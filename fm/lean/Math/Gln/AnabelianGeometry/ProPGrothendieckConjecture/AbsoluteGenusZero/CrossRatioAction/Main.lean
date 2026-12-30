import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf)

theorem mobius_crossRatio_fractionalLinear {K : Type} [Field K] {a b c d : K} (n : a * d ≠ b * c) {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : K} (h₁ : y₁ * (c * x₁ + d) = a * x₁ + b)
    (h₂ : y₂ * (c * x₂ + d) = a * x₂ + b) (h₃ : y₃ * (c * x₃ + d) = a * x₃ + b) (h₄ : y₄ * (c * x₄ + d) = a * x₄ + b) :
    xr y₁ y₂ y₃ y₄ = xr x₁ x₂ x₃ x₄ := by
  have z : ∀ {x y : K}, y * (c * x + d) = a * x + b → c * x + d ≠ 0 := fun {x y} h e => n (by
    rw [e, mul_zero] at h; linear_combination a * e + c * h)
  have s : ∀ {x y x' y' : K}, y * (c * x + d) = a * x + b → y' * (c * x' + d) = a * x' + b →
      y - y' = (x - x') * ((a * d - b * c) / ((c * x + d) * (c * x' + d))) := fun {x y x' y'} h h' => by
    rw [← mul_div_assoc, eq_div_iff (mul_ne_zero (z h) (z h'))]
    linear_combination (c * x' + d) * h - (c * x + d) * h'
  have t := div_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 n)) (mul_ne_zero (mul_ne_zero (z h₁) (z h₂)) (mul_ne_zero (z h₃) (z h₄)))
  rw [xr, xr, s h₄ h₁, s h₃ h₂, s h₄ h₂, s h₃ h₁, ← mul_div_mul_right _ ((x₄ - x₂) * (x₃ - x₁)) t]
  have := z h₁; have := z h₂; have := z h₃; have := z h₄
  congr 1 <;> field_simp

theorem xa_map {K L : Type} [Field K] [Field L] (f : K ≃+* L) (a b c d : K) : f (xr a b c d) = xr (f a) (f b) (f c) (f d) := by
  simp [xr]

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem xa_alg {x : F} (h : IsAlgebraic k x) : ∃ c, algebraMap k F c = x :=
  minpoly.mem_range_of_degree_eq_one k x (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))

theorem xa_ge (M : IntermediateField k F) (s : F ≃ₐ[M] F) : s ∈ Ge M := (_root_.mem_fixingSubgroup_iff _).2 fun y m => by
  obtain ⟨c, rfl⟩ := xa_alg (k := k) m
  exact s.commutes (algebraMap k M c)

theorem xa_conj {M : IntermediateField k F} (γ : RingAut F) (m : ∀ z, γ z ∈ M → z ∈ M) (s : Ge M) : ∃ s' : Ge M, ∀ z, s'.1 (γ z) = γ (s.1 z) :=
  ⟨⟨AlgEquiv.ofRingEquiv (f := (γ.symm.trans s.1.toRingEquiv).trans γ) fun y => by
    have := s.1.commutes ⟨γ.symm y, m _ (by simp)⟩
    change s.1 (γ.symm y) = γ.symm y at this
    change γ (s.1 (γ.symm y)) = y
    rw [this, RingEquiv.apply_symm_apply], xa_ge M _⟩, fun z => by
      change γ (s.1 (γ.symm (γ z))) = _
      rw [RingEquiv.symm_apply_apply]⟩

omit [IsAlgClosed k] in
theorem xa_zero {V : ValuationSubring F} (l : IsPlaceTrivialOnConstants k V) {c : k} (h : V.valuation (algebraMap k F c) < 1) : c = 0 := by
  by_contra n
  have := (V.valuation_le_one_iff _).2 (l.2 _ (isAlgebraic_algebraMap c⁻¹))
  have e : V.valuation (algebraMap k F c) * V.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ n, map_one, map_one]
  exact (mul_lt_one_of_lt_of_le h this).ne e

omit [IsAlgClosed k] in
theorem xa_val {V : ValuationSubring F} (l : IsPlaceTrivialOnConstants k V) {a b c d v v' : k} {x x' : F} (h : V.valuation (x - algebraMap k F v) < 1)
    (h' : V.valuation (x' - algebraMap k F v') < 1) (e : x' * (c • x + algebraMap k F d) = a • x + algebraMap k F b) : v' * (c * v + d) = a * v + b := by
  have q : ∀ t : k, V.valuation (algebraMap k F t) ≤ 1 := fun t => (V.valuation_le_one_iff _).2 (l.2 _ (isAlgebraic_algebraMap t))
  refine sub_eq_zero.1 (xa_zero l ?_)
  have : algebraMap k F (v' * (c * v + d) - (a * v + b)) = (x - algebraMap k F v) * algebraMap k F (a - c * v') +
      (x' - algebraMap k F v') * (algebraMap k F (-c) * (x - algebraMap k F v) + algebraMap k F (-(c * v + d))) := by
    simp only [Algebra.smul_def] at e
    simp only [map_sub, map_add, map_mul, map_neg]
    linear_combination e
  rw [this]
  refine V.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact mul_lt_one_of_lt_of_le h (q _)
  · refine mul_lt_one_of_lt_of_le h' (V.valuation.map_add_le ?_ (q _))
    rw [map_mul]; exact mul_le_one' (q _) h.le

omit [IsAlgClosed k] in
theorem xa_lt (V : ValuationSubring F) (γ : RingAut F) (y : F) : (V.comap γ.toRingHom).valuation y < 1 ↔ V.valuation (γ y) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap]
  simp
end
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  {M : IntermediateField k F} {h : Ge M →* P} {O : Subgroup P} {x x' : F} {v v' : Cusp₂ S → k}

theorem isLayerCoordinate_map_cuspidalAut {γ : RingAut F} {g : RingAut k} {κ : CuspidalAut S} (o : Og γ g) (X : ActsByCuspidalAut h γ κ) (c : IsLayerCoordinate h O x v) :
    IsLayerCoordinate h (CuspidalAut.mp κ O) (γ x) fun a => g (v (κ.1.2.2.symm a)) := by
  have bk : ∀ s' : Ge M, ∃ s : Ge M, ∀ z, s'.1 (γ z) = γ (s.1 z) := fun s' => by
    obtain ⟨s, e⟩ := xa_conj γ.symm (fun z m => by simpa using (X.1 (γ.symm z)).2 m) s'
    exact ⟨s, fun z => by simpa using (congrArg γ (e (γ z))).symm⟩
  refine ⟨fun z m => ?_, fun s' => ?_, fun V a l e => ?_⟩
  · obtain ⟨z, rfl⟩ := γ.surjective z
    have := c.1 ((X.1 z).1 m)
    clear m
    induction this using adjoin_induction with
    | mem y n => exact (show y = x from n) ▸ mem_adjoin_simple_self k (γ x)
    | algebraMap t => exact (o t).symm ▸ _root_.algebraMap_mem _ _
    | add _ _ _ _ i j => exact map_add γ _ _ ▸ add_mem i j
    | inv _ _ i => exact map_inv₀ γ _ ▸ inv_mem i
    | mul _ _ _ _ i j => exact map_mul γ _ _ ▸ mul_mem i j
  · obtain ⟨s, e⟩ := bk s'
    rw [X.2 s s' e, e, γ.injective.eq_iff, ← c.2.1]
    exact Subgroup.mem_map_iff_mem κ.1.1.injective
  · obtain ⟨a, rfl⟩ := κ.1.2.2.surjective a
    have i : ∀ s s' : Ge M, (∀ z, s'.1 (γ z) = γ (s.1 z)) → ((∀ y ∈ V.comap γ.toRingHom, (V.comap γ.toRingHom).valuation (s.1 y - y) < 1) ↔
        ∀ y ∈ V, V.valuation (s'.1 y - y) < 1) := fun s s' e => by
      rw [γ.surjective.forall (p := fun y => y ∈ V → _)]
      refine forall_congr' fun y => imp_congr Iff.rfl ?_
      rw [xa_lt, e, map_sub]
    have := c.2.2 (V.comap γ.toRingHom) a ⟨fun n => l.1 (top_unique fun y _ => ?_), fun y m => ?_⟩ (κ.1.1.injective.image_injective ?_)
    · simpa only [xa_lt, map_sub, o _, Equiv.symm_apply_apply] using this
    · obtain ⟨y, rfl⟩ := γ.surjective y
      exact n.ge (ValuationSubring.mem_top y)
    · obtain ⟨t, rfl⟩ := xa_alg m
      exact l.2 (γ _) ((o t).symm ▸ isAlgebraic_algebraMap _)
    · trans InertiaImage h V
      · refine Set.ext fun q => ⟨?_, ?_⟩
        · rintro ⟨_, ⟨s, m, rfl⟩, rfl⟩
          obtain ⟨s', e⟩ := xa_conj γ (fun z => (X.1 z).1) s
          exact ⟨s', (i s s' e).1 m, X.2 s s' e⟩
        · rintro ⟨s', m, rfl⟩
          obtain ⟨s, e⟩ := bk s'
          exact ⟨_, ⟨s, (i s s' e).2 m, rfl⟩, (X.2 s s' e).symm⟩
      · rw [e, ← Set.range_comp, show κ.1.1 ∘ a.1 = (κ.1.2.2 a).1 ∘ κ.1.2.1.mulLeft from funext (κ.2.2.2 a),
          κ.1.2.1.mulLeft.surjective.range_comp]

theorem xa_mem [IsGalois M F] (c : IsLayerCoordinate h O x v) (c' : IsLayerCoordinate h O x' v') : k⟮x'⟯ ≤ k⟮x⟯ := by
  rw [adjoin_simple_le_iff, ← mem_extendScalars c.1, ← InfiniteGalois.fixedField_fixingSubgroup (extendScalars c.1)]
  intro s
  exact (c'.2.1 ⟨s.1, xa_ge M _⟩).1 ((c.2.1 ⟨s.1, xa_ge M _⟩).2 (s.2 ⟨x, mem_adjoin_simple_self k x⟩))

theorem xa_two [IsAlgClosed F] [CharZero k] (mb : RationalGeneratorsMoebiusRelated) {C} (m : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h) (c : IsLayerCoordinate h O x v) (c' : IsLayerCoordinate h O x' v') {a₀ b₀ : Cusp₂ S} (n : v a₀ ≠ v b₀) :
    ∃ a b c d : k, a * d ≠ b * c ∧ x' * (c • x + algebraMap k F d) = a • x + algebraMap k F b ∧ ∀ e, v' e * (c * v e + d) = a * v e + b := by
  have := m.1.2.2.2.1
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M F := ⟨inferInstance, inferInstance⟩
  have : IsGalois M F := {}
  have pl : ∀ a : Cusp₂ S, ∃ V, IsPlaceTrivialOnConstants k V ∧ InertiaImage h V = Set.range a.1 := fun a => by
    obtain ⟨i, q, e⟩ := a.2
    obtain ⟨V, l, f⟩ := m.2.2.2.2.2.le (Or.inr ⟨i, q, rfl⟩)
    exact ⟨V, l, f.symm.trans (congrArg Set.range (funext e)).symm⟩
  have tr : Transcendental k x := fun al => n (by
    obtain ⟨t, rfl⟩ := xa_alg al
    have : ∀ y, t = v y := fun y => by
      obtain ⟨V, l, f⟩ := pl y
      exact sub_eq_zero.1 (xa_zero l (map_sub (algebraMap k F) _ _ ▸ c.2.2 V y l f))
    rw [← this, ← this])
  obtain ⟨a, b, d, e, i, j⟩ := mb k F x x' tr (le_antisymm (xa_mem c' c) (xa_mem c c'))
  refine ⟨a, b, d, e, i, j, fun y => ?_⟩
  obtain ⟨V, l, f⟩ := pl y
  exact xa_val l (c.2.2 V y l f) (c'.2.2 V y l f) j

omit [IsAlgClosed k] in
theorem xa_member : Og (1 : RingAut F) (1 : RingAut k) ∧ ActsByCuspidalAut h 1 (1 : CuspidalAut S) :=
  ⟨fun _ => rfl, fun _ => Iff.rfl, fun _ _ e => congrArg h (Subtype.ext (AlgEquiv.ext e))⟩
end

theorem xa_of (ly : LayersGenusZero) (mb : RationalGeneratorsMoebiusRelated) : FieldMapsMoveCrossRatios := by
  intro p _ n P _ _ _ S F _ _ _ M C h _ m u w ζ γ g fm o κ X
  have key : ∀ O a b, IsLayer₂ S O → ¬ SameCuspClass O a b → _ := fun O a b l t =>
    xa_two mb m (isLayerCoordinate_map_cuspidalAut o X (fm.2 O l).1) (fm.2 _ ((ly p n P S O l).2.2.2 κ).1).1 (a₀ := κ.1.2.2 a) (b₀ := κ.1.2.2 b) (by
      simpa only [Equiv.symm_apply_apply, g.injective.ne_iff] using mt (fm.1.sep O a b l).1 t)
  refine ⟨fun O a b c d l s _ => ?_, fun O a b c l s => ?_⟩ <;> obtain ⟨α, β, δ, ε, i, j, e⟩ := key O a b l s.1
  · rw [Tr, cr, mobius_crossRatio_fractionalLinear i (e _) (e _) (e _) (e _), cr, xa_map]
    simp only [Equiv.symm_apply_apply]
  · have e' := fun y => congrArg (algebraMap _ F) (e y)
    simp only [map_mul, map_add] at e'
    simp only [Algebra.smul_def] at j
    rw [wn, wn, mobius_crossRatio_fractionalLinear (fun q => i ((algebraMap _ F).injective (by simpa only [map_mul] using q))) (e' _) (e' _) (e' _) j, xa_map]
    simp only [Equiv.symm_apply_apply, o _]
end ProPGrothendieck.AbsoluteGenusZero

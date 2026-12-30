import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Classical
theorem kq_iff_mv_self {k K Ω : Type} [Field k] [NormedField K] [Field Ω] [Algebra k Ω] [Algebra K Ω] {d : ℕ} {t : Fin d → Ω} {R : Subalgebra K Ω}
    (h : ∀ z, z ∈ CoordinateIntegralClosure k t ↔ z ∈ integralClosure R Ω) {m : Ideal (integralClosure R Ω)} {x : RationalPoints₂ k t} (hm : ∀ y a, y.1 = a.1 → (y ∈ m ↔ x a = 0))
    (s : Ω →+* Ω) (σ : k →+* k) (hs : ∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c)) : StabilisesPoint m s ↔ MovesPointTo₃ s σ x x := by
  refine ⟨fun H a b e => ?_, fun H y z e => ?_⟩
  · let a' := a - algebraMap k _ (x a)
    let b' := b - algebraMap k _ (σ (x a))
    have h1 := H ⟨a', (h _).1 a'.2⟩ ⟨b', (h _).1 b'.2⟩ (by
      show b.1 - algebraMap k Ω _ = s (a.1 - algebraMap k Ω _)
      rw [map_sub, hs, e])
    rw [hm _ b' rfl, hm _ a' rfl] at h1
    have h2 := h1.2 (by simp [a'])
    simpa [b', sub_eq_zero] using h2
  · rw [hm z ⟨z, (h _).2 z.2⟩ rfl, hm y ⟨y, (h _).2 y.2⟩ rfl, H ⟨y, (h _).2 y.2⟩ ⟨z, (h _).2 z.2⟩ e, map_eq_zero]
theorem fieldRange_adjoin_eq_subfield_closure {k₀ K Ω : Type} [Field k₀] [Field K] [Field Ω] [Algebra k₀ K] [FiniteDimensional k₀ K] [Algebra K Ω] (A : Finset Ω) (T : Set Ω)
    (hT : T ⊆ Algebra.adjoin K (A : Set Ω)) : ∃ S : Finset Ω, (algebraMap (IntermediateField.adjoin K (A : Set Ω)) Ω).fieldRange =
      Subfield.closure (T ∪ S ∪ Set.range fun c : k₀ => algebraMap K Ω (algebraMap _ _ c)) := by
  let b := Module.finBasis k₀ K
  refine ⟨A ∪ Finset.univ.image fun i => algebraMap K Ω (b i), le_antisymm ?_ (Subfield.closure_le.2 ?_)⟩
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    show x ∈ _
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact Subfield.subset_closure (.inl (.inr (Finset.mem_union_left _ hx)))
    | algebraMap c =>
      rw [← b.sum_repr c, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (Subfield.subset_closure (.inr ⟨_, rfl⟩))
        (Subfield.subset_closure (.inl (.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
    | add x y _ _ h1 h2 => exact add_mem h1 h2
    | inv x _ h1 => exact inv_mem h1
    | mul x y _ _ h1 h2 => exact mul_mem h1 h2
  · rintro x ((h | h) | ⟨c, rfl⟩)
    · exact ⟨⟨x, IntermediateField.algebra_adjoin_le_adjoin K _ (hT h)⟩, rfl⟩
    · rcases Finset.mem_union.1 h with h | h
      · exact ⟨⟨x, IntermediateField.subset_adjoin K _ h⟩, rfl⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
        exact ⟨⟨_, IntermediateField.algebraMap_mem _ _⟩, rfl⟩
    · exact ⟨⟨_, IntermediateField.algebraMap_mem _ _⟩, rfl⟩
theorem exists_continuous_restriction_to_constants (p : ℕ) [Fact p.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra ℚ_[p] F] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] F Ω]
    [Algebra (Qb p) Ω] [IsScalarTower ℚ_[p] (Qb p) Ω] : ∃ r : (Ω ≃ₐ[F] Ω) →* padicAbsGaloisGroup p, Continuous r ∧ ∀ s c, s (algebraMap (Qb p) Ω c) = algebraMap _ Ω (r s c) := by
  let u : (Ω ≃ₐ[F] Ω) →* (Ω ≃ₐ[ℚ_[p]] Ω) := MonoidHom.mk' (fun s => s.restrictScalars ℚ_[p]) fun _ _ => rfl
  have h : ∀ s c, s (algebraMap (Qb p) Ω c) = algebraMap _ Ω (((AlgEquiv.restrictNormalHom (Qb p)).comp u) s c) := fun s c =>
    (AlgEquiv.restrictNormal_commutes (u s) _ c).symm
  refine ⟨_, continuous_of_continuousAt_one _ fun U hU => ?_, h⟩
  rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
  obtain ⟨S, hS⟩ := hU
  rw [Filter.mem_map, mem_nhds_one_galois_iff_exists_finset]
  exact ⟨S.image (algebraMap _ Ω), fun s hs => hS _ fun x hx => (algebraMap _ Ω).injective ((h s x).symm.trans (hs _ (Finset.mem_image_of_mem _ hx)))⟩
section
variable {k₀ k K Ω Q E : Type} [Field k₀] [Field k] [Field K] [Field Ω] [Algebra k₀ k] [Algebra k Ω] [Algebra K Ω] {d : ℕ} {t : Fin d → Ω} {R : Subalgebra K Ω} {F : IntermediateField K Ω}
  [Group Q] [Group E] (hA : ∀ z, z ∈ CoordinateIntegralClosure k t ↔ z ∈ integralClosure R Ω) (π : E →* (Ω ≃ₐ[F] Ω)) (σ : E →* (k ≃ₐ[k₀] k))
include hA
theorem exists_subgroup_mem_iff_mv_self (hF : R ≤ F.toSubalgebra) (x : RationalPoints₂ k t) : ∃ D : Subgroup E, ∀ e, e ∈ D ↔ MovesPointTo₃ (π e) (σ e) x x := by
  have kp : ∀ e, ∀ z ∈ CoordinateIntegralClosure k t, π e z ∈ CoordinateIntegralClosure k t := fun e z hz => by
    let s : Ω →ₐ[R] Ω := { (π e : Ω →+* Ω) with commutes' := fun y => (π e).commutes ⟨y, hF y.2⟩ }
    exact (hA _).2 (IsIntegral.map s ((hA z).1 hz))
  refine ⟨⟨⟨⟨{e | MovesPointTo₃ (π e) (σ e) x x}, fun {e f} he hf u v h => ?_⟩, fun u v h => ?_⟩, fun {e} he u v h => ?_⟩, fun _ => Iff.rfl⟩
  · rw [map_mul] at h
    rw [he ⟨_, kp f _ u.2⟩ v h, hf u _ rfl, map_mul]; rfl
  · rw [map_one] at h
    rw [map_one, show v = u from Subtype.ext h]; rfl
  · rw [he v u (by rw [h, map_inv]; exact ((π e).apply_symm_apply _).symm), map_inv]
    exact ((σ e).symm_apply_apply _).symm
theorem exists_eq_conj_of_mv_self (j : Q →* E) (κ : E →* MulAut Q) (hi : Function.Injective j) (hk : π.ker = j.range) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹)
    (hm : ∀ m : Ideal (integralClosure R Ω), m.IsMaximal ↔ ∃ x : RationalPoints₂ k t, ∀ y a, y.1 = a.1 → (y ∈ m ↔ x a = 0))
    (hu : ∀ m : Ideal (integralClosure R Ω), m.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ m) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e)
    (x : RationalPoints₂ k t) (e : E) (he : MovesPointTo₃ (π e) (σ e) x x) (h1 : σ e = 1) : ∃ q, κ e = MulAut.conj q := by
  let i : integralClosure R Ω →+* CoordinateIntegralClosure k t := (algebraMap _ Ω).codRestrict _ fun z => (hA _).2 z.2
  obtain ⟨f, h2, h3⟩ := hu ((RingHom.ker x).comap i) ((hm _).2 ⟨x, fun y u h => by
    rw [show u = i y from Subtype.ext h.symm, Ideal.mem_comap, RingHom.mem_ker]⟩) (π e) fun y z h => by
      rw [Ideal.mem_comap, RingHom.mem_ker, map_sub, map_sub, he (i y) (i z) h, h1]
      exact sub_self _
  obtain ⟨q, h4⟩ : e * f⁻¹ ∈ j.range := hk.le (by rw [MonoidHom.mem_ker, map_mul, map_inv, h2, mul_inv_cancel])
  refine ⟨q, MulEquiv.ext fun u => hi ((hκ e u).trans ?_)⟩
  show _ = j (q * u * q⁻¹)
  rw [map_mul, map_mul, map_inv, h4, show j u = f * j u * f⁻¹ from eq_mul_inv_of_mul_eq (h3 u).symm]
  conv_lhs => rw [h3 u]
  group
end
theorem higherBaseNormalForm_of_baseNormalisation : ActionPropertyDictionary → BaseNormalisation → RationalPointProperties → DecompositionGroupConj → HigherBaseNormalForm := by
  intro dx no _ lod p _ K Ω Q E _ _ _ _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g a b j π hp hF hR hs hpro hj hi hπ ho hk hu
  subst hF hR
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let _ : Algebra ℚ_[p] Ω := ((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨c⟩ : Nonempty (Qb p →ₐ[ℚ_[p]] Ω) := ⟨IsAlgClosed.lift⟩
  let _ : Algebra (Qb p) Ω := c.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun x => (c.commutes x).symm
  have : IsScalarTower ℚ_[p] (IntermediateField.adjoin K (A : Set Ω)) Ω := .of_algebraMap_eq fun _ => rfl
  have hc : ∀ x : ℚ_[p], algebraMap K Ω (algebraMap _ _ x) = algebraMap (Qb p) Ω (algebraMap _ _ x) := fun x => (c.commutes x).symm
  obtain ⟨r, cr, hr⟩ := exists_continuous_restriction_to_constants p (IntermediateField.adjoin K (A : Set Ω)) Ω
  obtain ⟨d, t, ht, tb, hA, hm⟩ := no ℚ_[p] K (Qb p) Ω A hc
  obtain ⟨S, hS⟩ := fieldRange_adjoin_eq_subfield_closure (k₀ := ℚ_[p]) A (Set.range t) (Set.range_subset_iff.2 ht)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  have hq : ∀ q, π (j q) = 1 := fun q => hk.ge ⟨q, rfl⟩
  let Z : Ac Y := { E := E, j := j, κ := κ, pr := r.comp π, con := ⟨hj, hi, cr.comp hπ⟩,
                    inn := fun e q => ⟨hκ e q, by rw [MonoidHom.comp_apply, hq, map_one]⟩ }
  choose De hD using exists_subgroup_mem_iff_mv_self hA π (r.comp π) (IntermediateField.algebra_adjoin_le_adjoin K _)
  let W : HigherBaseExtension Z :=
    { Ω := Ω, F := IntermediateField.adjoin K (A : Set Ω), d := d, t := t, S := S, π := π, De := De, tb := tb, con := ⟨hπ, ho, hk⟩
      gen := by rw [hS]; simp only [hc]
      pr := fun e => hr (π e)
      de := hD
      unr := fun x e he => exists_eq_conj_of_mv_self hA π (r.comp π) j κ hi hk hκ hm hu x e ((hD x e).1 he) }
  have H := fun B m => dx.1 p Y Z B K Ω _ (Algebra.adjoin K (A : Set Ω)) m π hc W.pr
  have H0 := (H ⊤ ⊤ fun e => iff_of_true (fun _ _ _ => Iff.rfl) trivial).2.2
  have H1 : ∀ m : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), m.IsMaximal → ∃ x, ∀ e, StabilisesPoint m (π e) ↔ e ∈ De x := fun m h =>
    ((hm m).1 h).imp fun x hx e => (kq_iff_mv_self hA hx (π e) (r (π e)) (hr (π e))).trans (hD x e).symm
  refine ⟨‹_›, Y, Z, W, fun ⟨m, h, o⟩ => ?_, fun ⟨m, h, w⟩ => ?_, Iff.rfl, H0.2.2.2, H0.1.1, H0.2.1.1, id⟩
  · obtain ⟨x, hx⟩ := H1 m h
    exact ⟨x, (dx.2 p Y Z _ (lod p Y Z W x).1).1 ((H _ m hx).1.1 o)⟩
  · obtain ⟨x, hx⟩ := H1 m h
    exact ⟨x, (H _ m hx).2.1.1 w⟩
end ProPGrothendieck.SurfaceActionLimitTower.M

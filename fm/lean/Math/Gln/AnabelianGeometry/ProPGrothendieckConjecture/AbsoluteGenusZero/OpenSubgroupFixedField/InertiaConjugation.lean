import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
theorem exists_idempotent_mean_twisted_action {k V D : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [Group D] (Z : Subfield k) (ψ : D →* k) [Finite (D ⧸ ψ.ker)] (R : D →* Module.End k V)
    (r1 : ∀ d, ψ d = 1 → R d = 1) (hZ : ∀ d, ψ d ∈ Z) : ∃ ε : Module.End k V, ε ∈ Submodule.span Z (Set.range R) ∧ ε * ε = ε ∧ ∀ v, v ∈ ε.range ↔ ∀ d, ψ d • R d v = v := by
  let χ : D →* Module.End k V := { toFun := fun d => ψ d • R d, map_one' := by simp, map_mul' := fun x y => by simp [smul_smul, mul_comm] }
  let φ : D ⧸ ψ.ker →* Module.End k V := QuotientGroup.lift _ χ fun d m => by
    have m' : ψ d = 1 := m
    show ψ d • R d = 1
    rw [r1 d m', m', one_smul]
  have := Fintype.ofFinite (D ⧸ ψ.ker)
  let c : k := Fintype.card (D ⧸ ψ.ker)
  have c0 : c ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let ε : Module.End k V := c⁻¹ • ∑ q, φ q
  have a : ∀ q, φ q * ε = ε := fun q => by
    simp only [ε, mul_smul_comm, Finset.mul_sum, ← map_mul]
    rw [Equiv.sum_comp (Equiv.mulLeft q) φ |>.symm]
    rfl
  have b : ∀ v, (∀ q, φ q v = v) → ε v = v := fun v h => by
    simp only [ε, LinearMap.smul_apply, LinearMap.sum_apply, h, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ c0, one_smul]
  refine ⟨ε, ?_, LinearMap.ext fun v => b _ fun q => LinearMap.congr_fun (a q) v, fun v => ⟨?_, fun h => ⟨v, b v fun q => ?_⟩⟩⟩
  · refine Submodule.smul_mem _ (⟨c⁻¹, inv_mem (natCast_mem Z _)⟩ : Z) (sum_mem fun q _ => ?_)
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
    exact Submodule.smul_mem _ (⟨ψ d, hZ d⟩ : Z) (Submodule.subset_span ⟨d, rfl⟩)
  · rintro ⟨w, rfl⟩ d
    exact LinearMap.congr_fun (a d) w
  · obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
    exact h d
variable {p : ℕ} [Fact p.Prime] {G N E : Type} [Group G] [TopologicalSpace G] [Group N] [TopologicalSpace N] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable (p) in
def padicComplexHomsSubmodule (S : Set G) : Submodule ℂ_[p] (G → ℂ_[p]) where
  carrier := PadicComplexHoms p S
  add_mem' := fun ⟨a, b, c⟩ ⟨a', b', c'⟩ => ⟨a.add a', fun x y => by simp only [Pi.add_apply, b, b']; ring, fun x m => by simp [c x m, c' x m]⟩
  zero_mem' := ⟨continuous_const, fun _ _ => (add_zero _).symm, fun _ _ => rfl⟩
  smul_mem' := fun r _ ⟨a, b, c⟩ => ⟨a.const_smul r, fun x y => by simp only [Pi.smul_apply, b, smul_add], fun x m => by simp [c x m]⟩
theorem mem_hc_of_mem_span {S : Set G} (l : Submodule.span ℂ_[p] (PadicComplexHoms p S)) : l.1 ∈ PadicComplexHoms p S := (Submodule.span_eq (padicComplexHomsSubmodule p S)).le l.2
theorem hc_apply_conj {S : Set G} {l} (h : l ∈ PadicComplexHoms p S) (x y : G) : l (x * y * x⁻¹) = l y := by
  have := h.2.1 (x * y * x⁻¹) x
  rw [inv_mul_cancel_right, h.2.1, add_comm] at this
  exact (add_right_cancel this).symm
theorem exists_conj_representation_span_hc (J : N →* E) (je : Topology.IsEmbedding J) {S : Set N} {S' : Set G} (f : G →* N) (bij : Set.BijOn (· ∘ f) (PadicComplexHoms p S) (PadicComplexHoms p S')) (Γ : Subgroup E)
    (hΓ : ∀ (e : Γ) x, ∃ y, J y = e * J x * e.1⁻¹ ∧ (x ∈ S → y ∈ S)) : ∃ ρ : Γ →* Module.End ℂ_[p] (Fin 1 → Submodule.span ℂ_[p] (PadicComplexHoms p S')),
      ∀ (e : Γ) l u v, J (f v) = e * J (f u) * e.1⁻¹ → (ρ e l 0).1 v = (l 0).1 u := by
  choose c hc hS using hΓ
  have cc : ∀ e, Continuous (c e) := fun e => je.continuous_iff.2 (by
    rw [show J ∘ c e = fun x => e * J x * e.1⁻¹ from funext (hc e)]
    have := je.continuous
    fun_prop)
  have cm : ∀ e x y, c e (x * y) = c e x * c e y := fun e x y => je.injective (by simp [hc])
  let τ : Γ →* Module.End ℂ_[p] (padicComplexHomsSubmodule p S) :=
    { toFun := fun e => (LinearMap.funLeft ℂ_[p] ℂ_[p] (c e⁻¹)).restrict fun l m => ⟨m.1.comp (cc _), fun x y => (congrArg l (cm _ x y)).trans (m.2.1 _ _), fun x o => m.2.2 _ (hS _ x o)⟩
      map_one' := LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (je.injective (by simp [hc])))
      map_mul' := fun a b => LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (je.injective (by simp [hc, mul_assoc]))) }
  let T : padicComplexHomsSubmodule p S →ₗ[ℂ_[p]] (Fin 1 → Submodule.span ℂ_[p] (PadicComplexHoms p S')) := LinearMap.pi fun _ =>
    (LinearMap.funLeft ℂ_[p] ℂ_[p] f).restrict fun l m => Submodule.subset_span (bij.1 m)
  let Φ := LinearEquiv.ofBijective T ⟨fun a b h => Subtype.ext (bij.2.1 a.2 b.2 (congrArg (·.1) (congrFun h 0))), fun l => by
    obtain ⟨m, o, w⟩ := bij.2.2 (mem_hc_of_mem_span (l 0))
    exact ⟨⟨m, o⟩, funext fun i => Subsingleton.elim 0 i ▸ Subtype.ext w⟩⟩
  refine ⟨Φ.conjRingEquiv.toMonoidHom.comp τ, fun e l u v h => ?_⟩
  obtain ⟨l, rfl⟩ := Φ.surjective l
  show (Φ (τ e (Φ.symm (Φ l))) 0).1 v = _
  rw [Φ.symm_apply_apply]
  exact congrArg l.1 (je.injective (by simp [hc, h, mul_assoc]))
theorem exists_idempotent_character_part {D : Type} [Group D] [TopologicalSpace D] (j : D →* E) (je : Topology.IsEmbedding j) (ψ : D →* ℂ_[p]) [Finite (D ⧸ ψ.ker)] {S : Set ψ.ker} {S' : Set G}
    (f : G →* ψ.ker) (fs : Function.Surjective f) (bij : Set.BijOn (· ∘ f) (PadicComplexHoms p S) (PadicComplexHoms p S')) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* Module.End ℂ_[p] H)
    (hS : ∀ (e : E) (x y : ψ.ker), j y = e * j x * e⁻¹ → x ∈ S → y ∈ S) (hΓ : ∀ e, e ∈ Γ ↔ ∀ x, ∃ y, j y = e * j x * e⁻¹ ∧ ψ y = ψ x)
    (hH : ∀ l, l ∈ H ↔ l ∈ PadicComplexHoms p S ∧ ∀ (d : D) x, l (MulAut.conjNormal d x) = ψ d * l x)
    (hη : ∀ (e : Γ) (l : H) (x y : ψ.ker), j y.1 = e.1 * j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) (h0 : H ≠ ⊥) :
    ∃ (ρ : Γ →* Module.End ℂ_[p] (Fin 1 → Submodule.span ℂ_[p] (PadicComplexHoms p S'))) (ε : Module.End ℂ_[p] _) (T : H →ₗ[ℂ_[p]] _),
      (∀ (e : Γ) l u v, j (f v) = e * j (f u) * e.1⁻¹ → (ρ e l 0).1 v = (l 0).1 u) ∧ (∀ e, Commute ε (ρ e) ∧ T ∘ₗ η e = ρ e ∘ₗ T) ∧
      ε ∈ Submodule.span (Subfield.closure (Set.range ψ)) (ρ '' {e | e.1 ∈ j.range}) ∧ ε * ε = ε ∧ ε ≠ 0 ∧ ε.range = T.range := by
  have hc : ∀ (e : Γ) (x : ψ.ker), ∃ y : ψ.ker, j y = e * j x * e.1⁻¹ := fun e x => let ⟨y, a, b⟩ := (hΓ _).1 e.2 x; ⟨⟨y, b.trans x.2⟩, a⟩
  obtain ⟨ρ, hρ⟩ := exists_conj_representation_span_hc (p := p) (j.comp ψ.ker.subtype) (je.comp .subtypeVal) f bij Γ fun e x => let ⟨y, a⟩ := hc e x; ⟨y, a, hS e x y a⟩
  replace hρ : ∀ (e : Γ) l u v, j (f v) = e * j (f u) * e.1⁻¹ → (ρ e l 0).1 v = (l 0).1 u := hρ
  have hu : ∀ (e : Γ) v, ∃ u, j (f v) = e * j (f u) * e.1⁻¹ := fun e v => by
    obtain ⟨y, a⟩ := hc e⁻¹ (f v)
    obtain ⟨u, rfl⟩ := fs y
    exact ⟨u, by simp [a, mul_assoc]⟩
  have ex : ∀ a b : Fin 1 → Submodule.span ℂ_[p] (PadicComplexHoms p S'), (∀ v, (a 0).1 v = (b 0).1 v) → a = b := fun a b h =>
    funext fun i => Subsingleton.elim 0 i ▸ Subtype.ext (funext h)
  have cj : ∀ d x, ψ (d * x * d⁻¹) = ψ x := fun d x => by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  let g : D →* Γ := j.codRestrict Γ fun d => (hΓ _).2 fun x => ⟨d * x * d⁻¹, by simp, cj d x⟩
  have r1 : ∀ d, ψ d = 1 → ρ.comp g d = 1 := fun d m => LinearMap.ext fun l => ex _ _ fun v => by
    obtain ⟨t, e⟩ := fs ⟨d, m⟩
    refine (hρ (g d) l (t⁻¹ * v * t⁻¹⁻¹) v (by simp [e, g, mul_assoc])).trans (hc_apply_conj (mem_hc_of_mem_span _) _ _)
  obtain ⟨ε, a, b, c⟩ := exists_idempotent_mean_twisted_action (Subfield.closure (Set.range ψ)) ψ (ρ.comp g) r1 fun d => Subfield.subset_closure ⟨d, rfl⟩
  let T : H →ₗ[ℂ_[p]] (Fin 1 → Submodule.span ℂ_[p] (PadicComplexHoms p S')) := LinearMap.pi fun _ =>
    (LinearMap.funLeft ℂ_[p] ℂ_[p] f).restrict fun l m => Submodule.subset_span (bij.1 ((hH l).1 m).1)
  have hT : ∀ l v, (T l 0).1 v = l.1 (f v) := fun _ _ => rfl
  have cn : ∀ (d : D) u v, j (f v) = g d * j (f u) * (g d).1⁻¹ ↔ f v = MulAut.conjNormal d (f u) := fun d u v => by
    rw [Subtype.ext_iff, ← je.injective.eq_iff]; simp [g]
  have rg : ε.range = T.range := SetLike.ext fun w => (c w).trans ⟨fun h => by
    obtain ⟨l, o, e⟩ := bij.2.2 (mem_hc_of_mem_span (w 0))
    refine ⟨⟨l, (hH l).2 ⟨o, fun d x => ?_⟩⟩, ex _ _ (congrFun e)⟩
    obtain ⟨u, rfl⟩ := fs x
    obtain ⟨v, k⟩ := fs (MulAut.conjNormal d (f u))
    have := congrFun (congrArg (·.1) (congrFun (h d) 0)) v
    rw [← k]
    exact (congrFun e v).trans (this.symm.trans (congrArg (ψ d * ·) ((hρ _ w u v ((cn d u v).2 k)).trans (congrFun e u).symm))), by
    rintro ⟨l, rfl⟩ d
    refine ex _ _ fun v => ?_
    obtain ⟨u, k⟩ := hu (g d) v
    rw [hT, (cn d u v).1 k, ((hH _).1 l.2).2]
    exact congrArg (ψ d * ·) (hρ _ _ u v k)⟩
  refine ⟨ρ, ε, T, hρ, fun e => ⟨?_, LinearMap.ext fun l => ex _ _ fun v => ?_⟩, Submodule.span_mono ?_ a, b, fun z => h0 ?_, rg⟩
  · refine Submodule.span_induction (p := fun A _ => Commute A (ρ e)) ?_ (Commute.zero_left _) (fun _ _ _ _ => Commute.add_left) (fun r _ _ h => h.smul_left r) a
    rintro _ ⟨d, rfl⟩
    obtain ⟨y, k, o⟩ := (hΓ _).1 e.2 d
    have := r1 (y * d⁻¹) (by rw [map_mul, o, ← map_mul, mul_inv_cancel, map_one])
    have k' : e * g d = g (y * d⁻¹) * (g d * e) := Subtype.ext (by simp [g, k])
    show ρ _ * _ = _ * ρ _
    rw [← map_mul, ← map_mul, k', map_mul ρ (g (y * d⁻¹))]
    exact ((congrArg (· * _) this).trans (one_mul _)).symm
  · obtain ⟨u, k⟩ := hu e v
    exact (hη e l _ _ k).trans (hρ e (T l) u v k).symm
  · rintro _ ⟨d, rfl⟩
    exact ⟨g d, ⟨d, rfl⟩, rfl⟩
  · refine eq_bot_iff.2 fun l m => funext fun x => ?_
    obtain ⟨v, rfl⟩ := fs x
    have : T ⟨l, m⟩ = 0 := by simpa [z] using rg.ge ⟨_, rfl⟩
    exact congrFun (congrArg (·.1) (congrFun this 0)) v
open Multiplicative ProPGrothendieck.CuspidalExtension in
theorem conj_mem_sUnion_inertia {r : ℕ} {B P : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] [T2Space E] {χ : B →* ℤ_[p]ˣ} (X : Mx χ 0 r P E)
    (e : E) (x y : P) (h : X.j y = e * X.j x * e⁻¹) (m : x ∈ ⋃₀ CuspidalInertiaGroups X.S) : y ∈ ⋃₀ CuspidalInertiaGroups X.S := by
  have ex : ∀ q, ∃ y, X.j y = e * X.j q * e⁻¹ := fun q => (X.ex _).1 (by simp [(X.ex _).2 ⟨q, rfl⟩])
  choose σ hσ using ex
  obtain ⟨_, rfl | ⟨i, q, rfl⟩, m⟩ := m
  · exact ⟨_, Or.inl rfl, X.inj (by simp [h, show x = 1 from m])⟩
  obtain ⟨t, rfl⟩ := m
  obtain ⟨i', k⟩ := (X.mark e σ hσ).1 i
  obtain ⟨s, k⟩ := isConj_iff.1 k
  have c := fun i => (X.S.c i).continuous
  have d := X.j.continuous
  have w : ∀ t : ℤ_[p], e * X.j (X.S.c i (ofAdd t)) * e⁻¹ = X.j (s * X.S.c i' (ofAdd (χ (X.π e) * t)) * s⁻¹) := fun t => by
    refine PadicInt.denseRange_natCast.induction_on t (isClosed_eq ((continuous_const.mul (d.comp ((c i).comp continuous_ofAdd))).mul continuous_const) (d.comp (by
      have := (c i').comp (continuous_ofAdd.comp (continuous_const_mul (χ (X.π e) : ℤ_[p])))
      exact (continuous_const.mul this).mul continuous_const))) fun n => ?_
    rw [mul_comm _ (n : ℤ_[p]), ← nsmul_eq_mul, ← nsmul_one, ofAdd_nsmul, ofAdd_nsmul, map_pow, map_pow, map_pow, ← conj_pow, ← conj_pow, k, map_pow, hσ]
  refine ⟨_, Or.inr ⟨i', σ q * s, rfl⟩, ofAdd (χ (X.π e) * toAdd t), X.inj ?_⟩
  have := w (toAdd t)
  rw [ofAdd_toAdd] at this
  show X.j (σ q * s * _ * (σ q * s)⁻¹) = _
  rw [mul_inv_rev, mul_assoc, mul_assoc, map_mul, ← mul_assoc s, ← mul_assoc (s * _), map_mul, ← this, h, map_inv, hσ]
  simp [mul_assoc]
end ProPGrothendieck.AbsoluteGenusZero

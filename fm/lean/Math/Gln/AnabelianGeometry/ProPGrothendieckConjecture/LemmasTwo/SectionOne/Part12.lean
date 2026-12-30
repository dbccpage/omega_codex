import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable {p : ℕ} [Fact p.Prime]
theorem motive_pullback_of_hom_of_linearEquiv {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra Ω Ω'] {r : ℕ} {C : Fin r → IntermediateField Ω Ω'} {Γ Γ' H H' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ']
    [AddCommGroup H] [Module ℂ_[p] H] [AddCommGroup H'] [Module ℂ_[p] H'] {π : Γ → Ω → Ω} {η : Γ →* End ℂ_[p] H} {π' : Γ' → Ω → Ω} {η' : Γ' →* End ℂ_[p] H'} {Z : Subfield ℂ_[p]}
    {ε : End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)} {d : ℕ} {T : Fin d → H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C} (φ : Γ' →* Γ) (hφ : Continuous φ) (Φ : H' ≃ₗ[ℂ_[p]] H) (hπ : ∀ e, π' e = π (φ e))
    (hη : ∀ e l, Φ (η' e l) = η (φ e) (Φ l)) (h : AbsoluteGenusZero.IsCurveMotiveRealization C π η Z ε (Set.range T)) : AbsoluteGenusZero.IsCurveMotiveRealization C π' η' Z ε (Set.range fun i => T i ∘ₗ Φ.toLinearMap) := by
  obtain ⟨σ, a, ρ, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨σ.comp φ, fun e => a (φ e), fun e => ρ (φ e), fun i => ⟨(h1 i).1, fun z m => ⟨((h1 i).2 z m).1.preimage hφ, fun e e' => by have := ((h1 i).2 z m).2 (φ e) (φ e'); rwa [← map_mul] at this⟩⟩,
    fun e => ⟨hπ e ▸ (h2 _).1, (h2 _).2.1, ?_⟩, h3, h4, h5, h6.trans ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine LinearMap.ext fun l => ?_
    have := LinearMap.congr_fun ((h2 (φ e)).2.2 (T i) ⟨i, rfl⟩) (Φ l)
    simpa [hη] using this
  · rw [iSup_range, iSup_range]
    exact iSup_congr fun i => (LinearEquiv.range_comp Φ (T i)).symm
section
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
variable (p) in
def additiveMapsSubmodule (S : Set G) : Submodule ℂ_[p] (G → ℂ_[p]) where
  carrier := AbsoluteGenusZero.PadicComplexHoms p S
  add_mem' {l l'} a b := ⟨a.1.add b.1, fun x y => by simp only [Pi.add_apply, a.2.1, b.2.1]; ring, fun x m => by simp [a.2.2 x m, b.2.2 x m]⟩
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  smul_mem' c l a := ⟨a.1.const_smul c, fun x y => by simp only [Pi.smul_apply, a.2.1, smul_add], fun x m => by simp [a.2.2 x m]⟩
variable {S : Set G} {l : G → ℂ_[p]}
theorem lq_one (h : l ∈ AbsoluteGenusZero.PadicComplexHoms p S) : l 1 = 0 := by simpa using h.2.1 1 1
theorem lq_inv (h : l ∈ AbsoluteGenusZero.PadicComplexHoms p S) (x : G) : l x⁻¹ = -l x := eq_neg_of_add_eq_zero_left (by rw [← h.2.1, inv_mul_cancel, lq_one h])
theorem conj_invariant_of_hasTopPowerWeightCofinally (h : l ∈ AbsoluteGenusZero.PadicComplexHoms p S) (a b : G) : l (a * b * a⁻¹) = l b := by rw [h.2.1, h.2.1, lq_inv h]; ring
theorem lq_bij [CompactSpace G] [T2Space G'] {S' : Set G'} (f : G →* G') (fc : Continuous f) (fs : Surjective f) (h1 : ∀ x ∈ S, f x ∈ S') (h2 : ∀ y ∈ S', ∃ x ∈ S, f x = y)
    (hk : ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p S, ∀ x, f x = 1 → l x = 0) {H : Submodule ℂ_[p] (G → ℂ_[p])} {H' : Submodule ℂ_[p] (G' → ℂ_[p])} (hH : (H : Set (G → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p S)
    (hH' : (H' : Set (G' → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p S') : ∃ Φ : H' ≃ₗ[ℂ_[p]] H, ∀ l x, (Φ l).1 x = l.1 (f x) := by
  have a : ∀ l ∈ H', LinearMap.funLeft ℂ_[p] ℂ_[p] f l ∈ H := fun l m => by
    replace m := hH'.le m
    exact hH.ge ⟨m.1.comp fc, fun x y => by simp [LinearMap.funLeft_apply, m.2.1], fun x k => m.2.2 _ (h1 x k)⟩
  refine ⟨.ofBijective ((LinearMap.funLeft _ _ f).restrict a) ⟨fun l l' e => Subtype.ext (fs.injective_comp_right (congrArg (·.1) e)), fun l => ?_⟩, fun l x => rfl⟩
  have m := hH.le l.2
  have k : ∀ x y, f x = f y → l.1 x = l.1 y := fun x y e => by
    have := hk _ m (x * y⁻¹) (by simp [e])
    rw [m.2.1, lq_inv m] at this
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  have w : ∀ x, l.1 (surjInv fs (f x)) = l.1 x := fun x => k _ _ (surjInv_eq fs _)
  refine ⟨⟨fun y => l.1 (surjInv fs y), hH'.ge ⟨?_, fun x y => ?_, fun y o => ?_⟩⟩, Subtype.ext (funext w)⟩
  · exact (fc.isClosedMap.isQuotientMap fc fs).continuous_iff.2 (by convert m.1 using 1; exact funext w)
  · rw [← m.2.1]; exact k _ _ (by simp [surjInv_eq])
  · obtain ⟨x, a, rfl⟩ := h2 y o
    exact (w x).trans (m.2.2 x a)
end
theorem mulAut_inv_mem_of_finite_index {P : Type} [Group P] (O : Subgroup P) (h0 : O.index ≠ 0) (s : MulAut P) (h : ∀ x ∈ O, s x ∈ O) : ∀ x ∈ O, s⁻¹ x ∈ O := by
  have le : O.map s.toMonoidHom ≤ O := by rintro _ ⟨x, m, rfl⟩; exact h x m
  have i : (O.map s.toMonoidHom).index = O.index := Subgroup.index_map_equiv _ _
  have t := Subgroup.relIndex_mul_index le
  rw [i] at t
  have o : (O.map s.toMonoidHom).relIndex O = 1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) (t.trans (one_mul _).symm)
  intro x m
  obtain ⟨y, k, rfl⟩ := Subgroup.relIndex_eq_one.1 o m
  show s⁻¹ (s y) ∈ O
  rw [MulAut.inv_apply_self]; exact k
section
variable {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {χ : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ}
omit [Pf P] [Pf E] in
theorem lq_im (X : Mx χ g n P E) (O : OpenSubgroup P) (e : E) (h : ∀ x ∈ O, KernelConj X e x ∈ O) : ∀ x ∈ O, KernelConj X e⁻¹ x ∈ O := by
  obtain ⟨a, ha⟩ := X.S.pro O
  rw [map_inv]
  exact mulAut_inv_mem_of_finite_index O.toSubgroup (by rw [ha]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero) _ h
theorem lq_dat (X : Mx χ g n P E) (O : OpenSubgroup P) : ∃ (N : Subgroup E) (Δ : Subgroup N) (_ : Δ.Normal) (H : Submodule ℂ_[p] (O → ℂ_[p])) (ϖ : N ⧸ Δ → Ω → Ω) (η : N ⧸ Δ →* End ℂ_[p] H),
    (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, X.j y = e * X.j x * e⁻¹) ∧ (∀ e, e ∈ Δ ↔ ∃ x : O, X.j x = e.1) ∧ (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S} ∧ (∀ e : N, ϖ e = X.π e) ∧
    ∀ (e : N) (l : H) (x y : O), X.j y = e * X.j x * e.1⁻¹ → (η e l).1 y = l.1 x := by
  have c0 : ∀ e, (∀ x : O, ∃ y : O, X.j y = e * X.j x * e⁻¹) ↔ ∀ x ∈ O, KernelConj X e x ∈ O := fun e => ⟨fun h x m => by
    obtain ⟨y, k⟩ := h ⟨x, m⟩
    rw [← j_kernelConj] at k
    exact X.inj k ▸ y.2, fun h x => ⟨⟨_, h x x.2⟩, j_kernelConj X e x⟩⟩
  let N : Subgroup E :=
    { carrier := {e | ∀ x ∈ O, KernelConj X e x ∈ O}
      mul_mem' := fun a b x m => by rw [map_mul]; exact a _ (b x m)
      one_mem' := fun x m => by simpa using m
      inv_mem' := fun a => lq_im X O _ a }
  let Δ : Subgroup N := (O.toSubgroup.map X.j.toMonoidHom).subgroupOf N
  have hΔ : ∀ e, e ∈ Δ ↔ ∃ x : O, X.j x = e.1 := fun e => ⟨fun ⟨x, m, k⟩ => ⟨⟨x, m⟩, k⟩, fun ⟨x, k⟩ => ⟨x, x.2, k⟩⟩
  have nΔ : Δ.Normal := ⟨fun e m a => (hΔ _).2 (by
    obtain ⟨x, k⟩ := (hΔ _).1 m
    exact ⟨⟨_, a.2 x x.2⟩, by rw [j_kernelConj, k]; rfl⟩)⟩
  let c : N → O → O := fun e x => ⟨KernelConj X e.1 x.1, e.2 x x.2⟩
  let H := additiveMapsSubmodule p {x : O | x.1 ∈ ⋃₀ CuspGroups₄ X.S}
  have hc : ∀ e, ∀ l ∈ H, LinearMap.funLeft ℂ_[p] ℂ_[p] (c e) l ∈ H := fun e l m =>
    ⟨m.1.comp (Continuous.subtype_mk (continuous_kernelConj_apply X continuous_const continuous_subtype_val) _), fun x y => by
      show l (c e (x * y)) = l (c e x) + l (c e y)
      rw [← m.2.1]; exact congrArg l (Subtype.ext (map_mul _ _ _)), fun x k => m.2.2 _ (by
      obtain ⟨z, a, b⟩ := cusp_union_conj_stable X rfl e.1 x.1 k
      rw [← j_kernelConj] at b
      show KernelConj X e.1 x.1 ∈ ⋃₀ CuspGroups₄ X.S
      exact X.inj b ▸ a)⟩
  have ci : ∀ (e : N) (y : O), X.j (c e⁻¹ y) = e.1⁻¹ * X.j y * e.1 := fun e y => by
    show X.j (KernelConj X (e.1)⁻¹ y.1) = _
    rw [j_kernelConj, inv_inv]
  let η₀ : N →* End ℂ_[p] H :=
    { toFun := fun e => (LinearMap.funLeft _ _ (c e⁻¹)).restrict (hc e⁻¹)
      map_one' := LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (Subtype.ext (by simp [c])))
      map_mul' := fun a b => LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (Subtype.ext (by simp [c, map_mul]))) }
  refine ⟨N, Δ, nΔ, H, fun q => QuotientGroup.lift Δ (X.π.toMonoidHom.comp N.subtype) (fun e m => ?_) q, QuotientGroup.lift Δ η₀ fun e m => ?_, fun e => (c0 e).symm, hΔ, rfl, fun e => rfl, fun e l x y k => ?_⟩
  · obtain ⟨x, k⟩ := (hΔ e).1 m
    show X.π e.1 = 1
    rw [← k]; exact Mx_proj_comp_j X _
  · obtain ⟨x, k⟩ := (hΔ e).1 m
    refine LinearMap.ext fun l => Subtype.ext (funext fun y => ?_)
    show l.1 (c e⁻¹ y) = l.1 y
    rw [show c e⁻¹ y = x⁻¹ * y * x⁻¹⁻¹ from Subtype.ext (X.inj ((ci e y).trans (by simp [← k])))]
    exact conj_invariant_of_hasTopPowerWeightCofinally l.2 _ _
  · show l.1 (c e⁻¹ y) = l.1 x
    exact congrArg l.1 (Subtype.ext (X.inj ((ci e y).trans (by simp [k, mul_assoc]))))
end
end ProPGrothendieck.MotivicMarkedExtensions

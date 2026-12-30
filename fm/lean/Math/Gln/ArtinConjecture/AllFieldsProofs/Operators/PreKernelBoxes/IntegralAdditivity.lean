import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.TestSetAtoms
open ArtinAllFields.EF.Op ArtinAllFields.Cx

section Integ
variable {Y R W : Type} [TopologicalSpace Y] [CommRing R] [AddCommGroup W] [Module R W]

theorem finite_values {f : Y → W} (hf : ArtinSoluble.L.Loc.IsCc f) : ∃ s : Finset W, ∀ y, f y ≠ 0 → f y ∈ s := by
  obtain ⟨t, ht⟩ := hf.compact.isCompact.elim_finite_subcover (fun y : Y => {x | f x = f y})
    (fun y => hf.smooth.isOpen_fiber _) (fun y _ => Set.mem_iUnion.2 ⟨y, rfl⟩)
  refine ⟨t.image f, fun y hy => ?_⟩
  obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.1 (ht (subset_tsupport f hy))
  exact Finset.mem_image.2 ⟨z, hz, hz'.symm⟩

theorem integ_eq_sum {μ : Set Y → R} (hμ : ArtinAllFields.Kron.IsDist .univ μ) (f : Y → W) (s : Finset W)
    (hs : ∀ y, f y ≠ 0 → f y ∈ s) : integ μ f = ∑ w ∈ s, μ (f ⁻¹' {w}) • w := by
  unfold integ
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  rw [Function.mem_support] at hw
  by_contra hws
  apply hw
  by_cases h0 : w = 0
  · simp [h0]
  · have e : f ⁻¹' {w} = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hy
      exact hws (by rw [← hy]; exact hs y (by rw [hy]; exact h0))
    rw [e, isDist_empty' hμ, zero_smul]
where
  isDist_empty' {μ : Set Y → R} (hμ : ArtinAllFields.Kron.IsDist .univ μ) : μ ∅ = 0 := by
    have t : ArtinAllFields.Kron.IsTest (Set.univ : Set Y) ∅ := ⟨isCompact_empty, isOpen_empty, Set.empty_subset _⟩
    have := hμ ∅ ∅ t t disjoint_bot_left
    simpa using this

theorem isTest_fiber {f : Y → W} (hf : ArtinSoluble.L.Loc.IsCc f) {w : W} (hw : w ≠ 0) :
    ArtinAllFields.Kron.IsTest .univ (f ⁻¹' {w}) :=
  ⟨hf.compact.isCompact.of_isClosed_subset (hf.smooth.isClosed_fiber w)
      (fun y hy => subset_tsupport f (by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy; rw [Function.mem_support, hy]; exact hw)),
    hf.smooth.isOpen_fiber w, Set.subset_univ _⟩

theorem integ_add {μ : Set Y → R} (hμ : ArtinAllFields.Kron.IsDist .univ μ) {f g : Y → W} (hf : ArtinSoluble.L.Loc.IsCc f)
    (hg : ArtinSoluble.L.Loc.IsCc g) (hd : ∀ y, f y = 0 ∨ g y = 0) : integ μ (f + g) = integ μ f + integ μ g := by
  obtain ⟨sf, hsf⟩ := finite_values hf
  obtain ⟨sg, hsg⟩ := finite_values hg
  have hs : ∀ y, (f + g) y ≠ 0 → (f + g) y ∈ sf ∪ sg := fun y hy => by
    rcases hd y with h | h
    · simp only [Pi.add_apply, h, zero_add] at hy ⊢; exact Finset.mem_union_right _ (hsg y hy)
    · simp only [Pi.add_apply, h, add_zero] at hy ⊢; exact Finset.mem_union_left _ (hsf y hy)
  rw [integ_eq_sum hμ _ (sf ∪ sg) hs, integ_eq_sum hμ f (sf ∪ sg) (fun y hy => Finset.mem_union_left _ (hsf y hy)),
    integ_eq_sum hμ g (sf ∪ sg) (fun y hy => Finset.mem_union_right _ (hsg y hy)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w = 0
  · simp [hw]
  rw [← add_smul]
  congr 1
  have e : (f + g) ⁻¹' {w} = f ⁻¹' {w} ∪ g ⁻¹' {w} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Pi.add_apply]
    rcases hd y with h | h
    · rw [h, zero_add]; exact ⟨Or.inr, fun h' => h'.elim (fun e => absurd e.symm hw) id⟩
    · rw [h, add_zero]; exact ⟨Or.inl, fun h' => h'.elim id (fun e => absurd e.symm hw)⟩
  rw [e]
  refine hμ _ _ (isTest_fiber hf hw) (isTest_fiber hg hw) (Set.disjoint_left.2 fun y hy hy' => ?_)
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy hy'
  rcases hd y with h | h
  · exact hw (hy ▸ h)
  · exact hw (hy' ▸ h)

end Integ

section Mu
variable {p : ℕ} [Fact p.Prime] {𝔈 : ArtinSoluble.L.Loc.Curve p} {N : ℕ} [NeZero N] [Fact (7 ≤ p)]
  {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing A] [Algebra Λ A] [Algebra (Witt p) Λ]
  {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L]

theorem isDist_mu_meas (𝔟 : Bd Λ A L) (F : ArtinSoluble.L.Loc.Model 𝔈 L) (s : Bool) (α : ArtinSoluble.C.Rec.Pole p (F.Idx N)) :
    ArtinAllFields.Kron.IsDist .univ (𝔟.φ ∘ meas (N := N) F s 𝔟.S 𝔟.Λ₀ α) := fun U U' hU hU' d => by
  simp only [Function.comp_apply, (isMeas F s N 𝔟.S 𝔟.Λ₀).dist α U U' hU hU' d, map_add]

theorem mu_add (𝔟 : Bd Λ A L) (F : ArtinSoluble.L.Loc.Model 𝔈 L) (s : Bool) (χ : Lˣ → Aˣ) {f g : GL (Fin N) L → A}
    (hf : ArtinSoluble.L.Loc.IsCc fun x => (𝔟.char x.det / χ x.det).val • f x)
    (hg : ArtinSoluble.L.Loc.IsCc fun x => (𝔟.char x.det / χ x.det).val • g x) (hd : ∀ x, f x = 0 ∨ g x = 0)
    (α : ArtinSoluble.C.Rec.Pole p (F.Idx N)) : 𝔟.mu F s χ (f + g) α = 𝔟.mu F s χ f α + 𝔟.mu F s χ g α := by
  unfold Bd.mu
  have e : (fun x => (𝔟.char x.det / χ x.det).val • (f + g) x) =
      (fun x => (𝔟.char x.det / χ x.det).val • f x) + (fun x => (𝔟.char x.det / χ x.det).val • g x) := by
    ext x; simp [mul_add]
  rw [e]
  exact integ_add (isDist_mu_meas 𝔟 F s α) hf hg (fun x => (hd x).imp (fun h => by simp [h]) (fun h => by simp [h]))

theorem isLocallyConstant_ratio (𝔟 : Bd Λ A L) (χ : Lˣ →* Aˣ) (hχ : ∀ u : Lˣ, ‖(u : L)‖ = 1 → χ u = 𝔟.char u) :
    IsLocallyConstant fun x : GL (Fin N) L => 𝔟.char x.det / χ x.det := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  have hx : ‖((GeneralLinearGroup.det x : Lˣ) : L)‖ ≠ 0 := norm_ne_zero_iff.2 (Units.ne_zero _)
  refine ⟨(fun y : GL (Fin N) L => ((GeneralLinearGroup.det y : Lˣ) : L)) ⁻¹' Metric.sphere 0 ‖((GeneralLinearGroup.det x : Lˣ) : L)‖,
    (IsUltrametricDist.isOpen_sphere _ hx).preimage ?_, by simp, fun y hy => ?_⟩
  · simp only [Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.continuous_val.matrix_det
  · simp only [Set.mem_preimage, mem_sphere_zero_iff_norm] at hy
    set u := GeneralLinearGroup.det y / GeneralLinearGroup.det x with hu_def
    have hu : ‖(u : L)‖ = 1 := by
      rw [hu_def, Units.val_div_eq_div_val, norm_div, hy]; exact div_self hx
    have e : GeneralLinearGroup.det y = u * GeneralLinearGroup.det x := by rw [hu_def, div_mul_cancel]
    rw [e, map_mul, map_mul, hχ u hu]
    exact mul_div_mul_left_eq_div _ _ _

theorem isCc_indicator (𝔟 : Bd Λ A L) (χ : Lˣ →* Aˣ) (hχ : ∀ u : Lˣ, ‖(u : L)‖ = 1 → χ u = 𝔟.char u)
    {U : Set (GL (Fin N) L)} (hU : ArtinAllFields.Kron.IsTest .univ U) :
    ArtinSoluble.L.Loc.IsCc fun x : GL (Fin N) L => (𝔟.char x.det / χ x.det).val • U.indicator (fun _ => (1 : A)) x := by
  have hcl : IsClopen U := ⟨hU.compact.isClosed, hU.isOpen⟩
  refine ⟨(isLocallyConstant_ratio 𝔟 χ hχ).comp₂ ?_ (fun r (i : A) => r.val • i),
    HasCompactSupport.intro hU.compact fun x hx => by simp [Set.indicator_of_notMem hx]⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  by_cases hx : x ∈ U
  · exact ⟨U, hU.isOpen, hx, fun y hy => by simp [hx, hy]⟩
  · exact ⟨Uᶜ, hcl.isClosed.isOpen_compl, hx, fun y hy => by simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]⟩

theorem mu_indicator_union (𝔟 : Bd Λ A L) (F : ArtinSoluble.L.Loc.Model 𝔈 L) (s : Bool) (χ : Lˣ →* Aˣ)
    (hχ : ∀ u : Lˣ, ‖(u : L)‖ = 1 → χ u = 𝔟.char u) {U U' : Set (GL (Fin N) L)} (hU : ArtinAllFields.Kron.IsTest .univ U)
    (hU' : ArtinAllFields.Kron.IsTest .univ U') (d : Disjoint U U') (α : ArtinSoluble.C.Rec.Pole p (F.Idx N)) :
    𝔟.mu F s χ ((U ∪ U').indicator fun _ => (1 : A)) α =
      𝔟.mu F s χ (U.indicator fun _ => (1 : A)) α + 𝔟.mu F s χ (U'.indicator fun _ => (1 : A)) α := by
  rw [Set.indicator_union_of_disjoint d]
  refine mu_add 𝔟 F s χ (isCc_indicator 𝔟 χ hχ hU) (isCc_indicator 𝔟 χ hχ hU') (fun x => ?_) α
  by_cases hx : x ∈ U
  · exact Or.inr (Set.indicator_of_notMem (Set.disjoint_left.1 d hx) _)
  · exact Or.inl (Set.indicator_of_notMem hx _)

theorem mu_empty (𝔟 : Bd Λ A L) (F : ArtinSoluble.L.Loc.Model 𝔈 L) (s : Bool) (χ : Lˣ → Aˣ) (α : ArtinSoluble.C.Rec.Pole p (F.Idx N)) :
    𝔟.mu F s χ ((∅ : Set (GL (Fin N) L)).indicator fun _ => (1 : A)) α = 0 := by
  unfold Bd.mu
  rw [integ_eq_sum (isDist_mu_meas 𝔟 F s α) _ ∅ (fun y hy => absurd (by simp) hy), Finset.sum_empty]

end Mu
end ArtinAllFieldsProofs.TestSetAtoms

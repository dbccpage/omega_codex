import Gln.GaussianModel.AbcAndZeta.ModuloPrime.CenteredPoint.HarderNarasimhanFibres
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.HarmonicFibre
import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.UniformPoints
later_mathlib

open Function Set Discrete CatZeroCone EuclideanCone NumberField ModP ParabolicBundle FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Δ : Type} [Fintype Δ]
  [Nonempty Δ] {D : SampleSpace → Δ} {ϖ : ℝ≥0} {s : L}
  {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint L} {y : ι → CenteredFamily X Δ}

variable (ν) in
def fibre (ϖ : ℝ≥0) (y : ι → CenteredFamily X Δ) (s : L) : CenteredFamily X Δ :=
  ϖ⁻¹ • harderNarasimhanFibre ν (ϖ • y ·) s

section Off

variable (hs : ↑s ∉ range ν)
include hs

theorem fibre_apply (hD : Uniform D) :
    fibre ν ϖ y s D = ϖ⁻¹ • harderNarasimhanFibre ν (fun i => ϖ • y i D) s := by
  have pure (E) := isCentered_harderNarasimhanFibre hs (z := fun i => (ϖ • y i) E)
  simp [fibre, CenteredFamily.harderNarasimhanFibre_apply_of_isCentered (X := X) _
    (fun _ _ => smul_harderNarasimhanFibre ..) hD]

theorem fibre_coneAdd_fibre {Γ : Type} [Fintype Γ] [Nonempty Γ] {x : ι → CenteredFamily X Γ} {E}
    (hP : Uniform (pair E D)) :
    fibre ν ϖ x s E ∔ fibre ν ϖ y s D = ϖ⁻¹ • harderNarasimhanFibre ν
    (fun i => ϖ • (x i E ∔ y i D)) s := by
  simp only [fibre_apply hs hP.fst, fibre_apply hs hP.snd, smul_coneAdd ϖ]
  rw [FiltrationCone.harderNarasimhanFibre_coneAdd hs hP.independent
    (fun _ => (CenteredFamily.dependsOnVar _ hP.fst).nnreal_smul _)
    fun _ => (CenteredFamily.dependsOnVar _ hP.snd).nnreal_smul _, smul_coneAdd]

theorem fibre_prod {Γ : Type} [Fintype Γ] [Nonempty Γ] {x : ι → CenteredFamily X Γ} :
    fibre ν ϖ (fun i => (x i).prod (y i)) s = (fibre ν ϖ x s).prod (fibre ν ϖ y s) := by
  obtain ⟨E, D, hP⟩ := exists_uniform_pair Γ Δ
  refine CenteredFamily.eq_of_apply_eq (pair E D) ?_
  simp only [fibre_apply hs hP, CenteredFamily.prod_pair hP, fibre_coneAdd_fibre hs hP]

theorem _root_.ModP.CenteredFamily.LeAlong.fibre {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
    {x : ι → CenteredFamily X Γ} {f : Δ → Γ}
    {δ : ι → ℝ} (hϖ : ϖ ≠ 0) (h : ∀ i, LeAlong f (x i) (y i) (δ i)) :
    LeAlong f (fibre ν ϖ x s) (fibre ν ϖ y s) (∑ i, δ i) := by
  intro E D hE
  have near (i) : dist (ϖ • (x i (E + f ∘ D) ∔ y i D)) (ϖ • (x i E ∔ y i D)) ≤ ϖ * δ i := by
    grw [dist_smul_smul, h i hE]
  rw [fibre_coneAdd_fibre hs hE, fibre_coneAdd_fibre hs (hE.shear f),
    dist_smul_smul]
  grw [dist_harderNarasimhanFibre_le, near]
  simp [← Finset.mul_sum, hϖ]

variable (hϖ : ϖ ≠ 0)
include hϖ

theorem sum_inner_le_inner_fibre (D) (hD : Uniform D) (u : X) :
    ∑ i, ⟪y i D, u⟫ ≤ ⟪fibre ν ϖ y s D, u⟫ := by
  grw [fibre_apply hs hD, EuclideanCone.inner_smul_left, ← sum_inner_le_inner_harderNarasimhanFibre]
  simp [EuclideanCone.inner_smul_left, ← Finset.mul_sum, hϖ]

theorem inner_fibre_one : ⟪fibre ν ϖ y s, 1⟫ = ∑ i, ⟪y i, 1⟫ :=
  inner_one_eq_sum (sum_inner_le_inner_fibre hs hϖ)

theorem fibre_coneAdd_smul_one (a : ι → ℝ≥0) :
    fibre ν ϖ (fun i => y i ∔ a i • 1) s = fibre ν ϖ y s ∔ (∑ i, a i) • 1 :=
  CenteredFamily.ext fun D hD => by
  obtain ⟨o, reads⟩ := hD.exists_isOppositeInfo X
  have shift := harderNarasimhanFibre_coneAdd_smul_of_splits ν s reads.isOpposite
    (fun i => (reads.splits ((y i).dependsOnVar hD)).smul ϖ) (ϖ * a ·)
  simpa [fibre_apply hs hD, smul_coneAdd, smul_smul, ← Finset.mul_sum, hD, hϖ] using
    congrArg (ϖ⁻¹ • ·) shift

theorem harderNarasimhanFibre_coneAdd_oppositeInfo {o : X} (hD : Uniform D) (reads : IsOppositeInfo D o)
    (a : ι → ℝ≥0) : harderNarasimhanFibre ν (fun i => ϖ • (y i D ∔ a i • o)) s =
      ϖ • (fibre ν ϖ y s D ∔ (∑ i, a i) • o) := by
  simpa [fibre_apply hs hD, smul_coneAdd, smul_smul, Finset.mul_sum, hϖ] using
    harderNarasimhanFibre_coneAdd_smul_of_splits ν s reads.isOpposite.symm
      (fun i => (reads.splits ((y i).dependsOnVar hD)).symm.smul ϖ) (ϖ * a ·)

end Off

theorem fibre_balanced (hϖ : ϖ ≠ 0) {N : ℕ} {i u w} (card : Fintype.card ι = N + 1)
    (last : y i = (N : ℝ≥0) • u) (completes : ∀ v ≠ i, y v ∔ u = w) :
    fibre ν ϖ y s = (N : ℝ≥0) • w := by
  rw [fibre, harderNarasimhanFibre, harderNarasimhanFiltration₂_eq_const_smul (y := ϖ • u) (w := ϖ • w) _ card
    (by rw [last, smul_comm]) fun v ne => by rw [← smul_coneAdd, completes v ne],
    LimitBundleFiltration.fibre_const, smul_comm, inv_smul_smul₀ hϖ]

end HeightUpperBound

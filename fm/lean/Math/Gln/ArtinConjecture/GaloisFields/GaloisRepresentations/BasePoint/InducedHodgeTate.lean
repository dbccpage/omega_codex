import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions

set_option autoImplicit false
open scoped Classical Pointwise Matrix
open DworkFamily.St RegularReciprocity.PadicHodgeComparison
open ArtinGalois.Data (IndRep Cosets)
noncomputable section
namespace ArtinGaloisProofs.InducedHodgeTateWeightStep
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def IsDeRhamWithHodgeTateWeights (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) (M : Γ p → Multiset ℤ) : Prop :=
  IsDeRhamLocalRep H ρ ∧ ∀ γ, HasHodgeTateWeightMultiset H ρ γ (M γ)

theorem IsDeRhamWithHodgeTateWeights.move {H H' : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p n} {M : Γ p → Multiset ℤ} (h : IsDeRhamWithHodgeTateWeights H ρ M)
    (o : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) (e : ∀ g ∈ H', ρ' g = ρ g) : IsDeRhamWithHodgeTateWeights H' ρ' M := by
  have C := ctx p
  obtain ⟨-, -, c, d, -⟩ := C.law.res n H H' ρ ρ' 1 1 o (fun g hg => by simpa using le hg)
    (fun g hg => by simpa using e g hg)
  refine ⟨c h.1, fun γ => ?_⟩
  have t := (d (C.law.hodgeTateOfDeRham _ _ _ h.1)).2 γ (M γ)
  rw [mul_one] at t
  exact t.1 (h.2 γ)

theorem IsDeRhamWithHodgeTateWeights.desc {H H' : Subgroup (Γ p)} {ρ : LocalGaloisMatrixFunction p n} {M : Γ p → Multiset ℤ} (h : IsDeRhamWithHodgeTateWeights H' ρ M)
    (o : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) (r : IsContinuousRepOnOpenSubgroup H ρ) : IsDeRhamWithHodgeTateWeights H ρ M := by
  have C := ctx p
  have d : IsDeRhamLocalRep H ρ := (C.law.desc n H H' ρ le r).1 h.1
  refine ⟨d, fun γ => ?_⟩
  obtain ⟨-, -, -, e, -⟩ := C.law.res n H H' ρ ρ 1 1 o (fun g hg => by simpa using le hg)
    (fun g hg => by simp)
  have t := (e (C.law.hodgeTateOfDeRham _ _ _ d)).2 γ (M γ)
  rw [mul_one] at t
  exact t.2 (h.2 γ)

theorem IsDeRhamWithHodgeTateWeights.dual {H : Subgroup (Γ p)} {ρ τ : LocalGaloisMatrixFunction p n} {M : Γ p → Multiset ℤ} (h : IsDeRhamWithHodgeTateWeights H ρ M)
    (e : ∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ) : IsDeRhamWithHodgeTateWeights H τ fun γ => (M γ).map fun a => -a := by
  have C := ctx p
  obtain ⟨-, d, t⟩ := C.law.dual n H ρ τ e
  exact ⟨d h.1, fun γ => (t (C.law.hodgeTateOfDeRham _ _ _ h.1)).2 γ _ (h.2 γ)⟩

theorem IsDeRhamWithHodgeTateWeights.diag {H : Subgroup (Γ p)} {χ : Fin n → Γ p → (PadicAlgClosure p)ˣ} {a : Γ p → Fin n → ℤ}
    (o : IsOpen (H : Set (Γ p))) (h : ∀ l, IsDeRhamWithHodgeTateWeights H (PadicHodge.dgL fun _ : Fin 1 => χ l) fun γ => {a γ l}) :
    IsDeRhamWithHodgeTateWeights H (PadicHodge.dgL χ) fun γ => Finset.univ.val.map (a γ) := by
  have C := ctx p
  obtain ⟨-, d, t⟩ := C.law.diag n H χ o
  exact ⟨d.2 fun l => (h l).1, fun γ => t γ (a γ) fun l => ⟨C.law.hodgeTateOfDeRham _ _ _ (h l).1, (h l).2 γ⟩⟩

theorem gal_open {F : Fld} (fd : FiniteDimensional ℚ F) : IsOpen (Gal F : Set AbsGaloisRat) := by
  have := fd
  exact IntermediateField.fixingSubgroup_isOpen F

def mat {N : ℕ} (s : Fin N → AbsGaloisRat) (Mf : Fld) (ψ : Rep p 1) (g : AbsGaloisRat) : Matrix (Fin N) (Fin N) (Ql p) :=
  fun a b => if (s a)⁻¹ * g * s b ∈ Gal Mf then (ψ ((s a)⁻¹ * g * s b)).val 0 0 else 0

variable {N : ℕ} {s : Fin N → AbsGaloisRat} {kf Mf : Fld} {ψ : Rep p 1}

theorem psi_mul (hψ : IsRep Mf ψ) {x y : AbsGaloisRat} (hx : x ∈ Gal Mf) (hy : y ∈ Gal Mf) :
    (ψ (x * y)).val 0 0 = (ψ x).val 0 0 * (ψ y).val 0 0 := by
  rw [hψ.1 x hx y hy]
  simp [Matrix.mul_apply]

theorem psi_one (hψ : IsRep Mf ψ) : (ψ 1).val 0 0 = 1 := by
  have h := hψ.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  have h1 : ψ 1 = 1 := mul_left_cancel (h.symm.trans (mul_one _).symm)
  simp [h1]

theorem mat_mul (hψ : IsRep Mf ψ) (cos : Cosets kf Mf s) (g : AbsGaloisRat) {h : AbsGaloisRat} (hh : h ∈ Gal kf) :
    mat s Mf ψ (g * h) = mat s Mf ψ g * mat s Mf ψ h := by
  ext a c
  obtain ⟨b, hb⟩ := cos.2.2 (h * s c) (mul_mem hh (cos.1 c))
  have hb' : (s b)⁻¹ * h * s c ∈ Gal Mf := by rwa [mul_assoc]
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · have e : (s a)⁻¹ * (g * h) * s c = ((s a)⁻¹ * g * s b) * ((s b)⁻¹ * h * s c) := by group
    simp only [mat]
    rw [e, Subgroup.mul_mem_cancel_right _ hb', if_pos hb']
    split
    · rw [psi_mul hψ ‹_› hb']
    · rw [zero_mul]
  · intro b' _ ne
    simp only [mat]
    rw [if_neg (fun hc : (s b')⁻¹ * h * s c ∈ Gal Mf => ne (cos.2.1 b' b ?_)), mul_zero]
    have e : (s b')⁻¹ * s b = ((s b')⁻¹ * h * s c) * ((s b)⁻¹ * h * s c)⁻¹ := by group
    rw [e]; exact mul_mem hc (inv_mem hb')
  · simp

theorem mat_one (hψ : IsRep Mf ψ) (cos : Cosets kf Mf s) : mat s Mf ψ 1 = 1 := by
  ext a b
  rcases eq_or_ne a b with rfl | ne
  · simp [mat, psi_one hψ]
  · simp only [mat, mul_one, Matrix.one_apply_ne ne]
    exact if_neg fun h => ne (cos.2.1 a b h)

theorem val_indRep (hψ : IsRep Mf ψ) (cos : Cosets kf Mf s) {g : AbsGaloisRat} (hg : g ∈ Gal kf) :
    (IndRep s Mf ψ g).val = mat s Mf ψ g := by
  have u : IsUnit (mat s Mf ψ g) := by
    refine IsUnit.of_mul_eq_one (mat s Mf ψ g⁻¹) ?_
    rw [← mat_mul hψ cos g (inv_mem hg), mul_inv_cancel, mat_one hψ cos]
  unfold IndRep
  dsimp only
  rw [dif_pos (by exact u)]
  rfl

theorem cont_ext (fd : FiniteDimensional ℚ Mf) (hψ : IsRep Mf ψ) :
    Continuous fun x : AbsGaloisRat => if x ∈ Gal Mf then (ψ x).val 0 0 else 0 := by
  have o := gal_open fd
  have cl : IsClosed (Gal Mf : Set AbsGaloisRat) := Subgroup.isClosed_of_isOpen _ o
  have c : ContinuousOn (fun x => (ψ x).val 0 0) (Gal Mf : Set AbsGaloisRat) :=
    continuousOn_pi.1 (continuousOn_pi.1 hψ.2 0) 0
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ Gal Mf
  · refine (c.continuousAt (o.mem_nhds hx)).congr ?_
    filter_upwards [o.mem_nhds hx] with y hy using (if_pos hy).symm
  · refine (continuousAt_const (y := (0 : Ql p))).congr ?_
    filter_upwards [cl.isOpen_compl.mem_nhds hx] with y hy using (if_neg hy).symm

theorem isRep_indRep (fd : FiniteDimensional ℚ Mf) (hψ : IsRep Mf ψ) (cos : Cosets kf Mf s) :
    IsRep kf (IndRep s Mf ψ) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, val_indRep hψ cos ha, val_indRep hψ cos hb, val_indRep hψ cos (mul_mem ha hb),
      mat_mul hψ cos a hb]
  · have c : Continuous (mat s Mf ψ) := continuous_pi fun a => continuous_pi fun b =>
      (cont_ext fd hψ).comp ((continuous_const.mul continuous_id).mul continuous_const)
    exact c.continuousOn.congr fun g hg => val_indRep hψ cos hg

theorem val_indRep_diag (hψ : IsRep Mf ψ) (cos : Cosets kf Mf s) {g : AbsGaloisRat} (hg : g ∈ Gal kf)
    (hd : ∀ a, (s a)⁻¹ * g * s a ∈ Gal Mf) :
    (IndRep s Mf ψ g).val = Matrix.diagonal fun a => (ψ ((s a)⁻¹ * g * s a)).val 0 0 := by
  rw [val_indRep hψ cos hg]
  ext a b
  rcases eq_or_ne a b with rfl | ne
  · simp [mat, hd a]
  · simp only [mat, Matrix.diagonal_apply_ne _ ne]
    refine if_neg fun h => ne (cos.2.1 a b ?_)
    have e : (s a)⁻¹ * s b = ((s a)⁻¹ * g * s b) * ((s b)⁻¹ * g * s b)⁻¹ := by group
    rw [e]; exact mul_mem h (inv_mem (hd b))

end ArtinGaloisProofs.InducedHodgeTateWeightStep

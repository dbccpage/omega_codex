import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineSlopes.UnramifiedSlopeZero
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.UnramifiedWeilDeligne
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilDeligneStructure
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix
open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.UnramifiedSlopeZero
variable {p : ℕ} [Fact p.Prime]

def dualRepresentation {n : ℕ} (W : LocalGaloisMatrixFunction p n) : LocalGaloisMatrixFunction p n := fun g =>
  ⟨(W g)⁻¹.valᵀ, (W g).valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩

theorem ht_zero {n : ℕ} {H : Subgroup (Γ p)} {W : LocalGaloisMatrixFunction p n} (hr : IsContinuousRepOnOpenSubgroup H W)
    (hu : ∀ g ∈ H, PadicHodge.Deg g 0 0 → W g = 1) : ∀ γ M, HasHodgeTateWeightMultiset H W γ M → ∀ m ∈ M, m ≤ 0 := by
  intro γ M hM m hm
  have h0 := ((PadicHodge.local_admissibility_laws p).unr n H W hr hu).2 γ
  have e : M = Multiset.replicate n 0 := by
    ext i
    rw [hM i]
    exact (h0 i).symm
  rw [e] at hm
  rw [Multiset.eq_of_mem_replicate hm]

theorem root_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) (hA : IsUnit A) {α : PadicAlgClosure p}
    (hα : α ∈ A.charpoly.roots) : α ≠ 0 ∧ α⁻¹ ∈ (A⁻¹ᵀ).charpoly.roots := by
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly] at hα
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have h0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_sub, Matrix.det_neg] at hα
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hd.ne_zero) hα
  refine ⟨h0, ?_⟩
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
  have e1 : (α⁻¹ • (1 : Matrix (Fin n) (Fin n) (PadicAlgClosure p))) - A⁻¹ =
      (-α⁻¹) • (A⁻¹ * (α • (1 : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) - A)) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hd, smul_sub, smul_smul,
      neg_mul, inv_mul_cancel₀ h0, neg_smul, one_smul, neg_smul]
    abel
  have e : Matrix.scalar (Fin n) α⁻¹ - A⁻¹ᵀ = ((-α⁻¹) • (A⁻¹ * (α • (1 : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) - A)))ᵀ := by
    rw [← e1, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.scalar_apply,
      Matrix.smul_one_eq_diagonal]
  have hα' : (α • (1 : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) - A).det = 0 := by
    rwa [Matrix.smul_one_eq_diagonal, ← Matrix.scalar_apply]
  rw [e, Matrix.det_transpose, Matrix.det_smul, Matrix.det_mul, hα', mul_zero, mul_zero]

theorem unrZero (h1 : ArtinGalois.AutomorphyLiftingGlobalData.SlNonneg) : UnrZero := by
  intro p _ n H W hc hu s hs
  have hs0 := hs
  obtain ⟨r, N, hwd, hsl⟩ := hs0
  have hτ : ∀ g ∈ H, (dualRepresentation W g).val = (W g)⁻¹.valᵀ := fun _ _ => rfl
  have hcτ : IsCrystallineRep H (dualRepresentation W) := ((PadicHodge.local_admissibility_laws p).dual n H W (dualRepresentation W) hτ).1 hc
  have huτ : ∀ g ∈ H, PadicHodge.Deg g 0 0 → dualRepresentation W g = 1 := fun g hg hd => by
    apply Units.ext
    simp [dualRepresentation, hu g hg hd]
  have hwdτ := SemistableCompatibility.wd_dual n H W (dualRepresentation W) r N hτ hwd
  have SU := ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds p n H (dualRepresentation W)
  obtain ⟨s', hs'⟩ := SU.2.1 _ _ hwdτ
  obtain ⟨γ, hγ, f, hf, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hc.1.1
  have hnn := h1 p n H W hc (ht_zero hc.1 hu) s hs
  have hnn' := h1 p n H (dualRepresentation W) hcτ (ht_zero hcτ.1 huτ) s' hs'
  obtain ⟨r', N', hwd', hsl'⟩ := hs'
  have cp := SU.1 r' N' _ _ hwd' hwdτ γ hγ 0 f hd
  have e1 := hsl γ hγ f hf hd
  have e2 := hsl' γ hγ f hf hd
  rw [cp] at e2
  have hU : IsUnit (r γ) := (SemistableCompatibility.wd_str n H W r N hwd).2.1 γ hγ ⟨0, f, hd⟩
  refine Multiset.eq_replicate.2 ⟨?_, fun x hx => ?_⟩
  · rw [e1, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  · have h0 := hnn x hx
    rw [e1] at hx
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨-, hα'⟩ := root_inv _ hU hα
    have h2 := hnn' _ (by rw [e2]; exact Multiset.mem_map_of_mem _ hα')
    rw [norm_inv, Real.logb_inv, neg_div] at h2
    linarith

theorem crystallineSlopeLemma_of_nonneg_of_count (h1 : ArtinGalois.AutomorphyLiftingGlobalData.SlNonneg) (h2 : ArtinGalois.AutomorphyLiftingGlobalData.SlCount) : LemmaB1_4 := crystallineSlopeLemmaOfCount_of_unrZero (unrZero h1) h1 h2

end ArtinGaloisProofs.UnramifiedSlopeZero

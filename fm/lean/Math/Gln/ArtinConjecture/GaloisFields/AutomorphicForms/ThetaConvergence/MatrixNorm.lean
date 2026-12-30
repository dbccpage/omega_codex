import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.CommonDenominator
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompactAdeleDenominator
open ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicAnalyticInputs

theorem mnorm_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ ArtinGalois.KA.entrywiseNorm A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem mnorm_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    ArtinGalois.KA.entrywiseNorm (A * B) ≤ ArtinGalois.KA.entrywiseNorm A * ArtinGalois.KA.entrywiseNorm B := by
  calc ArtinGalois.KA.entrywiseNorm (A * B) = ∑ i, ∑ j, ‖∑ l, A i l * B l j‖ := by simp [ArtinGalois.KA.entrywiseNorm, Matrix.mul_apply]
  _ ≤ ∑ i, ∑ j, ∑ l, ‖A i l‖ * ‖B l j‖ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (norm_sum_le _ _).trans (by simp)
  _ = ∑ i, ∑ l, ‖A i l‖ * ∑ j, ‖B l j‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  _ ≤ ∑ i, ∑ l, ‖A i l‖ * ArtinGalois.KA.entrywiseNorm B := by
        gcongr with i _ l _
        exact Finset.single_le_sum (f := fun l => ∑ j, ‖B l j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ l)
  _ = ArtinGalois.KA.entrywiseNorm A * ArtinGalois.KA.entrywiseNorm B := by simp [ArtinGalois.KA.entrywiseNorm, Finset.sum_mul]

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

def phi (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ :=
  (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).toRingHom.comp
    ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))

theorem archComponent_eq_map_coordinate (w : InfinitePlace k) (s : RamanujanSelberg.G k N) : cI w s = s.val.map (phi w) := by
  unfold cI; rfl

theorem phi_cont (w : InfinitePlace k) : Continuous (phi w) := by
  show Continuous fun a : RamanujanSelberg.Ad k => NumberField.InfinitePlace.Completion.extensionEmbedding w (a.1 w)
  exact (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
    ((continuous_apply w).comp continuous_fst)

theorem archComponent_mul_eq (w : InfinitePlace k) (a b : RamanujanSelberg.G k N) : cI w (a * b) = cI w a * cI w b := by
  rw [archComponent_eq_map_coordinate, archComponent_eq_map_coordinate, archComponent_eq_map_coordinate, Units.val_mul, Matrix.map_mul]

theorem mnorm_cont (w : InfinitePlace k) {X : Type} [TopologicalSpace X] (f : X → Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))
    (hf : Continuous f) : Continuous fun x => ArtinGalois.KA.entrywiseNorm ((f x).map (phi w)) := by
  unfold ArtinGalois.KA.entrywiseNorm
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((phi_cont w).comp (hf.matrix_elem i j)).norm

variable (g : GlobalChoices k)

theorem bar_inv_val (y : RamanujanSelberg.G k N) : ((g.bar y)⁻¹).val = (↑(y⁻¹) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)).map g.c := by
  unfold GlobalChoices.bar
  rw [← map_inv]; rfl

theorem decomp (s y : RamanujanSelberg.G k N) : s = y * g.act s y * (g.bar y)⁻¹ := by
  simp [GlobalChoices.act, mul_assoc]

theorem adelicScalar_comm_norm (z : (RamanujanSelberg.Ad k)ˣ) (y : RamanujanSelberg.G k N) : RamanujanSelberg.blockScalarDiagonal N z * y = y * RamanujanSelberg.blockScalarDiagonal N z := by
  have h : (RamanujanSelberg.blockScalarDiagonal N z).val = Matrix.scalar (Fin N) (z : RamanujanSelberg.Ad k) := by
    ext i j; simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal]
  ext1
  rw [Units.val_mul, Units.val_mul, h]
  exact (Matrix.scalar_commute _ (fun r => Commute.all _ r) _)

theorem cpt_val (w : RamanujanSelberg.Pl k) (y : RamanujanSelberg.G k N) (i j : Fin N) : (cpt w y).val i j = (y.val i j).2 w := rfl

end ArtinGaloisProofs.CompactAdeleDenominator

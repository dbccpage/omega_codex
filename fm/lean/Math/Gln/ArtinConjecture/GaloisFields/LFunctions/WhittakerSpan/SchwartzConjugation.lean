import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GrowthAndConvergence
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped NNReal Pointwise
noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
namespace ArtinGaloisProofs.ZetaIntegralSpan₂
variable {x : LF} {n : ℕ}

instance bK (x : LF) : BorelSpace x.K := ⟨rfl⟩

def cj (g : x.G n) (M : Matrix (Fin n) (Fin n) x.K) : Matrix (Fin n) (Fin n) x.K := g.val * M * g⁻¹.val

theorem conjugation_mul (g h : x.G n) (M : Matrix (Fin n) (Fin n) x.K) : cj (g * h) M = cj g (cj h M) := by
  simp [cj, Matrix.mul_assoc, _root_.mul_inv_rev]

theorem conjugation_one (M : Matrix (Fin n) (Fin n) x.K) : cj (1 : x.G n) M = M := by simp [cj]

theorem cj_inv_cj_cancel (g : x.G n) (M : Matrix (Fin n) (Fin n) x.K) : cj g⁻¹ (cj g M) = M := by
  rw [← conjugation_mul, inv_mul_cancel, conjugation_one]

theorem cj_cj_inv_cancel (g : x.G n) (M : Matrix (Fin n) (Fin n) x.K) : cj g (cj g⁻¹ M) = M := by
  rw [← conjugation_mul, mul_inv_cancel, conjugation_one]

theorem continuous_conjugation₃ (g : x.G n) : Continuous (cj g) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

def GeneralLinearSynonym (x : LF) (n : ℕ) : Type := x.G n
instance : Group (GeneralLinearSynonym x n) := inferInstanceAs (Group (x.G n))
def toGeneralLinearSynonym : x.G n →* GeneralLinearSynonym x n := MonoidHom.id _

instance actCG : DistribMulAction (GeneralLinearSynonym x n) (Fin n → Fin n → x.K) where
  smul c M := cj (show x.G n from c) (Matrix.of M)
  one_smul M := conjugation_one (x := x) M
  mul_smul a b M := conjugation_mul (x := x) a b M
  smul_zero a := by
    show cj (show x.G n from a) 0 = 0
    simp [cj]
  smul_add a M N := by
    show cj (show x.G n from a) (of M + of N) = cj (show x.G n from a) (of M) + cj (show x.G n from a) (of N)
    simp only [cj]
    rw [Matrix.mul_add, Matrix.add_mul]

theorem smul_eq (g : x.G n) (M : Fin n → Fin n → x.K) : toGeneralLinearSynonym g • M = cj g M := rfl

instance : ContinuousConstSMul (GeneralLinearSynonym x n) (Fin n → Fin n → x.K) :=
  ⟨fun c => continuous_conjugation₃ (x := x) (show x.G n from c)⟩

theorem chi_one (g : x.G n) : distribHaarChar (Fin n → Fin n → x.K) (toGeneralLinearSynonym g) = 1 := by
  let m : Measure (Fin n → Fin n → x.K) := Measure.addHaar
  have : m.IsAddHaarMeasure := inferInstance
  let box : Set (Fin n → Fin n → x.K) := {M | SymplecticTransfer.IsIntegralMatrix₃ x.v (Matrix.of M)}
  have hc : IsCompact box := SymplecticTransfer.isCompact_integralMatrices (F := x.F) (v := x.v) (ι := Fin n) (κ := Fin n)
  have ho : IsOpen box := SymplecticTransfer.isOpen_integralMatrices (F := x.F) (v := x.v) (ι := Fin n) (κ := Fin n)
  have h0 : m box ≠ 0 := (ho.measure_pos m ⟨0, fun i j => by simp⟩).ne'
  have h1 : m box ≠ ⊤ := hc.measure_lt_top.ne
  have key : ∀ c : GeneralLinearSynonym x n, (∀ M ∈ box, c • M ∈ box) → (∀ M ∈ box, c⁻¹ • M ∈ box) →
      distribHaarChar (Fin n → Fin n → x.K) c = 1 := fun c hc1 hc2 => by
    refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := m) h0 h1 (r := 1) ?_
    have : c • box = box := by
      ext M
      refine ⟨fun ⟨N, hN, e⟩ => e ▸ hc1 N hN, fun hM => ⟨c⁻¹ • M, hc2 M hM, smul_inv_smul c M⟩⟩
    rw [this]; simp
  refine SymplecticTransfer.char_triv_GL (F := x.F) (v := x.v) ((distribHaarChar (Fin n → Fin n → x.K)).comp toGeneralLinearSynonym)
    (fun k hk => ?_) ?_ g
  · obtain ⟨a, b⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hk
    refine key (toGeneralLinearSynonym k) (fun M hM => ?_) (fun M hM => ?_)
    · exact (a.mul hM).mul b
    · have : ((toGeneralLinearSynonym k)⁻¹ : GeneralLinearSynonym x n) = toGeneralLinearSynonym k⁻¹ := (map_inv _ _).symm
      rw [this, smul_eq]
      have a' : SymplecticTransfer.IsIntegralMatrix₃ x.v (k⁻¹⁻¹ : x.G n).val := by simpa using a
      exact (b.mul hM).mul a'
  · have comm : ∀ M : Fin n → Fin n → x.K, toGeneralLinearSynonym (SymplecticTransfer.tμ n x.v fun _ => 1) • M = M := fun M => by
      rw [smul_eq]
      have e := SymplecticTransfer.tμ_const_comm (F := x.F) (v := x.v) (n := n) 1
      have hs : ∀ A : Matrix (Fin n) (Fin n) x.K, (SymplecticTransfer.tμ n x.v fun _ => 1).val * A = A * (SymplecticTransfer.tμ n x.v fun _ => 1).val :=
        fun A => by
          ext i j
          simp [SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
      show (SymplecticTransfer.tμ n x.v fun _ => 1).val * of M * (SymplecticTransfer.tμ n x.v fun _ => 1)⁻¹.val = M
      rw [hs, Matrix.mul_assoc]
      simp
      rfl
    refine key (toGeneralLinearSynonym (SymplecticTransfer.tμ n x.v fun _ => 1)) (fun M hM => by rwa [comm]) (fun M hM => ?_)
    have := comm ((toGeneralLinearSynonym (SymplecticTransfer.tμ n x.v fun _ => 1))⁻¹ • M)
    rw [smul_inv_smul] at this
    rwa [← this]

instance (μ : Measure (Fin n → Fin n → x.K)) [μ.IsAddHaarMeasure] :
    SMulInvariantMeasure (GeneralLinearSynonym x n) (Fin n → Fin n → x.K) μ := ⟨fun c s _ => by
  have h := distribHaarChar_mul (μ := μ) (toGeneralLinearSynonym (show x.G n from c⁻¹)) s
  rw [chi_one] at h
  rw [Set.preimage_smul]
  exact h.symm.trans (by simp)⟩

theorem integral_comp_conjugation (μ : Measure (Fin n → Fin n → x.K)) [μ.IsAddHaarMeasure] (g : x.G n)
    (f : (Fin n → Fin n → x.K) → ℂ) : ∫ M, f (cj g M) ∂μ = ∫ M, f M ∂μ :=
  integral_smul_eq_self (μ := μ) f (g := toGeneralLinearSynonym g)

theorem pi_haar (D : Ms x) : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => D.dx).IsAddHaarMeasure := by
  haveI := D.haar
  have : SigmaFinite D.dx := inferInstance
  have : (Measure.pi fun _ : Fin n => D.dx).IsAddHaarMeasure := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin n => D.dx) := inferInstance
  infer_instance

theorem cj_mul_cj_eq_cj_mul (g : x.G n) (A B : Matrix (Fin n) (Fin n) x.K) : cj g A * cj g B = cj g (A * B) := by
  simp only [cj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (g⁻¹.val) g.val, Units.inv_mul, Matrix.one_mul]

theorem trace_conjugation₂ (g : x.G n) (M : Matrix (Fin n) (Fin n) x.K) : (cj g M).trace = M.trace := by
  rw [cj, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp

theorem godementJacquetFourier_comp_cj (D : Ms x) (φ : Fn x n) (g : x.G n) (u : Fin n → Fin n → x.K) :
    godementJacquetFourier D (fun M => φ (cj g M)) u = godementJacquetFourier D φ (cj g u) := by
  haveI := pi_haar (n := n) D
  unfold godementJacquetFourier
  rw [← integral_comp_conjugation _ g (fun l => φ l * (D.ψ (Matrix.trace (Matrix.of (cj g u) * Matrix.of l)) : ℂ))]
  congr 1
  funext l
  congr 3
  show Matrix.trace (of u * of l) = Matrix.trace (cj g (of u) * cj g (of l))
  rw [cj_mul_cj_eq_cj_mul, trace_conjugation₂]

theorem isSchwartzVanishing_comp_cj {φ : Fn x n} (h : IsSchwartzVanishingIf false φ) (g : x.G n) : IsSchwartzVanishingIf false (fun M => φ (cj g M)) := by
  refine ⟨⟨h.1.1.comp_continuous (continuous_conjugation₃ g), ?_⟩, fun e => absurd e (by simp)⟩
  exact h.1.2.comp_homeomorph (Homeomorph.smul (toGeneralLinearSynonym g) : (Fin n → Fin n → x.K) ≃ₜ (Fin n → Fin n → x.K))

end ArtinGaloisProofs.ZetaIntegralSpan₂

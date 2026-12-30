import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.MirabolicCharacter
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.IntegralInverse
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open ArtinGalois.EllipticWhittakerLocal Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks

section lin
variable {K : Type} [Field K] (n r : ℕ)

theorem TF_map_add (p : Matrix (Fin r) (Fin r) K) (b b' : QL.OffBlockIndex n r → K) : ConjugatedCoordinates n r p (b + b') = ConjugatedCoordinates n r p b + ConjugatedCoordinates n r p b' := by
  funext q; unfold ConjugatedCoordinates; simp only [Pi.add_apply]; split_ifs
  · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by rw [mul_add]
  · rfl

theorem TF_map_smul (p : Matrix (Fin r) (Fin r) K) (a : K) (b : QL.OffBlockIndex n r → K) : ConjugatedCoordinates n r p (a • b) = a • ConjugatedCoordinates n r p b := by
  funext q; unfold ConjugatedCoordinates; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  · rfl

theorem TF_TF_eq_TF_mul (p p' : Matrix (Fin r) (Fin r) K) (b : QL.OffBlockIndex n r → K) : ConjugatedCoordinates n r p (ConjugatedCoordinates n r p' b) = ConjugatedCoordinates n r (p * p') b := by
  funext q; unfold ConjugatedCoordinates
  split_ifs with h
  · simp only [dif_pos (show (_ : ℕ) < r ∧ 2 * r < n from ⟨Fin.isLt _, h.2⟩)]
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
  · rfl

theorem TF_one_apply (b : QL.OffBlockIndex n r → K) : ConjugatedCoordinates n r (1 : Matrix (Fin r) (Fin r) K) b = b := by
  funext q; unfold ConjugatedCoordinates
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨q.1.1.val, h.1⟩]
    · rw [Matrix.one_apply, if_pos rfl, one_mul]
    · intro c _ hc; rw [Matrix.one_apply, if_neg (Ne.symm hc), zero_mul]
    · simp
  · rfl

def BlockActionLinearMap (p : Matrix (Fin r) (Fin r) K) : (QL.OffBlockIndex n r → K) →ₗ[K] (QL.OffBlockIndex n r → K) where
  toFun := ConjugatedCoordinates n r p
  map_add' := TF_map_add n r p
  map_smul' := TF_map_smul n r p

def BlockActionLinearEquiv (p : GL (Fin r) K) : (QL.OffBlockIndex n r → K) ≃ₗ[K] (QL.OffBlockIndex n r → K) :=
  LinearEquiv.ofLinear (BlockActionLinearMap n r p.val) (BlockActionLinearMap n r (p⁻¹).val)
    (LinearMap.ext fun b => by
        show ConjugatedCoordinates n r p.val (ConjugatedCoordinates n r (p⁻¹).val b) = b
        rw [TF_TF_eq_TF_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, TF_one_apply])
    (LinearMap.ext fun b => by
        show ConjugatedCoordinates n r (p⁻¹).val (ConjugatedCoordinates n r p.val b) = b
        rw [TF_TF_eq_TF_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, TF_one_apply])
end lin

section meas
variable (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r : ℕ)

theorem norm_TF_le_one (p : Matrix (Fin r) (Fin r) x.K) (hp : ∀ i j, ‖p i j‖ ≤ 1) (b : QL.OffBlockIndex n r → x.K)
    (hb : ∀ q, ‖b q‖ ≤ 1) (q : QL.OffBlockIndex n r) : ‖ConjugatedCoordinates n r p b q‖ ≤ 1 := by
  unfold ConjugatedCoordinates; split_ifs
  · exact ultrametric_norm_sum_le₅ _ _ 1 zero_le_one fun c _ => by
      rw [norm_mul]; exact mul_le_one₀ (hp _ _) (norm_nonneg _) (hb _)
  · exact hb q

theorem measurePreserving_TF (p : x.G r) (hp : ∀ i j, ‖p.val i j‖ ≤ 1) (hp' : ∀ i j, ‖(p⁻¹).val i j‖ ≤ 1) :
    MeasurePreserving (ConjugatedCoordinates n r p.val) (Measure.pi fun _ : QL.OffBlockIndex n r => D.dx) (Measure.pi fun _ : QL.OffBlockIndex n r => D.dx) := by
  haveI := SymplecticTransfer.fvProper x.v
  haveI : BorelSpace x.K := ⟨rfl⟩
  haveI : D.dx.IsAddHaarMeasure := D.haar
  let L : (QL.OffBlockIndex n r → x.K) ≃L[x.K] (QL.OffBlockIndex n r → x.K) := (BlockActionLinearEquiv n r p).toContinuousLinearEquiv
  have hL : ∀ b, L b = ConjugatedCoordinates n r p.val b := fun b => rfl
  set μ := Measure.pi fun _ : QL.OffBlockIndex n r => D.dx with hμ
  have hmeas : Measurable (ConjugatedCoordinates n r p.val) := L.continuous.measurable
  refine ⟨hmeas, ?_⟩
  haveI : (μ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  have h := Measure.isAddLeftInvariant_eq_smul (μ.map L) μ
  set S : Set (QL.OffBlockIndex n r → x.K) := Set.pi Set.univ fun _ => {a : x.K | ‖a‖ ≤ 1} with hSdef
  have hSm : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_le continuous_norm.measurable measurable_const
  have hS : L ⁻¹' S = S := by
    ext b; simp only [Set.mem_preimage, hL, hSdef, Set.mem_pi, Set.mem_univ, Set.mem_setOf_eq, true_implies]
    constructor
    · intro hb q
      have e : b = ConjugatedCoordinates n r (p⁻¹).val (ConjugatedCoordinates n r p.val b) := by
        rw [TF_TF_eq_TF_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, TF_one_apply]
      rw [e]; exact norm_TF_le_one x n r _ hp' _ hb q
    · intro hb q; exact norm_TF_le_one x n r _ hp _ hb q
  have hball0 : D.dx {a : x.K | ‖a‖ ≤ 1} ≠ 0 :=
    (IsOpen.measure_ne_zero D.dx (SymplecticTransfer.isOpen_int x.v) ⟨0, by simp⟩)
  have hballt : D.dx {a : x.K | ‖a‖ ≤ 1} ≠ ⊤ := (SymplecticTransfer.isCompact_int x.v).measure_lt_top.ne
  have hS0 : μ S ≠ 0 := by
    rw [hμ, hSdef, Measure.pi_pi]; exact Finset.prod_ne_zero_iff.2 fun _ _ => hball0
  have hSt : μ S ≠ ⊤ := by
    rw [hμ, hSdef, Measure.pi_pi]; exact ENNReal.prod_ne_top fun _ _ => hballt
  have e1 : (μ.map L) S = μ S := by rw [Measure.map_apply L.continuous.measurable hSm, hS]
  have hc : Measure.addHaarScalarFactor (μ.map L) μ = 1 := by
    have e2 := e1
    rw [h, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e2
    have : ((Measure.addHaarScalarFactor (μ.map L) μ : NNReal) : ENNReal) = 1 := by
      have := (ENNReal.mul_eq_right hS0 hSt).1 e2
      exact this
    exact_mod_cast this
  change μ.map L = μ
  rw [h, hc, one_smul]
end meas
end ArtinGaloisProofs.SplitLocalKernelBlocks

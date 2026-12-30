import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.UnipotentTranslation
import Gln.ArtinConjecture.GaloisFields.LFunctions.TestIntegralAtOne.PointwiseIdentity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.WhittakerAveraging
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.Injectivity
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Metric SymplecticTransfer
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertMirabolicAverage
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_one
variable {x : LocalCorrespondence.LF} {m : ℕ}
local instance instBorelSpaceK_artinConjecture_1 : BorelSpace x.K := ⟨rfl⟩

theorem ev_smul' {n : ℕ} (a : ℂ) (W : x.G n → ℂ) (X : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (a • W) X = a * LocalCorrespondence.ev W X := by
  unfold LocalCorrespondence.ev; split_ifs <;> simp

theorem eval_const_mul₂ {n : ℕ} (a : ℂ) (W : x.G n → ℂ) (X : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun g => a * W g) X = a * LocalCorrespondence.ev W X := by
  unfold LocalCorrespondence.ev; split_ifs <;> simp

theorem kirillovInnerProduct_smul_smul (D : LocalCorrespondence.Ms x) (a : ℂ) (W : x.G (m + 1) → ℂ) :
    kirillovInnerProduct D (a • W) (a • W) = a * conj a * kirillovInnerProduct D W W := by
  unfold kirillovInnerProduct LocalCorrespondence.iwasawaIntegral₂
  rw [← tsum_mul_left]; congr 1; funext t
  have hf : (fun h : x.G m => LocalCorrespondence.ev (a • W) (QL.d1 h.val) * conj (LocalCorrespondence.ev (a • W) (QL.d1 h.val))) =
      fun h => (a * conj a) * (LocalCorrespondence.ev W (QL.d1 h.val) * conj (LocalCorrespondence.ev W (QL.d1 h.val))) := by
    funext h; rw [ev_smul', map_mul]; ring
  rw [hf]; simp only [eval_const_mul₂]; rw [integral_const_mul]; ring

theorem ev_mirab (W : x.G (m + 1) → ℂ) (h : x.G m) (c : Fin m → x.K) :
    LocalCorrespondence.ev W (mirabolicMatrix h.val c) = W (MirabolicElement₂ h c) := by
  rw [mirab_eq, ← Mb_val_eq_B4, ev_val]

theorem kirillov_injective_inv_character (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x (m + 1)) (hg : σ.Generic) (W : x.G (m + 1) → ℂ)
    (hW : W ∈ σ.Wh D.ψ⁻¹) (h : ∀ g : x.G m, LocalCorrespondence.ev W (QL.d1 g.val) = 0) : W = 0 := by
  have hs : {b : x.K | ∀ a : x.K, ‖a‖ ≤ 1 → (D.ψ⁻¹) (a * b) = 1} = {b | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} := by
    ext b; simp only [Set.mem_ofPred_eq, AddChar.inv_apply]
    constructor
    · intro h a ha; have := h (-a) (by rwa [norm_neg]); rwa [neg_mul, neg_neg] at this
    · intro h a ha; have := h (-a) (by rwa [norm_neg]); rwa [neg_mul] at this
  have hc : Continuous (⇑(D.ψ⁻¹) : x.K → Circle) := by
    have e : (⇑(D.ψ⁻¹) : x.K → Circle) = fun a => D.ψ (-a) := funext fun a => AddChar.inv_apply _ _
    rw [e]; exact D.cont.comp continuous_neg
  let D' : LocalCorrespondence.Ms x := { D with ψ := D.ψ⁻¹, cont := hc, ne := inv_ne_one.2 D.ne, self := by rw [hs]; exact D.self }
  exact ArtinGaloisProofs.KirillovInjectivity₂.main D' σ W hW h

theorem det_P0 {n : ℕ} (P0 : Subgroup (x.G n)) (hc : IsCompact (P0 : Set (x.G n))) (p : x.G n) (hp : p ∈ P0) :
    ‖p.val.det‖ = 1 := by
  have hcont : Continuous fun g : x.G n => ‖g.val.det‖ := (Units.continuous_val.matrix_det).norm
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hcont.continuousOn
  have hle : ∀ q ∈ P0, ‖q.val.det‖ ≤ 1 := fun q hq => by
    by_contra hgt; push Not at hgt
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B hgt
    have := hB (q ^ k) (P0.pow_mem hq k)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Units.val_pow_eq_pow_val, det_pow, norm_pow] at this
    linarith
  have h1 := hle p hp
  have h2 := hle p⁻¹ (P0.inv_mem hp)
  have h3 : ‖p.val.det‖ * ‖(p⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, norm_one]
  nlinarith [norm_nonneg p.val.det, norm_nonneg (p⁻¹).val.det]

theorem bound_P0 {n : ℕ} (P0 : Subgroup (x.G n)) (hc : IsCompact (P0 : Set (x.G n))) :
    ∃ B : ℝ, ∀ p ∈ P0, ∀ i j, ‖p.val i j‖ ≤ B := by
  have hv : Continuous fun g : x.G n => (g.val : Matrix (Fin n) (Fin n) x.K) := Units.continuous_val
  have hcont : Continuous fun g : x.G n => ∑ i, ∑ j, ‖g.val i j‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hv.matrix_elem i j).norm
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B, fun p hp i j => ?_⟩
  have := hB p hp
  refine le_trans (le_trans ?_ (Real.le_norm_self _)) this
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ‖p.val i j‖) (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => ‖p.val i j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)

theorem unit_row (k : RamanujanSelberg.KO x.v m) (i : Fin m) : ∃ j, 1 ≤ ‖k.1.val i j‖ := by
  have h1 : (k.1.val * (k.1⁻¹).val) i i = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq]
  rw [Matrix.mul_apply] at h1
  obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.univ_nonempty_iff.2 ⟨i⟩) (fun j => k.1.val i j * (k.1⁻¹).val j i)
  rw [h1, norm_one, norm_mul] at hj
  refine ⟨j, ?_⟩
  have := (integral_and_inv_integral_of_maximalCompact k).2 j i
  nlinarith [norm_nonneg (k.1.val i j), norm_nonneg ((k.1⁻¹).val j i)]

end ArtinGaloisProofs.InertMirabolicAverage

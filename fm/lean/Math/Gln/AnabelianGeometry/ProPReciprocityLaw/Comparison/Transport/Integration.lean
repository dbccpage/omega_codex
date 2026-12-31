import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Expansion
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Connection
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Analytic
import Gln.AbelianVarieties.MumfordTate.TateForms.FormalGeometry.SeriesSummation.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
open MvPowerSeries Model Analytic Family
open scoped Matrix

variable {κ Q : Type} [CommRing Q] {n g p : ℕ} [Fact p.Prime]

def HasPrimitives (S : Subring (MvPowerSeries (Fin n) Q)) : Prop :=
  ∀ H, constantCoeff H = 0 → (∀ ν, pderiv ν H ∈ S) → H ∈ S

theorem HasPrimitives.sub_mem [Fintype κ] [DecidableEq κ] {S : Subring (MvPowerSeries (Fin n) Q)}
    (hS : HasPrimitives S) {J K : Matrix κ κ (MvPowerSeries (Fin n) Q)} (hKJ : K * J = 1)
    (hJ : ∀ i j, J i j ∈ S) (hK : ∀ i j, K i j ∈ S) (h1 : J.map constantCoeff = 1)
    {L : κ → MvPowerSeries (Fin n) Q}
    (hc : ∀ ν, ∃ c, J.map (pderiv ν) = c * J ∧ ∀ i, pderiv ν (L i) - (c *ᵥ L) i ∈ S) (i : κ) :
    L i - ∑ j, J i j * C (constantCoeff (L j)) ∈ S := by
  obtain ⟨M, rfl⟩ : ∃ M, J *ᵥ M = L := ⟨K *ᵥ L, by simp [mul_eq_one_comm.1 hKJ]⟩
  simp only [RingHom.map_mulVec, h1, Matrix.one_mulVec, Function.comp]
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  refine sum_mem fun j _ => mul_mem (hJ i j) (hS _ (by simp) fun ν => ?_)
  obtain ⟨c, e, h⟩ := hc ν
  rw [Matrix.mulVec_mulVec, ← e] at h
  have : (K *ᵥ J *ᵥ fun j => pderiv ν (M j)) j ∈ S := sum_mem fun k _ => mul_mem (hK j k) (by
    simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_comm] using h k)
  simpa [hKJ] using this

theorem eq_zero_or_eq_add_single (d : Fin n →₀ ℕ) : d = 0 ∨ ∃ ν e, d = e + Finsupp.single ν 1 :=
  (eq_or_ne d 0).imp_right fun h => (Finsupp.ne_iff.1 h).imp fun _ => exists_eq_add_single

section series
variable {U : κ → MvPowerSeries (Fin g) ℂ_[p]} {H : MvPowerSeries (Fin n) (MvPowerSeries (Fin g) ℂ_[p])}

theorem isRegularSeries_of_pderiv {ν d} (h : IsRegularSeries U (coeff d (pderiv ν H))) :
    IsRegularSeries U (coeff (d + Finsupp.single ν 1) H) := by
  convert h.smul ((d ν : ℂ_[p]) + 1)⁻¹ using 1
  ext m
  rw [coeff_smul, coeff_pderiv, coeff_mul_succ, mul_comm, mul_inv_cancel_right₀ (Nat.cast_add_one_ne_zero _)]

theorem hasPrimitives_regular : HasPrimitives (seriesOver (Fin n) (regularSeries U).toSubring) := by
  intro H h0 h d
  obtain rfl | ⟨ν, d, rfl⟩ := eq_zero_or_eq_add_single d
  · exact (show coeff 0 H = 0 from h0) ▸ zero_mem _
  · exact isRegularSeries_of_pderiv (h ν d)

theorem weight_mono {d d' : Fin n →₀ ℕ} {k k' : ℕ} (hd : d.degree ≤ d'.degree) (hk : k ≤ k') :
    (((d.degree : ℕ) : ℝ) + 2) ^ k ≤ (((d'.degree : ℕ) : ℝ) + 2) ^ k' := by
  exact_mod_cast pow_le_pow (Nat.add_le_add_right hd 2) (by omega) hk

variable (n g p) in
def logGrowth : Subring (MvPowerSeries (Fin n) (MvPowerSeries (Fin g) ℂ_[p])) where
  carrier := {H | ∃ k : ℕ, ∀ d : Fin n →₀ ℕ, BoundedBy (((d.degree : ℕ) + 2) ^ k) (coeff d H)}
  zero_mem' := ⟨0, fun _ => boundedBy_zero (by positivity)⟩
  one_mem' := ⟨0, fun d => by
    rw [pow_zero, coeff_one]
    split_ifs
    exacts [boundedBy_one, boundedBy_zero zero_le_one]⟩
  neg_mem' := fun ⟨k, h⟩ => ⟨k, fun d => boundedBy_neg (h d)⟩
  add_mem' := fun ⟨k, h⟩ ⟨k', h'⟩ => ⟨k + k', fun d =>
    (boundedBy_mono (h d) (weight_mono le_rfl (by omega))).add
      (boundedBy_mono (h' d) (weight_mono le_rfl (by omega)))⟩
  mul_mem' := fun ⟨k, h⟩ ⟨k', h'⟩ => ⟨k + k', fun d => by
    rw [coeff_mul, pow_add]
    refine boundedBy_sum (by positivity) fun e he => ?_
    obtain rfl : e.1 + e.2 = d := by simpa using he
    exact (boundedBy_mono (h _) (weight_mono (by simp) le_rfl)).mul
      (boundedBy_mono (h' _) (weight_mono (by simp) le_rfl))⟩

theorem hasPrimitives_logGrowth : HasPrimitives (logGrowth n g p) := by
  intro H h0 h
  choose k hk using h
  refine ⟨Finset.univ.sup k + 1, fun d => ?_⟩
  obtain rfl | ⟨ν, d, rfl⟩ := eq_zero_or_eq_add_single d
  · exact (show coeff 0 H = 0 from h0) ▸ boundedBy_zero (by positivity)
  intro m
  have := hk ν d m
  rw [coeff_pderiv, coeff_mul_succ] at this
  rw [pow_succ']
  exact (norm_le_degree_mul this).trans (mul_le_mul (by simp)
    (weight_mono (by simp) (Finset.le_sup (Finset.mem_univ ν))) (by positivity) (by positivity))

theorem isAnalyticElement_of_hasSum {t : Fin n → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1)
    (hr : ∀ d, IsRegularSeries U (coeff d H)) (hg : H ∈ logGrowth n g p) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hs : ∀ m, HasSum (fun d => coeff m (coeff d H) * ∏ i, t i ^ d i) (coeff m f)) :
    IsAnalyticElement U f := by
  obtain ⟨k, hk⟩ := hg
  obtain ⟨ρ, h0, h1, hρ⟩ := MumfordTateTateForms.LG.exists_radius_lt_one_norm_le ht
  exact .of_hasSum (t := fun d : Fin n →₀ ℕ => (∏ i, t i ^ d i) • coeff d H)
    (fun d => ((hr d).smul _).isAnalyticElement)
    (fun d => boundedBy_smul (MumfordTateTateForms.LG.norm_prod_pow_le_pow_degree h0 hρ d) (hk d))
    (((MumfordTateTateForms.LG.tendsto_add_two_pow_mul_pow_zero k h0 h1).comp MumfordTateTateForms.LG.tendsto_finsupp_degree_cofinite_atTop₂).congr fun _ => mul_comm _ _)
    fun m => by simpa only [coeff_smul, mul_comm] using hs m

end series

def defect (e : Q →+* ℂ_[p]) (T : Q →+* MvPowerSeries (Fin n) ℂ_[p]) (F : ThetaLaw Q g)
    (J : Matrix (Fin (g + g)) (Fin (g + g)) Q) (i : Fin (g + g)) :
    MvPowerSeries (Fin n) (MvPowerSeries (Fin g) ℂ_[p]) :=
  expansion T (F.quasiLog i) - ∑ j, map C (T (J i j)) * C (map e (F.quasiLog j))

variable {e e' : Q →+* ℂ_[p]} {T : Q →+* MvPowerSeries (Fin n) ℂ_[p]} {F : ThetaLaw Q g}
  {J : Matrix (Fin (g + g)) (Fin (g + g)) Q}

theorem coeff_defect (i d) : coeff d (defect e T F J i) =
    coeff d (expansion T (F.quasiLog i)) - ∑ j, coeff d (T (J i j)) • map e (F.quasiLog j) := by
  simp only [defect, map_sub, map_sum, coeff_mul_C, coeff_map, smul_eq_C_mul]

variable [Algebra ℚ Q] {R : Subring Q} {δ : Fin n → Derivation ℚ Q Q} {U : κ → MvPowerSeries (Fin g) Q}

variable (R δ F U J) in
structure IsFlatFrame : Prop where
  isOver : F.IsOver R
  hasCoeffsIn : ∀ i, HasCoeffsIn R (U i)
  coordinate : ∀ ν i, mapDeriv (δ ν) (U i) ∈ regular R U
  symplectic : Jᵀ * riemannForm Q g * J = riemannForm Q g
  connection : ∀ ν, ∃ c : Matrix (Fin (g + g)) (Fin (g + g)) Q, J.map (δ ν) = c * J ∧
    ∀ i, mapDeriv (δ ν) (F.quasiLog i) - ∑ j, C (c i j) * F.quasiLog j ∈ regular R U

namespace IsFlatFrame
variable (hJ : IsFlatFrame F J R δ U) (hT : IsTaylorMap R δ e T) {f : MvPowerSeries (Fin g) Q}
include hJ hT

theorem isRegularSeries_expansion (hf : f ∈ regular R U) (d : Fin n →₀ ℕ) :
    IsRegularSeries (fun i => map e (U i)) (coeff d (expansion T f)) := by
  induction d using WellFoundedLT.induction generalizing f with | _ d ih =>
  obtain rfl | ⟨ν, d, rfl⟩ := eq_zero_or_eq_add_single d
  · rw [coeff_zero_eq_constantCoeff, hT.constantCoeff_expansion]
    exact isRegularSeries_map e (fun c hc => hT.constantCoeff_eq c ▸ hT.boundedBy c hc 0) hJ.hasCoeffsIn hf
  · refine isRegularSeries_of_pderiv ?_
    rw [hT.pderiv_expansion]
    exact ih d (lt_add_of_pos_right _ (pos_iff_ne_zero.2 (by simp)))
      (mapDeriv_mem_regular (hT.deriv_mem ν) (hJ.coordinate ν) hf)

theorem expansion_mem_logGrowth (hf : f ∈ regular R U) : expansion T f ∈ logGrowth n g p :=
  ⟨0, by simpa using hT.boundedBy_expansion (hasCoeffsIn_of_mem_regular hJ.hasCoeffsIn hf)⟩

theorem defect_mem (h1 : J.map e = 1) {S : Subring (MvPowerSeries (Fin n) (MvPowerSeries (Fin g) ℂ_[p]))}
    (hS : HasPrimitives S) (hf : ∀ f ∈ regular R U, expansion T f ∈ S)
    (hm : ∀ i j, map C (T (J i j)) ∈ S) (i) : defect e T F J i ∈ S := by
  let φ : Q →+* MvPowerSeries (Fin n) (MvPowerSeries (Fin g) ℂ_[p]) := (map C).comp T
  obtain ⟨K, hKJ, hK⟩ := exists_inverse hJ.symplectic (S.comap φ) hm
  simp only [defect, ← hT.constantCoeff_expansion]
  refine hS.sub_mem (J := J.map φ) (K := K.map φ) (L := fun i => expansion T (F.quasiLog i))
    (by rw [← Matrix.map_mul, hKJ, Matrix.map_one _ φ.map_zero φ.map_one]) hm hK ?_ (fun ν => ?_) i
  · rw [← Matrix.map_one (C (R := ℂ_[p])) (map_zero _) (map_one _), ← h1]
    exact Matrix.ext fun i j => congrArg C (hT.constantCoeff_eq (J i j))
  obtain ⟨c, hc, hL⟩ := hJ.connection ν
  refine ⟨c.map φ, ?_, fun i => ?_⟩
  · rw [← Matrix.map_mul, ← hc]
    exact Matrix.ext fun i j => by
      simp only [Matrix.map_apply, φ, RingHom.comp_apply, hT.map_deriv, map_pderiv_eq]
  · have := hf _ (hL i)
    simp only [map_sub, map_sum, map_mul, expansion_C, ← hT.pderiv_expansion] at this
    exact this

theorem isRegularSeries_defect (h1 : J.map e = 1) (i d) :
    IsRegularSeries (fun i => map e (U i)) (coeff d (defect e T F J i)) :=
  hJ.defect_mem hT h1 hasPrimitives_regular (fun _ => hJ.isRegularSeries_expansion hT)
    (fun _ _ _ => isRegularSeries_C _) i d

variable {t : Fin n → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1)
  (hs : ∀ c ∈ R, HasSum (fun d => coeff d (T c) * ∏ i, t i ^ d i) (e' c))
include ht hs

theorem isAnalyticElement_coordinate (i) : IsAnalyticElement (fun i => map e (U i)) (map e' (U i)) :=
  isAnalyticElement_of_hasSum ht (hJ.isRegularSeries_expansion hT (coordinate_mem i))
    (hJ.expansion_mem_logGrowth hT (coordinate_mem i)) fun m => hs _ (hJ.hasCoeffsIn i m)

theorem isAnalyticElement_quasiLog (h1 : J.map e = 1) {k : ℕ}
    (hk : ∀ (d : Fin n →₀ ℕ) i j, ‖coeff d (T (J i j))‖ ≤ ((d.degree : ℕ) + 2) ^ k) (i) :
    IsAnalyticElement (fun i => map e (U i))
      (map e' (F.quasiLog i) - ∑ j, MumfordTateTateForms.LG.sm t (T (J i j)) • map e (F.quasiLog j)) := by
  refine isAnalyticElement_of_hasSum ht (hJ.isRegularSeries_defect hT h1 i)
    (hJ.defect_mem hT h1 hasPrimitives_logGrowth (fun _ => hJ.expansion_mem_logGrowth hT)
      (fun i j => ⟨k, fun d => boundedBy_C (hk d i j)⟩) i) fun m => ?_
  simp only [coeff_defect, map_sub, map_sum, coeff_smul, coeff_expansion, coeff_map, sub_mul,
    Finset.sum_mul, mul_right_comm _ (e _)]
  refine .sub ?_ (hasSum_sum fun j _ =>
    (MumfordTateTateForms.LG.HasPolynomialGrowthCoeff.summable ht ⟨1, k, fun d => by simpa using hk d i j⟩).hasSum.mul_right _)
  obtain rfl | ⟨a, m, rfl⟩ := eq_zero_or_eq_add_single m
  · exact hs _ (by simp [hJ.isOver.constantCoeff_quasiLog])
  rw [← hasSum_mul_right_iff (Nat.cast_add_one_ne_zero (m a))]
  simpa only [coeff_pderiv, map_mul, map_add, map_natCast, map_one, coeff_mul_succ,
    mul_right_comm _ (_ + 1 : ℂ_[p])] using hs _ (hJ.isOver.pderiv_mem i a m)

end IsFlatFrame

end MainClauses.AnabelianReciprocity.ProP.Comparison.Transport

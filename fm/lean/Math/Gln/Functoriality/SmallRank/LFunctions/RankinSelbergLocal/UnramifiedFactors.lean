import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalFunctionalEquation
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL LocalHarmonicAnalysis.WeilRepresentationPresentation
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding ext GG
open LocalHarmonicAnalysis.MirabolicRankinSelberg (ext)
open SymplecticTransfer.E2 (nd normDetPow_mul normDetPow_add normDetPow_of_mem_integralGL)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n m j : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {α : Fin n → ℂ} {β : Fin m → ℂ} {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)}
open Polynomial
def rankinSelbergEulerPolynomial (α : Fin n → ℂ) (β : Fin m → ℂ) : ℂ[X] := ∏ i, ∏ j, (1 - C (α i * β j) * X)
theorem rankinSelbergEulerPolynomial_eval (x) : (rankinSelbergEulerPolynomial α β).eval x = eul α β x := by simp [rankinSelbergEulerPolynomial, eul, eval_prod]
theorem eul_comm (x) : eul α β x = eul β α x := by simp only [eul, mul_comm (α _)]; exact prod_comm
theorem rankinSelbergEulerPolynomial_natDegree (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) : (rankinSelbergEulerPolynomial α β).natDegree = n * m := by
  have d : ∀ i j, (1 - C (α i * β j) * X : ℂ[X]).natDegree = 1 := fun i j => by
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp [natDegree_C_mul_X _ (mul_ne_zero (hα i) (hβ j)), -map_mul]
  have z : ∀ i j, (1 - C (α i * β j) * X : ℂ[X]) ≠ 0 := fun i j e => by
    have := d i j; rw [e] at this; simp at this
  rw [rankinSelbergEulerPolynomial, natDegree_prod _ _ fun i _ => prod_ne_zero_iff.2 fun j _ => z i j]
  simp only [natDegree_prod _ _ fun j _ => z _ j, d]; simp
theorem poly_ext {P Q : ℂ[X]} (h : ∀ᶠ s in lR, P.eval (Xs v s) = Q.eval (Xs v s)) : P = Q := by
  by_contra e
  obtain ⟨s, a, b⟩ := (h.and (poly_ev (v := v) (sub_ne_zero.2 e))).exists
  exact b (by simp [a])
theorem ev_big (α : Fin n → ℂ) (β : Fin m → ℂ) : ∀ᶠ s in lR, ∀ i j, ‖α i * β j‖ < qv v ^ s.re :=
  eventually_all.2 fun i => eventually_all.2 fun j =>
    ((tendsto_rpow_atTop_of_base_gt_one _ (one_lt_residueCard₇ v)).comp tendsto_comap).eventually_gt_atTop _
theorem rankinSelbergEulerPolynomial_ne_zero : rankinSelbergEulerPolynomial α β ≠ 0 := fun e => by simpa [e, eul] using rankinSelbergEulerPolynomial_eval (α := α) (β := β) 0
theorem eul_dvd {P : ℂ[X]} {Ψ e} (q : Quot v P Ψ e) (h : ∀ᶠ s in lR, Ψ s = (eul α β ((qv v : ℂ) ^ (-s)))⁻¹) :
    rankinSelbergEulerPolynomial α β ∣ P := by
  obtain ⟨⟨p, N, a⟩, b⟩ := quot_iff.1 q
  have : rankinSelbergEulerPolynomial α β * p = P * X ^ N := poly_ext (v := v) (by
    filter_upwards [b, h, poly_ev (v := v) (rankinSelbergEulerPolynomial_ne_zero (α := α) (β := β))] with s b h z
    rw [rankinSelbergEulerPolynomial_eval] at z
    simp only [eval_mul, eval_pow, eval_X, rankinSelbergEulerPolynomial_eval, ← a, b, h]
    change eul α β (Xs v s) * ((eul α β (Xs v s))⁻¹ * _ * _) = _
    field_simp)
  refine IsCoprime.dvd_of_dvd_mul_right (IsCoprime.pow_right ?_) ⟨p, this.symm⟩
  refine IsCoprime.prod_left fun i _ => IsCoprime.prod_left fun j _ => ⟨1, C (α i * β j), by ring⟩
theorem eq_eul {P : ℂ[X]} (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) (d : rankinSelbergEulerPolynomial α β ∣ P) (p0 : P.eval 0 = 1)
    (l : P.natDegree ≤ n * m) : P = rankinSelbergEulerPolynomial α β := by
  obtain ⟨c, rfl⟩ := d
  have c0 : c ≠ 0 := by rintro rfl; simp at p0
  rw [natDegree_mul rankinSelbergEulerPolynomial_ne_zero c0, rankinSelbergEulerPolynomial_natDegree hα hβ] at l
  rw [eq_C_of_natDegree_eq_zero (p := c) (by omega)] at p0 ⊢
  simp only [eval_mul, rankinSelbergEulerPolynomial_eval, eul, mul_zero, sub_zero, prod_const_one, one_mul, eval_C] at p0
  simp [p0]
theorem quot_one {Ψ} (h : ∀ᶠ s in lR, Ψ s = (eul α β ((qv v : ℂ) ^ (-s)))⁻¹) : Quot v (rankinSelbergEulerPolynomial α β) Ψ 1 :=
  quot_iff.2 ⟨isLaurentPolynomialIn_const 1, by
    filter_upwards [h, poly_ev (v := v) (rankinSelbergEulerPolynomial_ne_zero (α := α) (β := β))] with s h z
    rw [rankinSelbergEulerPolynomial_eval] at z ⊢
    rw [h]; exact (inv_mul_cancel₀ z).symm⟩
theorem gen_inv (w : Generic ρ ψ) (g : ρ.Good) (hc : Continuous ψ) (h1 : ψ ≠ 1) : Generic ρ ψ⁻¹ := by
  obtain ⟨Λ, S⟩ := exists_whittakerFunctionalData_of_generic hc h1 g w
  obtain ⟨y, e⟩ := S.flip.one
  exact ⟨_, S.flip.wh.2 ⟨y, rfl⟩, fun z => zero_ne_one ((congrFun z 1).symm.trans (by simpa [Wf] using e))⟩
theorem unr_ne (h : Unram v ψ) : ψ ≠ 1 := fun e => let ⟨x, _, h⟩ := h.2; h (by simp [e])
def UnramifiedFactorProperties (α : Fin n → ℂ) (β : Fin m → ℂ) (P Pd : ℂ[X]) (ε : ℂ → ℂ) : Prop := P.eval 0 = 1 ∧ Pd.eval 0 = 1 ∧
  rankinSelbergEulerPolynomial α β ∣ P ∧ rankinSelbergEulerPolynomial α⁻¹ β⁻¹ ∣ Pd ∧ (P = rankinSelbergEulerPolynomial α β → Pd = rankinSelbergEulerPolynomial α⁻¹ β⁻¹ → ε = 1)
section
variable (g : ρ.Good) (h : HeckeM ρ α) (hc : Continuous ψ) (hψ : Unram v ψ) (w : Generic ρ ψ)
include g h hc hψ w
theorem unramifiedFactors_of_lt (g' : ρ'.Good) (h' : HeckeM ρ' β) (w' : Generic ρ' ψ) (l : m < n) {P Pd ε} (L : LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε) :
    UnramifiedFactorProperties α β P Pd ε := by
  obtain ⟨W, a, b⟩ := sph_cs g h hc hψ w
  obtain ⟨W', a', b'⟩ := sph_cs g' h' (cont_inv hc) (unram_inv hψ) (gen_inv w' g' hc (unr_ne hψ))
  have i := hecke_ne h
  have i' := hecke_ne h'
  have e := fun j (hj : m + j < n) => (ev_big (v := v) α β).mono fun s => psiJ_eq_inv_eulerFactor (selfDualVolume_of_unramified hψ) hψ b b' hj i i'
  have e' := fun j (hj : m + j < n) => (ev_big (v := v) α⁻¹ β⁻¹).mono fun s => psiJ_eq_inv_eulerFactor (selfDualVolume_of_unramified hψ) (unram_inv hψ)
    (cs_tilde b i) (cs_tilde b' i') hj (fun a => inv_ne_zero (i a)) fun a => inv_ne_zero (i' a)
  obtain ⟨_, q⟩ := L.1.2.1 _ ⟨W, a, W', a', rfl⟩
  obtain ⟨_, q'⟩ := L.2.1.2.1 _ ⟨W, a, W', a', rfl⟩
  refine ⟨L.1.1, L.2.1.1, eul_dvd q (e 0 l), eul_dvd q' (e' 0 l), ?_⟩
  rintro rfl rfl
  funext s
  have := L.2.2 W a W' a' 1 1 (quot_one (e 0 l)) (by
    rw [isCasselmanShalika_rightTranslate (cs_tilde b i) (blockWeylElement_mem_integralGL l.le)]; exact quot_one (e' _ (by omega))) s
  simpa [sgn_sph g' h'.1] using this.symm
theorem unramifiedFactors_of_eq {ρ' : Rp (GLv (Fin n) v)} {β : Fin n → ℂ} (g' : ρ'.Good) (h' : HeckeM ρ' β) (w' : Generic ρ' ψ) {P Pd ε}
    (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε) : UnramifiedFactorProperties α β P Pd ε := by
  obtain ⟨W, a, b⟩ := sph_cs g h hc hψ w
  obtain ⟨W', a', b'⟩ := sph_cs g' h' (cont_inv hc) (unram_inv hψ) (gen_inv w' g' hc (unr_ne hψ))
  have i := hecke_ne h
  have i' := hecke_ne h'
  have e := (ev_big (v := v) α β).mono fun s => psiE_eq_inv_eulerFactor b b' i i'
  have e' := (ev_big (v := v) α⁻¹ β⁻¹).mono fun s => psiE_eq_inv_eulerFactor
    (cs_tilde b i) (cs_tilde b' i') (fun a => inv_ne_zero (i a)) fun a => inv_ne_zero (i' a)
  obtain ⟨_, q⟩ := L.1.2.1 _ ⟨W, a, W', a', _, integralIndicator_mem_schwartzBruhat₂, rfl⟩
  obtain ⟨_, q'⟩ := L.2.1.2.1 _ ⟨W, a, W', a', _, integralIndicator_mem_schwartzBruhat₂, rfl⟩
  refine ⟨L.1.1, L.2.1.1, eul_dvd q e, eul_dvd q' e', ?_⟩
  rintro rfl rfl
  funext s
  have := L.2.2 W a W' a' _ integralIndicator_mem_schwartzBruhat₂ 1 1 (quot_one e) (by rw [hat_one hψ]; exact quot_one e') s
  simpa [sgn_sph g' h'.1] using this.symm
theorem unramifiedFactors_of_lEpsilon (g' : ρ'.Good) (h' : HeckeM ρ' β) (w' : Generic ρ' ψ) {P Pd ε} (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : UnramifiedFactorProperties α β P Pd ε := by
  rcases L with ⟨l, L⟩ | ⟨l, L⟩ | ⟨rfl, L⟩
  · exact unramifiedFactors_of_lt g h hc hψ w g' h' w' l L
  · have c : ∀ (α : Fin n → ℂ) (β : Fin m → ℂ), rankinSelbergEulerPolynomial α β = rankinSelbergEulerPolynomial β α := fun α β =>
      Polynomial.funext fun x => by rw [rankinSelbergEulerPolynomial_eval, rankinSelbergEulerPolynomial_eval, eul_comm]
    simpa only [UnramifiedFactorProperties, c] using unramifiedFactors_of_lt g' h' hc hψ w' g h w l L
  · exact unramifiedFactors_of_eq g h hc hψ w g' h' w' L
end
theorem gen_shift (w : Generic ρ ψ) (a : (Fv F v)ˣ) : Generic ρ (ψ.mulShift a) := by
  obtain ⟨_, ⟨Λ, b, y, rfl⟩, z⟩ := w
  let d : GLv (Fin n) v := dg fun i => a ^ (-(i : ℤ))
  refine ⟨fun g => (Λ ∘ₗ ρ.π d) (ρ.π g y), ⟨_, fun u hu x => ?_, y, rfl⟩, fun e => z (funext fun g => by
    simpa [← Module.End.mul_apply, ← map_mul] using congrFun e (d⁻¹ * g))⟩
  have e : supA (d * u * d⁻¹).val = a * supA u.val := by
    rw [superdiagonalSum_fin, superdiagonalSum_fin, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [diagonalGL_conj_val, h, mul_right_comm, ← Units.val_mul, ← _root_.zpow_neg, ← _root_.zpow_add]; simp
    · simp
  have := b (d * u * d⁻¹) (hu.conj_diagonalGL _) (ρ.π d x)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul] at this
  exact this.trans (by rw [AddChar.mulShift_apply, ← e]; rfl)
theorem ex_unr (hc : Continuous ψ) (h1 : ψ ≠ 1) : ∃ a : (Fv F v)ˣ, Unram v (ψ.mulShift a) ∧ Continuous (ψ.mulShift a) := by
  obtain ⟨c, p, x, q, r⟩ := exists_conductor ψ hc h1
  refine ⟨unif v ^ (-c), ⟨fun y hy => p ((unif v ^ (-c)).val * y) ?_, (unif v ^ c).val * x, ?_, ?_⟩, hc.comp (continuous_const_mul _)⟩
  · rw [norm_mul, norm_unif_zpow, neg_neg]; exact mul_le_of_le_one_right (residueCard_zpow_pos _).le hy
  · rw [norm_mul, norm_unif_zpow]
    exact (mul_le_mul_of_nonneg_left q (residueCard_zpow_pos _).le).trans_eq (by rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; simp)
  · rwa [AddChar.mulShift_apply, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_mul]
def DL (v : Pl F) (d : ℕ) (f : ℂ → ℂ) : Prop := ∃ R : ℂ[X], R.natDegree ≤ d ∧ ∀ s, f s = R.eval (Xs v s)
theorem DL.prod {ι : Type} {S : Finset ι} {d : ι → ℕ} {f : ι → ℂ → ℂ} (h : ∀ i ∈ S, DL v (d i) (f i)) :
    DL v (∑ i ∈ S, d i) fun s => ∏ i ∈ S, f i s := by
  choose! R a b using h
  exact ⟨∏ i ∈ S, R i, (natDegree_prod_le _ _).trans (sum_le_sum a), fun s => by
    rw [eval_prod]; exact prod_congr rfl fun i hi => b i hi s⟩
theorem blk_card (β : Blocks n) : ∑ i, Fintype.card (β.B i) = n := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk), Fintype.card_fin]
section gal
open WeilDeligneTheory LocalCoefficients SymmetricPowerDeduction.Loc
attribute [local instance] LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
variable {x : Pt}
theorem dl_lFactorInv_spQ {χ : x.Kˣ →* ℂˣ} (c : Continuous χ) (k) : DL x.v 1 (ParameterLFactorInv (spQ x χ k)) := by
  by_cases u : IsUnramifiedQuasiCharacter x χ
  · exact ⟨1 - C (χ (unif x.v) * Xs x.v (k / 2)) * X, by compute_degree, fun s => by
      rw [LocalCoefficients.PrincipalSeriesSegments.parameterLFactorInv_specialParameter c, InverseTateLFactor, if_pos u, neg_add, Complex.cpow_add _ _ qc0]; simp [Xs]; ring⟩
  · exact ⟨1, by simp, fun s => by rw [LocalCoefficients.PrincipalSeriesSegments.parameterLFactorInv_specialParameter c, InverseTateLFactor, if_neg u]; simp⟩
theorem seg_card {χ : x.Kˣ →* ℂˣ} {k} {τ : Rp (GLv (Fin n) x.v)} (h : IsSeg (chr x χ) k τ) : n = k + 1 := by
  obtain ⟨-, -, β, π, e, a, -⟩ := h
  refine (blk_card β).symm.trans ?_
  rw [sum_congr rfl fun i _ => let ⟨e, _⟩ := a i; Fintype.card_congr e]; simp [e]
theorem dl_lFactorInv_tenP_and_dual {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} {φ φ'} (S : CharStd x ρ φ) (S' : CharStd x ρ' φ') :
    DL x.v (n * m) (ParameterLFactorInv (tenP φ φ')) ∧ DL x.v (n * m) (ParameterLFactorInv (SymmetricPowerDeduction.Loc.dualP (tenP φ φ'))) := by
  obtain ⟨-, β, Δ, χ, k, t, -, h, -, rfl⟩ := S
  obtain ⟨-, β', Δ', χ', k', t', -, h', -, rfl⟩ := S'
  have c : ∀ i j, Continuous ⇑(χ i * χ' j) := fun i j => (h i).1.mul (h' j).1
  have le : ∑ i, ∑ j, ∑ _l ∈ range (min (k i) (k' j) + 1), 1 ≤ n * m := by
    refine le_of_le_of_eq ?_ (congrArg₂ (· * ·) (blk_card β) (blk_card β'))
    rw [sum_mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [seg_card (h i).2.2, seg_card (h' j).2.2]
    have := min_le_left (k i) (k' j)
    simp only [sum_const, card_range, smul_eq_mul]; nlinarith
  simp only [AutomorphicRepresentationsGL.Ld.tenP_sum_left₂, tensorParameter_sum, LocalCoefficients.PrincipalSeriesSegments.tenP_spQ_clebschGordan (h _).1 (h' _).1, dualParameter_sum, LocalCoefficients.PrincipalSeriesSegments.dual_specialParameter (c _ _)]
  constructor
  · obtain ⟨R, a, b⟩ := DL.prod (S := univ) fun i _ => DL.prod (S := univ) fun j _ =>
      DL.prod (S := range (min (k i) (k' j) + 1)) fun l _ => dl_lFactorInv_spQ (c i j) (k i + k' j - 2 * l)
    exact ⟨R, a.trans le, fun s => by simp only [parameterLFactorInv_sum₂, ← b]; exact prod_comm⟩
  · obtain ⟨R, a, b⟩ := DL.prod (S := univ) fun i _ => DL.prod (S := univ) fun j _ =>
      DL.prod (S := range (min (k i) (k' j) + 1)) fun l _ => dl_lFactorInv_spQ (χ := (χ i * χ' j)⁻¹) (c i j).inv (k i + k' j - 2 * l)
    exact ⟨R, a.trans le, fun s => by simp only [parameterLFactorInv_sum₂, ← b]; exact prod_comm⟩
theorem sub_std {ρ : Rp (GLv (Fin n) x.v)} {ψ z} (hn : 0 < n) (g : ρ.Good)
    (q : AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel n) (fun _ => triv _) z) ρ) (G : GoodPsi x ψ) (w : Generic ρ ψ) : ∃ φ, CharStd x ρ φ := by
  rw [← Lc.induced_twist_zero_eq (x := x)] at q
  exact (LocalCoefficients.psAll x n ρ (fun i => E.om x (z i)) ψ hn (fun _ => E.continuous_normQuasicharacter _) g
    ((congrArg (fun π => AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel n) π 0) ρ) (funext fun i =>
      Lc.tw_eq (x := x) (AutomorphicRepresentationsGL.triv (GLv ((borel n).B i) x.v)) (z i))).mp q) G w).imp fun _ => And.left
theorem key_pt {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} {ψ ψ0 P Pd ε P0 Pd0 ε0 z z'} (hn : 0 < n) (hm : 0 < m)
    (g : ρ.Good) (g' : ρ'.Good) (h : AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel n) (fun _ => triv _) z) ρ)
    (h' : AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel m) (fun _ => triv _) z') ρ') (G : GoodPsi x ψ) (w : Generic ρ ψ) (w' : Generic ρ' ψ)
    (G0 : GoodPsi x ψ0) (w0 : Generic ρ ψ0) (w0' : Generic ρ' ψ0) (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) (L0 : HasPairLAndEpsilonFactors ρ ρ' ψ0 P0 Pd0 ε0) :
    P0 = P ∧ Pd0 = Pd ∧ P.natDegree ≤ n * m ∧ Pd.natDegree ≤ n * m := by
  obtain ⟨φ, S⟩ := sub_std hn g h G w
  obtain ⟨φ', S'⟩ := sub_std hm g' h' G w'
  have A := LocalCoefficients.ps_all.1 x n m ρ ρ' φ φ' ψ P Pd ε hn hm S S' G w w' L
  have A0 := LocalCoefficients.ps_all.1 x n m ρ ρ' φ φ' _ P0 Pd0 ε0 hn hm S S' G0 w0 w0' L0
  obtain ⟨⟨R, r1, r2⟩, R', r1', r2'⟩ := dl_lFactorInv_tenP_and_dual S S'
  obtain rfl : P = R := poly_ext (v := x.v) (.of_forall fun s => (A s).1.trans (r2 s))
  obtain rfl : Pd = R' := poly_ext (v := x.v) (.of_forall fun s => (A s).2.1.trans (r2' s))
  exact ⟨poly_ext (v := x.v) (.of_forall fun s => (A0 s).1.trans (A s).1.symm),
    poly_ext (v := x.v) (.of_forall fun s => (A0 s).2.1.trans (A s).2.1.symm), r1, r1'⟩
theorem ex_pt (v : Pl F) : ∃ (x : Pt) (c : Fv x.k x.v ≃+* Fv F v), Ld.IsNormPreservingLocalIso c := by
  let f : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let e : F ≃ₐ[ℚ] f.fieldRange := AlgEquiv.ofInjectiveField f
  have : NumberField f.fieldRange := { to_finiteDimensional := e.toLinearEquiv.finiteDimensional }
  exact ⟨ptV f.fieldRange (plE e.symm.toRingEquiv v), completionTransportEquiv e.symm.toRingEquiv v, norm_completionTransportEquiv v, (over_placeTransport _ v).residue_card_eq_of_over.symm⟩
section
variable {K : Type} [Field K] [NumberField K] {w : Pl K} {c : Fv K w ≃+* Fv F v}
theorem sub_pull (h : Ld.IsNormPreservingLocalIso c) {z} : AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel n) (fun _ => triv _) z) ρ →
    AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel n) (fun _ => triv _) z) (Ld.pull c ρ) := fun ⟨A, a1, a2, T, b1, b2⟩ => by
  refine ⟨A.map (LinearMap.funLeft ℂ _ (Ld.gm c)), ?_, ?_, T ∘ₗ LinearMap.funLeft ℂ _ (Ld.gm c.symm), ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; exact h.ind (a1 hf)
  · rintro g _ ⟨f, hf, rfl⟩; exact ⟨_, a2 (Ld.gm c g) f hf, funext fun u => (congrArg f (map_mul _ u g)).symm⟩
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨f, hf, rfl⟩ := b1.ge (Submodule.mem_top (x := y))
    exact ⟨_, ⟨f, hf, rfl⟩, congrArg T (funext fun g => congrArg f (Ld.gm_gm g))⟩
  · rintro g _ ⟨f, hf, rfl⟩
    refine Eq.trans (congrArg T (funext fun u => congrArg f ?_)) ((b2 (Ld.gm c g) f hf).trans
      (congrArg _ (congrArg T (funext fun u => congrArg f (Ld.gm_gm u).symm))))
    rw [map_mul, Ld.gm_gm]
theorem gen_pull : Generic ρ ψ → Generic (Ld.pull c ρ) (Ld.pψ c ψ) := fun ⟨W, a, b⟩ =>
  ⟨W ∘ Ld.gm c, (Ld.whittakerModel_pullback (c := c) ρ ψ).ge ⟨W, a, rfl⟩, fun e => b (funext fun g => by
    simpa [Ld.gm_gm] using congrFun e (Ld.gm c.symm g))⟩
theorem psi_pull (h : Ld.IsNormPreservingLocalIso c) (hc : Continuous ψ) (h1 : ψ ≠ 1) : Continuous (Ld.pψ c ψ) ∧ Ld.pψ c ψ ≠ 1 :=
  ⟨hc.comp h.cont, fun e => h1 (AddChar.ext _ _ fun y => by simpa [Ld.pψ] using DFunLike.congr_fun e (c.symm y))⟩
end
theorem le_unr {P Pd ε} (hn : 0 < n) (hm : 0 < m) (g : ρ.Good) (g' : ρ'.Good) (h : HeckeM ρ α) (h' : HeckeM ρ' β)
    (hc : Continuous ψ) (h1 : ψ ≠ 1) (w : Generic ρ ψ) (w' : Generic ρ' ψ)
    (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : P = rankinSelbergEulerPolynomial α β ∧ Pd = rankinSelbergEulerPolynomial α⁻¹ β⁻¹ ∧ (Unram v ψ → ε = 1) := by
  obtain ⟨a, u, c⟩ := ex_unr hc h1
  obtain ⟨P0, Pd0, ε0, L0⟩ := MirabolicRankinSelberg.exists_LE ρ ρ' _ hn hm g g' c (unr_ne u) (gen_shift w a) (gen_shift w' a)
  obtain ⟨x, e, t⟩ := ex_pt v
  obtain ⟨rfl, rfl, r1, r1'⟩ := key_pt (x := x) hn hm (t.good g) (t.good g') (sub_pull t h.2.choose_spec.1)
    (sub_pull t h'.2.choose_spec.1) (psi_pull t hc h1) (gen_pull w) (gen_pull w') (psi_pull t c (unr_ne u))
    (gen_pull (gen_shift w a)) (gen_pull (gen_shift w' a)) (t.le L) (t.le L0)
  have U := unramifiedFactors_of_lEpsilon g h c u (gen_shift w a) g' h' (gen_shift w' a) L0
  have e := eq_eul (hecke_ne h) (hecke_ne h') U.2.2.1 U.1 r1
  have e' := eq_eul (fun i => inv_ne_zero (hecke_ne h i)) (fun i => inv_ne_zero (hecke_ne h' i)) U.2.2.2.1 U.2.1 r1'
  exact ⟨e, e', fun u => (unramifiedFactors_of_lEpsilon g h hc u w g' h' w' L).2.2.2.2 e e'⟩
theorem standard_characters_eq (x : Pt) : WeilDeligneTheory.psi x = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi x.v := by
  obtain ⟨ψ, a, b⟩ := (LocalCoefficients.wlf.psi.std x).1
  refine (b _ (Classical.epsilon_spec ⟨ψ, a⟩)).trans (b _ ⟨fun y hy => LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv _ _
    (Valued.toNormedField.norm_le_one_iff.2 hy), fun q hq => ?_⟩).symm
  refine (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_eq (q := q) ⟨by
    show ‖AdelicSymplecticBasics.toV x.v q - AdelicSymplecticBasics.toV x.v q‖ ≤ 1; simp, fun w hw => (norm_toV_le_one_iff w q).2 (hq w hw)⟩).trans ?_
  show Circle.exp _ = _
  simp
theorem psi_unr (k : CharactersWithLocalConditions.Fld) [NumberField k] : ∀ᶠ v in cofinite, Unram v (WeilDeligneTheory.psi (ptV k v)) :=
  (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram (F := k)).mono fun v h => by rw [standard_characters_eq]; exact h
end gal
end RankinSelbergTheory
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL LocalHarmonicAnalysis.WeilRepresentationPresentation
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding ext GG
open LocalHarmonicAnalysis.MirabolicRankinSelberg (ext)
open SymplecticTransfer.E2 (nd normDetPow_mul normDetPow_add normDetPow_of_mem_integralGL)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n m j : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)} {W : GLv (Fin n) v → ℂ} {W' : GLv (Fin m) v → ℂ}
theorem IsIrreducibleGeneric₂.x_cpt (S : IsIrreducibleGeneric₂ ρ ψ) (hj : m + j < n) (h : W ∈ Wh ρ ψ) : ∃ Ω, IsCompact Ω ∧ ∀ (g : GLv (Fin m) v),
    ∀ x : Fin j → Fin m → Fv F v, x ∉ Ω → W (blk n g x) = 0 :=
  let ⟨R, e⟩ := S.x_supp hj h; ⟨_, isCompact_matrixNormBall R, fun g x hx => by_contra fun z => hx (e g x z)⟩
theorem IsIrreducibleGeneric₂.blk_cont (S : IsIrreducibleGeneric₂ ρ ψ) (hm : m ≤ n) (h : W ∈ Wh ρ ψ) :
    Continuous fun p : GLv (Fin m) v × (Fin j → Fin m → Fv F v) => W (blk n p.1 p.2) := by
  simp only [blk_eq hm]
  exact (S.cont h).comp (((emb_cont hm).comp continuous_fst).mul ((continuous_lowerUnipotent₃ hm).comp continuous_snd))
theorem IsIrreducibleGeneric₂.xI_cont (S : IsIrreducibleGeneric₂ ρ ψ) (hj : m + j < n) (h : W ∈ Wh ρ ψ) : Continuous (xI j W : GLv (Fin m) v → ℂ) := by
  obtain ⟨W₁, a, e⟩ := S.red hj h
  rw [show (xI j W : GLv (Fin m) v → ℂ) = _ from funext e]
  exact (S.cont a).comp (emb_cont _)
theorem IsIrreducibleGeneric₂.dual_mem (S : IsIrreducibleGeneric₂ ρ ψ) (h : W ∈ Wh ρ ψ) (w) : rt w (AutomorphicRepresentationsGL.tilde W) ∈ Wh (tR ρ) ψ⁻¹ :=
  rightTranslate_mem_whittakerModel (S.tilde.2 ⟨_, h, rfl⟩) w
theorem IsIrreducibleGeneric₂.good (S : IsIrreducibleGeneric₂ ρ ψ) : ρ.Good := let ⟨_, S⟩ := S; ⟨S.s, S.i⟩
theorem IsIrreducibleGeneric₂.gen (S : IsIrreducibleGeneric₂ ρ ψ) : Generic ρ ψ := let ⟨W, a, b⟩ := S.one; ⟨W, a, fun e => by simp [e] at b⟩
theorem cs_of_fix {α} (S : IsIrreducibleGeneric₂ ρ ψ) (h : HeckeM ρ α) (hψ : Unram v ψ) (hW : W ∈ Wh ρ ψ) (e : W 1 = 1)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, W (g * k) = W g) : IsCasselmanShalika ψ α W := by
  obtain ⟨Λ, S⟩ := S
  obtain ⟨y, rfl⟩ := S.wh.1 hW
  obtain ⟨W, a⟩ := exists_isCasselmanShalika hψ α
  have hy : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y := fun k hk => sub_eq_zero.1 (eq_zero_of_whittakerFunctional_eq_zero S fun g => by
    simpa [Wf, sub_eq_zero] using hK k hk g)
  rwa [show Wf ρ.π Λ y = W from funext fun g => by
    rw [Wf, hecke_cs S.s h hψ S.w hy a, show Λ y = 1 by simpa [Wf] using e, one_mul]]
theorem borel_char {z : Fin n → ℂ} {l} {p : GLv (Fin n) v} (h : (borel n).HasLeviComponent l p) :
    ∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ (z i + (borel n).rho i) = iwasawaSphericalFunction (fun a => (qv v : ℂ) ^ (-z a)) p := by
  obtain ⟨u, μ, s, a, b, e, d⟩ := Up.dec (p := p) fun a b c => h.1 a b c
  have e' : ∀ i : Fin n, (((qv v : ℝ) : ℂ) ^ (z i + rhoB n i)) ^ (-μ i) =
      ↑(qv v ^ (-(((n : ℝ) - 1) / 2 - i) * ↑(μ i))) * ((qv v : ℂ) ^ (-z i)) ^ μ i := fun i => by
    rw [Complex.ofReal_cpow (residueCard_pos₃ v).le, ← Complex.cpow_int_mul, ← Complex.cpow_int_mul,
      ← Complex.cpow_add _ _ qc0, rhoB]
    congr 1; push_cast; ring
  have d' : ∀ i : Fin n, ‖p.val i i‖ = qv v ^ (-μ i) := fun i => by
    rw [d, norm_mul, diagonal_mem_integralGL_iff.1 b i, mul_one, norm_unif_zpow]
  rw [show iwasawaSphericalFunction _ p = _ from e ▸ isPhi_iwasawaSphericalFunction _ _ _ _ b a, δnh, Complex.ofReal_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have U : Subsingleton ((borel n).B i) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  rw [det_eq_elem_of_subsingleton _ (⟨i, rfl⟩ : (borel n).B i), ← h.2, d' i, LA.zpow_cpow,
    show (borel n).rho i = rhoB n i from Lc.rho_borel i]
  exact e' i
open SymplecticTransfer.LB Jac in
theorem sph_emb (g : ρ.Good) (s : ρ.Sph) : ∃ 𝔤 : Fam n v, 𝔤.Unr ∧ ∃ z, ∃ T : ρ.Y →ₗ[ℂ] 𝔤.Fn, Function.Injective T ∧
    (∀ x, T x ∈ 𝔤.InducedFamilySpace z) ∧ ∀ g x, T (ρ.π g x) = rt g (T x) := by
  classical
  obtain ⟨W, h0, hK⟩ := s
  obtain ⟨𝔤, sc, z, T, inj, hT, e, -⟩ := exists_emb ρ.π g.1 g.2
  have fK : ∀ k ∈ IntegralGLSubgroup v (Fin n), T W k = T W 1 := fun k hk => by
    have := congrFun (e k W) 1
    rw [hK k hk] at this
    simpa using this.symm
  have y0 : T W 1 ≠ 0 := fun e0 => h0 (inj (a₁ := W) (a₂ := 0) (funext fun g => by
    obtain ⟨p, k, hp, hk, rfl⟩ := iwasawa_parabolicGL (fun a => -(𝔤.β.blk a : ℤ)) g
    obtain ⟨l, hl⟩ := 𝔤.β.exists_hasLeviComponent (p := p) fun a b e => hp a b (by simpa using e)
    rw [(Fam.mem_Pi.1 (hT W)).2 l p k hl, fK k hk, e0]; simp))
  have sp : ∀ i, fx (𝔤.δ i).π (IntegralGLSubgroup v _) ≠ ⊥ := fun i => fx_factor_ne_bot_of_fx_res_dl 𝔤 i _ integralGLSubgroup_compact (fun k hk => by
    have hl : ∀ j, Pi.mulSingle (M := fun j => GL (𝔤.β.B j) (Fv F v)) i k j ∈ IntegralGLSubgroup v _ := fun j => by
      by_cases e : j = i
      · subst e; simpa using hk
      · simp [e]
    have := (Fam.mem_Pi.1 (hT W)).2 _ _ 1 (𝔤.β.hasLeviComponent_levi (Pi.mulSingle i k))
    have hk' : 𝔤.β.levi (Pi.mulSingle i k) ∈ IntegralGLSubgroup v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩
    rw [mul_one, fK _ hk', Finset.prod_eq_one fun j _ => by
      simp [norm_det_integralGLSubgroup (hl j)], one_smul] at this
    exact this.symm
    · simp only [Blocks.levi_val, Blocks.leviMatrix]; split_ifs
      exacts [(mem_integralGLSubgroup.1 (hl _)).1 _ _, by simp]
    · rw [(𝔤.β.hasLeviComponent_levi _).det, norm_prod]; exact Finset.prod_eq_one fun j _ => norm_det_integralGLSubgroup (hl j)) y0
  have ss : ∀ i, Subsingleton (𝔤.β.B i) := fun i =>
    let ⟨x, a, b⟩ := (Submodule.ne_bot_iff _).1 (sp i); sph_cusp (𝔤.δ i).smooth (sq_cusp _ (sc i)) a b
  refine ⟨𝔤, ⟨fun a b e => congrArg Subtype.val ((ss _).elim ⟨a, e⟩ ⟨b, rfl⟩), fun i k hk => ?_⟩, z, T, inj, hT, e⟩
  obtain ⟨x, a, b⟩ := (Submodule.ne_bot_iff _).1 (sp i)
  obtain ⟨c, hc⟩ := (glD v _).schur (𝔤.δ i).smooth (𝔤.δ i).irr ((𝔤.δ i).π k) fun g => by
    rw [← map_mul, ← map_mul]; congr 1
    refine Units.ext (Matrix.ext fun a b => ?_)
    have := ss i; have : Unique (𝔤.β.B i) := uniqueOfSubsingleton a
    simp [mul_apply, Subsingleton.elim _ a, mul_comm]
  have := a k hk
  rw [hc] at this ⊢
  rw [smul_left_injective ℂ b (show c • x = (1 : ℂ) • x by simpa using this), one_smul]
theorem hecke_ex (g : ρ.Good) (s : ρ.Sph) : ∃ α, HeckeM ρ α := by
  obtain ⟨𝔤, U, z, T, inj, hT, e⟩ := sph_emb g s
  obtain ⟨χ, hχ⟩ := exists_sat U.1
  obtain ⟨e1⟩ := exists_equiv U.1
  choose w hw using fun a => exists_log v (y_ne U.1 hχ z a)
  have ew : 𝔤.y χ z = fun a => (qv v : ℂ) ^ (-(-w a)) := funext fun a => by rw [neg_neg, hw]
  let E : 𝔤.Y ≃ₗ[ℂ] PiTensorProduct ℂ fun i => (AutomorphicRepresentationsGL.triv (GLv ((borel n).B i) v)).Y :=
    e1.trans (PiTensorProduct.constantBaseRingEquiv (Fin n) ℂ).toLinearEquiv.symm
  let S := (LinearMap.compLeft E.toLinearMap (GLv (Fin n) v)) ∘ₗ T
  have si : Function.Injective S := fun x y h => inj (funext fun g => E.injective (congrFun h g))
  have se : ∀ g x, S (ρ.π g x) = rt g (S x) := fun g x => funext fun u => congrArg E (congrFun (e g x) u)
  obtain ⟨r, hr⟩ := S.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 si)
  have hr : ∀ x, r (S x) = x := LinearMap.congr_fun hr
  refine ⟨_, s, fun a => -w a, ⟨LinearMap.range S, ?_, ?_, r, ?_, ?_⟩, fun _ => rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, b⟩ := (mem_Pi' U hχ).1 (hT x)
    refine AutomorphicComparison.mem_parabolicInducedSpace.2 ⟨a.comp E, fun l p g h => ?_⟩
    refine (congrArg E (b p (fun a b c => h.1 a b c) g)).trans ((map_smul _ _ _).trans ?_)
    rw [ew, ← borel_char h]
    exact congrArg _ (LinearMap.congr_fun PiTensorProduct.map_one _).symm
  · rintro g _ ⟨x, rfl⟩; exact ⟨_, se g x⟩
  · exact eq_top_iff.2 fun x _ => ⟨_, ⟨x, rfl⟩, hr x⟩
  · rintro g _ ⟨x, rfl⟩; rw [← se, hr, hr]
end RankinSelbergTheory
end
end

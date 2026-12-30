import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.SchurTest
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.LanglandsLimit
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.ArchimedeanOperators
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CentralIntegration
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.CuspidalPairing
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.WhittakerCoefficients
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.ZetaIntegralBound
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H.R
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L LocalHarmonicAnalysis.Lr.G LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors UnitaryExponents
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem upper (up : Up) (cs : CoefSpan) {π : Cusp K (Fin n)} (hn : 0 < n) (hu : π.Unitary) (w : AutomorphicRepresentationsGL.RP K) {φ}
    (h : HasRealParameter (jR w) π.1 φ) : ∀ y ∈ φ, y.2 < 1 / 2 := by
  obtain ⟨ω, hω⟩ := AutomorphicRepresentationsGL.Cusp.exists_cc π
  obtain ⟨β, a', ε', a0, a2, rfl, m⟩ := h
  obtain ⟨S, Ad⟩ := admissible_real ext Lr.inv n β a' ε' a0 a2
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℝ, a = fun i => (a' (β.blk i)).2 := ⟨_, rfl⟩
  rw [← ha] at Ad
  have a1 := Ad.anti
  suffices a ⟨0, hn⟩ < 1 / 2 by
    intro y hy
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨i, rfl⟩ := β.surj b
    rw [show (a' (β.blk i)).2 = a i by rw [ha]]
    exact (a1 (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le _)).trans_lt this
  by_contra! l
  have ex : ∃ j, ∃ h : j < n, a ⟨j, h⟩ < a ⟨0, hn⟩ := by
    by_contra! z
    have := cen_sum Ad (jR w) (V := π.1)
      (fun z => (ω.χ (adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) z))) : ℂ))
      (fun φ h z g => by rw [jR_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω φ h]) (fun z => norm_centralCharacter_eq_one_of_unitary hu hω _) m
    simp only [sj] at this
    rw [Finset.filter_true_of_mem (fun a _ => a.2)] at this
    have ne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact (Finset.sum_pos (fun (i : Fin n) _ => by linarith [z i.1 i.2]) Finset.univ_nonempty).ne' this
  classical
  obtain ⟨jn, hj⟩ := Nat.find_spec ex
  have mn := fun i => Nat.find_min ex (m := i)
  generalize Nat.find ex = j at jn hj mn
  have eq : ∀ i : Fin n, i.val < j → a i = a ⟨0, hn⟩ := fun i hi =>
    le_antisymm (a1 (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le _)) (not_lt.1 fun z => mn i hi ⟨i.2, z⟩)
  have j0 : 0 < j := Nat.pos_of_ne_zero fun e => by subst e; exact lt_irrefl _ hj
  have sje : sj j a = j * a ⟨0, hn⟩ := by
    rw [sj, Finset.sum_congr rfl fun i hi => eq i (Finset.mem_filter.1 hi).2, Finset.sum_const, nsmul_eq_mul,
      Fin.card_filter_val_lt, min_eq_right jn.le]
  obtain ⟨D, s0, -⟩ := E5.exists_inner_eq_integral hu
  obtain ⟨A, x, x0, hA, T, mp, mp0⟩ := E5.arch1' (WhittakerModels.plR w) D s0 Ad.gk m
  obtain ⟨u, v, L, ku, kv, L0, t⟩ := LanglandsLimit.lowA x0 Ad mp mp0 (j := j) ⟨jn.le, fun p q hp hq =>
    (a1 (show (⟨j, jn⟩ : Fin n) ≤ q from hq)).trans_lt (hj.trans_eq (eq p hp).symm)⟩
  obtain ⟨-, μ, D₁, hμ, hD, -⟩ := π.2
  obtain ⟨k, c, φ, φ', p, e⟩ := cs K n π w D s0 A μ D₁ hn hu hμ hD hA u ku v kv
  choose ε C ε0 b using fun i => up K n π w hn hu μ D₁ hμ hD (φ i) (φ' i) (p i).1 (p i).2.1 (p i).2.2.1 (p i).2.2.2.1
    (p i).2.2.2.2.1 (p i).2.2.2.2.2 j j0 jn
  have jp : (0 : ℝ) < j := by exact_mod_cast j0
  have t2 : Tendsto (fun t : ℝ => ∑ i, ‖c i‖ * (C i * t ^ (j * (a ⟨0, hn⟩ - 1 / 2 + ε i / 2)))) (𝓝[>] 0)
      (𝓝 (∑ i, ‖c i‖ * (C i * 0))) := tendsto_finsetSum _ fun i _ => by
    have q : 0 < j * (a ⟨0, hn⟩ - 1 / 2 + ε i / 2) := mul_pos jp (by linarith [ε0 i])
    have := (Real.continuousAt_rpow_const 0 _ (.inr q.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Real.zero_rpow q.ne'] at this
    exact (this.const_mul _).const_mul _
  refine absurd (le_of_tendsto_of_tendsto t t2 ?_) (by simpa using L0)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  rw [e, sje, LanglandsLimit.sj_re_rhoB jn.le, dk_real_eq_one]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_pos_of_pos hs.1 _).le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (b i s hs.1 hs.2) (Real.rpow_pos_of_pos hs.1 _).le).trans_eq ?_)
    (norm_nonneg _)
  rw [mul_left_comm, ← Real.rpow_add hs.1]; congr 2; ring
theorem glue (up : Up) (cs : CoefSpan) : UnitaryExponentBoundRealPlaces := fun K _ _ n π hn hu w φ h y hy => by
  refine abs_lt.2 ⟨?_, upper up cs hn hu w h y hy⟩
  have := upper up cs hn hu.dual w ((LocalHarmonicAnalysis.parR_iff π.dual w _).2 rfl) (y.1.dual, -y.2) (by
    rw [((LocalHarmonicAnalysis.locAll.2.1 K n π).1 w).2.1, ← (LocalHarmonicAnalysis.parR_iff π w φ).1 h]; exact Multiset.mem_map_of_mem _ hy)
  simp only at this; linarith
end RankinSelbergTheory.H.R
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H.R
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : AutomorphicRepresentationsGL.RP K)

def tw (u : ℝ) : IdeleGroup₃ K := ((Pi.mulSingle w (Units.mk0 (Real.exp (2 * u)) (Real.exp_pos _).ne'), 1), 1)
theorem zw_eq_scA_tw_realPlace (u : ℝ) : (zw w u : G K n) = scA (tw w u) := by
  refine Prod.ext (Prod.ext (funext fun v => ?_) ?_) ?_
  · by_cases h : v = w
    · subst h; simp [zw, jR_apply₂, scA, tw, scal]
    · simp [zw, jR_apply₂, scA, tw, Pi.mulSingle_eq_of_ne h]
  · funext v; simp [zw, jR_apply₂, scA, tw]
  · simp [zw, jR_apply₂, scA, tw]



theorem finU_partialWhittakerCoefficient_realPlace {χ : AddChar (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) {φ : G K n → ℂ} (hc : Continuous φ)
    (hf : IsRightTranslationFinite ((jR w) '' (UnitaryMaximalCompact ℝ (Fin n) : Set _)) φ) : IsRightTranslationFinite ((jR w) '' (UnitaryMaximalCompact ℝ (Fin n) : Set _)) (PartialWhittakerCoefficient χ 1 φ) := by
  set S := (jR w) '' (UnitaryMaximalCompact ℝ (Fin n) : Set (GL (Fin n) ℝ))
  set V := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k φ) '' S)
  have cV : ∀ ψ ∈ V, Continuous ψ := fun ψ hψ => by
    induction hψ using Submodule.span_induction with
    | mem x hx => obtain ⟨k, -, rfl⟩ := hx; exact hc.comp (continuous_id.mul continuous_const)
    | zero => exact continuous_const
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx => exact hx.const_smul c
  let L : V →ₗ[ℂ] (G K n → ℂ) :=
    { toFun := fun ψ => PartialWhittakerCoefficient χ 1 ψ.1, map_add' := fun a b => partialWhittakerCoefficient_add hχ (cV _ a.2) (cV _ b.2) 1,
      map_smul' := fun c a => partialWhittakerCoefficient_smul c a.1 1 }
  have : FiniteDimensional ℂ V := hf
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range L) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨⟨SymplecticTransfer.rt k φ, Submodule.subset_span ⟨k, hk, rfl⟩⟩, funext fun g => ?_⟩
  show PartialWhittakerCoefficient χ 1 (SymplecticTransfer.rt k φ) g = SymplecticTransfer.rt k (PartialWhittakerCoefficient χ 1 φ) g
  rw [RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂]; rfl
theorem exists_whittakerTypeRealPlace (hK : KFiniteMajorantRealPlace) (hn : 0 < n) {π : Cusp K (Fin n)} (hu : π.Unitary) {φ : G K n → ℂ} (hφ : φ ∈ π.1) (sc : IsSmoothBoundedCuspidal φ)
    (hf : IsRightTranslationFinite ((jR w) '' (UnitaryMaximalCompact ℝ (Fin n) : Set _)) φ) : ∃ C, WhittakerTypeRealPlace w (PartialWhittakerCoefficient (χb K true) 1 φ) C := by
  have cφ : Continuous φ := sc.cont
  have cW := RankinSelbergTheory.A1.continuous_partialWhittakerCoefficient (RankinSelbergTheory.WhittakerModels.additiveCharacter_property true) cφ 1
  obtain ⟨C, hC⟩ := hK K n w _ cW (finU_partialWhittakerCoefficient_realPlace w (RankinSelbergTheory.WhittakerModels.additiveCharacter_property true) cφ hf)
  obtain ⟨ω, hω⟩ := π.exists_cc
  refine ⟨C, cW, fun γ hγ g => congrArg Norm.norm (RankinSelbergTheory.C2.W_inv (RankinSelbergTheory.WhittakerModels.additiveCharacter_property true) (RankinSelbergTheory.C2.pa_of_au sc.toAu) (k := 0) (by omega) γ hγ g),
    fun u g => ?_, hC⟩
  rw [zw_eq_scA_tw_realPlace, WK_scA_mul (tw w u) (ω.χ (tw w u)) (fun g => hω φ hφ _ g), norm_mul, RankinSelbergTheory.UnitaryExponents.norm_centralCharacter_eq_one_of_unitary hu hω, one_mul]
theorem hs (x : ℝ) : ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal √x := by
  rcases le_total x 0 with h | h
  · simp [ENNReal.ofReal_of_nonpos h, Real.sqrt_eq_zero'.2 h]
  · rw [ENNReal.ofReal_rpow_of_nonneg h (by norm_num), Real.sqrt_eq_rpow]
theorem antitone_smul_vv {s : ℝ} (h : 0 ≤ s) : Antitone (s • vv n) := fun a b l => mul_le_mul_of_nonneg_left (by
  have := a.2
  have := b.2
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  have l : (a : ℕ) ≤ b := l
  simp only [vv]; split_ifs <;> first | omega | linarith) h
theorem up (hP : PsiConv) (hR : L2PairingResidueBound) (hK : KFiniteMajorantRealPlace) : Up := by
  intro K _ _ n π w hn hu μ₁ D₁ hμ₁ hD₁ φ φ' p p' s s' f f' j j0 jn
  obtain ⟨Φ, ⟨sb, -, F0, Φw, Φ', m1, m2, n1, n2, hΦ, eΦ⟩, hP⟩ := hP K n π w hn hu
  let μ : Measure (G K n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  have := sfin μ
  have : μ.IsMulRightInvariant := L2.haar_right μ
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨c, c0, hR⟩ := hR K n π hn hu μ DN μ₁ D₁ hμ hDN hμ₁ hD₁
  have mΦ : Measurable fun g : G K n => ‖Φ (lr g)‖ₑ := (sb.1.1.comp lr_cont').measurable.enorm
  obtain ⟨ε1, C1, e1, b1⟩ := HasLandauBound.span mΦ (hP μ DN hμ hDN) p
  obtain ⟨ε2, C2, e2, b2⟩ := HasLandauBound.span mΦ (hP μ DN hμ hDN) p'
  obtain ⟨C, hW⟩ := exists_whittakerTypeRealPlace w hK hn hu (span_mem p).1 s f
  obtain ⟨C', hW'⟩ := exists_whittakerTypeRealPlace w hK hn hu (span_mem p').1 s' f'
  obtain ⟨τ, τ0, τ1, τ2, τ3⟩ : ∃ τ : ℝ, 0 < τ ∧ 2 * τ ≤ ε1 ∧ 2 * τ ≤ ε2 ∧ 2 * τ ≤ 1 := ⟨min (min ε1 ε2) 1 / 2, by positivity,
    by linarith [min_le_left (min ε1 ε2) 1, min_le_left ε1 ε2], by linarith [min_le_left (min ε1 ε2) 1, min_le_right ε1 ε2],
    by linarith [min_le_right (min ε1 ε2) 1]⟩
  have np : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have jp : (0 : ℝ) < j := by exact_mod_cast j0
  have jl : (j : ℝ) ≤ n := by exact_mod_cast jn.le
  have η0 : 0 < τ * j / (4 * (n * n)) := by positivity
  have η1 : τ * j / (4 * (n * n)) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  obtain ⟨D1, d1⟩ := S1_bd (j := j) (antitone_smul_vv (n := n) (s := 1 - τ) (by linarith)) η0 η1
  obtain ⟨D2, d2⟩ := S2_bd (n := n) (j := j) η0 η1
  have eΦ' : ∀ g : G K n, ‖Φ (lr g)‖ₑ = ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) := fun g => by
    rw [eΦ, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (n1 _) (n2 _))]
  refine ⟨τ / 2, c * (√C * √C' * (√D1 * √D2) * (√C1 * √C2)) / ‖FT Φ 0‖, half_pos τ0, fun t t0 t1 => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 F0), mul_assoc c]
  refine hR (rt (jR w (LocalHarmonicAnalysis.Lr.L.at' ℝ n j t)) φ) φ' Φ _ τ (π.rinv _ _ (span_mem p).1) (span_mem p').1
    ((L2.inv K n _ s).2.2.1 _) s' sb (by positivity) τ0 fun σ s1 s2 => ?_
  have k := key w hDN hn m1 n1 m2 n2 hΦ hW hW' (LocalHarmonicAnalysis.Lr.L.at' ℝ n j t) σ (σ - (1 - τ))
  rw [sub_sub_cancel] at k
  have a1 := ENNReal.rpow_le_rpow (b1 σ (-(σ - (1 - τ))) s1 (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have a2 := ENNReal.rpow_le_rpow (b2 σ (σ - (1 - τ)) s1 (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have a3 := ENNReal.rpow_le_rpow (mul_le_mul' (d1 t t0 t1) (d2 t t0 t1)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hs C1] at a1
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hs C2] at a2
  rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal _) _ (by norm_num), hs, hs, Real.sqrt_mul' _ (by positivity),
    Real.sqrt_mul' _ (by positivity), Real.sqrt_eq_rpow (t ^ _), Real.sqrt_eq_rpow (t ^ _), ← Real.rpow_mul t0.le,
    ← Real.rpow_mul t0.le, ← ENNReal.ofReal_mul (by positivity), mul_mul_mul_comm, ← Real.rpow_add t0, dk_real_eq_one,
    LanglandsLimit.sj_re_rhoB jn.le, show LocalHarmonicAnalysis.Lr.L.sj j ((1 - τ) • vv n) = (1 - τ) * j from sj_smul_vv jn _] at a3
  have ex : 1 * ((j : ℝ) * (n - j) / 2 - (1 - τ) * j - n * n * (τ * j / (4 * (n * n)))) * (1 / 2) +
      1 * ((j : ℝ) * (n - j) / 2 - n * n * (τ * j / (4 * (n * n)))) * (1 / 2) = (j * (n - j) - (1 - τ / 2) * j) / 2 := by
    field_simp; ring
  rw [ex] at a3
  simp only [eΦ', mul_assoc _ (ENNReal.ofReal (Φw _ * _)), WhittakerModels.partialWhittakerCoefficient_rightTranslate₂] at a1 a2 ⊢
  have h2 : ENNReal.ofReal (σ - 1) = ENNReal.ofReal (σ - 1) ^ (1 / 2 : ℝ) * ENNReal.ofReal (σ - 1) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  refine (mul_le_mul' h2.le k).trans (le_trans (le_of_eq ?_) ((mul_le_mul' (mul_le_mul' (le_refl (ENNReal.ofReal √C *
    ENNReal.ofReal √C')) a3) (mul_le_mul' a1 a2)).trans (le_of_eq ?_)))
  · ring
  · simp (disch := positivity) only [← ENNReal.ofReal_mul]
    congr 1; ring
end RankinSelbergTheory.H.R
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.RealPlaceExponents₃
open AutomorphicRepresentationsGL
open RankinSelbergTheory.EqualRankIntegral (JEc Dat exists_entireFamily_constants auxiliary_statement_holds₂ LocalIntegrandEqualRank bd_lev fix_mono pInv_of_SC norm_cpow_ad ad_cpow_cont exp_mod)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def pr (μ₁ : Measure (G1 K (Fin n))) (D₁ : Set (G1 K (Fin n))) (φ φ' : G K n → ℂ) : ℂ := ∫ g in D₁, φ g.1 * φ' g.1 ∂μ₁
def Lim (μ : Measure (G K n)) (DP : Set (G K n)) (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (r : ℂ) : Prop :=
  Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * EqualRankIntegral₂ μ DP φ φ' Φ (σ : ℂ)) (𝓝[>] 1) (𝓝 r)
theorem lim_of [NeZero n] {μ : Measure (G K n)} {DP} {μ₁ : Measure (G1 K (Fin n))} {D₁} {U : Subgroup (GF K n)} {L : ℕ} {c : ℝ}
    {k : ℕ} {C : ℝ} {φ φ' : G K n → ℂ} {Φ : AdelicRowVector K (Fin n) → ℂ} (h : JEc μ DP μ₁ D₁ U L 1 2 c k C) (d : Dat U L φ φ' Φ 0) :
    Lim μ DP φ φ' Φ (c * pr μ₁ D₁ φ φ' * FT Φ 0 / nd K (Fin n)) := by
  obtain ⟨B, hB⟩ := d.sc.bd k
  obtain ⟨B', hB'⟩ := d.sc'.bd 0
  obtain ⟨A, b1, b2⟩ := d.bd k
  obtain ⟨E, Ed, -, hR⟩ := h.2 φ φ' B B' Φ A 0 d.sc d.fix hB d.sc' hB' d.sb b1 b2 d.z0 d.cen
  have hE := hR.2
  have n0 : (nd K (Fin n) : ℂ) ≠ 0 := by exact_mod_cast (archimedeanDimension_pos (K := K) (ι := Fin n)).ne'
  set R : ℂ := c * ∫ g in D₁, φ g.1 * φ' g.1 ∂μ₁ with hRd
  have c1 : Continuous fun σ : ℝ => (σ : ℂ) := Complex.continuous_ofReal
  let f : ℝ → ℂ := fun σ => ((σ : ℂ) - 1) * E σ + R * (FT Φ 0 / nd K (Fin n)) -
    R * (((σ : ℂ) - 1) * (Φ 0 / (nd K (Fin n) * σ)))
  have fc : ContinuousAt f 1 := by
    refine ((((c1.sub continuous_const).mul (Ed.continuous.comp c1)).continuousAt).add continuousAt_const).sub
      (continuousAt_const.mul ((c1.sub continuous_const).continuousAt.mul
        (continuousAt_const.div (continuousAt_const.mul c1.continuousAt) ?_)))
    simpa using n0
  have f1 : f 1 = c * pr μ₁ D₁ φ φ' * FT Φ 0 / nd K (Fin n) := by
    simp only [f, Complex.ofReal_one, sub_self, zero_mul, zero_add, mul_zero, sub_zero, mul_div_assoc, hRd, pr]
  have t : Tendsto f (𝓝[>] 1) (𝓝 (c * pr μ₁ D₁ φ φ' * FT Φ 0 / nd K (Fin n))) := by
    rw [← f1]; exact fc.tendsto.mono_left nhdsWithin_le_nhds
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : (1 : ℝ) < σ := hσ
  have e := ((hE σ).1 (by simpa using hσ')).2
  have s1 : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hσ'.ne')
  have s0 : (σ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < σ).ne'
  rw [e]
  simp only [f, add_zero]
  field_simp
  ring
theorem Dat_mono {U U' : Subgroup (GF K n)} {L : ℕ} {φ φ' : G K n → ℂ} {Φ : AdelicRowVector K (Fin n) → ℂ} {z : ℂ}
    (d : Dat U L φ φ' Φ z) (e : U' ≤ U) (M : ℕ) : Dat U' (L * M) φ φ' Φ z :=
  ⟨d.sc, fix_mono d.fix e, d.sc', d.sb, fun k => let ⟨A, a, b⟩ := d.bd k; ⟨A, bd_lev a M, bd_lev b M⟩, d.z0, d.cen⟩
theorem res_ex (hJ : EqualRankFunctionalEquation₃) {μ : Measure (G K n)} {DP} {μ₁ : Measure (G1 K (Fin n))} {D₁} (hn : 0 < n) (hμ : μ.IsHaarMeasure)
    (hP : IsRationalFundamentalDomain (n - 1) μ DP) (hμ₁ : μ₁.IsHaarMeasure) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ (U : Subgroup (GF K n)) (L : ℕ) (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ), IsOpen (U : Set (GF K n)) →
      0 < L → Dat U L φ φ' Φ 0 → Lim μ DP φ φ' Φ (c * pr μ₁ D₁ φ φ' * FT Φ 0 / nd K (Fin n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have n0 : (nd K (Fin n) : ℂ) ≠ 0 := by exact_mod_cast (archimedeanDimension_pos (K := K) (ι := Fin n)).ne'
  by_cases hr : ∃ (U₀ : Subgroup (GF K n)) (L₀ : ℕ) (φ₀ φ₀' : G K n → ℂ) (Φ₀ : AdelicRowVector K (Fin n) → ℂ), IsOpen (U₀ : Set (GF K n)) ∧
      0 < L₀ ∧ Dat U₀ L₀ φ₀ φ₀' Φ₀ 0 ∧ pr μ₁ D₁ φ₀ φ₀' * FT Φ₀ 0 ≠ 0
  · obtain ⟨U₀, L₀, φ₀, φ₀', Φ₀, o₀, l₀, d₀, ne⟩ := hr
    obtain ⟨c₀, k₀, C₀, h₀⟩ := exists_entireFamily_constants hJ μ DP μ₁ D₁ U₀ L₀ 1 2 hn hμ hP hμ₁ hD o₀ l₀
    refine ⟨c₀, h₀.1, fun U L φ φ' Φ o l d => ?_⟩
    have oI : IsOpen ((U ⊓ U₀ : Subgroup (GF K n)) : Set (GF K n)) := by rw [Subgroup.coe_inf]; exact o.inter o₀
    obtain ⟨c, k, C, h⟩ := exists_entireFamily_constants hJ μ DP μ₁ D₁ (U ⊓ U₀) (L * L₀) 1 2 hn hμ hP hμ₁ hD oI (Nat.mul_pos l l₀)
    have b := lim_of h (by simpa only [mul_comm L L₀] using Dat_mono d₀ (inf_le_right : U ⊓ U₀ ≤ U₀) L)
    have e := tendsto_nhds_unique (lim_of h₀ d₀) b
    have cc : (c₀ : ℂ) = c := by
      rw [div_left_inj' n0, mul_assoc, mul_assoc] at e
      exact mul_right_cancel₀ ne e
    rw [cc]
    exact lim_of h (Dat_mono d (inf_le_left : U ⊓ U₀ ≤ U) L₀)
  · refine ⟨1, one_pos, fun U L φ φ' Φ o l d => ?_⟩
    obtain ⟨c, k, C, h⟩ := exists_entireFamily_constants hJ μ DP μ₁ D₁ U L 1 2 hn hμ hP hμ₁ hD o l
    have z : pr μ₁ D₁ φ φ' * FT Φ 0 = 0 := by_contra fun e => hr ⟨U, L, φ, φ', Φ, o, l, d, e⟩
    have t := lim_of h d
    rw [mul_assoc, z] at t ⊢
    simpa using t
def wΦ (Φ : AdelicRowVector K (Fin n) → ℂ) (σ : ℝ) (g : G K n) : ℝ≥0∞ := ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ)
def ρΦ (Φ : AdelicRowVector K (Fin n) → ℂ) (σ : ℝ) (g : G K n) : ℂ := Φ (lr g) * ((ad g : ℝ) : ℂ) ^ (σ : ℂ)
theorem ρΦ_norm (Φ : AdelicRowVector K (Fin n) → ℂ) (σ : ℝ) (g : G K n) : ‖ρΦ Φ σ g‖ₑ = wΦ Φ σ g := by
  rw [ρΦ, wΦ, enorm_mul, ← ofReal_norm (((ad g : ℝ) : ℂ) ^ (σ : ℂ)), norm_cpow_ad, Complex.ofReal_re]
theorem ρΦ_cont {Φ : AdelicRowVector K (Fin n) → ℂ} (h : Continuous Φ) (σ : ℝ) : Continuous (ρΦ (n := n) Φ σ) :=
  (h.comp C2.lr_cont).mul (ad_cpow_cont _)
theorem wΦ_meas {Φ : AdelicRowVector K (Fin n) → ℂ} (h : Continuous Φ) (σ : ℝ) : Measurable (wΦ (n := n) Φ σ) :=
  funext (ρΦ_norm Φ σ) ▸ (ρΦ_cont h σ).measurable.enorm
theorem wΦ_P (hn : 0 < n) (Φ : AdelicRowVector K (Fin n) → ℂ) (σ : ℝ) : IsMirabolicRationalInvariant (wΦ (n := n) Φ σ) := fun γ hγ g => by
  simp only [wΦ, C2.lr_P hn γ hγ g, C2.ad_P γ hγ g]
theorem wΦ_N (hn : 0 < n) (Φ : AdelicRowVector K (Fin n) → ℂ) (σ : ℝ) : IsAdelicUnipotentInvariant (wΦ (n := n) Φ σ) := fun u hu g => by
  simp only [wΦ, C2.lr_N hn u hu g, C2.ad_N u hu g]
theorem ρΦ_P (hn : 0 < n) (Φ : AdelicRowVector K (Fin n) → ℂ) (σ : ℝ) : IsMirabolicRationalInvariant (ρΦ (n := n) Φ σ) := fun γ hγ g => by
  simp only [ρΦ, C2.lr_P hn γ hγ g, C2.ad_P γ hγ g]
theorem ρΦ_N (hn : 0 < n) (Φ : AdelicRowVector K (Fin n) → ℂ) (σ : ℝ) : IsAdelicUnipotentInvariant (ρΦ (n := n) Φ σ) := fun u hu g => by
  simp only [ρΦ, C2.lr_N hn u hu g, C2.ad_N u hu g]
theorem enorm_complex_conj (z : ℂ) : ‖conj z‖ₑ = ‖z‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
theorem mirabolic_lintegral_le_whittaker_lintegral (hC : Chain) (hJ : EqualRankIntegral.EqualRankIntegrandBound) {μ : Measure (G K n)} {DP DN} (hn : 0 < n) (hμ : μ.IsHaarMeasure) (hP : IsRationalFundamentalDomain (n - 1) μ DP)
    (hN : IsRationalFundamentalDomain 0 μ DN) {U : Subgroup (GF K n)} {L : ℕ} (hU : IsOpen (U : Set (GF K n))) (hL : 0 < L) {φ φ' : G K n → ℂ} {z : ℂ}
    (z0 : z.re = 0) (s1 : IsSmoothBoundedCuspidal φ) (f1 : Fix U φ) (c1 : ∀ (τ : ℝ) g, φ (scA (aI τ) * g) = Complex.exp (z * τ) * φ g)
    (s2 : IsSmoothBoundedCuspidal φ') (f2 : Fix U φ') (c2 : ∀ (τ : ℝ) g, φ' (scA (aI τ) * g) = Complex.exp (z * τ) * φ' g)
    {Φ : AdelicRowVector K (Fin n) → ℂ} (Φc : Continuous Φ) (bd : ∀ k : ℕ, ∃ A, Bd L k A Φ) {σ : ℝ} (hσ : 1 < σ) :
    ‖EqualRankIntegral₂ μ DP φ (star φ') Φ (σ : ℂ)‖ₑ ≤ ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 φ g‖ₑ * ‖PartialWhittakerCoefficient (χb K true) 1 φ' g‖ₑ * ‖Φ (lr g)‖ₑ *
      ENNReal.ofReal (ad g ^ σ) ∂μ := by
  obtain ⟨k, C, hc⟩ := auxiliary_statement_holds₂ hJ hn hμ hP hU hL hσ
  obtain ⟨B₁, h₁⟩ := s1.bd k
  obtain ⟨B₂, h₂⟩ := s2.bd k
  obtain ⟨A, bA⟩ := bd k
  have e1 := hc.sq s1 f1 h₁ z0 c1 bA
  have e2 := hc.sq s2 f2 h₂ z0 c2 bA
  have i2 : IsSmoothBoundedCuspidal (star φ') := (L2.inv K n φ' s2).2.1
  have fin1 : ∫⁻ g in DP, ‖φ g‖ₑ ^ 2 * wΦ Φ σ g ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_of_eq (lintegral_congr fun g => by simp only [wΦ, mul_assoc])).trans e1)
  have fin2 : ∫⁻ g in DP, ‖star φ' g‖ₑ ^ 2 * wΦ Φ σ g ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_of_eq (lintegral_congr fun g => by
      simp only [wΦ, mul_assoc, Pi.star_apply, RCLike.star_def, enorm_complex_conj])).trans e2)
  obtain ⟨-, -, heq⟩ := hC K n (χb K true) μ DP DN φ (star φ') (wΦ Φ σ) (wΦ Φ σ) (ρΦ Φ σ) hn (L2.ps_χb true) hμ hP hN
    s1.cont i2.cont (pInv_of_SC s1) (pInv_of_SC i2) (Or.inl (C2.mirabolicCuspidal_of_cusp (L2.ps_χb _) s1.toCu)) (wΦ_meas Φc σ) (wΦ_meas Φc σ)
    (ρΦ_cont Φc σ).measurable (wΦ_P hn Φ σ) (wΦ_P hn Φ σ) (ρΦ_P hn Φ σ) (wΦ_N hn Φ σ) (wΦ_N hn Φ σ) (ρΦ_N hn Φ σ)
    (fun g => by rw [ρΦ_norm, _root_.sq]) fin1 fin2
  have e : EqualRankIntegral₂ μ DP φ (star φ') Φ (σ : ℂ) = ∫ g in DP, φ g * star φ' g * ρΦ Φ σ g ∂μ := rfl
  rw [e, heq]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun g => ?_))
  have e3 := ((L2.inv K n φ' s2).2.2.2 true g).2
  rw [L2.χb_not] at e3
  rw [enorm_mul, enorm_mul, e3, enorm_complex_conj, ρΦ_norm, wΦ]
  simp only [mul_assoc]
theorem residueBound_of_decay (hD : Decay) : RankinSelbergTheory.H.L2PairingResidueBound := by
  have hJE := D.je hD
  have hJL := D.jl hD
  intro K _ _ n π hn hu μ DN μ₁ D₁ hμ hN hμ₁ hD₁
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨DP, hDP⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 (n - 1)
  obtain ⟨c, c0, hc⟩ := res_ex hJE hn hμ hDP hμ₁ hD₁
  have n0 : 0 < nd K (Fin n) := archimedeanDimension_pos
  obtain ⟨z, z0, hz⟩ := id hu
  refine ⟨nd K (Fin n) / c, by positivity, fun φ φ' Φ B δ m m' s s' sb B0 δ0 hB => ?_⟩
  obtain ⟨U₁, Uo₁, Uf₁⟩ := s.lev
  obtain ⟨U₂, Uo₂, Uf₂⟩ := s'.lev
  have Uo : IsOpen ((U₁ ⊓ U₂ : Subgroup (GF K n)) : Set (GF K n)) := by rw [Subgroup.coe_inf]; exact Uo₁.inter Uo₂
  have f1 : Fix (U₁ ⊓ U₂) φ := fix_mono Uf₁ inf_le_left
  have f2 : Fix (U₁ ⊓ U₂) φ' := fix_mono Uf₂ inf_le_right
  obtain ⟨Φc, N₁, hN₁, b₁⟩ := sb.1
  obtain ⟨-, N₂, hN₂, b₂⟩ := sb.2
  have bd : ∀ k : ℕ, ∃ A, Bd (N₁ * N₂) k A Φ ∧ Bd (N₁ * N₂) k A (FT Φ) := fun k => by
    obtain ⟨A₁, a₁⟩ := b₁ k
    obtain ⟨A₂, a₂⟩ := b₂ k
    refine ⟨max A₁ A₂, a₁.mono le_rfl (le_max_left _ _) N₂, ?_⟩
    rw [mul_comm]; exact a₂.mono le_rfl (le_max_right _ _) N₁
  have i2 : IsSmoothBoundedCuspidal (star φ') := (L2.inv K n φ' s').2.1
  have d : Dat (U₁ ⊓ U₂) (N₁ * N₂) φ (star φ') Φ 0 := ⟨s, f1, i2, sb, bd, by simp, fun τ g => by
    simp only [Pi.star_apply, hz φ m τ g, hz φ' m' τ g, zero_mul, Complex.exp_zero, one_mul, star_mul', RCLike.star_def]
    linear_combination (φ g * conj (φ' g)) * exp_mod z0 τ⟩
  have lim := hc _ _ _ _ _ Uo (Nat.mul_pos hN₁ hN₂) d
  have nb : ∀ σ : ℝ, 1 < σ → σ ≤ 1 + δ → ‖((σ : ℂ) - 1) * EqualRankIntegral₂ μ DP φ (star φ') Φ (σ : ℂ)‖ ≤ B := fun σ h1 h2 => by
    have e := mirabolic_lintegral_le_whittaker_lintegral C2.chain hJL hn hμ hDP hN Uo (Nat.mul_pos hN₁ hN₂) z0 s f1 (hz φ m) s' f2 (hz φ' m')
      Φc (fun k => (bd k).imp fun _ h => h.1) h1
    have e0 : ‖((σ : ℂ) - 1)‖ₑ = ENNReal.ofReal (σ - 1) := by
      rw [← ofReal_norm, show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have e2 : ENNReal.ofReal ‖((σ : ℂ) - 1) * EqualRankIntegral₂ μ DP φ (star φ') Φ (σ : ℂ)‖ ≤ ENNReal.ofReal B := by
      rw [ofReal_norm, enorm_mul, e0]
      exact (mul_le_mul_right e _).trans (hB σ h1 h2)
    exact (ENNReal.ofReal_le_ofReal_iff B0).1 e2
  have le := le_of_tendsto lim.norm (by
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 1 + δ by linarith)] with σ hσ using nb σ hσ.1 hσ.2)
  have ep : pr μ₁ D₁ φ (star φ') = ∫ g in D₁, φ g.1 * conj (φ' g.1) ∂μ₁ := rfl
  rw [ep, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg c0.le,
    Real.norm_of_nonneg n0.le, div_le_iff₀ n0] at le
  rw [div_mul_eq_mul_div, le_div_iff₀ c0]
  linarith
end RankinSelbergTheory.RealPlaceExponents₃
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ExponentUpperBound
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L LocalHarmonicAnalysis.Lr.G LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors UnitaryExponents H
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem upper (lo : H.Low) (up : Up) (cs : CoefSpan) {π : Cusp K (Fin n)} (hn : 0 < n) (hu : π.Unitary) (w : CP K) {φ}
    (h : HasComplexParameter (jC w) π.1 φ) : ∀ y ∈ φ, y.2.re < 1 / 2 := by
  obtain ⟨ω, hω⟩ := AutomorphicRepresentationsGL.Cusp.exists_cc π
  obtain ⟨a, a1, rfl, m⟩ := h
  suffices (a ⟨0, hn⟩).2.re < 1 / 2 by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
    exact (a1 (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le _)).trans_lt this
  by_contra! l
  have ex : ∃ j, ∃ h : j < n, (a ⟨j, h⟩).2.re < (a ⟨0, hn⟩).2.re := by
    by_contra! z
    have := cen_sum (admissible_principalSeries_complex (fun i => (a i).1) (fun i => (a i).2) a1) (jC w) (V := π.1)
      (fun z => (ω.χ (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) z))) : ℂ))
      (fun φ h z g => by rw [jC_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω φ h]) (fun z => norm_centralCharacter_eq_one_of_unitary hu hω _) (span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ m)
    simp only [sj] at this
    rw [Finset.filter_true_of_mem (fun a _ => a.2)] at this
    have ne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact (Finset.sum_pos (fun (i : Fin n) _ => by linarith [z i.1 i.2]) Finset.univ_nonempty).ne' this
  classical
  obtain ⟨jn, hj⟩ := Nat.find_spec ex
  have mn := fun i => Nat.find_min ex (m := i)
  generalize Nat.find ex = j at jn hj mn
  have eq : ∀ i : Fin n, i.val < j → (a i).2.re = (a ⟨0, hn⟩).2.re := fun i hi =>
    le_antisymm (a1 (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le _)) (not_lt.1 fun z => mn i hi ⟨i.2, z⟩)
  have j0 : 0 < j := Nat.pos_of_ne_zero fun e => by subst e; exact lt_irrefl _ hj
  have sje : sj j (fun i => (a i).2.re) = j * (a ⟨0, hn⟩).2.re := by
    rw [sj, Finset.sum_congr rfl fun i hi => eq i (Finset.mem_filter.1 hi).2, Finset.sum_const, nsmul_eq_mul,
      Fin.card_filter_val_lt, min_eq_right jn.le]
  obtain ⟨D, s0, -⟩ := E5.exists_inner_eq_integral hu
  obtain ⟨A, x, x0, hA, mp⟩ := E5.arch1' (WhittakerModels.plC w) D s0 isGK_span_prin m
  obtain ⟨u, v, L, ku, kv, L0, t⟩ := lo n A x a j x0 a1 mp ⟨jn.le, fun p q hp hq =>
    (a1 (show (⟨j, jn⟩ : Fin n) ≤ q from hq)).trans_lt (hj.trans_eq (eq p hp).symm)⟩ j0 jn
  obtain ⟨-, μ, D₁, hμ, hD, -⟩ := π.2
  obtain ⟨k, c, φ, φ', p, e⟩ := cs K n π w D s0 A μ D₁ hn hu hμ hD hA u ku v kv
  choose ε C ε0 b using fun i => up K n π w hn hu μ D₁ hμ hD (φ i) (φ' i) (p i).1 (p i).2.1 (p i).2.2.1 (p i).2.2.2.1
    (p i).2.2.2.2.1 (p i).2.2.2.2.2 j j0 jn
  have jp : (0 : ℝ) < j := by exact_mod_cast j0
  have t2 : Tendsto (fun t : ℝ => ∑ i, ‖c i‖ * (C i * t ^ (j * (2 * (a ⟨0, hn⟩).2.re - 1 + ε i)))) (𝓝[>] 0)
      (𝓝 (∑ i, ‖c i‖ * (C i * 0))) := tendsto_finsetSum _ fun i _ => by
    have q : 0 < j * (2 * (a ⟨0, hn⟩).2.re - 1 + ε i) := mul_pos jp (by linarith [ε0 i])
    have := (Real.continuousAt_rpow_const 0 _ (.inr q.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Real.zero_rpow q.ne'] at this
    exact (this.const_mul _).const_mul _
  refine absurd (le_of_tendsto_of_tendsto t t2 ?_) (by simpa using L0)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  rw [e, sje]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_pos_of_pos hs.1 _).le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (b i s hs.1 hs.2) (Real.rpow_pos_of_pos hs.1 _).le).trans_eq ?_)
    (norm_nonneg _)
  rw [mul_left_comm, ← Real.rpow_add hs.1]; congr 2; ring
theorem glue : Glue := fun lo up cs _ K _ _ n π hn hu w φ h y hy => by
  refine abs_lt.2 ⟨?_, upper lo up cs hn hu w h y hy⟩
  have := upper lo up cs hn hu.dual w ((LocalHarmonicAnalysis.parC_jC_iff_eq π.dual w _).2 rfl) (-y.1, -y.2) (by
    rw [((LocalHarmonicAnalysis.locAll.2.1 K n π).2 w).2.1, ← (LocalHarmonicAnalysis.parC_jC_iff_eq π w φ).1 h]; exact Multiset.mem_map_of_mem _ hy)
  simp only [Complex.neg_re] at this; linarith
end RankinSelbergTheory.ExponentUpperBound
end
end
section
namespace RankinSelbergTheory.H.R
theorem msR : UnitaryExponentBoundRealPlaces := glue (up psiConv (RealPlaceExponents₃.residueBound_of_decay A2.decay) kFiniteMajorantRealPlace_holds) (coefSpan S1.scOf)
theorem ms_of_unitaryExponentBoundComplexPlaces (h : UnitaryExponentBoundComplexPlaces) : ArchimedeanComponentProperty := fun K _ _ n π hn u => ⟨msR K n π hn u, h K n π hn u⟩
end RankinSelbergTheory.H.R
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
theorem upC (hP : PsiConv) (hR : L2PairingResidueBound) (hK : KFiniteMajorantComplexPlace) : Up := by
  intro K _ _ n π w hn hu μ₁ D₁ hμ₁ hD₁ φ φ' p p' s s' f f' j j0 jn
  obtain ⟨Φ, ⟨sb, -, F0, Φw, Φ', m1, m2, n1, n2, hΦ, eΦ⟩, hP⟩ := hP K n π w hn hu
  let μ : Measure (G K n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  have := sfin μ
  have : μ.IsMulRightInvariant := L2.haar_right μ
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨c, c0, hR⟩ := hR K n π hn hu μ DN μ₁ D₁ hμ hDN hμ₁ hD₁
  have mΦ : Measurable fun g : G K n => ‖Φ (lr g)‖ₑ := (sb.1.1.comp lr_cont').measurable.enorm
  obtain ⟨ε1, C1, e1, b1⟩ := HasLandauBound.span mΦ (hP μ DN hμ hDN) p
  obtain ⟨ε2, C2, e2, b2⟩ := HasLandauBound.span mΦ (hP μ DN hμ hDN) p'
  obtain ⟨C, hW⟩ := exists_whittakerTypeComplexPlace w hK hn hu (span_mem p).1 s f
  obtain ⟨C', hW'⟩ := exists_whittakerTypeComplexPlace w hK hn hu (span_mem p').1 s' f'
  obtain ⟨τ, τ0, τ1, τ2, τ3⟩ : ∃ τ : ℝ, 0 < τ ∧ 2 * τ ≤ ε1 ∧ 2 * τ ≤ ε2 ∧ 2 * τ ≤ 1 := ⟨min (min ε1 ε2) 1 / 2, by positivity,
    by linarith [min_le_left (min ε1 ε2) 1, min_le_left ε1 ε2], by linarith [min_le_left (min ε1 ε2) 1, min_le_right ε1 ε2],
    by linarith [min_le_right (min ε1 ε2) 1]⟩
  have np : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have jp : (0 : ℝ) < j := by exact_mod_cast j0
  have jl : (j : ℝ) ≤ n := by exact_mod_cast jn.le
  have η0 : 0 < τ * j / (4 * (n * n)) := by positivity
  have η1 : τ * j / (4 * (n * n)) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  obtain ⟨D1, d1⟩ := S1_bd (j := j) (e := (1 - τ) • vv n) (R.antitone_smul_vv (n := n) (s := 1 - τ) (by linarith)) η0 η1
  obtain ⟨D2, d2⟩ := S2_bd (n := n) (j := j) η0 η1
  have eΦ' : ∀ g : G K n, ‖Φ (lr g)‖ₑ = ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) := fun g => by
    rw [eΦ, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (n1 _) (n2 _))]
  refine ⟨τ / 2, c * (√C * √C' * (√D1 * √D2) * (√C1 * √C2)) / ‖FT Φ 0‖, half_pos τ0, fun t t0 t1 => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 F0), mul_assoc c]
  refine hR (rt (jC w (LocalHarmonicAnalysis.Lr.L.at' ℂ n j t)) φ) φ' Φ _ τ (π.rinv _ _ (span_mem p).1) (span_mem p').1
    ((L2.inv K n _ s).2.2.1 _) s' sb (by positivity) τ0 fun σ s1 s2 => ?_
  have k := key w hDN hn m1 n1 m2 n2 hΦ hW hW' (LocalHarmonicAnalysis.Lr.L.at' ℂ n j t) σ (σ - (1 - τ))
  rw [sub_sub_cancel] at k
  have a1 := ENNReal.rpow_le_rpow (b1 σ (-(σ - (1 - τ))) s1 (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have a2 := ENNReal.rpow_le_rpow (b2 σ (σ - (1 - τ)) s1 (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have a3 := ENNReal.rpow_le_rpow (mul_le_mul' (d1 t t0 t1) (d2 t t0 t1)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), R.hs C1] at a1
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), R.hs C2] at a2
  rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal _) _ (by norm_num), R.hs, R.hs, Real.sqrt_mul' _ (by positivity),
    Real.sqrt_mul' _ (by positivity), Real.sqrt_eq_rpow (t ^ _), Real.sqrt_eq_rpow (t ^ _), ← Real.rpow_mul t0.le,
    ← Real.rpow_mul t0.le, ← ENNReal.ofReal_mul (by positivity), mul_mul_mul_comm, ← Real.rpow_add t0, dk_complex_eq_two,
    LanglandsLimit.sj_re_rhoB jn.le, show LocalHarmonicAnalysis.Lr.L.sj j ((1 - τ) • vv n) = (1 - τ) * j from sj_smul_vv jn _] at a3
  have ex : 2 * ((j : ℝ) * (n - j) / 2 - (1 - τ) * j - n * n * (τ * j / (4 * (n * n)))) * (1 / 2) +
      2 * ((j : ℝ) * (n - j) / 2 - n * n * (τ * j / (4 * (n * n)))) * (1 / 2) = j * (n - j) - (1 - τ / 2) * j := by
    field_simp; ring
  rw [ex] at a3
  simp only [eΦ', mul_assoc _ (ENNReal.ofReal (Φw _ * _)), WhittakerModels.partialWhittakerCoefficient_rightTranslate₂] at a1 a2 ⊢
  have h2 : ENNReal.ofReal (σ - 1) = ENNReal.ofReal (σ - 1) ^ (1 / 2 : ℝ) * ENNReal.ofReal (σ - 1) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  refine (mul_le_mul' h2.le k).trans (le_trans (le_of_eq ?_) ((mul_le_mul' (mul_le_mul' (le_refl (ENNReal.ofReal √C *
    ENNReal.ofReal √C')) a3) (mul_le_mul' a1 a2)).trans (le_of_eq ?_)))
  · ring
  · simp (disch := positivity) only [← ENNReal.ofReal_mul]
    congr 1; ring
theorem MS_holds : ArchimedeanComponentProperty := R.ms_of_unitaryExponentBoundComplexPlaces (ExponentUpperBound.glue LanglandsLimit.low (upC ZetaIntegralBound.psiConv (RealPlaceExponents₃.residueBound_of_decay A2.decay) WhittakerEstimates.kFiniteMajorantComplexPlace_holds) (CuspidalMatrixCoefficients.coefSpan S1.scOf) S1.scOf)
end RankinSelbergTheory.H
end
end

import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Minors
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeExponents
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.WhittakerSeries
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Northcott
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.MellinArgument
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.LocalSections
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.AdelicComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocalBounds
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.SmallLevels
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.TrivialDatum
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.D
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (SIntegerRing₂ PrimeTo nrm rowsFrom)
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ} {𝒢 : SemilocalUnitaryGroup S n}
  {b0 b1 σ C3 κ : ℝ} {𝒟 : Data 𝒢 b0 b1 (σ + C3) κ} {C1 b3 Cu : ℝ} {uc : (Fin n → 𝓞 K) → RationalUnitaryGroup K n}
theorem leviScalar_one : 𝒢.mT 1 = 1 := by simp [SemilocalUnitaryGroup.mT]
theorem avg_le {X : Type} [Fintype X] {f : X → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ k, ‖f k‖ ≤ B) :
    ‖(Fintype.card X : ℂ)⁻¹ * ∑ k, f k‖ ≤ B := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine inv_mul_le_of_le_mul₀ (by positivity) hB ((norm_sum_le _ _).trans ?_)
  simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun k _ => h k
theorem sum_snd (X : Type) [Fintype X] {ι : Type} {μ : ι → ℝ} (hμ : Summable μ) (h0 : ∀ i, 0 ≤ μ i) :
    Summable fun p : X × ι => μ p.2 := by
  simpa using (Summable.of_finite (f := fun _ : X => (1 : ℝ))).mul_of_nonneg hμ (fun _ => zero_le_one) h0
theorem EE_pos_of_one_le {e ς b0 b3 C3 Λ : ℝ} {N T : ℕ} (hΛ : 1 ≤ Λ) (hN : N ≠ 0) (hT : 1 ≤ T) : 0 < MonomialBoundFactor e ς b0 b3 C3 Λ N T := by
  have : 0 < T := hT
  have : 0 < N := Nat.pos_of_ne_zero hN
  unfold MonomialBoundFactor; positivity
def averagingPhase (S : Finset (Pl K)) (χ : AddChar (AdeleRingProduct K) ℂ) (r : Fin n → K) (T : ℕ) {N : ℕ} (k : ResidueVectorReps K n N) : ℂ :=
  chA S χ ((fun i => -(2 * (r i / T))) ⬝ᵥ fun i => (cX k i : K))
variable (𝒢 uc) in
def gg {N : ℕ} (k : ResidueVectorReps K n N) (t : Kˣ) (g : 𝒢.G) : 𝒢.G := 𝒢.ρ (uc (cX k)) * (𝒢.mT t * g)
variable (𝒟 uc) in
def AveragedKernelTerm (N T : ℕ) (t : Kˣ) (r : Fin n → K) (g : 𝒢.G) (u : ℝ) (γ : RationalUnitaryGroup K n) : ℂ := (Fintype.card (ResidueVectorReps K n N) : ℂ)⁻¹ *
  ∑ k : ResidueVectorReps K n N, averagingPhase S 𝒟.χ r T k * (rho 𝒟 N T * FirstKernelTerm 𝒟 N (gg 𝒢 uc k t g) (u / (T : ℝ) ^ ee K n) γ)
variable (uc) in
def CellHeightFactor {N : ℕ} (T : ℕ) (k : ResidueVectorReps K n N) (γ : RationalUnitaryGroup K n) : ℝ :=
  hf ∅ (fB (γ * uc (cX k))) * max 1 (nA fun i => fv (γ * uc (cX k)) i / T)
theorem one_le_cellHeightFactor {N : ℕ} (T : ℕ) (k : ResidueVectorReps K n N) (γ : RationalUnitaryGroup K n) : 1 ≤ CellHeightFactor uc T k γ :=
  one_le_mul_of_one_le_of_one_le (tDen K ∅ _ _).1 (le_max_left _ _)
theorem GA_unipotent_mul (N T t r g u γ) {ν : RationalUnitaryGroup K n} (h : SymplecticTransfer.UniT ν.1) : AveragedKernelTerm 𝒟 uc N T t r g u (ν * γ) = AveragedKernelTerm 𝒟 uc N T t r g u γ := by
  simp only [AveragedKernelTerm, FA_unipotent_mul 𝒟 _ _ _ _ h]
variable (H : Hy 𝒟 C1 b3 Cu uc)
include H
theorem Hy.bd0 {w Kx sg} (h : KernelMinorEstimate 𝒢 w Kx 𝒟.lev sg σ C1 C3 b3) (CS Λ : ℝ) {N : ℕ} (hl : 𝒟.lev ∣ N) (hN : N ≠ 0) :
    ∃ C : ℝ, ∀ γ g, ∀ x > 0, 𝒢.IsBoundedAtPlaces CS g → 𝒢.nG g ≤ Λ →
      ‖w (𝒢.ρ γ * g) * Kx N γ x‖ ≤ C * x ^ (sg * (σ + C3)) * ht γ ^ (-C1) := by
  obtain ⟨C, C0, hC⟩ := term_estimate_height_decay h H.hσ H.h3 H.hb CS le_rfl
  obtain ⟨c, c0, hc⟩ := H.l41 CS
  refine ⟨C * ((c * Λ ^ (-ee K n)) ^ (-σ) * ((N : ℝ) ^ (3 : ℝ) * Λ) ^ b3), fun γ g x hx hg hΛ => ?_⟩
  have g1 := 𝒢.one_le_groupNorm g
  have : 0 < Λ := by linarith
  have p : PrimeTo S ((1 : ℕ) : 𝓞 K) := by simpa using CellEstimates.primeTo_one
  have := hC N hl hN γ 1 1 1 g Λ x (c * Λ ^ (-ee K n)) 1 (Gd_one_of_one_le le_rfl hN) (by simp) p hg hΛ hx (by positivity)
    (le_trans ?_ (hc _ 1 1 g (by simp) p hg).1) one_pos (one_le_bracket₂ 𝒢 _)
  · simp only [leviScalar_one, map_one, one_mul, Nat.cast_one, mul_one, Real.one_rpow] at this
    exact this.trans_eq (by ring)
  · rw [Nat.cast_one, mul_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hΛ (neg_nonpos.2 (by positivity))) c0.le
theorem Hy.summable_weight_mul_kernel {w Kx sg} (h : KernelMinorEstimate 𝒢 w Kx 𝒟.lev sg σ C1 C3 b3) {N : ℕ} (hl : 𝒟.lev ∣ N) (hN : N ≠ 0) (g) {x : ℝ}
    (hx : 0 < x) : Summable fun γ : 𝒟.Rp => w (𝒢.ρ γ * g) * Kx N γ x := by
  obtain ⟨B, hB⟩ := loc_bd 𝒢 g
  obtain ⟨C, hC⟩ := H.bd0 h B B hl hN
  exact .of_norm_bounded (H.cnt.mul_left _) fun γ => hC γ g x hx hB.self_of_nhds.1 hB.self_of_nhds.2
theorem Hy.phi (t : Kˣ) (r : Fin n → K) : ∃ φ : 𝒟.Rep r → 𝒟.Rp, Function.Injective φ ∧
    (∀ a : 𝒟.Rep r, ∃ ν : RationalUnitaryGroup K n, SymplecticTransfer.UniT ν.1 ∧ 𝒢.mm (sc n t⁻¹ * a) = ν * φ a) ∧
    ∀ (γ : 𝒟.Rp) (ν : RationalUnitaryGroup K n) a, SymplecticTransfer.UniT ν.1 → γ = ν * 𝒢.mm a → ea a = (fun i => r i / t) → γ ∈ Set.range φ := by
  choose R hR using fun γ => (𝒟.hRp γ).exists
  have key : ∀ a a', (∃ ν : RationalUnitaryGroup K n, SymplecticTransfer.UniT ν.1 ∧ 𝒢.mm (sc n t⁻¹ * a) = ν * 𝒢.mm (sc n t⁻¹ * a')) ↔
      ∃ ν, SymplecticTransfer.UniT ν ∧ a = ν * a' := fun a a' => by
    rw [H.mmN]
    refine exists_congr fun ν => and_congr_right fun _ => ?_
    rw [← mul_assoc, sc_comm, mul_assoc, mul_right_inj]
  refine ⟨fun a => ⟨R (𝒢.mm (sc n t⁻¹ * a)), (hR _).1⟩, fun a a' e => ?_, fun a => (hR _).2, fun γ ν a hν e ha => ?_⟩
  · obtain ⟨ν, h1, h2⟩ := (hR (𝒢.mm (sc n t⁻¹ * a))).2
    obtain ⟨ν', h1', h2'⟩ := (hR (𝒢.mm (sc n t⁻¹ * a'))).2
    have := (key a a').1 ⟨ν * ν'⁻¹, h1.mul h1'.inv, by
      rw [h2, show R _ = R _ from Subtype.ext_iff.1 e, mul_assoc, ← inv_mul_eq_iff_eq_mul.2 h2']⟩
    exact Subtype.ext (((𝒟.hRep r).2 a ((𝒟.hRep r).1 a a.2)).unique ⟨a.2, 1, .one, (one_mul _).symm⟩ ⟨a'.2, this⟩)
  · obtain ⟨a', h1, h2⟩ := ((𝒟.hRep r).2 (sc n t * a) (funext fun i => by
      refine (ea_sc_mul t a i).trans ?_
      rw [ha, mul_div_cancel₀ _ t.ne_zero])).exists
    obtain ⟨ν', h3, h4⟩ := (key _ _).2 h2
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h4
    refine ⟨⟨a', h1⟩, Subtype.ext ((𝒟.hRp _).unique (hR _) ⟨γ.2, (ν * ν')⁻¹, (hν.mul h3).inv, ?_⟩)⟩
    rw [e, h4]; simp [mul_assoc]
theorem Hy.c_eq (r g u) : 𝒟.c r g u = ∑' a : 𝒟.Rep r, 𝒟.tm g u a := by
  rw [Data.c]
  split_ifs with h
  · have : IsEmpty (𝒟.Rep r) := ⟨fun a => by
      have e := congrArg (· ᵥ* (a.1⁻¹).val) ((𝒟.hRep r).1 a a.2)
      simp only [vecMul_vecMul, Units.mul_inv, vecMul_one, h, zero_vecMul] at e
      have hn := H.hn
      simpa [SymplecticTransfer.eA, show n - 1 + 1 = n by omega] using congrFun e ⟨n - 1, by omega⟩⟩
    simp
  · rfl
theorem Hy.GA_mm_eq_character_sum_mul (N T t r g u a) : AveragedKernelTerm 𝒟 uc N T t r g u (𝒢.mm a) = (Fintype.card (ResidueVectorReps K n N) : ℂ)⁻¹ *
    (∑ k : ResidueVectorReps K n N, chA S 𝒟.χ ((fun i => 2 * (ea a i - r i / T)) ⬝ᵥ fun i => (cX k i : K))) *
      (rho 𝒟 N T * FirstKernelTerm 𝒟 N (𝒢.mT t * g) (u / (T : ℝ) ^ ee K n) (𝒢.mm a)) := by
  rw [AveragedKernelTerm, mul_assoc, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [gg, H.FA_rho_uc_mul, mul_left_comm (rho 𝒟 N T), ← mul_assoc, averagingPhase, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem Hy.norm_kernelTerm_le (CS : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N T : ℕ) (t : Kˣ) g (u Λ : ℝ), 𝒟.lev ∣ N → N ≠ 0 → t.val = T →
    PrimeTo S (T : 𝓞 K) → 𝒢.IsBoundedAtPlaces CS g → 𝒢.nG g ≤ Λ → 0 < u → ∀ (k : ResidueVectorReps K n N) γ,
    ‖rho 𝒟 N T * SecondKernelTerm 𝒟 N (gg 𝒢 uc k t g) (u / (T : ℝ) ^ ee K n) γ‖ ≤
      C * u ^ (-(σ + C3)) * MonomialBoundFactor (ee K n) (σ + C3) b0 b3 C3 Λ N T * CellHeightFactor uc T k γ ^ (-σ) * ht γ ^ (-C1) := by
  obtain ⟨C, C0, hC⟩ := term_estimate_height_decay H.sB H.hσ H.h3 H.hb CS H.hu
  obtain ⟨c, c0, hc⟩ := H.l41 CS
  refine ⟨C * c ^ (-σ), by positivity, fun N T t g u Λ hl hN ht hT hg hΛ hu k γ => ?_⟩
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast one_le_T hT
  have g1 := 𝒢.one_le_groupNorm g
  have D0 := one_pos.trans_le (one_le_cellHeightFactor (uc := uc) T k γ)
  have p := ht_pos γ
  have E0 := EE_pos_of_one_le (e := ee K n) (ς := σ + C3) (b0 := b0) (b3 := b3) (C3 := C3) (g1.trans hΛ) hN (one_le_T hT)
  have x0 : 0 < u / (T : ℝ) ^ ee K n := by positivity
  by_cases h : 𝒟.KB N γ (u / (T : ℝ) ^ ee K n) = 0
  · rw [SecondKernelTerm, h, mul_zero, mul_zero, norm_zero]; positivity
  have a := hC N hl hN γ _ T t g Λ _ _ 1 (H.gd N hN k) ht hT hg hΛ x0 (by positivity)
    ((hc _ T t g ht hT hg).2.2.1 (by rw [(H.cell _ γ).2.1]; exact 𝒟.trans N hl hN γ _ x0 h)) one_pos (one_le_bracket₂ 𝒢 _)
  have b := rpow_mul_le_monomialBoundFactor_neg_exponent (Δ := CellHeightFactor uc T k γ) N1 T1 g1 hΛ c0 hu (e := ee K n) (by positivity) H.hσ H.h3 H.h0 H.hb D0
  rw [Real.one_rpow, mul_one] at a
  rw [norm_mul]
  refine (mul_le_mul (rho_le 𝒟 hl hN ht (one_le_T hT)) a (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (by ring)
theorem Hy.averagedKernelTerm_norm_le (CS CO : ℝ) : ∃ (e : ℕ) (C : ℝ), e ≠ 0 ∧ 0 ≤ C ∧ ∀ (N T : ℕ) (t : Kˣ) g (u Λ : ℝ) (r : Fin n → K),
    𝒟.lev ∣ N → e ∣ N → N ≠ 0 → t.val = T → PrimeTo S (T : 𝓞 K) → 𝒢.IsBoundedAtPlaces CS g → 𝒢.nG g ≤ Λ → 0 < u → nA r ≤ Λ →
    (∀ v ∈ S, ∀ i, ‖toV v (r i)‖ ≤ CO) → (∀ i, N * (r i / T) ∈ SIntegerRing₂ S) → ∀ γ,
    (∀ (ν : RationalUnitaryGroup K n) a, SymplecticTransfer.UniT ν.1 → γ = ν * 𝒢.mm a → ea a ≠ fun i => r i / T) → ‖AveragedKernelTerm 𝒟 uc N T t r g u γ‖ ≤
      C * u ^ (σ + C3) * MonomialBoundFactor (ee K n) (σ + C3) b0 b3 C3 Λ N T * (T : ℝ) ^ (-σ) * ht γ ^ (-C1) := by
  obtain ⟨C, C0, hC⟩ := term_estimate_height_decay H.sA H.hσ H.h3 H.hb CS H.hu
  obtain ⟨c, c0, hc⟩ := H.l41 CS
  obtain ⟨c', c0', hc'⟩ := H.oth CS CO
  obtain ⟨e, e0, he⟩ := H.eps CS
  refine ⟨e, C * c ^ (-σ) * max 1 (c' ^ (-(σ + C3))), e0, by positivity,
    fun N T t g u Λ r hl hl' hN ht hT hg hΛ hu hr hO hi γ hγ => ?_⟩
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast one_le_T hT
  have g1 := 𝒢.one_le_groupNorm g
  have p := ht_pos γ
  have E0 := EE_pos_of_one_le (e := ee K n) (ς := σ + C3) (b0 := b0) (b3 := b3) (C3 := C3) (g1.trans hΛ) hN (one_le_T hT)
  have x0 : 0 < u / (T : ℝ) ^ ee K n := by positivity
  have R := rho_le 𝒟 hl hN ht (one_le_T hT)
  by_cases hP : InP γ
  swap
  · refine avg_le (by positivity) fun k => ?_
    have a := hC N hl hN γ _ T t g Λ _ _ 1 (H.gd N hN k) ht hT hg hΛ x0 (by positivity)
      ((hc _ T t g ht hT hg).2.1 (by rwa [(H.cell _ γ).1])) one_pos (one_le_bracket₂ 𝒢 _)
    have b := rpow_mul_le_monomialBoundFactor N1 T1 g1 hΛ c0 hu (e := ee K n) (by positivity) H.hσ H.h3 H.h0 H.hb (d := Module.finrank ℚ K)
      (by exact_mod_cast Module.finrank_pos)
    rw [Real.one_rpow, mul_one] at a
    rw [norm_mul, norm_mul, show ‖averagingPhase S 𝒟.χ r T k‖ = 1 from norm_semilocalChar 𝒟.ps _, one_mul]
    refine (mul_le_mul R a (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    refine (le_mul_of_one_le_right (by positivity) (le_max_left 1 (c' ^ (-(σ + C3))))).trans_eq (by ring)
  by_cases h0 : AveragedKernelTerm 𝒟 uc N T t r g u γ = 0
  · rw [h0, norm_zero]; positivity
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h0)
  obtain ⟨ν, a, hν, rfl⟩ := (H.inP γ hP).2.2 (he N hl hl' hN γ _ _ hP (boundedAtPlaces_integral_mul 𝒢 (fun v _ a b =>
    ⟨int_le ((H.gd N hN k).1 a b).1 v, int_le ((H.gd N hN k).1 a b).2 v⟩) (boundedAtPlaces_leviScalar_mul 𝒢 ht hT hg)) x0
    (right_ne_zero_of_mul (right_ne_zero_of_mul hk)))
  rw [GA_unipotent_mul _ _ _ _ _ _ _ hν, H.GA_mm_eq_character_sum_mul] at h0 ⊢
  have h1 := right_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have h2 := right_ne_zero_of_mul h1
  rw [𝒟.cell N hl hN a _ x0] at h2
  classical
  have h3 := avg (chA S 𝒟.χ) _ (fun x => by
    have a1 := (ite_ne_right_iff.1 h2).1 fun i => 2 * x i
    have a2 := Cell.semilocalAddCharRational_of_mem_sIntegers 𝒟.ps 𝒟.triv (q := ∑ i, N * (r i / T) * (-2 * x i : 𝓞 K))
      (sum_mem fun i _ => mul_mem (hi i) (CellEstimates.coe_ringOfIntegers_mem_sIntegerRing _))
    refine Eq.trans (congrArg _ ?_) ((Cell.semilocalAddCharRational_add _ _).trans ((congrArg₂ _ a1 a2).trans (one_mul _)))
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      push_cast; simp only [map_ofNat]; ring) (right_ne_zero_of_mul (left_ne_zero_of_mul h0))
  have h4 := hc' T t a g r Λ ht hT hg hΛ hr hO (hγ ν a hν rfl) h3 (left_ne_zero_of_mul h1)
  have Λ0 : 0 < Λ := by linarith
  have a1 := hC N hl hN (ν * 𝒢.mm a) 1 T t g Λ _ _ (c' * T / Λ) (Gd_one_of_one_le H.hu hN) ht hT hg hΛ x0 (by positivity)
    (hc _ T t g ht hT hg).1 (by positivity) (by rwa [map_one, one_mul, map_mul, mul_assoc, br_unipotent_mul 𝒢 hν])
  rw [map_one, one_mul] at a1
  have b := rpow_mul_le_monomialBoundFactor_two_constants N1 T1 g1 hΛ c0 hu (e := ee K n) (by positivity) H.hσ H.h3 H.h0 H.hb c0'
  rw [norm_mul, ← FA_unipotent_mul 𝒟 _ _ _ _ hν]
  refine (mul_le_of_le_one_left (norm_nonneg _) (avg_le zero_le_one fun k => (norm_semilocalChar 𝒟.ps _).le)).trans ?_
  rw [norm_mul]
  refine (mul_le_mul R a1 (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  calc _ = C * c ^ (-σ) * c' ^ (-(σ + C3)) * u ^ (σ + C3) * MonomialBoundFactor (ee K n) (σ + C3) b0 b3 C3 Λ N T * (T : ℝ) ^ (-σ) *
        UnitaryConverseTheorem.ht (ν * 𝒢.mm a) ^ (-C1) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _
end UnitaryConverseTheorem.D
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.D
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (SIntegerRing₂ PrimeTo nrm rowsFrom)
theorem wt_sum (X : Type) [Fintype X] [Nonempty X] {ι : Type} {μ : ι → ℝ} (hμ : Summable μ) (h0 : ∀ i, 0 ≤ μ i) :
    HasSum (fun p : X × ι => (Fintype.card X : ℝ)⁻¹ * μ p.2) (∑' i, μ i) := by
  have h := (sum_snd X hμ h0).mul_left (Fintype.card X : ℝ)⁻¹
  refine h.hasSum_iff.2 ?_
  rw [h.tsum_prod, tsum_fintype]
  simp [tsum_mul_left]
def bb (e b0 b3 C3 : ℝ) : ℝ := 3 * b3 + e + e * b0 + e * C3
theorem monomialBoundFactor_le {e ς b0 b3 C3 Λ N T L X : ℝ} (hΛ : 0 ≤ Λ) (h0 : 0 ≤ N * T) (hb : 0 ≤ bb e b0 b3 C3) (hL : 0 ≤ L) (hX : 0 ≤ X)
    (h : N * T ≤ L * X ^ 4) : MonomialBoundFactor e ς b0 b3 C3 Λ N T ≤ Λ ^ (e * ς + ς + b3) * (L ^ bb e b0 b3 C3 * X ^ (4 * bb e b0 b3 C3)) := by
  rw [Real.rpow_mul hX, ← Real.mul_rpow hL (by positivity), show X ^ (4 : ℝ) = X ^ 4 by exact_mod_cast Real.rpow_natCast X 4]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 h hb) (by positivity)
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ} {𝒢 : SemilocalUnitaryGroup S n}
  {b0 b1 σ C3 κ : ℝ} {𝒟 : Data 𝒢 b0 b1 (σ + C3) κ} {C1 b3 Cu : ℝ} {uc : (Fin n → 𝓞 K) → RationalUnitaryGroup K n}
variable (𝒟 uc) in
def tB (N T : ℕ) (t : Kˣ) (g : 𝒢.G) (u : ℝ) (p : ResidueVectorReps K n N × 𝒟.Rp) : ℂ := (Fintype.card (ResidueVectorReps K n N) : ℂ)⁻¹ *
  (rho 𝒟 N T * SecondKernelTerm 𝒟 N (gg 𝒢 uc p.1 t g) (u / (T : ℝ) ^ ee K n) p.2)
theorem sc_cancel (t : Kˣ) (a : GL (Fin n) K) : sc n t * (sc n t⁻¹ * a) = a := by
  rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
theorem nonempty_residueVectorReps {N : ℕ} (hN : N ≠ 0) : Nonempty (ResidueVectorReps K n N) := ⟨fun _ => ⟨0, Nat.pos_of_ne_zero hN⟩⟩
variable (H : Hy 𝒟 C1 b3 Cu uc)
include H
theorem Hy.bb0 : 0 ≤ bb (ee K n) b0 b3 C3 := by
  have := H.h0; have := H.h3; have := H.hb
  unfold bb; positivity
theorem Hy.core (CS CO : ℝ) : ∃ (e : ℕ) (C : ℝ), e ≠ 0 ∧ 0 ≤ C ∧ ∀ (N T : ℕ) (t : Kˣ) g (u Λ : ℝ) (r : Fin n → K),
    𝒟.lev ∣ N → e ∣ N → N ≠ 0 → t.val = T → PrimeTo S (T : 𝓞 K) → 𝒢.IsBoundedAtPlaces CS g → 𝒢.nG g ≤ Λ → 0 < u → nA r ≤ Λ →
    (∀ v ∈ S, ∀ i, ‖toV v (r i)‖ ≤ CO) → (∀ i, N * (r i / T) ∈ SIntegerRing₂ S) →
    ‖𝒟.c r g u - ∑' p : ResidueVectorReps K n N × 𝒟.Rp, averagingPhase S 𝒟.χ r T p.1 * tB 𝒟 uc N T t g u p‖ ≤
      C * u ^ (σ + C3) * MonomialBoundFactor (ee K n) (σ + C3) b0 b3 C3 Λ N T * (T : ℝ) ^ (-σ) := by
  obtain ⟨e, C, e0, C0, hC⟩ := H.averagedKernelTerm_norm_le CS CO
  have μ0 : ∀ γ : 𝒟.Rp, 0 ≤ ht γ.1 ^ (-C1) := fun γ => (Real.rpow_pos_of_pos (ht_pos _) _).le
  refine ⟨e, C * ∑' γ : 𝒟.Rp, ht γ.1 ^ (-C1), e0, mul_nonneg C0 (tsum_nonneg μ0),
    fun N T t g u Λ r hl hl' hN ht hT hg hΛ hu hr hO hi => ?_⟩
  have T0 : (0 : ℝ) < T := by exact_mod_cast one_le_T hT
  have x0 : 0 < u / (T : ℝ) ^ ee K n := by positivity
  have E0 := EE_pos_of_one_le (e := ee K n) (ς := σ + C3) (b0 := b0) (b3 := b3) (C3 := C3) ((𝒢.one_le_groupNorm g).trans hΛ) hN (one_le_T hT)
  obtain ⟨φ, φ1, φ2, φ3⟩ := H.phi t r
  have hA : HasSum (fun γ : 𝒟.Rp => AveragedKernelTerm 𝒟 uc N T t r g u γ) _ := (hasSum_sum fun (k : ResidueVectorReps K n N) _ =>
    ((H.summable_weight_mul_kernel H.sA hl hN (gg 𝒢 uc k t g) x0).hasSum.mul_left (rho 𝒟 N T)).mul_left (averagingPhase S 𝒟.χ r T k)).mul_left _
  have hB : ∀ k : ResidueVectorReps K n N, HasSum (fun γ : 𝒟.Rp => averagingPhase S 𝒟.χ r T k * tB 𝒟 uc N T t g u (k, γ)) _ := fun k =>
    (((H.summable_weight_mul_kernel H.sB hl hN (gg 𝒢 uc k t g) x0).hasSum.mul_left (rho 𝒟 N T)).mul_left _).mul_left _
  have sB : Summable fun p : ResidueVectorReps K n N × 𝒟.Rp => averagingPhase S 𝒟.χ r T p.1 * tB 𝒟 uc N T t g u p :=
    .of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun k => (hB k).summable.norm, .of_finite⟩)
  have e1 : ∑' p : ResidueVectorReps K n N × 𝒟.Rp, averagingPhase S 𝒟.χ r T p.1 * tB 𝒟 uc N T t g u p = ∑' γ : 𝒟.Rp, AveragedKernelTerm 𝒟 uc N T t r g u γ := by
    rw [hA.tsum_eq, sB.tsum_prod, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [(hB k).tsum_eq, 𝒟.AB N hl hN _ _ x0]; ring
  have e2 : ∀ a : 𝒟.Rep r, 𝒟.tm g u a = AveragedKernelTerm 𝒟 uc N T t r g u (φ a) := fun a => by
    obtain ⟨ν, h1, h2⟩ := φ2 a
    have y : ∀ i, ea (sc n t⁻¹ * a.1) i = r i / T := fun i => by
      rw [ea_sc_mul, show ea a.1 = r from (𝒟.hRep r).1 a a.2, ← ht, Units.val_inv_eq_inv_val, div_eq_inv_mul]
    have := nonempty_residueVectorReps (K := K) (n := n) hN
    rw [← GA_unipotent_mul _ _ _ _ _ _ _ h1, ← h2, H.GA_mm_eq_character_sum_mul, rho_mul_FA_eq_tm 𝒟 hl hN ht hT _ (fun i => y i ▸ hi i) g hu, sc_cancel]
    simp only [y, sub_self, mul_zero, dotProduct, zero_mul, Finset.sum_const_zero, AddChar.map_zero_eq_one, Finset.sum_const,
      Finset.card_univ, nsmul_one]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]
  rw [H.c_eq, e1, tsum_congr e2]
  exact (split_sum φ1 hA.summable H.cnt μ0 (by positivity) fun γ hγ => hC N T t g u Λ r hl hl' hN ht hT hg hΛ hu hr hO hi γ
    fun ν a h1 h2 h3 => hγ (φ3 γ ν a h1 h2 (ht ▸ h3))).trans_eq (by ring)
theorem Hy.exists_summable_bound_term (r : Fin n → K) (CS Λ : ℝ) : ∃ μ : 𝒟.Rep r → ℝ, Summable μ ∧ ∀ g, ∀ u > 0, 𝒢.IsBoundedAtPlaces CS g → 𝒢.nG g ≤ Λ →
    ∀ a : 𝒟.Rep r, ‖𝒟.tm g u a‖ ≤ u ^ (σ + C3) * μ a := by
  obtain ⟨-, m, m1, -, hm⟩ := tDen K S _ r
  have hN : 𝒟.lev * m ≠ 0 := mul_ne_zero 𝒟.lev_ne (by omega)
  obtain ⟨C, hC⟩ := H.bd0 H.sA CS Λ (dvd_mul_right _ m) hN
  obtain ⟨φ, φ1, φ2, -⟩ := H.phi 1 r
  refine ⟨fun a => ‖rho 𝒟 (𝒟.lev * m) 1‖ * C * ht (φ a).1 ^ (-C1), (H.cnt.comp_injective φ1).mul_left _,
    fun g u hu hg hΛ a => ?_⟩
  obtain ⟨ν, h1, h2⟩ := φ2 a
  have := rho_mul_FA_eq_tm 𝒟 (T := 1) (t := 1) (dvd_mul_right _ m) hN (by simp) (by simpa using CellEstimates.primeTo_one) (sc n 1⁻¹ * a.1)
    (fun i => by
      rw [ea_sc_mul, show ea a.1 = r from (𝒟.hRep r).1 a a.2, inv_one, Units.val_one, one_mul, Nat.cast_mul, mul_assoc]
      exact mul_mem (natCast_mem _ _) (hm i)) g hu
  rw [sc_cancel, h2, FA_unipotent_mul _ _ _ _ _ h1, leviScalar_one, one_mul, Nat.cast_one, Real.one_rpow, div_one] at this
  rw [← this, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hC _ g u hu hg hΛ) (norm_nonneg _)).trans_eq (by rw [one_mul]; ring)
theorem Hy.luc (r : Fin n → K) {u : ℝ} (hu : 0 < u) : LocallyUniformAbsConv fun (a : 𝒟.Rep r) g => 𝒟.tm g u a := by
  refine ⟨fun g => ∑' a : 𝒟.Rep r, ‖𝒟.tm g u a‖, tendstoLocallyUniformly_of_forall_exists_nhds fun g₀ => ?_⟩
  obtain ⟨B, hB⟩ := loc_bd 𝒢 g₀
  obtain ⟨μ, h1, h2⟩ := H.exists_summable_bound_term r B B
  exact ⟨_, hB, tendstoUniformlyOn_tsum (h1.mul_left _) fun a g hg => (norm_norm _).trans_le (h2 g u hu hg.1 hg.2 a)⟩
theorem Hy.tB_le_EE_mul_rpow (CS : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N T : ℕ) (t : Kˣ) g (u Λ : ℝ), 𝒟.lev ∣ N → N ≠ 0 → t.val = T →
    PrimeTo S (T : 𝓞 K) → 𝒢.IsBoundedAtPlaces CS g → 𝒢.nG g ≤ Λ → 0 < u → ∀ p, ‖tB 𝒟 uc N T t g u p‖ ≤
      C * u ^ (-(σ + C3)) * MonomialBoundFactor (ee K n) (σ + C3) b0 b3 C3 Λ N T * CellHeightFactor uc T p.1 p.2.1 ^ (-σ) *
        ((Fintype.card (ResidueVectorReps K n N) : ℝ)⁻¹ * ht p.2.1 ^ (-C1)) := by
  obtain ⟨C, C0, hC⟩ := H.norm_kernelTerm_le CS
  refine ⟨C, C0, fun N T t g u Λ hl hN ht hT hg hΛ hu p => ?_⟩
  rw [tB, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (hC N T t g u Λ hl hN ht hT hg hΛ hu p.1 p.2) (by positivity)).trans_eq (by ring)
theorem Hy.l56 (hσ : 4 * bb (ee K n) b0 b3 C3 + C3 + 2 ≤ σ) (g) : ∃ C : ℝ,
    (∀ u > 0, ‖𝒟.c (SymplecticTransfer.eA n K) g u‖ ≤ C * u ^ (σ + C3)) ∧ ∀ u ≥ 1, ‖𝒟.c (SymplecticTransfer.eA n K) g u‖ ≤ C * u ^ (-2 : ℝ) := by
  obtain ⟨B, hB⟩ := loc_bd 𝒢 g
  obtain ⟨hg, hΛ⟩ := hB.self_of_nhds
  obtain ⟨μ, h1, h2⟩ := H.exists_summable_bound_term (SymplecticTransfer.eA n K) B B
  obtain ⟨e, CA, e0, A0, hA⟩ := H.core B 1
  obtain ⟨CB, B0, hB⟩ := H.tB_le_EE_mul_rpow B
  obtain ⟨l, l1, hl⟩ := ex_T S
  have μ0 : ∀ γ : 𝒟.Rp, 0 ≤ ht γ.1 ^ (-C1) := fun γ => (Real.rpow_pos_of_pos (ht_pos _) _).le
  have s0 : 0 ≤ ∑' γ : 𝒟.Rp, ht γ.1 ^ (-C1) := tsum_nonneg μ0
  set Λ := max B (nA (SymplecticTransfer.eA n K))
  have Λ0 : 0 ≤ Λ := le_max_of_le_right (nA_vector_nonneg _)
  set b := bb (ee K n) b0 b3 C3 with hb
  set Q := Λ ^ (ee K n * (σ + C3) + (σ + C3) + b3) * ((𝒟.lev * e : ℝ) * l ^ 2) ^ b with hQ
  have Q0 : 0 ≤ Q := by positivity
  refine ⟨max (∑' a, μ a) (CA * Q + CB * Q * ∑' γ : 𝒟.Rp, ht γ.1 ^ (-C1)), fun u hu => ?_, fun u hu => ?_⟩
  · rw [H.c_eq]
    refine (tsum_of_norm_bounded (h1.hasSum.mul_left _) (h2 g u hu hg hΛ)).trans ?_
    rw [mul_comm]; gcongr; exact le_max_left _ _
  have u0 : 0 < u := by linarith
  obtain ⟨T, hT, T1, T2⟩ := hl (u ^ 2) (one_le_pow₀ hu)
  have TK : (T : K) ≠ 0 := Nat.cast_ne_zero.2 (by have := one_le_T hT; omega)
  have hN : 𝒟.lev * e * T ≠ 0 := mul_ne_zero (mul_ne_zero 𝒟.lev_ne e0) (by have := one_le_T hT; omega)
  have d1 : 𝒟.lev ∣ 𝒟.lev * e * T := (dvd_mul_right _ _).mul_right _
  have a := hA _ T (Units.mk0 _ TK) g u Λ (SymplecticTransfer.eA n K) d1 ((dvd_mul_left _ _).mul_right _) hN rfl hT hg
    (le_max_of_le_left hΛ) u0 (le_max_right _ _) (fun v _ i => by unfold SymplecticTransfer.eA; split_ifs <;> simp) fun i => by
      rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ TK]
      refine mul_mem (natCast_mem _ _) ?_
      unfold SymplecticTransfer.eA; split_ifs
      exacts [one_mem _, zero_mem _]
  have E := monomialBoundFactor_le (e := ee K n) (ς := σ + C3) (N := (𝒟.lev * e * T : ℕ)) (T := T) (L := (𝒟.lev * e : ℝ) * l ^ 2) Λ0
    (by positivity) H.bb0 (by positivity) u0.le (by
      push_cast
      calc _ = (𝒟.lev * e : ℝ) * (T * T) := by ring
        _ ≤ (𝒟.lev * e : ℝ) * (l * u ^ 2 * (l * u ^ 2)) := by gcongr
        _ = _ := by ring)
  rw [← mul_assoc, ← hb, ← hQ] at E
  have := nonempty_residueVectorReps (K := K) (n := n) hN
  have c := tsum_of_norm_bounded ((wt_sum (ResidueVectorReps K n (𝒟.lev * e * T)) H.cnt μ0).mul_left (CB * u ^ (-(σ + C3)) * (Q * u ^ (4 * b))))
    (f := fun p => averagingPhase S 𝒟.χ (SymplecticTransfer.eA n K) T p.1 * tB 𝒟 uc _ T (Units.mk0 _ TK) g u p) fun p => by
      rw [norm_mul, show ‖averagingPhase S 𝒟.χ _ T p.1‖ = 1 from norm_semilocalChar 𝒟.ps _, one_mul]
      refine (hB _ T _ g u Λ d1 hN rfl hT hg (le_max_of_le_left hΛ) u0 p).trans
        (mul_le_mul_of_nonneg_right ((mul_le_mul (mul_le_mul_of_nonneg_left E (by positivity))
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_cellHeightFactor _ _ _) (neg_nonpos.2 H.hσ))
        (Real.rpow_nonneg (zero_le_one.trans (one_le_cellHeightFactor _ _ _)) _) (by positivity)).trans_eq (mul_one _))
        (mul_nonneg (by positivity) (μ0 _)))
  have t1 : (T : ℝ) ^ (-σ) ≤ u ^ (2 * -σ) := by
    rw [Real.rpow_mul u0.le, Real.rpow_two]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) T1.le (neg_nonpos.2 H.hσ)
  have h3 := H.h3
  have t2 : u ^ (σ + C3) * u ^ (4 * b) * u ^ (2 * -σ) ≤ u ^ (-2 : ℝ) := by
    rw [← Real.rpow_add u0, ← Real.rpow_add u0]; exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  have t3 : u ^ (-(σ + C3)) * u ^ (4 * b) ≤ u ^ (-2 : ℝ) := by
    rw [← Real.rpow_add u0]; exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add a c).trans ?_)
  calc _ ≤ CA * u ^ (σ + C3) * (Q * u ^ (4 * b)) * u ^ (2 * -σ) + _ := by gcongr
    _ = CA * Q * (u ^ (σ + C3) * u ^ (4 * b) * u ^ (2 * -σ)) + (CB * Q * ∑' γ : 𝒟.Rp, ht γ.1 ^ (-C1)) *
      (u ^ (-(σ + C3)) * u ^ (4 * b)) := by ring
    _ ≤ CA * Q * u ^ (-2 : ℝ) + (CB * Q * ∑' γ : 𝒟.Rp, ht γ.1 ^ (-C1)) * u ^ (-2 : ℝ) := by gcongr
    _ ≤ _ := by rw [← add_mul]; gcongr; exact le_max_right _ _
end UnitaryConverseTheorem.D
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.D
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (SIntegerRing₂ PrimeTo nrm rowsFrom)
section
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ} {𝒢 : SemilocalUnitaryGroup S n}
  {b0 b1 σ C3 κ : ℝ} {𝒟 : Data 𝒢 b0 b1 (σ + C3) κ} {C1 b3 Cu : ℝ} {uc : (Fin n → 𝓞 K) → RationalUnitaryGroup K n}
theorem nrm_dvd {D : 𝓞 K} (hD : D ≠ 0) : ∃ (a : ℕ) (q : 𝓞 K), a ≠ 0 ∧ (a : ℝ) = nrm D ∧ (a : K) = q * D := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {D}))
  refine ⟨_, q, fun e => ?_, (CellEstimates.nrm_eq_absNorm D).symm, by exact_mod_cast congrArg ((↑) : 𝓞 K → K) hq.symm⟩
  have := CellEstimates.nrm_pos hD
  rw [CellEstimates.nrm_eq_absNorm, e] at this; simp at this
theorem archimedeanSupNorm_neg {ι : Type} [Fintype ι] (x : ι → K) : nA (fun i => -x i) = nA x := by
  simp only [nA, map_neg, Prod.fst_neg]; exact norm_neg fun i => ((φK K (x i)).1 : ArchimedeanCompletionProduct K)
theorem sz_cont (CS : ℝ) : Continuous (SemilocalUnitaryGroup.sz (𝒢 := 𝒢) (C := CS)) :=
  (((continuous_groupNorm 𝒢).comp continuous_subtype_val.fst).add continuous_subtype_val.snd).add
    (continuous_subtype_val.snd.inv₀ fun p => p.2.2.ne')
theorem sz_le {CS Λ : ℝ} {p : 𝒢.Par CS} (h : SemilocalUnitaryGroup.sz p ≤ Λ) : 𝒢.nG p.1.1 ≤ Λ ∧ p.1.2 ≤ Λ ∧ p.1.2⁻¹ ≤ Λ := by
  have := 𝒢.one_le_groupNorm p.1.1
  have := p.2.2
  have := inv_pos.2 this
  unfold SemilocalUnitaryGroup.sz at h
  exact ⟨by linarith, by linarith, by linarith⟩
variable (H : Hy 𝒟 C1 b3 Cu uc)
include H
theorem Hy.cdata {N : ℕ} (hl : 𝒟.lev ∣ N) (hN : N ≠ 0) {z : K} (q : 𝓞 K) (hz : (N : K) = q * z) (k : ResidueVectorReps K n N) (γ) :
    ∃ (m : ℕ) (β : Fin n → K), 1 ≤ m ∧ (m : ℝ) ≤ hf ∅ (fB (γ * uc (cX k))) ∧ (∀ j, (m : K) ^ 2 * β j ∈ SIntegerRing₂ S) ∧
      ∀ x > 0, 𝒟.KB N γ x ≠ 0 → β = fun j => fv γ j / z := by
  obtain ⟨-, m, m1, m2, m3⟩ := tDen K ∅ _ (fB (γ * uc (cX k)))
  by_cases h : ∃ x > 0, 𝒟.KB N γ x ≠ 0
  swap
  · exact ⟨m, 0, m1, m2, fun j => by simp, fun x hx hk => (h ⟨x, hx, hk⟩).elim⟩
  obtain ⟨x, hx, hk⟩ := h
  obtain ⟨Cv, C', -, -, hF⟩ := 𝒟.fB.bd
  have z0 : z ≠ 0 := right_ne_zero_of_mul (hz ▸ Nat.cast_ne_zero.2 hN)
  refine ⟨m, _, m1, m2, fun j => mem_sIntegers_iff.2 fun v hv => ?_, fun _ _ _ => rfl⟩
  obtain ⟨y, y1, y2⟩ := ((hF N hl hN γ x hx hk).1 ⟨v, hv⟩).1
  have a := cell_f v y y1 y2 m (B := 1) (fun p => by
    rw [fB_eq_sum_fB_mul (H.cell (cX k) γ).2.1, Finset.mul_sum, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [← mul_assoc, map_mul, norm_mul]
    exact mul_le_one₀ (mem_sIntegers_iff.1 (m3 _) v (by simp)) (norm_nonneg _) (int_le ((H.gd N hN k).1 _ _).2 v)) j
  rw [mul_one, hz, map_mul (toV v) (q : K), norm_mul] at a
  rw [show (m : K) ^ 2 * (fv γ j / z) = m * (m * fv γ j / z) by ring, map_mul, norm_mul, map_div₀, norm_div]
  refine mul_le_one₀ (norm_toV_natCast_le_one v m) (by positivity) (div_le_one_of_le₀ (a.trans ?_) (norm_nonneg _))
  exact mul_le_of_le_one_left (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one q)
theorem Hy.supp (CS : ℝ) : ∃ i₀ : ℕ, ∀ r (p : 𝒢.Par CS), 𝒟.c r p.1.1 p.1.2 ≠ 0 → (emb S r).2 ∈ CellEstimates.Omega S n i₀ := by
  obtain ⟨C, hC⟩ := H.exists_bound_norm_entry_of_ne_zero CS
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt C (one_lt_two (α := ℝ))
  refine ⟨i, fun r p h j v => ?_⟩
  rw [H.c_eq] at h
  obtain ⟨a, ha⟩ : ∃ a : 𝒟.Rep r, 𝒟.tm p.1.1 p.1.2 a ≠ 0 := by
    by_contra e; exact h (by simp [not_exists_not.1 e])
  have := hC a _ p.2.1 (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))) v v.2 j
  rw [show ea a.1 = r from (𝒟.hRep r).1 a a.2] at this
  refine this.trans (hi.le.trans (pow_le_pow_left₀ zero_le_two ?_ _))
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.1
theorem Hy.cells (CS : ℝ) (i₀ : ℕ) : ∃ C, Cells S n 𝒟.χ (SemilocalUnitaryGroup.sz (C := CS)) (fun r p => 𝒟.c r p.1.1 p.1.2) i₀ σ
    (4 * bb (ee K n) b0 b3 C3) C (ee K n * (σ + C3) + (σ + C3) + b3 + (σ + C3)) := by
  obtain ⟨e, CA, e0, A0, hA⟩ := H.core CS (∑ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ i₀)
  obtain ⟨CB, B0, hB⟩ := H.tB_le_EE_mul_rpow CS
  obtain ⟨l, l1, hl⟩ := ex_T S
  have μ0 : ∀ γ : 𝒟.Rp, 0 ≤ ht γ.1 ^ (-C1) := fun γ => (Real.rpow_pos_of_pos (ht_pos _) _).le
  have s0 : 0 ≤ ∑' γ : 𝒟.Rp, ht γ.1 ^ (-C1) := tsum_nonneg μ0
  set b := bb (ee K n) b0 b3 C3 with hb
  set Q := ((𝒟.lev * e : ℝ) * l ^ 2) ^ b with hQ
  set M := ee K n * (σ + C3) + (σ + C3) + b3 with hM
  have Q0 : 0 ≤ Q := by positivity
  have ς0 := add_nonneg H.hσ H.h3
  have c1 : 0 ≤ CA * Q := by positivity
  have c2 : 0 ≤ CB * Q * ∑' γ : 𝒟.Rp, ht γ.1 ^ (-C1) := by positivity
  refine ⟨1 + CA * Q + CB * Q * ∑' γ : 𝒟.Rp, ht γ.1 ^ (-C1), fun D ν hD hν hle => ?_⟩
  have X1 := CellEstimates.one_le_nrm hD.1
  obtain ⟨T, hT, T1, T2⟩ := hl _ X1
  obtain ⟨a, qa, a0, a1, a2⟩ := nrm_dvd hD.1
  obtain ⟨a', qb, a0', a1', a2'⟩ := nrm_dvd hν.1
  have T0 : T ≠ 0 := by have := one_le_T hT; omega
  have TK : (T : K) ≠ 0 := Nat.cast_ne_zero.2 T0
  have DK := hD.coe_ne_zero
  have νK := hν.coe_ne_zero
  obtain ⟨N, hN'⟩ : ∃ N, N = 𝒟.lev * e * T * a * a' := ⟨_, rfl⟩
  have hN : N ≠ 0 := by have := 𝒟.lev_ne; rw [hN']; positivity
  have d1 : 𝒟.lev ∣ N := ⟨e * T * a * a', by rw [hN']; ring⟩
  have hz : (N : K) = ((𝒟.lev * e * qa * qb : 𝓞 K) : K) * (D * T * ν) := by
    rw [hN']; push_cast; rw [a2, a2']; simp only [RingOfIntegers.coe_eq_algebraMap]; ring
  have E : ∀ Λ, 0 ≤ Λ → MonomialBoundFactor (ee K n) (σ + C3) b0 b3 C3 Λ N T ≤ Λ ^ M * (Q * nrm D ^ (4 * b)) := fun Λ Λ0 =>
    monomialBoundFactor_le Λ0 (by positivity) H.bb0 (by positivity) (by positivity) (by
      rw [hN']; push_cast; rw [a1, a1']
      have := CellEstimates.nrm_nonneg ν
      calc _ = (𝒟.lev * e : ℝ) * (T * T * nrm D * nrm ν) := by ring
        _ ≤ (𝒟.lev * e : ℝ) * (l * nrm D * (l * nrm D) * nrm D * nrm D) := by gcongr
        _ = _ := by ring)
  choose m β m1 m2 m3 m4 using fun p : ResidueVectorReps K n N × 𝒟.Rp => H.cdata d1 hN _ hz p.1 p.2.1
  have := nonempty_residueVectorReps (K := K) (n := n) hN
  have W := (wt_sum (ResidueVectorReps K n N) H.cnt μ0).mul_left (CB * Q)
  refine ⟨ResidueVectorReps K n N × 𝒟.Rp, _, fun p => hf ∅ (fB (p.2.1 * uc (cX p.1))),
    fun p x => tB 𝒟 uc N T (Units.mk0 _ TK) x.1.1 x.1.2 p, fun p j => -(fv (p.2.1 * uc (cX p.1)) j / T), β, m,
    fun p => mul_nonneg (by positivity) (mul_nonneg (by positivity) (μ0 _)), W.summable, by rw [W.tsum_eq]; linarith,
    fun p => ?_, fun p => ?_, fun Λ x Λ2 hx p => ?_, fun Λ x Λ2 hx ζ hζ => ?_⟩
  · refine continuous_const.mul (continuous_const.mul (.mul (𝒟.hB.cont.comp (by unfold gg; fun_prop)) ?_))
    exact (𝒟.fB.cont N _).comp_continuous (by fun_prop) fun x => div_pos x.2.2 (by positivity)
  · have h1 := (tDen K ∅ _ (fB (p.2.1 * uc (cX p.1)))).1
    have h2 := le_mul_of_one_le_left (zero_le_one.trans h1)
      (by linarith : 1 ≤ 1 + CA * Q + CB * Q * ∑' γ : 𝒟.Rp, ht γ.1 ^ (-C1))
    refine ⟨h1, m1 p, (m2 p).trans h2, m3 p, fun j v hv => le_trans ?_ h2⟩
    rw [map_neg, norm_neg, map_div₀, norm_div, norm_natCast_eq_one_of_primeTo hT hv, div_one]
    exact le_hf (fB (p.2.1 * uc (cX p.1))) v (j, mid n)
  · obtain ⟨g1, g2, g3⟩ := sz_le hx
    have u0 := x.2.2
    have Λ0 : 0 < Λ := by linarith
    have D0 := zero_le_one.trans (one_le_cellHeightFactor (uc := uc) T p.1 p.2.1)
    have := μ0 p.2
    have t1 : x.1.2 ^ (-(σ + C3)) ≤ Λ ^ (σ + C3) := by
      rw [Real.rpow_neg u0.le, ← Real.inv_rpow u0.le]; gcongr
    refine (hB N T _ _ _ Λ d1 hN rfl hT x.2.1 g1 u0 p).trans ?_
    rw [archimedeanSupNorm_neg, Real.rpow_add Λ0 M]
    calc _ ≤ CB * Λ ^ (σ + C3) * (Λ ^ M * (Q * nrm D ^ (4 * b))) * CellHeightFactor uc T p.1 p.2.1 ^ (-σ) *
          ((Fintype.card (ResidueVectorReps K n N) : ℝ)⁻¹ * ht p.2.1 ^ (-C1)) := by
          have := EE_pos_of_one_le (e := ee K n) (ς := σ + C3) (b0 := b0) (b3 := b3) (C3 := C3) (by linarith : 1 ≤ Λ) hN (one_le_T hT)
          gcongr; exact E Λ Λ0.le
      _ = _ := by unfold CellHeightFactor; ring
  · obtain ⟨g1, g2, g3⟩ := sz_le hx
    have u0 := x.2.2
    have Λ0 : 0 < Λ := by linarith
    have := hA N T (Units.mk0 _ TK) _ _ Λ (fun j => (ζ j : K) / D) d1 ⟨𝒟.lev * T * a * a', by rw [hN']; ring⟩ hN rfl hT x.2.1
      g1 u0 hζ.1 (fun v hv i => (hζ.2 i ⟨v, hv⟩).trans (Finset.single_le_sum
        (f := fun v : Pl K => (Ideal.absNorm v.asIdeal : ℝ) ^ i₀) (fun _ _ => by positivity) hv)) fun i => by
      rw [hz, mul_assoc, show (D : K) * T * ν * ((ζ i : K) / D / T) = ν * ζ i by field_simp]
      exact mul_mem (CellEstimates.coe_ringOfIntegers_mem_sIntegerRing _) (mul_mem (CellEstimates.coe_ringOfIntegers_mem_sIntegerRing _) (ζ i).2)
    rw [tsum_congr (g := fun p => averagingPhase S 𝒟.χ (fun j => (ζ j : K) / D) T p.1 * tB 𝒟 uc N T (Units.mk0 _ TK) x.1.1 x.1.2 p)
      fun p => ?_]
    · refine this.trans ?_
      have t1 : (T : ℝ) ^ (-σ) ≤ nrm D ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by linarith) T1.le (neg_nonpos.2 H.hσ)
      have := EE_pos_of_one_le (e := ee K n) (ς := σ + C3) (b0 := b0) (b3 := b3) (C3 := C3) (by linarith : 1 ≤ Λ) hN (one_le_T hT)
      rw [Real.rpow_add Λ0 M, sub_eq_add_neg, Real.rpow_add (by linarith) (4 * b)]
      calc _ ≤ CA * Λ ^ (σ + C3) * (Λ ^ M * (Q * nrm D ^ (4 * b))) * nrm D ^ (-σ) := by gcongr; exact E Λ Λ0.le
        _ = CA * Q * (Λ ^ M * Λ ^ (σ + C3)) * (nrm D ^ (4 * b) * nrm D ^ (-σ)) := by ring
        _ ≤ _ := by gcongr; linarith
    by_cases h : 𝒟.KB N p.2 (x.1.2 / (T : ℝ) ^ ee K n) = 0
    · simp only [tB, SecondKernelTerm, h, mul_zero]
    have x0 : 0 < x.1.2 / (T : ℝ) ^ ee K n := by positivity
    rw [m4 p _ x0 h, ← Cell.semilocalAddCharRational_add]
    refine congrArg (semilocalAddCharRational S 𝒟.χ · * _) ?_
    simp only [(H.cell _ _).2.2 (𝒟.trans N d1 hN _ _ x0 h), dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by field_simp; ring
end
theorem exists_averaging_hypotheses (h4 : TCount) (h5 : PointwiseSeriesTermBound) (h6 : UniformCellHeightBound) (h7 : UnipotentCellAlgebra) (n d : ℕ) (b0 b1 : ℝ) (hn : 1 ≤ n) (h0 : 0 ≤ b0)
    (h1 : 0 ≤ b1) : ∃ C1 C3 b3 : ℝ, 0 ≤ C3 ∧ 0 ≤ b3 ∧ ∀ σ ≥ 0, ∃ κ0, ∀ κ ≥ κ0, ForAllCMSemilocal n d fun _ _ _ _ _ 𝒢 =>
      ∀ 𝒟 : Data 𝒢 b0 b1 (σ + C3) κ, ∃ Cu uc, Hy 𝒟 C1 b3 Cu uc := by
  obtain ⟨C1, c1, hc⟩ := h4 n d
  obtain ⟨C3, b3, c3, hb, hs⟩ := h5 n d b1 C1 hn h1 c1
  refine ⟨C1, C3, b3, c3, hb, fun σ hσ => ⟨2 * n * (σ + C3) + C1 * n + (σ + C3), fun κ hκ K _ _ _ S 𝒢 hd 𝒟 => ?_⟩⟩
  have st := hs (σ + C3) (by linarith) (σ + C3) (by linarith) κ hκ K S 𝒢 hd
  simp only [add_sub_cancel_right] at st
  obtain ⟨⟨uc, C, hu⟩, a1, -, -, a2⟩ := h7 K n 𝒢.mm hn 𝒢.isM
  obtain ⟨CX, x0, hX⟩ := exists_nA_cX_le_mul K n
  refine ⟨1 + |C| * (1 + CX) ^ 2, uc, hn, h0, hσ, c3, hb, le_add_of_nonneg_right (by positivity),
    st _ _ _ _ _ 𝒟.hA 𝒟.fA, st _ _ _ _ _ 𝒟.hB 𝒟.fB, fun CS => ?_, hc K hd _ 𝒟.hRp, fun N hN k => ⟨(hu _).2.1, fun a b => ?_⟩,
    fun c => (hu c).2.2.2.1, fun c => (hu c).2.2.2.2, a1, a2⟩
  · obtain ⟨c, c0, h⟩ := h6 n d hn K S 𝒢 hd CS
    subst hd
    refine ⟨c, c0, fun γ T t g e1 e2 e3 => ?_⟩
    obtain ⟨p1, p2, p3, p4⟩ := h γ T t g e1 e2 e3
    refine ⟨p1, by rwa [Real.rpow_natCast], ?_, fun a => ⟨(p4 a).1, (p4 a).2.1⟩⟩
    rwa [show (T : ℝ) ^ ee K n = T ^ (n * Module.finrank ℚ K) by rw [← Real.rpow_natCast]; push_cast; rfl]
  · have N1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have := nA_vector_nonneg fun i => (cX k i : K)
    have : C * (1 + nA fun i => (cX k i : K)) ^ 2 ≤ (1 + |C| * (1 + CX) ^ 2) * N ^ 2 :=
      calc _ ≤ |C| * ((1 + CX) * N) ^ 2 := by gcongr; exacts [le_abs_self _, by linarith [hX N k]]
        _ ≤ _ := by nlinarith
    exact ⟨(le_archimedeanSupNorm _ b).trans (((hu _).2.2.1 a a).1.trans this), (le_archimedeanSupNorm _ b).trans (((hu _).2.2.1 a a).2.trans this)⟩
end UnitaryConverseTheorem.D
namespace UnitaryConverseTheorem
open D in
theorem tAsm4 : ConvergenceBoundFromCells := fun h1 h2 _ h4 h5 h6 h7 => by
  refine ⟨fun n d n0 b0 b1 hn h0 hb1 => ?_, fun n d b0 b1 hn h0 hb1 => ?_⟩ <;>
    obtain ⟨C1, C3, b3, c3, hb, h⟩ := exists_averaging_hypotheses h4 h5 h6 h7 n d b0 b1 hn h0 hb1
  · obtain ⟨k₀, ς₁, hs⟩ := h1 n d n0 (4 * bb (n * d) b0 b3 C3) hn (by unfold bb; positivity)
    refine ⟨C3 + 2 * k₀ + d * |ς₁|, fun ς hς => ?_⟩
    obtain ⟨σ, rfl⟩ : ∃ σ, ς = σ + C3 := ⟨ς - C3, by ring⟩
    have a1 : (0 : ℝ) ≤ d * |ς₁| := by positivity
    have a2 : (0 : ℝ) ≤ k₀ := by positivity
    have σ0 : 0 ≤ σ := by linarith
    obtain ⟨κ0, hκ⟩ := h σ σ0
    refine ⟨κ0, n * d * (σ + C3) + (σ + C3) + b3 + (σ + C3), fun κ e K _ _ _ S 𝒢 hd hS 𝒟 => ?_⟩
    obtain ⟨Cu, uc, H⟩ := hκ κ e K S 𝒢 hd 𝒟
    refine ⟨fun CS => ?_, fun r u hu => H.luc r hu⟩
    subst hd
    have d0 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    obtain ⟨C₀, hC⟩ := hs (σ / Module.finrank ℚ K) ((le_abs_self _).trans ((le_div_iff₀' d0).2 (by linarith))) _
      (by positivity : 0 ≤ n * Module.finrank ℚ K * (σ + C3) + (σ + C3) + b3 + (σ + C3)) K S rfl hS
    obtain ⟨i₀, hi⟩ := H.supp CS
    obtain ⟨C, hc⟩ := H.cells CS i₀
    obtain ⟨C₂, C₃, C', p1, p2⟩ := h2 K S n _ _ _ _ i₀ k₀ _ _ _ _ C₀ 𝒟.ps 𝒟.triv (sz_cont CS) (by linarith) (by positivity) hc
    exact hC _ _ _ _ _ _ _ (sz_cont CS) (fun p => zero_le_one.trans ((𝒢.one_le_groupNorm _).trans (sz_le le_rfl).1)) p1 hi p2
  · refine ⟨4 * bb (n * d) b0 b3 C3 + 2 * C3 + 2, fun ς hς => ?_⟩
    obtain ⟨σ, rfl⟩ : ∃ σ, ς = σ + C3 := ⟨ς - C3, by ring⟩
    have : 0 ≤ bb (n * d) b0 b3 C3 := by unfold bb; positivity
    obtain ⟨κ0, hκ⟩ := h σ (by linarith)
    refine ⟨κ0, fun κ e K _ _ _ S 𝒢 hd 𝒟 g => ?_⟩
    obtain ⟨Cu, uc, H⟩ := hκ κ e K S 𝒢 hd 𝒟
    subst hd
    exact H.l56 (by linarith) g
end UnitaryConverseTheorem
end
end
section
namespace UnitaryConverseTheorem
theorem sec4 : UnitarySeriesConvergenceBound := (tAsm4 tStep tCells tDen tCount tStar t41 tAlg).1
theorem lem56 : Lem56 := (tAsm4 tStep tCells tDen tCount tStar t41 tAlg).2
theorem lemU : SeriesMajorantOnStrip := tAsmU tCount tStar t41 tAlg
theorem thmPk : MainTheoremFromIdentity := tPk sec4 sec5
theorem nonvanishingFromIdentity_holds : NonvanishingFromIdentity := tNv lem56 lemU whittakerCoefficientFormula_holds
end UnitaryConverseTheorem
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace LocalCongruenceSections
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryIndex EvenUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH nH uX uG mkU Skew V Ov SemilocalCompletion evO cO cL cP chosenPlaceAbove₂ OddUnitaryIntegralPoints EvenUnitaryIntegralPoints PrincipalCongruenceOddUnitary SemilocalIntegralGL gw LocalOddUnitary LocalEvenUnitary LocalSiegelLevi abA tA semilocalVectorHaarMeasure semilocalAddChar₂ sectionExtendByZero sectionWhittakerIntegral)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {v : V E} {n : ℕ}

theorem localMatrixAt_eq_map (w : Ov v) (g : LocalOddUnitary n v) : mW w g = (rG g).val.map (evO w) := Matrix.ext fun _ _ => rfl
theorem uX_mem_NG₂ (x : Fin n → SemilocalCompletion v) : uX x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) := by rw [unipotentSection_eq]; exact UnitaryLift.oddUnipotent_mem_NG _ _ _
theorem decomp (hI : UnitaryLift.IwasawaProperties n v) {g : LocalOddUnitary n v} {x : Fin n → SemilocalCompletion v} {h : LocalEvenUnitary n v} {N : ℕ}
    (hk : (UnitaryLift.emb h)⁻¹ * (uX x * g) ∈ PrincipalCongruenceOddUnitary n v N) :
    ∃ ν ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∃ μ : UnitaryLift.LocalCocharacter n v, ∃ kk ∈ OddUnitaryIntegralPoints n v, g = ν * mG (tA μ) * kk := by
  obtain ⟨a', b', κ, hκ, e0⟩ := hI.2.1 h
  obtain ⟨u, μ, k0, hk0, hu, e1⟩ := hI.1 a'
  set b4 := UnitaryLift.skC (tA μ).val (UnitaryLift.skC k0.val b')
  have eh : h = (mH u * nH b4) * mH (tA μ) * (mH k0 * κ) := by
    rw [e0, e1]
    calc mH (u * tA μ * k0) * nH b' * κ = mH u * mH (tA μ) * (mH k0 * nH b') * κ := by
          simp only [map_mul, mul_assoc]
      _ = mH u * (mH (tA μ) * nH (UnitaryLift.skC k0.val b')) * (mH k0 * κ) := by rw [UnitaryLift.evenLevi_mul_evenUnipotent]; group
      _ = _ := by rw [UnitaryLift.evenLevi_mul_evenUnipotent]; group; rfl
  have eh' : UnitaryLift.emb h = UnitaryLift.emb (mH u * nH b4) * mG (tA μ) * UnitaryLift.emb (mH k0 * κ) := by
    rw [eh]; simp only [map_mul]
  set k := (UnitaryLift.emb h)⁻¹ * (uX x * g) with hkdef
  have eg : g = (uX x)⁻¹ * UnitaryLift.emb h * k := by rw [hkdef]; group
  refine ⟨(uX x)⁻¹ * UnitaryLift.emb (mH u * nH b4), mul_mem (inv_mem (uX_mem_NG₂ x))
    (UnitaryLift.emb_mem_oddUnitaryBorelRadical_iff.2 (UnitaryLift.mem_evenUnitaryBorelRadical_iff.2 ⟨u, b4, hu, rfl⟩)), μ, UnitaryLift.emb (mH k0 * κ) * ((UnitaryLift.emb h)⁻¹ * (uX x * g)),
    mul_mem (UnitaryLift.emb_mem_oddUnitaryIntegralPoints_iff.2 (mul_mem (UnitaryLift.evenLevi_mem_evenIntegralSubgroup_iff.2 hk0) hκ)) (congruence_KN_le_KG N hk), ?_⟩
  rw [eg, eh']; group
theorem integral_of_mem_integralPoints {k : LocalOddUnitary n v} (hk : k ∈ OddUnitaryIntegralPoints n v) : IsIntegralWithInverse k := fun a b =>
  ⟨(norm_le_iff_forall_norm_evO_le zero_le_one).2 fun w => (mem_integralPoints_iff.1 hk w a b).1, (norm_le_iff_forall_norm_evO_le zero_le_one).2 fun w => (mem_integralPoints_iff.1 hk w a b).2⟩
theorem F0 {g : LocalOddUnitary n v} {x : Fin n → SemilocalCompletion v} {h : LocalEvenUnitary n v} {N : ℕ}
    (hk : (UnitaryLift.emb h)⁻¹ * (uX x * g) ∈ PrincipalCongruenceOddUnitary n v N) (w : Ov v) :
    ∃ y : Fin (2 * n + 1) → Fv E w.1, ‖y - Pi.single (mid n) 1‖ ≤ ‖(N : Fv E w.1)‖ ∧
      ∀ i : Fin (2 * n + 1), n ≤ i.1 → (mW w g *ᵥ y) i = if i = mid n then 1 else 0 := by
  set k := (UnitaryLift.emb h)⁻¹ * (uX x * g)
  have hki : k⁻¹ ∈ PrincipalCongruenceOddUnitary n v N := inv_mem hk
  refine ⟨fun i => evO w (mat k⁻¹ ((ixE n).symm i) (.inr ())), ?_, fun i hi => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have e : (Pi.single (mid n) 1 : Fin (2 * n + 1) → Fv E w.1) i =
        evO w ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) ((ixE n).symm i) (.inr ())) := by
      by_cases hi : i = mid n
      · subst hi
        have : (ixE n).symm (mid n) = .inr () := by rw [Equiv.symm_apply_eq, index_inr_eq_mid]
        rw [this, one_apply_eq, map_one, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hi, one_apply_ne, map_zero]
        intro e; apply hi; rw [← Equiv.apply_symm_apply (ixE n) i, e]; rfl
    rw [Pi.sub_apply, e, ← map_sub, ← Matrix.sub_apply]
    exact (mem_congruenceSubgroup_iff₅.1 hki).2 _ _ w
  · have eg : g = (uX x)⁻¹ * UnitaryLift.emb h * k := by simp [k]
    have e1 : (mW w g *ᵥ fun i => evO w (mat k⁻¹ ((ixE n).symm i) (.inr ()))) i =
        evO w ((mat g * mat k⁻¹) ((ixE n).symm i) (.inr ())) := by
      rw [mulVec, dotProduct, mul_apply, map_sum]
      refine (Fintype.sum_equiv (ixE n).symm _ _ fun j => ?_)
      rw [map_mul]; rfl
    rw [e1, ← mat_mul, eg, mul_inv_cancel_right, show (uX x)⁻¹ = uX (-x) from inv_eq_of_mul_eq_one_right (uX_mul_uX_neg x),
      mat_mul, mat_emb]
    rcases hj : (ixE n).symm i with ((j | j) | u)
    · have : (ixE n (.inl (.inl j))).1 = i.1 := by rw [← hj, Equiv.apply_symm_apply]
      simp at this; omega
    · have : (ixE n (.inl (.inr j))).1 = i.1 := by rw [← hj, Equiv.apply_symm_apply]
      have hm : i ≠ mid n := fun e => by
        rw [e] at this; simp [mid] at this; omega
      simp [hm, mat_unipotentSection, mul_apply, Fintype.sum_sum_type, one_apply]
    · have hm : i = mid n := by rw [← Equiv.apply_symm_apply (ixE n) i, hj]; rfl
      simp [hm, mat_unipotentSection, mul_apply, Fintype.sum_sum_type, one_apply]

theorem exists_uX_eq_emb_nH_mul_uG {θ : SemilocalCompletion v} (hθ : θ + star θ = 1) (x : Fin n → SemilocalCompletion v) :
    ∃ c : Skew n (SemilocalCompletion v), ∃ hb, uX x = UnitaryLift.emb (nH c) * uG x (-(θ • vecMulVec (star x) x)) hb := by
  have hM : (vecMulVec (star x) x)ᴴ = vecMulVec (star x) x := by ext i j; simp [vecMulVec_apply, mul_comm]
  have hb : -(θ • vecMulVec (star x) x) + (-(θ • vecMulVec (star x) x))ᴴ = -vecMulVec (star x) x := by
    rw [conjTranspose_neg, conjTranspose_smul, hM, ← neg_add, ← add_smul, hθ, one_smul]
  have hc : (-(⅟(2 : SemilocalCompletion v) • vecMulVec (star x) x) + θ • vecMulVec (star x) x) ∈ skewAdjoint (Matrix (Fin n) (Fin n) (SemilocalCompletion v)) := by
    show (-(⅟(2 : SemilocalCompletion v) • vecMulVec (star x) x) + θ • vecMulVec (star x) x)ᴴ = -(-(⅟(2 : SemilocalCompletion v) • vecMulVec (star x) x) + θ • vecMulVec (star x) x)
    rw [conjTranspose_add, conjTranspose_neg, conjTranspose_smul, conjTranspose_smul, hM, star_half]
    have e : star θ = 1 - θ := by rw [← hθ]; ring
    rw [e]
    have := invOf_two_add_invOf_two (R := SemilocalCompletion v)
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, one_mul]
    linear_combination (-(vecMulVec (star x) x i j)) * this
  refine ⟨⟨_, hc⟩, hb, ?_⟩
  rw [emb_siegelUnipotent, unipotentElement_mul, unipotentSection_eq]
  refine Subtype.ext (Units.ext ?_)
  change mat (uG _ _ _) = mat (uG _ _ _)
  rw [mat_unipotentElement, mat_unipotentElement, zero_add]
  congr 2
  ext i j
  simp [vecMulVec_apply]
theorem extension_eq_zero_or_eq_of_mem_integralPoints {χ : UnitaryLift.Psi v} {s : ℂ} {f : LocalEvenUnitary n v → UnitaryLift.FnL n v} {N : ℕ} (F : Facts χ s f N)
    {Z : LocalOddUnitary n v} (hZ : Z ∈ OddUnitaryIntegralPoints n v) : sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f Z = 0 ∨ ∃ κ ∈ EvenUnitaryIntegralPoints n v, sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f Z = f κ := by
  by_cases h : ∃ x, (UnitaryLift.emb x)⁻¹ * Z ∈ PrincipalCongruenceOddUnitary n v N
  · obtain ⟨x, hx⟩ := h
    refine Or.inr ⟨x, UnitaryLift.emb_mem_oddUnitaryIntegralPoints_iff.1 ?_, ?_⟩
    · have : UnitaryLift.emb x = Z * ((UnitaryLift.emb x)⁻¹ * Z)⁻¹ := by group
      rw [this]; exact mul_mem hZ (inv_mem (congruence_KN_le_KG N hx))
    · have := F.val x _ hx; rwa [mul_inv_cancel_left] at this
  · exact Or.inl (F.zero Z h)
theorem int_val {χ : UnitaryLift.Psi v} {s : ℂ} {f : LocalEvenUnitary n v → UnitaryLift.FnL n v} {N : ℕ} (F : Facts χ s f N)
    (hs : UnitaryLift.IsSec ⊤ s f) {θ : SemilocalCompletion v} (hθ1 : ‖θ‖ ≤ 1) (hθ : θ + star θ = 1) {kk : LocalOddUnitary n v} (hkk : kk ∈ OddUnitaryIntegralPoints n v)
    (x : Fin n → SemilocalCompletion v) :
    sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (uX x * kk) = 0 ∨ ∃ κ ∈ EvenUnitaryIntegralPoints n v, sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (uX x * kk) = f κ := by
  by_cases hx : ∃ h, (UnitaryLift.emb h)⁻¹ * (uX x * kk) ∈ PrincipalCongruenceOddUnitary n v N
  · obtain ⟨h, hh⟩ := hx
    have hx1 : ‖x‖ ≤ 1 := (vec_le zero_le_one).2 fun i w => norm_le_of_inv_emb_mul_uX_mul_mem_KN hh w (fun a b => (mem_integralPoints_iff.1 hkk w a b).2) i
    obtain ⟨c, hb, e⟩ := exists_uX_eq_emb_nH_mul_uG hθ x
    have hK : uG x _ hb ∈ OddUnitaryIntegralPoints n v := UnitaryLift.oddUnipotent_mem_oddIntegralSubgroup_iff.2 ⟨hx1, fun i j => by
      rw [Matrix.neg_apply, norm_neg, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_one₀ hθ1 (norm_nonneg _) ((norm_mul_le _ _).trans ?_)
      have h1 := norm_le_pi_norm x i
      have h2 := norm_le_pi_norm x j
      rw [Pi.star_apply, norm_star]
      exact mul_le_one₀ (h1.trans hx1) (norm_nonneg _) (h2.trans hx1)⟩
    rw [e, mul_assoc, extension_siegelUnipotent_mul F hs]
    exact extension_eq_zero_or_eq_of_mem_integralPoints F (mul_mem hK hkk)
  · exact Or.inl (F.zero _ hx)

end LocalCongruenceSections
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace LocalCongruenceSections
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryIndex EvenUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH nH uX uG mkU Skew V Ov SemilocalCompletion evO cO cL cP chosenPlaceAbove₂ OddUnitaryIntegralPoints EvenUnitaryIntegralPoints PrincipalCongruenceOddUnitary SemilocalIntegralGL gw LocalOddUnitary LocalEvenUnitary LocalSiegelLevi abA tA semilocalVectorHaarMeasure semilocalAddChar₂ sectionExtendByZero sectionWhittakerIntegral)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {v : V E} {n : ℕ}

theorem cond_bd (w : Ov v) {ψ : AddChar (Fv E w.1) Circle} {c : ℤ} {x0 : Fv E w.1} (hx0 : ‖x0‖ ≤ SymplecticTransfer.qv w.1 ^ (c + 1))
    (hψ : ψ x0 ≠ 1) {a : Fv E w.1} (h : ∀ z : Fv E w.1, ‖z‖ ≤ 1 → ψ (a * z) = 1) : ‖a‖ ≤ SymplecticTransfer.qv w.1 ^ c := by
  by_contra hlt
  push Not at hlt
  have ha : a ≠ 0 := by rintro rfl; simp at hlt; exact absurd hlt (not_lt.2 (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _).le)
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow ha
  have q1 := SymplecticTransfer.one_lt_residueCard₇ w.1
  have hkc : c + 1 ≤ k := by
    rw [hk] at hlt
    have := (zpow_lt_zpow_iff_right₀ q1).1 hlt
    omega
  apply hψ
  have e : x0 = a * (x0 / a) := by field_simp
  rw [e]
  refine h _ ?_
  rw [norm_div, hk, div_le_one (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _)]
  exact hx0.trans (zpow_le_zpow_right₀ q1.le hkc)
variable {χ : UnitaryLift.Psi v}
theorem cond_int {Φ : (Fin n → SemilocalCompletion v) → ℂ} {y0 : Fin n → SemilocalCompletion v} {B : Set (Fin n → SemilocalCompletion v)}
    (hΦ : ∀ x, ∀ y ∈ B, Φ (x + y) = Φ x) (hI : ∫ x, Φ x * semilocalAddChar₂ χ (y0 ⬝ᵥ star x) ∂semilocalVectorHaarMeasure n v ≠ 0) :
    ∀ y ∈ B, semilocalAddChar₂ χ (y0 ⬝ᵥ star y) = 1 := by
  intro y hy
  have e1 := integral_add_right_eq_self (μ := semilocalVectorHaarMeasure n v) (fun x => Φ x * semilocalAddChar₂ χ (y0 ⬝ᵥ star x)) y
  simp only [hΦ _ y hy, star_add, dotProduct_add, UnitaryLift.semilocalAddChar_add₂] at e1
  have e2 : ∫ x, Φ x * (semilocalAddChar₂ χ (y0 ⬝ᵥ star x) * semilocalAddChar₂ χ (y0 ⬝ᵥ star y)) ∂semilocalVectorHaarMeasure n v =
      (∫ x, Φ x * semilocalAddChar₂ χ (y0 ⬝ᵥ star x) ∂semilocalVectorHaarMeasure n v) * semilocalAddChar₂ χ (y0 ⬝ᵥ star y) := by
    rw [← integral_mul_const]; congr 1; funext x; ring
  rw [e2] at e1
  have := mul_left_cancel₀ hI (e1.trans (mul_one _).symm)
  exact this
theorem chain {μ : Fin n → ℤ} {c : ℤ} (hμ : ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j - c ≤ μ i) (hn : 1 ≤ n) (i : Fin n) :
    μ ⟨n - 1, by omega⟩ ≤ μ i + |c| * n := by
  have key : ∀ k : ℕ, ∀ i : Fin n, i.1 + k = n - 1 → μ ⟨n - 1, by omega⟩ ≤ μ i + |c| * k := by
    intro k
    induction k with
    | zero => intro i hi; simp only [add_zero] at hi; simp [show i = ⟨n - 1, by omega⟩ from Fin.ext hi]
    | succ k ih =>
      intro i hi
      have := ih ⟨i.1 + 1, by omega⟩ (by simp; omega)
      have h2 := hμ i ⟨i.1 + 1, by omega⟩ rfl
      have : c ≤ |c| := le_abs_self c
      push_cast
      nlinarith
  have := key (n - 1 - i.1) i (by omega)
  have h3 : ((n - 1 - i.1 : ℕ) : ℤ) ≤ n := by omega
  nlinarith [abs_nonneg c]
theorem one_add_pow_le_residueCard_rpow (v : Pl E) (hn : 1 ≤ n) (m : ℕ) : |(1 : ℝ)| * (1 + m : ℝ) ^ (n * (n - 1)) ≤
    1 * SymplecticTransfer.qv v ^ (((n : ℝ) ^ 2 - (n - 1) / 2) * m) := by
  have h1 : (1 + m : ℝ) ≤ SymplecticTransfer.qv v ^ m := by
    refine le_trans ?_ (pow_le_pow_left₀ zero_le_two (SymplecticTransfer.two_le_residueCard₃ v) m)
    have : 1 + m ≤ 2 ^ m := by rw [add_comm]; exact Nat.lt_two_pow_self
    exact_mod_cast this
  rw [abs_one, one_mul, one_mul]
  refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
  rw [← pow_mul, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ v).le ?_
  rw [Nat.cast_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ m.cast_nonneg
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast [Nat.cast_sub hn]
  nlinarith

theorem extract {N : ℕ} (hn : 1 ≤ n) (μ : UnitaryLift.LocalCocharacter n v)
    (h : ∀ y ∈ normBox (fun w => ‖(N : Fv E w.1)‖), semilocalAddChar₂ χ ((SymplecticTransfer.eA n _ ᵥ* (tA μ).val) ⬝ᵥ star y) = 1)
    (w : Ov v) (z : Fv E w.1) (hz : ‖z‖ ≤ 1) :
    χ w (evO w (UnitaryLift.tU μ ⟨n - 1, by omega⟩).val * ((N : Fv E w.1) * z)) = 1 := by
  classical
  set i0 : Fin n := ⟨n - 1, by omega⟩
  let ζ : SemilocalCompletion v := Pi.single (M := fun w : Ov v => Fv E w.1) w ((N : Fv E w.1) * z)
  let y : Fin n → SemilocalCompletion v := Pi.single i0 (star ζ)
  have hy : y ∈ normBox (fun w => ‖(N : Fv E w.1)‖) := by
    intro i w'
    by_cases hi : i = i0
    · subst hi
      simp only [y, Pi.single_eq_same]
      rw [norm_evO_star]
      by_cases hw : cO w' = w
      · subst hw
        have hζ : evO (cO w') ζ = (N : Fv E (cO w').1) * z := Pi.single_eq_same _ _
        rw [hζ, norm_mul, ← norm_natCast_conjPlace w' N]
        exact mul_le_of_le_one_right (norm_nonneg _) hz
      · show ‖(Pi.single (M := fun w : Ov v => Fv E w.1) w ((N : Fv E w.1) * z)) (cO w')‖ ≤ _
        rw [Pi.single_eq_of_ne hw, norm_zero]; exact norm_nonneg _
    · simp only [y, Pi.single_eq_of_ne hi, map_zero, norm_zero]; exact norm_nonneg _
  have e1 : (SymplecticTransfer.eA n _ ᵥ* (tA μ).val) ⬝ᵥ star y = (UnitaryLift.tU μ i0).val * ζ := by
    rw [dotProduct, Finset.sum_eq_single i0]
    · simp only [y, Pi.star_apply, Pi.single_eq_same, star_star, UnitaryLift.cocharacterTorusElement_eq_diagonal]
      change (SymplecticTransfer.eA n _ ᵥ* diagonal fun i => (UnitaryLift.tU μ i).val) i0 * ζ = _
      rw [vecMul_diagonal, SymplecticTransfer.eA, if_pos (by simp [i0]; omega), one_mul]
    · intro j _ hj; simp [y, Pi.single_eq_of_ne hj]
    · simp
  have := h y hy
  rw [e1, UnitaryLift.semilocalAddChar₂, Finset.prod_eq_single w] at this
  · have hζ : evO w ζ = (N : Fv E w.1) * z := Pi.single_eq_same _ _
    rw [map_mul, hζ] at this
    exact Circle.ext (by rw [this, Circle.coe_one])
  · intro w' _ hw'
    have : evO w' ((UnitaryLift.tU μ i0).val * ζ) = 0 := by
      rw [map_mul]
      have : evO w' ζ = 0 := Pi.single_eq_of_ne hw' _
      rw [this, mul_zero]
    rw [this, AddChar.map_zero_eq_one]; rfl
  · simp
def cf (χ : UnitaryLift.Psi v) (w : Ov v) : ℤ := open Classical in
  if UnitaryLift.Odd χ then 0 else if h : ∃ c : ℤ, ∃ x0 : Fv E w.1, ‖x0‖ ≤ SymplecticTransfer.qv w.1 ^ (c + 1) ∧ χ w x0 ≠ 1 then h.choose else 0
theorem exists_ne_one_norm_le_conductor (hok : UnitaryLift.IsUnramifiedAdditiveDatum χ) (w : Ov v) : ∃ x0 : Fv E w.1, ‖x0‖ ≤ SymplecticTransfer.qv w.1 ^ (cf χ w + 1) ∧ χ w x0 ≠ 1 := by
  unfold cf
  split_ifs with hO h
  · obtain ⟨x, hx, hx1⟩ := (hO w).2.2
    exact ⟨x, by simpa using hx, hx1⟩
  · exact h.choose_spec
  · exfalso; apply h
    obtain ⟨c, -, hc⟩ := SymplecticTransfer.exists_conductor (χ w) (hok.cont w) (hok.ne w)
    exact ⟨c, hc⟩
theorem cf_eq_zero_of_odd (hO : UnitaryLift.Odd χ) (w : Ov v) : cf χ w = 0 := by simp [cf, hO]

theorem step_bd {N : ℕ} {c : ℤ} (hn : 1 ≤ n) (hok : UnitaryLift.IsUnramifiedAdditiveDatum χ) (μ : UnitaryLift.LocalCocharacter n v)
    (hcond : ∀ y ∈ normBox (fun w => ‖(N : Fv E w.1)‖), semilocalAddChar₂ χ ((SymplecticTransfer.eA n _ ᵥ* (tA μ).val) ⬝ᵥ star y) = 1)
    (hμ : ∀ w, ∀ i j : Fin n, (j : ℕ) = i + 1 → μ w j - c ≤ μ w i) (w : Ov v) (i : Fin n) :
    ‖(N : Fv E w.1)‖ * ‖evO w (UnitaryLift.tU μ i).val‖ ≤ UnitaryLift.residueCardAbove v ^ ((|c| * n : ℤ) + ∑ w, |cf χ w|) := by
  obtain ⟨x0, hx0, hψ⟩ := exists_ne_one_norm_le_conductor hok w
  have ha := cond_bd w hx0 hψ (a := evO w (UnitaryLift.tU μ ⟨n - 1, by omega⟩).val * N)
    (fun z hz => by rw [mul_assoc]; exact extract hn μ hcond w z hz)
  have hq := UnitaryLift.qv_placeOver_eq_qE w
  have q1 := UnitaryLift.one_lt_placeResidueCard v
  have q0 := UnitaryLift.residueCardAbove_pos₂ v
  simp only [UnitaryLift.semilocalEval_cocharacterUnit, norm_mul, SymplecticTransfer.norm_unif_zpow, hq] at ha ⊢
  have hch := chain (hμ w) hn i
  have hN0 := norm_nonneg (N : Fv E w.1)
  calc ‖(N : Fv E w.1)‖ * UnitaryLift.residueCardAbove v ^ (-μ w i) ≤ ‖(N : Fv E w.1)‖ * UnitaryLift.residueCardAbove v ^ (-μ w ⟨n - 1, by omega⟩ + |c| * n) :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ q1.le (by linarith)) hN0
    _ = (UnitaryLift.residueCardAbove v ^ (-μ w ⟨n - 1, by omega⟩) * ‖(N : Fv E w.1)‖) * UnitaryLift.residueCardAbove v ^ (|c| * n) := by
        rw [zpow_add₀ q0.ne']; ring
    _ ≤ UnitaryLift.residueCardAbove v ^ cf χ w * UnitaryLift.residueCardAbove v ^ (|c| * n) := mul_le_mul_of_nonneg_right ha (zpow_pos q0 _).le
    _ = UnitaryLift.residueCardAbove v ^ (cf χ w + |c| * n) := (zpow_add₀ q0.ne' _ _).symm
    _ ≤ _ := zpow_le_zpow_right₀ q1.le (by
        have : cf χ w ≤ ∑ w, |cf χ w| := (le_abs_self _).trans
          (Finset.single_le_sum (f := fun w => |cf χ w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w))
        linarith)

theorem δ_le (w : Ov v) (μ : Fin n → ℤ) : SymplecticTransfer.δnh w.1 μ ≤ UnitaryLift.residueCardAbove v ^ (((n : ℝ) - 1) / 2 * ∑ i, |(μ i : ℝ)|) := by
  have q1 := UnitaryLift.one_lt_placeResidueCard v
  have q0 := UnitaryLift.residueCardAbove_pos₂ v
  rw [SymplecticTransfer.δnh, UnitaryLift.qv_placeOver_eq_qE, ← Real.rpow_sum_of_pos q0, Finset.mul_sum]
  refine Real.rpow_le_rpow_of_exponent_le q1.le (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ?_) (abs_nonneg _)
  have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  constructor <;> linarith
theorem B_bd (hn : 1 ≤ n) {b0 C C' : ℝ} {D : ℕ}
    (hC : ∀ m : ℕ, |C| * (1 + m : ℝ) ^ D ≤ C' * UnitaryLift.residueCardAbove v ^ (((n : ℝ) ^ 2 - (n - 1) / 2) * m)) (μ : UnitaryLift.LocalCocharacter n v) :
    C * (∏ w : Ov v, SymplecticTransfer.δnh w.1 (μ w) * SymplecticTransfer.qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|)) * (1 + ∑ w, ∑ i, |(μ w i : ℝ)|) ^ D ≤
      C' * (UnitaryLift.residueCardAbove v ^ (∑ w, ∑ i, |(μ w i : ℝ)|)) ^ (b0 + n ^ 2) := by
  have q1 := UnitaryLift.one_lt_placeResidueCard v
  have q0 := UnitaryLift.residueCardAbove_pos₂ v
  set M := ∑ w, ∑ i, |(μ w i : ℝ)| with hM
  have hMn : M = ((∑ w, ∑ i, (μ w i).natAbs : ℕ) : ℝ) := by push_cast; simp [hM]
  have hm := hC (∑ w, ∑ i, (μ w i).natAbs)
  rw [← hMn] at hm
  have hP : ∏ w : Ov v, SymplecticTransfer.δnh w.1 (μ w) * SymplecticTransfer.qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|) ≤
      UnitaryLift.residueCardAbove v ^ ((((n : ℝ) - 1) / 2 + b0) * M) := by
    rw [hM, Finset.mul_sum, Real.rpow_sum_of_pos q0]
    refine Finset.prod_le_prod₀ (fun w _ => mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (SymplecticTransfer.residueCard_pos₃ _).le _)
      (Real.rpow_nonneg (SymplecticTransfer.residueCard_pos₃ _).le _)) fun w _ => ?_
    rw [UnitaryLift.qv_placeOver_eq_qE, add_mul, Real.rpow_add q0]
    exact mul_le_mul (δ_le w (μ w)) le_rfl (Real.rpow_nonneg q0.le _) (Real.rpow_nonneg q0.le _)
  have hP0 : 0 ≤ ∏ w : Ov v, SymplecticTransfer.δnh w.1 (μ w) * SymplecticTransfer.qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|) :=
    Finset.prod_nonneg fun w _ => mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (SymplecticTransfer.residueCard_pos₃ _).le _)
      (Real.rpow_nonneg (SymplecticTransfer.residueCard_pos₃ _).le _)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← Real.rpow_mul q0.le]
  calc C * _ * (1 + M) ^ D = (C * (1 + M) ^ D) * (∏ w : Ov v, SymplecticTransfer.δnh w.1 (μ w) * SymplecticTransfer.qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|)) := by ring
    _ ≤ (|C| * (1 + M) ^ D) * UnitaryLift.residueCardAbove v ^ ((((n : ℝ) - 1) / 2 + b0) * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hP hP0 (by positivity)
    _ ≤ (C' * UnitaryLift.residueCardAbove v ^ (((n : ℝ) ^ 2 - (n - 1) / 2) * M)) * UnitaryLift.residueCardAbove v ^ ((((n : ℝ) - 1) / 2 + b0) * M) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add q0]; congr 2; ring
theorem prod_max_norm_uniformizerTorus (μ : UnitaryLift.LocalCocharacter n v) : ∏ w : Ov v, ∏ i, max ‖evO w (UnitaryLift.tU μ i).val‖ ‖evO w (UnitaryLift.tU μ i).val‖⁻¹ =
    UnitaryLift.residueCardAbove v ^ (∑ w, ∑ i, |(μ w i : ℝ)|) := by
  have q1 := UnitaryLift.one_lt_placeResidueCard v
  have q0 := UnitaryLift.residueCardAbove_pos₂ v
  rw [Real.rpow_sum_of_pos q0]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Real.rpow_sum_of_pos q0]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [UnitaryLift.semilocalEval_cocharacterUnit, SymplecticTransfer.norm_unif_zpow, UnitaryLift.qv_placeOver_eq_qE, SymplecticTransfer.HeightsAndSections.max_zpow q1]

end LocalCongruenceSections
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace LocalCongruenceSections
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryIndex EvenUnitaryIndex OddFormMatrix EvenFormMatrix ixE mat mG anisotropicDiagonalElement OddUnitaryBorelRadical oddUnitaryMap emb mH nH uX uG mkU Skew V Ov SemilocalCompletion evO cO cL cP chosenPlaceAbove₂ OddUnitaryIntegralPoints EvenUnitaryIntegralPoints PrincipalCongruenceOddUnitary SemilocalIntegralGL gw LocalOddUnitary LocalEvenUnitary LocalSiegelLevi abA tA semilocalVectorHaarMeasure semilocalAddChar₂ sectionExtendByZero sectionWhittakerIntegral)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {v : V E} {n : ℕ}

theorem whittakerIntegral_support_and_norm_bound (hI : UnitaryLift.IwasawaPropertiesAll) (hE : UnitaryLift.ExtensionByZeroAll) (hn : 1 ≤ n) (χ : UnitaryLift.Psi v) (b0 C : ℝ) (c : ℤ) (D : ℕ) (hb0 : 0 ≤ b0) :
    ∃ C' Cv : ℝ, 1 ≤ Cv ∧ (UnitaryLift.Odd χ → C = 1 → c = 0 → D = n * (n - 1) → C' = 1 ∧ Cv = 1) ∧
    ∀ s (f : LocalEvenUnitary n v → UnitaryLift.FnL n v) N, IsWhittakerSectionOfLevel χ s f N → (∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, UnitaryLift.SemilocalWhittakerBound b0 C c D (f k)) →
    ∀ g, sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) g ≠ 0 → (∀ w : Ov v, (∃ y : Fin (2 * n + 1) → Fv E w.1,
        ‖y - Pi.single (mid n) 1‖ ≤ ‖(N : Fv E w.1)‖ ∧ ∀ i : Fin (2 * n + 1), n ≤ i.1 →
          (mW w g *ᵥ y) i = if i = mid n then 1 else 0) ∧ rh (mW w g) n = rh (mW w g) (n + 1) ∧
        ∀ k, n < k → k ≤ 2 * n → ‖(N : Fv E w.1)‖ * rh (mW w g) (k + 1) ≤ Cv * rh (mW w g) k) ∧
      ‖sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) g‖ ≤ C' * (∏ w, rh (mW w g) (n + 1)) ^ (-(s.re + 1 + n / 2)) *
        (∏ w, tau n (mW w g)) ^ (b0 + n ^ 2) := by
  classical
  by_cases hok : UnitaryLift.IsUnramifiedAdditiveDatum χ
  swap
  · exact ⟨1, 1, le_rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun s f N hL => absurd hL.ok hok⟩
  have hIw := hI E n v χ hn hok
  obtain ⟨C0, hC0⟩ := SymplecticTransfer.HeightsAndSections.slack_bad (n := n) (chosenPlaceAbove₂ v).1 hn C D
  set C' : ℝ := if UnitaryLift.Odd χ ∧ C = 1 ∧ D = n * (n - 1) then 1 else C0 with hC'
  have hC : ∀ m : ℕ, |C| * (1 + m : ℝ) ^ D ≤ C' * UnitaryLift.residueCardAbove v ^ (((n : ℝ) ^ 2 - (n - 1) / 2) * m) := by
    intro m
    rw [hC']
    split_ifs with h
    · obtain ⟨-, rfl, rfl⟩ := h; exact one_add_pow_le_residueCard_rpow (chosenPlaceAbove₂ v).1 hn m
    · exact hC0 m
  refine ⟨C', UnitaryLift.residueCardAbove v ^ ((|c| * n : ℤ) + ∑ w, |cf χ w|), one_le_zpow₀ (UnitaryLift.one_lt_placeResidueCard v).le (by positivity), ?_, ?_⟩
  · intro hO hC1 hc0 hD
    refine ⟨by rw [hC', if_pos ⟨hO, hC1, hD⟩], ?_⟩
    simp [hc0, cf_eq_zero_of_odd hO]
  intro s f N hL hW g hg
  have F := facts_of hE hn hL
  obtain ⟨x, h, hk, -, -⟩ := ex_supp F hg
  have hF0 := F0 hk
  obtain ⟨ν, hν, μ, kk, hkk, rfl⟩ := decomp hIw hk
  have hIG := integral_of_mem_integralPoints hkk
  have e1 : sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) (ν * mG (tA μ) * kk) =
      semilocalAddChar₂ χ (UnitaryLift.whittakerArgument ν) * sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) (mG (tA μ) * kk) := by
    rw [mul_assoc]; exact F.eqv ν hν _
  have hm : sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) (mG (tA μ) * kk) ≠ 0 := fun h0 => hg (by rw [e1, h0, mul_zero])
  set y0 := SymplecticTransfer.eA n _ ᵥ* (tA μ).val
  set Φ : (Fin n → SemilocalCompletion v) → ℂ := fun x => sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f (uX x * kk) (tA μ) with hΦ
  have e2 : sectionWhittakerIntegral χ (sectionExtendByZero (PrincipalCongruenceOddUnitary n v N) f) (mG (tA μ) * kk) =
      (abA (tA μ) : ℂ) ^ (s + 1 + n / 2) * ∫ x, Φ x * semilocalAddChar₂ χ (y0 ⬝ᵥ star x) ∂semilocalVectorHaarMeasure n v := F.mG (tA μ) kk
  have hI0 : ∫ x, Φ x * semilocalAddChar₂ χ (y0 ⬝ᵥ star x) ∂semilocalVectorHaarMeasure n v ≠ 0 := fun h0 => hm (by rw [e2, h0, mul_zero])
  obtain ⟨θ, hθ1, hθ⟩ := UnitaryLift.exists_theta hL.ok
  have hval := int_val F hL.sec hθ1 hθ hkk
  obtain ⟨x1, hx1⟩ : ∃ x, Φ x ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hI0
    simp [hc]
  obtain ⟨κ1, hκ1, hκ1v⟩ : ∃ κ ∈ EvenUnitaryIntegralPoints n v, f κ (tA μ) ≠ 0 := by
    rcases hval x1 with h0 | ⟨κ, hκ, e⟩
    · exact absurd (by simp only [Φ, h0]; rfl) hx1
    · exact ⟨κ, hκ, by simpa only [Φ, e] using hx1⟩
  have hμ := ((hW κ1 hκ1) μ 1 (one_mem _)).1 (by rwa [mul_one])
  have hshift : ∀ x, ∀ y ∈ normBox (fun w => ‖(N : Fv E w.1)‖), Φ (x + y) = Φ x := by
    intro x y hy
    have hyK : kk⁻¹ * uX y * kk ∈ PrincipalCongruenceOddUnitary n v N := by
      have := conj_mem_KN_of_mem_KG (inv_mem hkk) (uX_mem_KN_of_norm_le hL.ne hL.two hy); rwa [inv_inv] at this
    simp only [Φ, ext_shift F hL.sec hyK]
  have hcond := cond_int (χ := χ) hshift hI0
  have hstep := step_bd hn hok μ hcond hμ
  set B := C * (∏ w : Ov v, SymplecticTransfer.δnh w.1 (μ w) * SymplecticTransfer.qv w.1 ^ (b0 * ∑ i, |(μ w i : ℝ)|)) *
    (1 + ∑ w, ∑ i, |(μ w i : ℝ)|) ^ D
  have hWB : ∀ κ ∈ EvenUnitaryIntegralPoints n v, ‖f κ (tA μ)‖ ≤ B := fun κ hκ => by
    have := ((hW κ hκ) μ 1 (one_mem _)).2; rwa [mul_one] at this
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hWB κ1 hκ1)
  have hΦB : ∀ x, ‖Φ x‖ ≤ (normBox (n := n) (fun _ : Ov v => (1 : ℝ))).indicator (fun _ => B) x := by
    intro x
    by_cases h0 : Φ x = 0
    · rw [h0, norm_zero]; exact Set.indicator_nonneg (fun _ _ => hB0) _
    · have hx : x ∈ normBox (n := n) (fun _ : Ov v => (1 : ℝ)) := by
        intro i w
        by_contra hc
        apply h0
        have : ¬ ∃ h, (UnitaryLift.emb h)⁻¹ * (uX x * kk) ∈ PrincipalCongruenceOddUnitary n v N := fun ⟨h, hh⟩ =>
          hc (norm_le_of_inv_emb_mul_uX_mul_mem_KN hh w (fun a b => (mem_integralPoints_iff.1 hkk w a b).2) i)
        simp [Φ, F.zero _ this]
      rw [Set.indicator_of_mem hx]
      rcases hval x with e | ⟨κ, hκ, e⟩
      · exact absurd (by simp only [Φ, e]; rfl) h0
      · simp only [Φ, e]; exact hWB κ hκ
  have hIB : ‖∫ x, Φ x * semilocalAddChar₂ χ (y0 ⬝ᵥ star x) ∂semilocalVectorHaarMeasure n v‖ ≤ B := by
    have hint : Integrable ((normBox (n := n) (fun _ : Ov v => (1 : ℝ))).indicator (fun _ => B)) (semilocalVectorHaarMeasure n v) :=
      (integrableOn_const (box_cpt 1 zero_le_one).measure_lt_top.ne).integrable_indicator (measurableSet_normBox _)
    refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun x => ?_)).trans_eq ?_
    · rw [norm_mul, UnitaryLift.norm_semilocalAddChar, mul_one]; exact hΦB x
    · rw [integral_indicator (measurableSet_normBox _), setIntegral_const, Measure.real, ← unit_eq_box, normalizedVolume_isAddHaarMeasure_and_unitBall.2]; simp
  refine ⟨fun w => ⟨hF0 w, ?_, ?_⟩, ?_⟩
  · rw [localMatrixAt_eq_map]; exact minorSup_iwasawa_mid_eq_succ hν hIG (UnitaryLift.tU μ) w
  · intro k hk1 hk2
    rw [localMatrixAt_eq_map]
    have := minorSup_iwasawa_step hν hIG (UnitaryLift.tU μ) w ⟨2 * n - k, by omega⟩
    have hk' : 2 * n - (2 * n - k) = k := by omega
    simp only [hk'] at this
    rw [UnitaryLift.cocharacterTorusElement_eq_diagonal, this]
    have ht : 0 < ‖evO (cO w) (UnitaryLift.tU μ ⟨2 * n - k, by omega⟩).val‖ := norm_pos_iff.2 (evO_unit_ne_zero _ _)
    have hs := hstep (cO w) ⟨2 * n - k, by omega⟩
    rw [norm_natCast_conjPlace] at hs
    have hr := minorSup_nonneg ((rG (ν * mG (SymplecticTransfer.dg (UnitaryLift.tU μ)) * kk)).val.map (evO w)) (k + 1)
    have : ‖(N : Fv E w.1)‖ ≤ UnitaryLift.residueCardAbove v ^ ((|c| * n : ℤ) + ∑ w, |cf χ w|) *
        ‖evO (cO w) (UnitaryLift.tU μ ⟨2 * n - k, by omega⟩).val‖⁻¹ := by
      rw [le_mul_inv_iff₀ ht]; exact hs
    calc ‖(N : Fv E w.1)‖ * rh _ (k + 1) ≤ (UnitaryLift.residueCardAbove v ^ ((|c| * n : ℤ) + ∑ w, |cf χ w|) *
          ‖evO (cO w) (UnitaryLift.tU μ ⟨2 * n - k, by omega⟩).val‖⁻¹) * rh _ (k + 1) := mul_le_mul_of_nonneg_right this hr
      _ = _ := by ring
  · have hpr : ∏ w : Ov v, rh (mW w (ν * mG (tA μ) * kk)) (n + 1) = (abA (tA μ))⁻¹ := by
      simp only [localMatrixAt_eq_map]; exact prod_rowHeight_iwasawa_finite hν hIG (UnitaryLift.tU μ)
    have hpt : ∏ w : Ov v, tau n (mW w (ν * mG (tA μ) * kk)) = UnitaryLift.residueCardAbove v ^ (∑ w, ∑ i, |(μ w i : ℝ)|) := by
      simp only [localMatrixAt_eq_map]; rw [UnitaryLift.cocharacterTorusElement_eq_diagonal, prod_tau_fin hν hIG (UnitaryLift.tU μ)]; exact prod_max_norm_uniformizerTorus μ
    have hA := UnitaryLift.absDet_pos₃ (tA μ)
    rw [hpr, hpt, e1, norm_mul, UnitaryLift.norm_semilocalAddChar, one_mul, e2, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hA,
      Real.inv_rpow hA.le, Real.rpow_neg hA.le, inv_inv]
    have hre : (s + 1 + (n : ℂ) / 2).re = s.re + 1 + n / 2 := by simp
    rw [hre]
    have hBB := B_bd hn hC μ (b0 := b0)
    have hAe := Real.rpow_nonneg hA.le (s.re + 1 + n / 2)
    calc abA (tA μ) ^ (s.re + 1 + n / 2) * ‖∫ x, Φ x * semilocalAddChar₂ χ (y0 ⬝ᵥ star x) ∂semilocalVectorHaarMeasure n v‖ ≤
          abA (tA μ) ^ (s.re + 1 + n / 2) * (C' * (UnitaryLift.residueCardAbove v ^ (∑ w, ∑ i, |(μ w i : ℝ)|)) ^ (b0 + n ^ 2)) :=
        mul_le_mul_of_nonneg_left (hIB.trans hBB) hAe
      _ = _ := by ring

end LocalCongruenceSections
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
theorem tLoc (hI : UnitaryLift.IwasawaPropertiesAll) (hE : UnitaryLift.ExtensionByZeroAll) : LocalSectionProperties := by
  intro E _ _ _ n v χ hn
  refine ⟨fun s f N hL => ?_, fun b0 C c D hb0 => LocalCongruenceSections.whittakerIntegral_support_and_norm_bound hI hE hn χ b0 C c D hb0,
    fun σ f N hL hσ hc g => LocalCongruenceSections.continuous_whittakerIntegral_param hE hn σ f N hL hc g⟩
  have F := LocalCongruenceSections.facts_of hE hn hL
  exact ⟨F.eqv, fun a => LocalCongruenceSections.valA F hL a, fun _ hN1 hf g hg => LocalCongruenceSections.spherical_value_eq_one F hL hN1 hf hg,
    fun R hsupp hR g hg w => LocalCongruenceSections.F3 F R hsupp hR g hg w⟩
end UnitaryConverseTheorem
end
end
section
namespace UnitaryConverseTheorem
theorem averagingDataFromIdentity_of_local_inputs (hI : UnitaryLift.IwasawaPropertiesAll) (hE : UnitaryLift.ExtensionByZeroAll) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) : AveragingDataFromIdentity := KD.localImpliesAveragingData_of_local_inputs hI hO (tLoc hI hE)
theorem stPack (h : UnitaryLift.LocalFactorPackage) : StPack := fun E _ _ _ n κ ψ m σ0 ℒ hn hE hL h31 =>
  ⟨fun b0 hb φ => (h E n κ b0 ψ m σ0 ℒ φ hn hb hE hL h31).1, fun φ hφ =>
    ((h E n κ 0 ψ m σ0 ℒ φ hn le_rfl hE hL h31).2 (fun w i => abs_nonpos_iff.1 (φ.bd w i)) hφ).imp fun _ p => p.2⟩
theorem main (hI : UnitaryLift.IwasawaPropertiesAll) (hE : UnitaryLift.ExtensionByZeroAll) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hP : UnitaryLift.LocalFactorPackage) (h31 : UnitaryZetaEquation) (h36 : UnitarySeriesHypotheses) :
    UnitaryLift.UnitaryLiftTheorem ∧ UnitaryLift.Lemma57 ∧ UnitaryLift.Lemma58 := tFin h31 (stPack hP) h36 (averagingDataFromIdentity_of_local_inputs hI hE hO) thmPk nonvanishingFromIdentity_holds
end UnitaryConverseTheorem
end

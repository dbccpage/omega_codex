import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TorsionTranslation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.LeafRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.TorsionValues

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}
  {χ χ' : AddChar (Fin (m + 1) → Fin h → ℤ_[p]) CC} {τ τ' : PS m CC →ₗ[CC] PS m CC}
  [CompleteSpace CC]
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
open AbsoluteGrothendieck.L0 (shift)

theorem Tr_hasSum (S : thickLeafComponentSetting io β r Ξ) (hτ : isCharacterTranslation β r χ τ) {ι : Type} (F : ι → PS m CC) (b : ι → ℝ)
    (hb0 : ∀ d, 0 ≤ b d) (hF : ∀ d, HLe β r (F d) (b d)) (hb : Tendsto b cofinite (𝓝 0)) {G : PS m CC}
    (hG : ∀ I, HasSum (fun d => MvPowerSeries.coeff I (F d)) (MvPowerSeries.coeff I G)) (I : Fin (m + 1) →₀ ℕ) :
    HasSum (fun d => MvPowerSeries.coeff I (τ (F d))) (MvPowerSeries.coeff I (τ G)) := by
  obtain ⟨B, hB⟩ := hb.bddAbove_range_of_cofinite
  obtain ⟨G', u, g, -, h2, hu, hg, hs⟩ := HLe_tsum S F b hb0 hF hb (le_max_right B 0)
    fun d => (hB ⟨d, rfl⟩).trans (le_max_left _ _)
  rw [show G = G' from MvPowerSeries.ext fun I => (hG I).unique (h2 I), hg.1, characterTranslation_sum hτ _ (fun a => a) g hg.2,
    map_sum]
  refine (hasSum_sum fun a ha => hasSum_coeff_mul_left (ex fun i => β i (a i))
    (hasSum_coeff_mul_left (MvPowerSeries.C (χ a)) (hs a ha)) I).congr_fun fun d => ?_
  rw [(hu d).1, characterTranslation_sum hτ _ (fun a => a) (u d) (hu d).2, map_sum]

omit [CompleteSpace CC] in
theorem Tr_mon (S : thickLeafComponentSetting io β r Ξ) (hτ : isCharacterTranslation β r χ τ) (d : Fin h →₀ ℕ) :
    τ (d.prod fun l e => basisExpSubOne β l ^ e) = ∏ l, (MvPowerSeries.C (χ fun _ => Pi.single l 1) *
      (ex fun i => β i (Pi.single l 1)) - 1) ^ d l := by
  have h1 : τ 1 = 1 := Tr_restr hτ (additiveForm_apply_zero (Set_add S)) (MvPowerSeries.isRestricted_one r)
  let φ : thickLeafHolomorphicSubring β r (Set_nn S) (Set_add S) →* PS m CC :=
    { toFun := fun f => τ f
      map_one' := h1
      map_mul' := fun f g => characterTranslation_mul hτ (Set_add S) f.2 g.2 }
  have := map_prod φ (fun l => (⟨basisExpSubOne β l, 1, HLe_Y S l⟩ : thickLeafHolomorphicSubring β r (Set_nn S) (Set_add S)) ^ d l)
    Finset.univ
  simp only [map_pow] at this
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Eq.trans (congrArg τ (by simp)) (this.trans (Finset.prod_congr rfl fun l _ => ?_))
  show τ (basisExpSubOne β l) ^ d l = _
  rw [basisExpSubOne, map_sub, h1, characterTranslation_expSeries hτ fun _ => Pi.single l 1]

theorem Tr_onL_const (S : thickLeafComponentSetting io β r Ξ) (hτ : isCharacterTranslation β r χ τ) (ζ : Fin h → ℂ_[p])
    (hχ : ∀ l, χ (fun _ => Pi.single l 1) = io (ζ l)) (f : padicComplexPowerSeries p h) (hf : f ∈ GaussPointLeaf.openDiscConvergentSubring p h) :
    MvPowerSeries.coeff 0 (τ (onL io β f)) = io (MvPowerSeries.constantCoeff (shift p ζ f)) := by
  obtain ⟨K, hK, hM⟩ := HLe_mon S
  have e0 : MvPowerSeries.constantCoeff (shift p ζ f) =
      ∑' J : Fin h →₀ ℕ, MvPowerSeries.coeff J f * ∏ i, (ζ i - 1) ^ J i := by
    show shift p ζ f 0 = _
    simp [shift]
  rw [e0]
  refine W71.Fn.eq_map_tsum_of_hasSum S.hio ?_
  refine (Tr_hasSum S hτ _ _ (fun d => by positivity) (fun d => by
    have := HLe_C_mul (Set_nn S) (io (MvPowerSeries.coeff d f)) (hM d)
    rwa [S.hio] at this) (W71.Fn.fn_lim hK f hf) (onL_hasSum io β f) 0).congr_fun fun d => ?_
  rw [← MvPowerSeries.smul_eq_C_mul, map_smul, Tr_mon S hτ, map_smul,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [hχ, GaussPointLeaf.constantCoeff_expSeries₃]

theorem Tr_onL (S : thickLeafComponentSetting io β r Ξ) (hτ : isCharacterTranslation β r χ τ) (ζ : Fin h → ℂ_[p])
    (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) (hχ : ∀ l, χ (fun _ => Pi.single l 1) = io (ζ l)) (f : padicComplexPowerSeries p h)
    (hf : ∀ ρ ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) : τ (onL io β f) = onL io β (shift p ζ f) := by
  classical
  have hd : ∀ (g : padicComplexPowerSeries p h) k, MvPowerSeries.pderiv (R := CC) k (onL io β g) = ∑ l, β k (Pi.single l 1) •
      onL io β ((1 + MvPowerSeries.X l) * MvPowerSeries.pderiv (R := ℂ_[p]) l g) := fun g k => by
    rw [GaussPointLeaf.pderiv_onL]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [GaussPointLeaf.onL_mul, GaussPointLeaf.onL_one_add_X, MvPowerSeries.smul_eq_C_mul]; ring
  have key : ∀ (n : ℕ) (I : Fin (m + 1) →₀ ℕ), I.degree = n → ∀ g ∈ GaussPointLeaf.openDiscConvergentSubring p h,
      MvPowerSeries.coeff I (τ (onL io β g)) = MvPowerSeries.coeff I (onL io β (shift p ζ g)) := by
    intro n
    induction n with
    | zero =>
      intro I hI g hg
      rw [(Finsupp.degree_eq_zero_iff I).mp hI, Tr_onL_const S hτ ζ hχ g hg,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, GaussPointLeaf.onL_constantCoeff]
    | succ n ih =>
      intro I hI g hg
      obtain ⟨k, hk⟩ : ∃ k, I k ≠ 0 := by
        by_contra hc
        simp only [not_exists, not_not] at hc
        rw [show I = 0 from Finsupp.ext hc] at hI
        simp at hI
      obtain ⟨J, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hk))
      have hJ : J.degree = n := by rw [map_add, Finsupp.degree_single] at hI; omega
      have hne : ((J k : CC) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (J k)
      refine mul_right_cancel₀ hne ?_
      rw [add_comm _ J, ← MvPowerSeries.coeff_pderiv, ← MvPowerSeries.coeff_pderiv,
        Tr_pderiv hτ S.pos k (onL_mem S.hio S.lin S.pos g hg), hd, hd, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, map_smul, map_smul, ih J hJ _ (GaussPointLeaf.one_add_X_mul_pderiv_mem_H hg l), GaussPointLeaf.shift_one_add_X_mul_pderiv hζ hg]
  exact MvPowerSeries.ext fun I => key _ I rfl f hf
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm

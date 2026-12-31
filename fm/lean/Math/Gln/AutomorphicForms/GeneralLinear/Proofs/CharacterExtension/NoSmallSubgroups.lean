import Gln.AutomorphicForms.GeneralLinear.CharacterExtension.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.CharacterOnPositiveReals
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.RankOneComponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterNoSmallSubgroups
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Rx

theorem nss (z : ℂ) (h : ∀ n : ℕ, ‖z ^ n - 1‖ < 1 / 2) : z = 1 := by
  by_contra hz
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖z - 1‖)
  have hre : ∀ i : ℕ, 1 / 2 < (z ^ i).re := fun i => by
    have h1 := Complex.abs_re_le_norm (z ^ i - 1)
    rw [Complex.sub_re, Complex.one_re] at h1
    have h2 : |(z ^ i).re - 1| < 1 / 2 := h1.trans_lt (h i)
    linarith [(abs_lt.1 h2).1]
  have hs : (N : ℝ) / 2 ≤ ‖∑ i ∈ Finset.range N, z ^ i‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    have := Finset.sum_le_sum (s := Finset.range N) fun i _ => (hre i).le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have hg : ‖∑ i ∈ Finset.range N, z ^ i‖ * ‖z - 1‖ = ‖z ^ N - 1‖ := by rw [← norm_mul, geom_sum_mul]
  have h3 : (N : ℝ) / 2 * ‖z - 1‖ < 1 / 2 :=
    calc (N : ℝ) / 2 * ‖z - 1‖ ≤ ‖∑ i ∈ Finset.range N, z ^ i‖ * ‖z - 1‖ := mul_le_mul_of_nonneg_right hs hpos.le
      _ = ‖z ^ N - 1‖ := hg
      _ < 1 / 2 := h N
  have h4 : 1 < (N : ℝ) * ‖z - 1‖ := by
    rw [div_lt_iff₀ hpos] at hN; linarith
  linarith

theorem main : GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility → St_bas → St_cmp → CharacterCuspidalSystem := by
  intro hp hbas hcmp k _ _ χ hχ
  have hb := hbas k
  have hc := hcmp k 1
  let φ : G k 1 →* ℂ := GeneralLinearForms.Proofs₂.AdelicWeakApproximation.ph χ
  have hφ : ∀ g, φ g = χ (GeneralLinearGroup.det g) := fun g => rfl
  have hφ1 : ∀ z : (Ad k)ˣ, φ (blockScalarDiagonal 1 z) = χ z := fun z => by rw [hφ, GeneralLinearForms.Proofs₂.TwistCentralCharacter.det_dia_one₃]
  have hrat : ∀ γ : GL (Fin 1) k, φ (GeneralLinearGroup.map (algebraMap k (Ad k)) γ) = 1 := fun γ => by
    rw [hφ, Matrix.GeneralLinearGroup.map_det]; exact hχ.triv _
  have hcusp : IsCuspForm (φ : G k 1 → ℂ) := {
    cont := hχ.cont.comp Matrix.GeneralLinearGroup.continuous_det
    inv := fun γ g => by rw [map_mul, hrat, one_mul]
    cen := fun z => ⟨χ z, fun g => by rw [map_mul, hφ1]⟩
    bdd := ⟨1, fun g => (hχ.abs _).le⟩
    cusp := fun i hi hin => by omega
    ne := fun h => by
      have := congrFun h 1
      simp at this }
  have hU : {y : G k 1 | ‖φ y - 1‖ < 1 / 2} ∈ 𝓝 (1 : G k 1) := by
    apply (isOpen_lt (continuous_norm.comp (hcusp.cont.sub continuous_const)) continuous_const).mem_nhds
    show ‖φ 1 - 1‖ < 1 / 2
    rw [map_one, sub_self, norm_zero]; norm_num
  obtain ⟨ε, M, hε, hM, hnear⟩ := hc.nhd' _ hU
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl k), ∀ v ∉ S, ‖pv v M.val‖ = 1 :=
    ⟨(Filter.eventually_cofinite.1 (GeneralLinearForms.Proofs₂.AdelicWeakApproximation.unit_ae hb M)).toFinset, fun v hv => by
      by_contra h; exact hv ((Set.Finite.mem_toFinset _).2 h)⟩
  have hko : ∀ v ∉ S, ∀ h ∈ KO v 1, φ (finitePlaceEmbedding v h) = 1 := by
    intro v hv h hh
    apply nss
    intro n
    have hhn : h ^ n ∈ KO v 1 := pow_mem hh n
    have hmem : finitePlaceEmbedding v (h ^ n) ∈ {y : G k 1 | ‖φ y - 1‖ < 1 / 2} := by
      apply hnear
      refine ⟨?_, fun w hw => absurd (Set.mem_univ w) hw, fun w => ?_⟩
      · rw [(hc.jF v (h ^ n)).1]; simp [hε.le]
      · by_cases hwv : w = v
        · subst hwv
          rw [(hc.jF w (h ^ n)).2.1]
          refine ⟨hhn, fun a b => ?_⟩
          rw [hS w hv]
          have hk := ((hc.ko w (h ^ n)).1 hhn a b).1
          rw [Matrix.sub_apply, sub_eq_add_neg]
          refine ((hb.nrm w _).2.2 _).2.trans (max_le hk ?_)
          rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
        · rw [(hc.jF v (h ^ n)).2.2 w hwv]
          exact ⟨one_mem _, fun a b => by simp⟩
    have : ‖φ (finitePlaceEmbedding v (h ^ n)) - 1‖ < 1 / 2 := hmem
    rwa [map_pow, map_pow] at this
  have hKOinv : ∀ v ∉ S, ∀ h ∈ KO v 1, ∀ g, φ (g * finitePlaceEmbedding v h) = φ g := fun v hv h hh g => by
    rw [map_mul, hko v hv h hh, mul_one]
  choose ϖ hϖ using fun v => (hp k 1 v).1
  have hind : ∀ v ∉ S, ∀ ϖ', Unif v ϖ' → φ (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ')) = φ (finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ v))) := by
    intro v hv ϖ' h'
    have hu : Valued.v (((ϖ v)⁻¹ * ϖ' : (v.adicCompletion k)ˣ) : v.adicCompletion k) = 1 := by
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hϖ v, h']
      exact inv_mul_cancel₀ WithZero.exp_ne_zero
    have e1 : ϖ' = ϖ v * ((ϖ v)⁻¹ * ϖ') := by group
    conv_lhs => rw [e1]
    rw [GeneralLinearForms.Proofs₂.TwistCentralCharacter.partialScalar_mul₆, map_mul, map_mul, hko v hv _ (GeneralLinearForms.Proofs₂.IdeleCharacters.scalarBlock_unit_mem_integralGL v _ hu), mul_one]
  have hsat : ∀ v ∉ S, Sat v (φ : G k 1 → ℂ) {φ (finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ v)))} := by
    intro v hv
    refine ⟨Multiset.card_singleton _, hKOinv v hv, fun ϖ' h' i hi g => ?_⟩
    have h6 := (hp k 1 v).2.2.2.2.2 φ ϖ' (hKOinv v hv) g
    interval_cases i
    · rw [h6.2]; simp [Multiset.esymm]
    · rw [h6.1, map_mul, hind v hv ϖ' h']
      simp [Multiset.esymm, Multiset.powersetCard_one, mul_comm]
  let f : Form k := ⟨1, one_pos, φ, hcusp⟩
  obtain ⟨η, -, hη, hηch⟩ := GeneralLinearForms.Proofs₂.IdeleCharacters.exists_centralCharacter_satake_prod hp f
  have hηχ : η = χ := by
    ext z
    have h1 := hη z 1
    change φ (blockScalarDiagonal 1 z * 1) = η z * φ 1 at h1
    rw [mul_one, map_one, mul_one, hφ1] at h1
    exact h1.symm
  refine ⟨S, fun v => φ (finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ v))), ⟨f, fun v hv => hsat v hv⟩, fun v hv => ?_⟩
  have h2 := (hηch v _ (hsat v hv)).1
  rwa [Multiset.prod_singleton, hηχ] at h2

end GeneralLinearForms.Proofs₂.CharacterNoSmallSubgroups

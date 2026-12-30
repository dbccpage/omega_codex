import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.CyclotomicCharacterSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.FiniteExtensionAutomorphisms

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem padicIntToCp_sub (a b : ℤ_[p]) : padicIntToPadicComplex p (a - b) = padicIntToPadicComplex p a - padicIntToPadicComplex p b :=
  map_sub (rankOneBaseCp p).ι a b

theorem padicIntToCp_mul (a b : ℤ_[p]) : padicIntToPadicComplex p (a * b) = padicIntToPadicComplex p a * padicIntToPadicComplex p b :=
  map_mul (rankOneBaseCp p).ι a b

theorem padicIntToCp_one : padicIntToPadicComplex p 1 = 1 := map_one (rankOneBaseCp p).ι

theorem padicIntToCp_zero : padicIntToPadicComplex p 0 = 0 := map_zero (rankOneBaseCp p).ι

theorem one_lt_prime_real₄ : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem alg_isometry : Isometry (algebraMap ℚ_[p] ℂ_[p]) :=
  AddMonoidHomClass.isometry_of_norm _ (fun a => padicComplex_norm_algebraMap a)

theorem padicIntToCp_eq_algebraMap (a : ℤ_[p]) : padicIntToPadicComplex p a = algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) := by
  have h : (fun a : ℤ_[p] => padicIntToPadicComplex p a) = fun a : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) := by
    refine PadicInt.denseRange_natCast.equalizer (rankOneBaseCp p).ι_cont
      ((alg_isometry p).continuous.comp
        (continuous_subtype_val : Continuous fun a : ℤ_[p] => (a : ℚ_[p]))) ?_
    funext n
    simp
  exact congrFun h a

theorem norm_padicIntToCp (a : ℤ_[p]) : ‖padicIntToPadicComplex p a‖ = ‖a‖ := by
  rw [padicIntToCp_eq_algebraMap, padicComplex_norm_algebraMap, PadicInt.norm_def]

theorem padicIntToCp_injective : Function.Injective (padicIntToPadicComplex p) := by
  intro a b h
  have : ‖padicIntToPadicComplex p (a - b)‖ = 0 := by rw [padicIntToCp_sub, h, sub_self, norm_zero]
  rw [norm_padicIntToCp, norm_eq_zero] at this
  exact sub_eq_zero.mp this

theorem smul_padicIntToCp (σ : padicAbsGaloisGroup p) (a : ℤ_[p]) : σ • padicIntToPadicComplex p a = padicIntToPadicComplex p a := by
  rw [padicIntToCp_eq_algebraMap, padicAbsGalois_smul_algebraMap]

theorem smulH_iota (σ : padicInertiaSubgroup p) (a : ℤ_[p]) : σ • padicIntToPadicComplex p a = padicIntToPadicComplex p a :=
  smul_padicIntToCp p (σ : padicAbsGaloisGroup p) a

theorem smul_log (τ : padicAbsGaloisGroup p) (u : ℂ_[p]) : τ • padicLogPadicComplex p u = padicLogPadicComplex p (τ • u) := by
  have hl : Function.LeftInverse (galoisExtendCompletion τ⁻¹) (galoisExtendCompletion τ) := by
    intro x
    have h := inv_smul_smul τ x
    exact h
  simp only [padicLogPadicComplex, padicLogSeries, padicAbsGalois_smul_def]
  rw [Function.LeftInverse.map_tsum (g := galoisExtendCompletion τ) _ (galoisExtendCompletion_continuous τ)
    (galoisExtendCompletion_continuous τ⁻¹) hl]
  congr 1
  funext k
  simp [map_div₀, map_pow, map_sub, map_neg, map_mul]

theorem log_alg (q : ℚ_[p]) :
    padicLogPadicComplex p (algebraMap ℚ_[p] ℂ_[p] q) = algebraMap ℚ_[p] ℂ_[p]
      (∑' k : ℕ, (-1 : ℚ_[p]) ^ k * (q - 1) ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[p])) := by
  rw [Topology.IsClosedEmbedding.map_tsum (g := algebraMap ℚ_[p] ℂ_[p]) _
    (alg_isometry p).isClosedEmbedding]
  simp [padicLogPadicComplex, padicLogSeries, map_div₀]

theorem log_iota (hLN : padicLogNormEq p) (u : ℤ_[p]) (hu : ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) :
    ∃ z : ℤ_[p], padicIntToPadicComplex p z = padicLogPadicComplex p (padicIntToPadicComplex p u) ∧ ‖z‖ = ‖u - 1‖ := by
  set q : ℚ_[p] := ∑' k : ℕ, (-1 : ℚ_[p]) ^ k * ((u : ℚ_[p]) - 1) ^ (k + 1) /
    ((k + 1 : ℕ) : ℚ_[p]) with hq
  have h1 : padicLogPadicComplex p (padicIntToPadicComplex p u) = algebraMap ℚ_[p] ℂ_[p] q := by
    rw [padicIntToCp_eq_algebraMap, log_alg]
  have hu' : ‖padicIntToPadicComplex p u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := by
    rw [← padicIntToCp_one, ← padicIntToCp_sub, norm_padicIntToCp]
    simpa [zpow_neg, inv_pow] using hu
  have h2 : ‖q‖ = ‖u - 1‖ := by
    rw [← padicComplex_norm_algebraMap, ← h1, hLN _ hu', ← padicIntToCp_one, ← padicIntToCp_sub,
      norm_padicIntToCp]
  have hle : ‖q‖ ≤ 1 := by
    rw [h2]
    refine le_trans hu ?_
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_lt_prime_real₄ p).le)
  obtain ⟨z, hz⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = q := ⟨⟨q, hle⟩, rfl⟩
  refine ⟨z, ?_, ?_⟩
  · rw [h1, padicIntToCp_eq_algebraMap, hz]
  · rw [PadicInt.norm_def, hz]
    exact h2

theorem inertiaCyclotomicChar_surjective (u : ℤ_[p]ˣ) : ∃ σ : padicInertiaSubgroup p, inertiaCyclotomicChar p σ = u := by
  have hon := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicCharacterSurjectiveMod_of_galoisAut p (AbsoluteGrothendieck.PadicGaloisTowers.Gal.galoisAutInducedByInertia_holds p)
  set S : Set ℤ_[p] := Set.range (fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]))
  have hS : IsClosed S := (isCompact_range (inertiaCyclotomicChar_cont (p := p))).isClosed
  have hmem : (u : ℤ_[p]) ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨σ, hσ⟩ := hon m u
    refine ⟨_, ⟨σ, rfl⟩, ?_⟩
    have hk : ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - u ∈
        (Ideal.span {(p : ℤ_[p]) ^ m} : Ideal ℤ_[p]) := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hσ, sub_self]
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at hk
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt hk hm
  rw [hS.closure_eq] at hmem
  obtain ⟨σ, hσ⟩ := hmem
  exact ⟨σ, Units.ext hσ⟩

theorem exists_padicCyclotomicChar_eq_neg_one : ∃ τ : padicAbsGaloisGroup p, ((padicCyclotomicChar (p := p) τ : ℤ_[p]ˣ) : ℤ_[p]) = -1 := by
  obtain ⟨σ, hσ⟩ := inertiaCyclotomicChar_surjective p (-1)
  refine ⟨(σ : padicAbsGaloisGroup p), ?_⟩
  have : padicCyclotomicChar (p := p) (σ : padicAbsGaloisGroup p) = -1 := hσ
  rw [this]
  simp

theorem exists_cyclotomicChar_ne_one_of_isOpen (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p))) :
    ∃ σ ∈ G, inertiaCyclotomicCharVal p σ ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have : Finite (padicInertiaSubgroup p ⧸ G) := Subgroup.quotient_finite_of_isOpen G hG
  have hidx : G.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hlt : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (one_lt_prime_real₄ p)
  have hnorm : ‖(1 : ℤ_[p]) + p‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
    · rw [norm_one]
      exact max_eq_left hlt.le
    · rw [norm_one]
      exact hlt.ne'
  obtain ⟨σ, hσ⟩ := inertiaCyclotomicChar_surjective p (PadicInt.isUnit_iff.mpr hnorm).unit
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hidx σ
  have h1 := hcon _ hmem
  have h2 : inertiaCyclotomicCharVal p (σ ^ n) = ((1 + p : ℕ) : ℤ_[p]) ^ n := by
    simp [inertiaCyclotomicCharVal, map_pow, hσ]
  rw [h2, ← Nat.cast_pow] at h1
  have h3 : (1 + p) ^ n = 1 := by exact_mod_cast h1
  have h4 : 1 < (1 + p) ^ n :=
    Nat.one_lt_pow hn.ne' (by have := (Fact.out : p.Prime).one_lt; omega)
  omega

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights

import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.BrauerNesbitt
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.Goursat
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.M DworkFamily.DworkMonodromyAllRanks DworkFamily.M.DworkMonodromyPermutation DworkFamily.DworkMonodromyAllRanks.BlockDiagonalMonodromy DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups DworkFamily.DworkMonodromyAllRanks.ModulusParameterMonotone DworkFamily.F.BigMonodromyFqLemmas

def DworkBlockExclusionNonDvd : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] [NeZero n] (j : Qb →+* Ql p) (J : Jac p j)
  (F : Fam N n u p j J) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)) (H : AddSubgroup (Fin n)),
  IsDworkParameterAnyRank N n u → ¬ p ∣ 2 * N → ¬ (p - 1) ∣ (n - 1) → ¬ (p - 1) ∣ n → DworkPicardLefschetz.PLr N n p F.rhob → IsAdaptedBasisAtZero F p0 X0 → H ≠ ⊤ →
  (∀ g, ScalesParameterByRootOfUnity N n u g → Q.BlockP H (X0⁻¹ * F.rhob g * X0)) → False

theorem dworkBlockExclusionNonDvd_of (aff : AffineLineSimplyConnected) (ca : InertiaFixesBlocks) (tv : BlockDiagonalMonodromyCriterion) (c1 : DworkMonodromyCaseOneSmallPrime) : DworkBlockExclusionNonDvd := by
  intro N n u p _ _ j J F p0 X0 H P hp hd1 hd2 hPL hA hH hB
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  by_cases hex : ∃ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 ∧ IsGeometricInertiaAt q g ∧
      ∃ i i' : Fin n, (X0⁻¹ * F.rhob g * X0).val i i' ≠ 0 ∧ i - i' ∉ H
  · obtain ⟨t0, q, g, h1, h2, h3⟩ := hex
    exact ca N n u p j J F p0 X0 H P hpN hPL hA hB t0 q g h1 h2 h3
  have hbd : ∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 → IsGeometricInertiaAt q g → IsCosetBlockDiagonal H (mm F X0 g) :=
    fun t0 q g h1 h2 i i' hne => by
      by_contra hi
      exact hex ⟨t0, q, g, h1, h2, i, i', hne, hi⟩
  have hGb := geo_bd aff P F X0 H hB hbd
  have hC := tv N n u p j J F p0 X0 H P hpN hPL hA hH hB fun g hg ho => over_bd P F hA hGb hg ho
  have hD := geo_mem aff P F X0 ⊥ (fun g _ b hb => by
      rw [Subgroup.mem_bot] at hb ⊢
      rw [hb, mul_one, mul_inv_cancel])
    (fun t0 q g h1 h2 => by
      rw [Subgroup.mem_bot]
      show X0⁻¹ * F.rhob g * X0 = 1
      rw [hC t0 q g h1 h2, mul_one, inv_mul_cancel])
  refine c1 N n u p j J F p0 X0 P hp hd1 hd2 hA fun g hg i i' hi => ?_
  have e : X0⁻¹ * F.rhob g * X0 = 1 := Subgroup.mem_bot.1 (hD g hg)
  rw [e]
  exact Matrix.one_apply_ne hi

theorem dworkBigImageSmallPrime_of_blockExclusion (gt : MonodromyContainsSpecialLinear) (blk : DworkBlockExclusionNonDvd) : DworkBigImageSmallPrime := by
  intro n hn
  obtain ⟨J₀, hJ₀⟩ := gt n hn
  refine ⟨max J₀ (8 * n + 8), ?_⟩
  intro N u p f e _ j J F P hPL braidPermutation₂ hnN hf hpN h2n hd1 hd2 hc1 hc2
  have : NeZero n := ⟨by omega⟩
  have hpp : p.Prime := Fact.out
  have hpN' := not_dvd' hpp hf hpN
  have hp2 : ¬ p ∣ 2 * N := fun h => by
    rcases (hpp.dvd_mul).1 h with h | h
    · exact h2n (Dvd.dvd.mul_right h n)
    · exact hpN' h
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨X0, hX0⟩ := F.spec0 p0
  have h0 : IsAdaptedBasisAtZero F p0 X0 := hX0
  obtain ⟨s0, z, ζ, hs0, hz, hr, hζ, hx⟩ := ex_xN P F h0 hpN'
  obtain ⟨s1, hs1, hφ⟩ := ex_phi P F h0 hz.pow_eq_one P.np.one_lt
  rw [← hr] at hφ
  have hnorm : ∀ g ∈ (rr P F X0).range, ∀ h ∈ (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0),
      g * h * g⁻¹ ∈ (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b * a⁻¹, (ge_normal P).conj_mem b hb a, by simp⟩
  have hsup : (rr P F X0).range ≤
      (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0) ⊔ (PlaceDecompositionGroup₄ N n u P p0).map (rr P F X0) := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨s, hs, h, hh, rfl⟩ := g0_split P p0 g
    rw [map_mul, sup_comm]
    exact Subgroup.mul_mem_sup ⟨s, hs, rfl⟩ ⟨h, hh, rfl⟩
  have htr : ∀ g ∈ (rr P F X0).range, g.val.trace ^ (p ^ f) = g.val.trace := by
    rintro _ ⟨g, rfl⟩
    have e1 : (rr P F X0 g).val.trace = (F.rhob g.1).val.trace := by
      rw [conjResidualRep_apply₂, Units.val_mul, Units.val_mul]
      exact Matrix.trace_units_conj' X0 _
    rw [e1]
    exact F.ratG g.1 g.2 f hpN
  have main := hJ₀ p f N u e (kl p) (rr P F X0).range ((DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0))
    ((PlaceDecompositionGroup₄ N n u P p0).map (rr P F X0)) (rr P F X0 s0) (rr P F X0 s1) ζ hpp hf fo (fin_range P F X0)
    (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) hnorm (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) (t_solv P F h0)
    hsup hζ P.ord P.unit1 (Prm_of_le braidPermutation₂ (le_max_left _ _)) hnN hc1 hc2 hx ⟨_, rfl⟩ ⟨_, rfl⟩ hφ htr
  rcases main with ⟨H, hH, hb⟩ | ⟨X, f', hf0, hfd, hpe', h1, h2⟩
  · exact (blk N n u p j J F p0 X0 H P hp2 hd1 hd2 hPL h0 hH fun g hg => hb _ ⟨⟨g, hg⟩, rfl⟩).elim
  · refine ⟨X * X0⁻¹, f', hf0, hfd, hpe', fun h hrat hdet => ?_, fun g hg => ?_⟩
    · obtain ⟨b, hb, e1⟩ := h1 h hrat hdet
      refine ⟨b.1, hb, ?_⟩
      rw [conjResidualRep_apply₂] at e1
      have e2 : F.rhob b.1 = X0 * (X0⁻¹ * F.rhob b.1 * X0) * X0⁻¹ := by group
      rw [e2, e1]
      group
    · obtain ⟨c, hc⟩ := h2 _ ⟨⟨g, hg⟩, rfl⟩
      refine ⟨c, ?_⟩
      have e1 : X * rr P F X0 ⟨g, hg⟩ * X⁻¹ = X * X0⁻¹ * F.rhob g * (X * X0⁻¹)⁻¹ := by
        rw [conjResidualRep_apply₂]; group
      rw [← e1]
      exact hc

theorem bigImageNonDvd_of_case_one (ci : DworkMonodromyCaseOneSmallPrime) : DworkBigImageSmallPrime := dworkBigImageSmallPrime_of_blockExclusion gtX (dworkBlockExclusionNonDvd_of affineLineSimplyConnected_holds inertiaFixesBlocks_holds blockDiagonalMonodromyCriterion_holds ci)

theorem bigImageNonDvd_of_case_one_alt (ci : DworkMonodromyCaseOneSmallPrime) : DworkBigImageSmallPrime := bigImageNonDvd_of_case_one ci

end DworkFamily.FontaineMazurCoprimeCase

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkTraceIdentitySmallPrimes
open DworkFamily.M DworkFamily.DworkMonodromyAllRanks DworkFamily.FontaineMazurCoprimeCase DworkFamily.M.DworkMonodromyPermutation DworkFamily.DworkMonodromyAllRanks.BlockDiagonalMonodromy DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups DworkFamily.DworkMonodromyAllRanks.ModulusParameterMonotone DworkFamily.F.BigMonodromyFqLemmas

def DworkBlockExclusionSmallPrime : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] [NeZero n] (j : Qb →+* Ql p) (J : Jac p j)
  (F : Fam N n u p j J) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)) (H : AddSubgroup (Fin n)),
  IsDworkParameterAnyRank N n u → ¬ p ∣ 2 * N → ¬ (p - 1) ∣ n → DworkPicardLefschetz.PLr N n p F.rhob → IsAdaptedBasisAtZero F p0 X0 → H ≠ ⊤ →
  (∀ g, ScalesParameterByRootOfUnity N n u g → Q.BlockP H (X0⁻¹ * F.rhob g * X0)) → False

theorem dworkBlockExclusionSmallPrime_of (aff : AffineLineSimplyConnected) (ca : InertiaFixesBlocks) (tv : BlockDiagonalMonodromyCriterion) (c1 : DworkMonodromyCaseOneTrivialInertia) : DworkBlockExclusionSmallPrime := by
  intro N n u p _ _ j J F p0 X0 H P hp hd2 hPL hA hH hB
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  by_cases hex : ∃ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 ∧ IsGeometricInertiaAt q g ∧
      ∃ i i' : Fin n, (X0⁻¹ * F.rhob g * X0).val i i' ≠ 0 ∧ i - i' ∉ H
  · obtain ⟨t0, q, g, h1, h2, h3⟩ := hex
    exact ca N n u p j J F p0 X0 H P hpN hPL hA hB t0 q g h1 h2 h3
  have hbd : ∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 → IsGeometricInertiaAt q g → IsCosetBlockDiagonal H (mm F X0 g) :=
    fun t0 q g h1 h2 i i' hne => by
      by_contra hi
      exact hex ⟨t0, q, g, h1, h2, i, i', hne, hi⟩
  have hGb := geo_bd aff P F X0 H hB hbd
  have hC := tv N n u p j J F p0 X0 H P hpN hPL hA hH hB fun g hg ho => over_bd P F hA hGb hg ho
  have hD := geo_mem aff P F X0 ⊥ (fun g _ b hb => by
      rw [Subgroup.mem_bot] at hb ⊢
      rw [hb, mul_one, mul_inv_cancel])
    (fun t0 q g h1 h2 => by
      rw [Subgroup.mem_bot]
      show X0⁻¹ * F.rhob g * X0 = 1
      rw [hC t0 q g h1 h2, mul_one, inv_mul_cancel])
  refine c1 N n u p j J F p0 X0 P hp hd2 hA (fun g hg i i' hi => ?_) hC
  have e : X0⁻¹ * F.rhob g * X0 = 1 := Subgroup.mem_bot.1 (hD g hg)
  rw [e]
  exact Matrix.one_apply_ne hi

theorem dworkBigImageSmallPrimeStrong_of_blockExclusion (gt : MonodromyContainsSpecialLinear) (blk : DworkBlockExclusionSmallPrime) : DworkBigImageSmallPrimeStrong := by
  intro n hn
  obtain ⟨J₀, hJ₀⟩ := gt n hn
  refine ⟨max J₀ (8 * n + 8), ?_⟩
  intro N u p f e _ j J F P hPL braidPermutation₂ hnN hf hpN h2n hd2 hc1 hc2
  have : NeZero n := ⟨by omega⟩
  have hpp : p.Prime := Fact.out
  have hpN' := not_dvd' hpp hf hpN
  have hp2 : ¬ p ∣ 2 * N := fun h => by
    rcases (hpp.dvd_mul).1 h with h | h
    · exact h2n (Dvd.dvd.mul_right h n)
    · exact hpN' h
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨X0, hX0⟩ := F.spec0 p0
  have h0 : IsAdaptedBasisAtZero F p0 X0 := hX0
  obtain ⟨s0, z, ζ, hs0, hz, hr, hζ, hx⟩ := ex_xN P F h0 hpN'
  obtain ⟨s1, hs1, hφ⟩ := ex_phi P F h0 hz.pow_eq_one P.np.one_lt
  rw [← hr] at hφ
  have hnorm : ∀ g ∈ (rr P F X0).range, ∀ h ∈ (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0),
      g * h * g⁻¹ ∈ (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b * a⁻¹, (ge_normal P).conj_mem b hb a, by simp⟩
  have hsup : (rr P F X0).range ≤
      (DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0) ⊔ (PlaceDecompositionGroup₄ N n u P p0).map (rr P F X0) := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨s, hs, h, hh, rfl⟩ := g0_split P p0 g
    rw [map_mul, sup_comm]
    exact Subgroup.mul_mem_sup ⟨s, hs, rfl⟩ ⟨h, hh, rfl⟩
  have htr : ∀ g ∈ (rr P F X0).range, g.val.trace ^ (p ^ f) = g.val.trace := by
    rintro _ ⟨g, rfl⟩
    have e1 : (rr P F X0 g).val.trace = (F.rhob g.1).val.trace := by
      rw [conjResidualRep_apply₂, Units.val_mul, Units.val_mul]
      exact Matrix.trace_units_conj' X0 _
    rw [e1]
    exact F.ratG g.1 g.2 f hpN
  have main := hJ₀ p f N u e (kl p) (rr P F X0).range ((DworkGeometricSubgroupAllRanks N n u P).map (rr P F X0))
    ((PlaceDecompositionGroup₄ N n u P p0).map (rr P F X0)) (rr P F X0 s0) (rr P F X0 s1) ζ hpp hf fo (fin_range P F X0)
    (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) hnorm (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) (t_solv P F h0)
    hsup hζ P.ord P.unit1 (Prm_of_le braidPermutation₂ (le_max_left _ _)) hnN hc1 hc2 hx ⟨_, rfl⟩ ⟨_, rfl⟩ hφ htr
  rcases main with ⟨H, hH, hb⟩ | ⟨X, f', hf0, hfd, hpe', h1, h2⟩
  · exact (blk N n u p j J F p0 X0 H P hp2 hd2 hPL h0 hH fun g hg => hb _ ⟨⟨g, hg⟩, rfl⟩).elim
  · refine ⟨X * X0⁻¹, f', hf0, hfd, hpe', fun h hrat hdet => ?_, fun g hg => ?_⟩
    · obtain ⟨b, hb, e1⟩ := h1 h hrat hdet
      refine ⟨b.1, hb, ?_⟩
      rw [conjResidualRep_apply₂] at e1
      have e2 : F.rhob b.1 = X0 * (X0⁻¹ * F.rhob b.1 * X0) * X0⁻¹ := by group
      rw [e2, e1]
      group
    · obtain ⟨c, hc⟩ := h2 _ ⟨⟨g, hg⟩, rfl⟩
      refine ⟨c, ?_⟩
      have e1 : X * rr P F X0 ⟨g, hg⟩ * X⁻¹ = X * X0⁻¹ * F.rhob g * (X * X0⁻¹)⁻¹ := by
        rw [conjResidualRep_apply₂]; group
      rw [← e1]
      exact hc

theorem bigImageSmallPrime_of_case_one (ci : DworkMonodromyCaseOneTrivialInertia) : DworkBigImageSmallPrimeStrong := dworkBigImageSmallPrimeStrong_of_blockExclusion gtX (dworkBlockExclusionSmallPrime_of affineLineSimplyConnected_holds inertiaFixesBlocks_holds blockDiagonalMonodromyCriterion_holds ci)

end DworkFamily.DworkTraceIdentitySmallPrimes

end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
open Matrix

noncomputable section
namespace DworkFamily.DworkTraceIdentitySmallPrimes
open DworkFamily.M DworkFamily.DworkMonodromyAllRanks DworkFamily.FontaineMazurCoprimeCase DworkFamily.DworkMonodromyAllRanks.DworkMonodromySubgroups DworkFamily.DworkMonodromyAllRanks.ModulusParameterMonotone DworkFamily.F.BigMonodromyFqLemmas DworkFamily.FontaineMazurCoprimeCase.GoursatScalarPairSmallPrime

def DworkBigImagePairSmallPrime : Prop := ∀ n : ℕ, 3 ≤ n → ∃ C : ℕ, ∀ (N u p f l : ℕ) (e : ℕ → ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp)
  (Fl : Fam N n u l jl Jl), IsDworkParameterAnyRank N n u → DworkPicardLefschetz.PLr N n p Fp.rhob → DworkPicardLefschetz.PLr N n l Fl.rhob → Q.HasPrimesOfPrescribedOrder n N u C e →
  Nat.Coprime n N → 0 < f → p ^ f ≡ 1 [MOD N] → l ≡ 1 [MOD N] → ¬ p ∣ 2 * n → ¬ (p - 1) ∣ n → p ^ (f * n ^ 2) < l →
  (∀ a b : ℕ, (p : ZMod N) ^ a * (u : ZMod N) ^ b ≠ -1) →
  (∀ a b : ℕ, (p : ZMod N) ^ a = (u : ZMod N) ^ b → (p : ZMod N) ^ a = 1) →
  ∃ (Xp : GL (Fin n) (kl p)) (Xl : GL (Fin n) (kl l)) (f' : ℕ), 0 < f' ∧ f' ∣ f ∧ p ^ f' ≡ 1 [MOD N] ∧
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹))) ∧
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl l)ˣ, HasFrobeniusFixedEntries l (c • (Xl * Fl.rhob g * Xl⁻¹))) ∧
    (∀ h : GL (Fin n) (kl l), HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ g, Geo g ∧ Fl.rhob g = Xl⁻¹ * h * Xl) ∧
    ∀ h : GL (Fin n) (kl p), HasFrobeniusFixedEntries (p ^ f') h →
      (∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = h.val.det) →
      ∃ g, Geo g ∧ (∃ c : (kl p)ˣ, Xp * Fp.rhob g * Xp⁻¹ = c • h) ∧ ∃ c' : (kl l)ˣ, Fl.rhob g = c' • 1


theorem bigImagePairSmallPrime_of_goursat (bq : DworkBigImageSmallPrimeStrong) (specialLinearLargeFieldBound_holds : SpecialLinearLargeFieldBound) (gour : DworkFamily.M.GoursatSimpleFactor) : DworkBigImagePairSmallPrime := by
  intro n hn
  obtain ⟨C, hC⟩ := bq n hn
  refine ⟨max C (4 * n ^ 2 + n + 23), ?_⟩
  intro N u p f l e _ _ jp jl Jp Jl Fp Fl P hPp hPl braidPermutation₂ hnN hf hpN hlN hp2 hp4 hl h1 h2
  have hn0 : n ≠ 0 := by omega
  have hPrm' : Q.HasPrimesOfPrescribedOrder n N u C e := Prm_of_le braidPermutation₂ (le_max_left _ _)
  have hq := big_q (p := p) hn braidPermutation₂
  have hle : p ^ f ≤ p ^ (f * n ^ 2) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.le_mul_of_pos_right f (by positivity))
  have hnn : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have hl4 : 4 * n ^ 2 + n + 23 < l := (hq f hf hpN).trans (hle.trans_lt hl)
  have hl1 : (l : ZMod N) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff l 1 N).2 hlN
    simpa using this
  obtain ⟨Xp, f', hf', hfd, hpe, b1, b2⟩ := hC N u p f e jp Jp Fp P hPp hPrm' hnN hf hpN hp2 hp4 h1 h2
  obtain ⟨Xl, f2, -, hfd2, -, d1, d2⟩ := hC N u l 1 e jl Jl Fl P hPl hPrm' hnN one_pos
    (by simpa using hlN)
    (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    (fun a b hab => by
      rw [hl1, one_pow, one_mul] at hab
      refine P.neg ⟨b % n, Nat.mod_lt _ (by omega), ?_⟩
      rw [← hab, ← P.ord, pow_mod_orderOf])
    (fun a b _ => by rw [hl1, one_pow])
  obtain rfl : f2 = 1 := Nat.dvd_one.1 hfd2
  simp only [pow_one] at d1 d2
  refine ⟨Xp, Xl, f', hf', hfd, hpe, b2, d2, d1, ?_⟩
  let Y₁ : DworkGeometricSubgroupAllRanks N n u P →* GL (Fin n) (kl p) := (rr P Fp Xp⁻¹).comp (DworkGeometricSubgroupAllRanks N n u P).subtype
  let Y₂ : DworkGeometricSubgroupAllRanks N n u P →* GL (Fin n) (kl l) := (rr P Fl Xl⁻¹).comp (DworkGeometricSubgroupAllRanks N n u P).subtype
  have e1 : ∀ g, Y₁ g = Xp * Fp.rhob g.1.1 * Xp⁻¹ := fun g => by
    show rr P Fp Xp⁻¹ g.1 = _
    rw [conjResidualRep_apply₂, inv_inv]
  have e2 : ∀ g, Y₂ g = Xl * Fl.rhob g.1.1 * Xl⁻¹ := fun g => by
    show rr P Fl Xl⁻¹ g.1 = _
    rw [conjResidualRep_apply₂, inv_inv]
  have hl' : (p ^ f') ^ n ^ 2 < l := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd hf hfd))).trans_lt hl
  rintro h hh ⟨a, ha, hdet⟩
  have hd0 : h.val.det ≠ 0 := (Matrix.isUnits_det_units h).ne_zero
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hdet
    exact hd0 hdet.symm
  let c : (kl p)ˣ := Units.mk0 a a0
  have hs : c⁻¹ • h ∈ LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL n p f' (kl p)) := by
    refine mem_special_fixed_iterateFrobeniusGL_iff.2 ⟨DworkFamily.M.MonodromyDecompositionGroup.rat_smul ?_ hh, ?_⟩
    · show (a⁻¹) ^ (p ^ f') = a⁻¹
      rw [inv_pow, ha]
    · rw [DworkFamily.M.MonodromyDecompositionGroup.smul_val, Matrix.det_smul, Fintype.card_fin]
      show (a⁻¹) ^ n * _ = 1
      rw [inv_pow, hdet, inv_mul_cancel₀ hd0]
  obtain ⟨g, ⟨c₁, hc⟩, c', hc'⟩ := exists_preimage_scalar_pair_goursat specialLinearLargeFieldBound_holds gour Y₁ Y₂ hf' hn (hq f' hf' hpe) hl4 hl'
    (fun g => by rw [e1]; exact b2 g.1.1 g.1.2)
    (fun h h1 h2 => by
      obtain ⟨g, hg, hr⟩ := b1 h h1 h2
      refine ⟨⟨⟨g, geo_g0 P hg⟩, hg⟩, ?_⟩
      rw [e1]
      show Xp * Fp.rhob g * Xp⁻¹ = h
      rw [hr]
      group)
    (fun g => by rw [e2]; exact d2 g.1.1 g.1.2)
    (fun h h1 h2 => by
      obtain ⟨g, hg, hr⟩ := d1 h h1 h2
      refine ⟨⟨⟨g, geo_g0 P hg⟩, hg⟩, ?_⟩
      rw [e2]
      show Xl * Fl.rhob g * Xl⁻¹ = h
      rw [hr]
      group)
    (c⁻¹ • h) hs
  refine ⟨g.1.1, g.2, ⟨c₁ * c⁻¹, by rw [← e1, hc, mul_smul]⟩, c', ?_⟩
  have e3 := e2 g
  rw [hc'] at e3
  have e4 : Fl.rhob g.1.1 = Xl⁻¹ * (Xl * Fl.rhob g.1.1 * Xl⁻¹) * Xl := by group
  rw [e4, ← e3, mul_assoc, DworkFamily.M.MonodromyDecompositionGroup.smul_one_comm, inv_mul_cancel_left]

end DworkFamily.DworkTraceIdentitySmallPrimes

namespace DworkFamily.DworkTraceIdentitySmallPrimes
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.C.InnerActionGeometricSubgroup DworkFamily.FontaineMazurCoprimeCase

theorem bigImageGoursatSmallPrime_of_bigImage (bq : DworkBigImageSmallPrimeStrong) (specialLinearLargeFieldBound_holds : SpecialLinearLargeFieldBound) : DworkBigImageGoursatSmallPrime := by
  intro n hn hodd
  obtain ⟨C0, hC⟩ := bigImagePairSmallPrime_of_goursat bq specialLinearLargeFieldBound_holds DworkFamily.M.goursatSimpleFactor_holds n hn
  refine ⟨C0, ?_⟩
  intro N u p f a l _ _ jp jl Jp Jl Fp Fl hX hlN hl hp2 hCe hpl hup hul
  have hnp : ¬ p ∣ n := fun h => hp2 (h.mul_left 2)
  have hp4 : ¬ (p - 1) ∣ n := fun h => by
    have hpo : Odd p := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left
      (fun e => hp2 (e ▸ Nat.dvd_mul_right 2 n))
    obtain ⟨k, hk⟩ := hpo
    have h2 : 2 ∣ n := (Dvd.intro k (by omega : 2 * k = p - 1)).trans h
    exact Nat.not_even_iff_odd.2 hodd (even_iff_two_dvd.2 h2)
  have hprimePowEqOne : (p : ZMod N) ^ f = 1 := by
    rw [hX.fo]
    exact pow_orderOf_eq_one _
  have hmod : p ^ f ≡ 1 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hprimePowEqOne
  have hed : ∀ d, ∃ e' : ℕ, d ∣ n → 1 < d → e'.Prime ∧ e' ∣ N ∧ orderOf (u : ZMod e') = d := by
    intro d
    by_cases h : d ∣ n ∧ 1 < d
    · obtain ⟨e', h1, h2, h3, -⟩ := hX.ed d h.1 h.2
      exact ⟨e', fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose e he using hed
  have hprm : DworkFamily.Q.HasPrimesOfPrescribedOrder n N u C0 e := fun d hd h1 => by
    obtain ⟨a1, a2, a3⟩ := he d hd h1
    exact ⟨a1, a2, hCe _ a1 a2, a3⟩
  obtain ⟨Xp, Xl, f', hf', hdvd, hmod', h1, -, h3, h4⟩ := hC N u p f l e jp jl Jp Jl Fp Fl hX.par
    hup.picardLefschetz_residual_of_unipotent hul.picardLefschetz_residual_of_unipotent hprm hX.cop hX.f0 hmod hl hp2 hp4 hpl hX.neg hX.triv
  have hff : f' = f := by
    refine Nat.dvd_antisymm hdvd ?_
    rw [hX.fo]
    apply orderOf_dvd_of_pow_eq_one
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod'
    push_cast at this
    exact this
  subst hff
  have hq0 : p ^ f' ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  exact DworkFamily.DworkMonodromyAllRanks.GoursatStructureAnyRank.goursat_structure_of_detClass_trivial hX.par hq0 Xp Xl h1 h3 h4
    (geometric_detClass_trivial_coprime N n u p f' jp Jp Fp Xp hX.par hX.pN hX.cop hnp hf' hmod' (fun _ => DworkFamily.DworkPicardLefschetz.trace_det_of_picardLefschetz_unipotent hup) h1)

end DworkFamily.DworkTraceIdentitySmallPrimes

end
end

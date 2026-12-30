import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.TwistLocalComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.IsotypicDescent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.TwoAuxiliaryLevels
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix ArtinGalois.ZCoh
open ArtinGalois.Fam.F8B_hk2 (uF uC IsUnitaryHeckeCharacter₆ toG)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
variable {L : NumberFieldOddRank}

def DeterminantCongruenceCondition (L : NumberFieldOddRank) (ℓ : ℕ) : Cond L := fun w => if (ℓ : 𝓞 L.K) ∈ w.asIdeal then UnitsCongruentOne₂ ℓ w else ⊤

theorem Vc_open {ℓ : ℕ} (hℓ : ℓ ≠ 0) (w : RamanujanSelberg.Pl L.K) : IsOpen (DeterminantCongruenceCondition L ℓ w : Set (w.adicCompletion L.K)ˣ) := by
  unfold DeterminantCongruenceCondition
  split_ifs
  · exact isOpen_unitsCongruentOne₂ ℓ hℓ w
  · exact isOpen_univ

def FinitePlacesAbove₂ (L : NumberFieldOddRank) {ℓ : ℕ} (hℓ : ℓ ≠ 0) : Finset (RamanujanSelberg.Pl L.K) := (above_finite (K := L.K) hℓ).toFinset

theorem Vc_top {ℓ : ℕ} (hℓ : ℓ ≠ 0) {w : RamanujanSelberg.Pl L.K} (h : w ∉ FinitePlacesAbove₂ L hℓ) : DeterminantCongruenceCondition L ℓ w = ⊤ :=
  if_neg fun e => h ((above_finite hℓ).mem_toFinset.2 e)

theorem det_unit {w : RamanujanSelberg.Pl L.K} {H : Subgroup (GL' L w)} (hH : IsCompact (H : Set (GL' L w))) {u : GL' L w} (hu : u ∈ H) :
    Valued.v ((GeneralLinearGroup.det u : (w.adicCompletion L.K)ˣ) : w.adicCompletion L.K) = 1 := by
  obtain ⟨M, hM⟩ := (hH.image (f := fun k : GL' L w => ‖k.val.det‖)
    (Units.continuous_val.matrix_det.norm)).bddAbove
  have le : ∀ v ∈ H, ‖v.val.det‖ ≤ 1 := fun v hv => by
    by_contra hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (not_le.1 hlt)
    refine absurd (hM ⟨v ^ n, H.pow_mem hv n, ?_⟩) (not_le.2 hn)
    show ‖(v ^ n).val.det‖ = _
    rw [Units.val_pow_eq_pow_val, Matrix.det_pow, norm_pow]
  have h1 : ‖u.val.det‖ * ‖(u⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, norm_one]
  have h : ‖u.val.det‖ = 1 := le_antisymm (le u hu) (by nlinarith [le _ (H.inv_mem hu), norm_nonneg u.val.det])
  have a := Valued.toNormedField.norm_le_one_iff.1 h.le
  refine le_antisymm a (le_of_not_gt fun hl => ?_)
  exact absurd (Valued.toNormedField.norm_lt_one_iff.2 hl) (not_lt.2 h.ge)

theorem det_mem_unitsCongruentOne_of_condition {ℓ : ℕ} {w : RamanujanSelberg.Pl L.K} {H : Subgroup (GL' L w)} (hH : IsCompact (H : Set (GL' L w)))
    {u : GL' L w} (hu : u ∈ H) (hV : GeneralLinearGroup.det u ∈ DeterminantCongruenceCondition L ℓ w) : GeneralLinearGroup.det u ∈ UnitsCongruentOne₂ ℓ w := by
  unfold DeterminantCongruenceCondition at hV
  split_ifs at hV with h
  · exact hV
  · refine ⟨det_unit hH hu, ?_⟩
    rw [lℓ_one h]
    exact le_trans (Valued.v.map_sub _ _) (by rw [det_unit hH hu, map_one, max_self])

theorem exists_ell (S : Set (RamanujanSelberg.Pl L.K)) (hS : S.Finite) (avoid : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 3 ≤ ℓ ∧ ℓ ≠ avoid ∧ ∀ w ∈ S, (ℓ : 𝓞 L.K) ∉ w.asIdeal := by
  have hb : {p : ℕ | p.Prime ∧ ∃ w ∈ S, (p : 𝓞 L.K) ∈ w.asIdeal}.Finite := by
    refine (hS.biUnion (t := fun w => {p : ℕ | p.Prime ∧ (p : 𝓞 L.K) ∈ w.asIdeal}) fun w _ =>
      Set.Subsingleton.finite fun p hp q hq => ?_).subset ?_
    · by_contra hne
      obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp.1 hq.1).2 hne))
      refine w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      have e' : (a : 𝓞 L.K) * (p : 𝓞 L.K) + (b : 𝓞 L.K) * (q : 𝓞 L.K) = 1 := by exact_mod_cast congrArg (Int.cast (R := 𝓞 L.K)) e
      rw [← e']
      exact add_mem (Ideal.mul_mem_left _ _ hp.2) (Ideal.mul_mem_left _ _ hq.2)
    · rintro p ⟨hp, w, hw, hm⟩
      exact Set.mem_biUnion hw ⟨hp, hm⟩
  obtain ⟨ℓ, h1, h2⟩ := Nat.infinite_setOfPred_prime.exists_notMem_finset (hb.toFinset ∪ {2, avoid})
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  have h1' : ℓ.Prime := h1
  refine ⟨ℓ, h1', by have := h1'.two_le; omega, h2.2.2, fun w hw hm => h2.1 ⟨h1', w, hw, hm⟩⟩

variable [IsTotallyComplex L.K] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem one_level (hc : HalfChar L) (hP : ∀ m : ℤ, TwistedCohomologyAtShift L m) (m : ℤ) {wt : (L.K →+* ℂ) → Fin L.N → ℤ}
    (σ : Representation ℂ (GL (Fin L.N) L.K) V) (hσ : ArtinGalois.RCt.IsWt wt σ) {U U' : Subgroup (FiniteAdelicGL₁₂ L)}
    {Uw Uw' : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S S' : Set (RamanujanSelberg.Pl L.K)} (hL : Lev L U Uw S)
    (hL' : Lev L U' Uw' S') (hN : Nice U U') (hS : S ⊆ S') (hoff : ∀ w ∉ S', Uw' w = Uw w)
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hab : ∀ w, (ℓ : 𝓞 L.K) ∈ w.asIdeal → w ∈ S')
    (hV : ∀ w, ∀ u ∈ Uw' w, GeneralLinearGroup.det u ∈ UnitsCongruentOne₂ ℓ w)
    {φ : RamanujanSelberg.G L.K L.N → ℂ} {pos : 0 < L.N} (hcu : RamanujanSelberg.IsCuspForm φ) {A : RamanujanSelberg.Pl L.K → Multiset ℂ} (hsph : ArtinGalois.Aut.Sph φ)
    (hra : RegAlgX L ⟨L.N, pos, φ, hcu⟩ ((m : ℝ) + 1 / 2))
    (hA : ∀ w ∉ S, ∃ a, RamanujanSelberg.Sat w φ a ∧ A w = shift L w ((m : ℝ) + 1 / 2) a)
    (hne : ∃ i, GeneralisedEigenspace L U σ S A i ≠ ⊥) :
    (∀ i < β L, GeneralisedEigenspace L U' σ S' A i = ⊥) ∧
    (∀ d, ∀ τ : ∀ w, LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N, (∀ w, ArtinGalois.Aut.Loc w φ (τ w)) →
      d = ∏ᶠ w, Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (τ w) (Uw' w)) → Module.finrank ℂ (GeneralisedEigenspace L U' σ S' A (β L)) = d) ∧
    ∀ W : Submodule ℂ (HcV L U' σ (β L)), W ≤ GeneralisedEigenspace L U' σ S' A (β L) →
      (∀ T, HkS L U' σ S' (β L) T → ∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = GeneralisedEigenspace L U' σ S' A (β L) := by
  obtain ⟨c, hcn, hcs, hcr⟩ := hc
  obtain ⟨χ, k, hodd, hn, hcont, hq, hk⟩ := half_exp hcn fun τ => let ⟨l, q1, _, q3⟩ := hcr τ; ⟨l, q1, fun z hz => let ⟨r, hr⟩ := q3 z hz; ⟨r, by rw [hr, hcn]; simp⟩⟩
  obtain ⟨ρ, hρk, hρ⟩ := exists_rho hℓ hodd hn hcont hq hk
  have hℓ0 : ℓ ≠ 0 := by omega
  let mm : InfinitePlace L.K → ℤ := fun w => (k w + 1) / 2
  have hmm : ∀ w, k w = 2 * mm w - 1 := fun w => by
    obtain ⟨r, hr⟩ := hodd w
    show k w = 2 * ((k w + 1) / 2) - 1
    omega
  have hwt := isWt_S L (sqrtNormTwistCharacter ρ) mm (sqrtNormTwistCharacter_principal_eq_prod hρ hρk hmm) σ hσ
  have hη : ∀ u ∈ U', ed (sqrtNormTwistCharacter ρ) u = 1 := fun u hu => sqrtNormTwistCharacter_eq_one_of_congruent hρ _ fun v => by
    have e : fv v (finiteIdeleInclusion (GeneralLinearGroup.det u)) = GeneralLinearGroup.det (at' v u) :=
      Units.ext (ArtinGaloisProofs.NormDetTwistShift.det_at L u v)
    rw [e]
    exact hV v _ ((mem_U hL'.1 u).1 hu v)
  have hA' : ∀ w, w ∉ S' → ∃ a, RamanujanSelberg.Sat w (twr ρ φ) a ∧
      ∀ (j : Fin (L.N + 1)) (ϖ : (w.adicCompletion L.K)ˣ) t, RamanujanSelberg.Unif w ϖ → IsLoc L w j ϖ t →
        ev L w j (shift L w (((m + 1 : ℤ) : ℝ)) a) = (ed (sqrtNormTwistCharacter ρ) t : ℂ) * ev L w j (A w) := fun w hw => by
    obtain ⟨a, ha, hAw⟩ := hA w fun h => hw (hS h)
    obtain ⟨ϖ₀, h₀⟩ := ArtinGaloisProofs.e_tw.exists_unif w
    have hwl : (ℓ : 𝓞 L.K) ∉ w.asIdeal := fun h => hw (hab w h)
    refine ⟨_, satake_characterTwist hρ hρk hwl ha h₀, fun j ϖ t hϖ ht => ?_⟩
    rw [hAw, ← ev_shift_half_characterTwist hρ hwl ((m : ℝ) + 1 / 2) a h₀ j (Nat.le_of_lt_succ j.2) hϖ ht]
    push_cast
    ring_nf
  choose fa hfa using hA'
  let A' : RamanujanSelberg.Pl L.K → Multiset ℂ := fun w => if h : w ∉ S' then shift L w (((m + 1 : ℤ) : ℝ)) (fa w h) else 0
  have hev : ∀ w ∉ S', ∀ (j : Fin (L.N + 1)) (ϖ : (w.adicCompletion L.K)ˣ) t, RamanujanSelberg.Unif w ϖ → IsLoc L w j ϖ t →
      ev L w j (A' w) = (ed (sqrtNormTwistCharacter ρ) t : ℂ) * ev L w j (A w) := fun w hw j ϖ t h1 h2 => by
    simp only [A', dif_pos hw]
    exact (hfa w hw).2 j ϖ t h1 h2
  have hG := fun i => map_hiso_GE_eq_GE_twist σ (sqrtNormTwistCharacter ρ) hη hL' hev i
  have hbot : ∀ i, GeneralisedEigenspace L U' (tw σ (sqrtNormTwistCharacter ρ)) S' A' i = ⊥ ↔ GeneralisedEigenspace L U' σ S' A i = ⊥ := fun i => by
    rw [← hG, Submodule.map_eq_bot_iff]
  obtain ⟨i₀, hi₀⟩ := hne
  have hne' : GeneralisedEigenspace L U' σ S' A i₀ ≠ ⊥ := fun hb => by
    obtain ⟨x, hx, xne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi₀
    have := GE_incl σ hL hL' hN hS hoff hx
    rw [hb, Submodule.mem_bot] at this
    exact xne (cohomologyMap_inclusion_injective σ hL hL' hN.1 i₀ (this.trans (map_zero _).symm))
  obtain ⟨h1, h2, h3⟩ := hP (m + 1) _ (tw σ (sqrtNormTwistCharacter ρ)) hwt U' Uw' S' ⟨L.N, pos, twr ρ φ, isCuspForm_characterTwist hρk hcu⟩ A' rfl hL'
    (spherical_characterTwist hρ hρk hℓ0 hsph) (regAlg_characterTwist hρ hρk hodd hra)
    (fun w hw => ⟨fa w hw, (hfa w hw).1, dif_pos hw⟩) ⟨i₀, fun h => hne' ((hbot i₀).1 h)⟩
  refine ⟨fun i hi => (hbot i).1 (h1 i hi), fun d τ hτ hd => ?_, GE_irreducible_of_twist σ (sqrtNormTwistCharacter ρ) hη hL' (hG _) h3⟩
  rw [← h2 d ⟨fun w => twI hρ hℓ0 w (τ w), fun w => localComponent_characterTwist hρ hρk hℓ0 w (τ w) hcu.ne (hτ w), ?_⟩, ← hG]
  · exact (LinearEquiv.finrank_map_eq _ _).symm
  · rw [hd]
    exact finprod_congr fun w => (finrank_fix_localTwist hρ hℓ0 w (τ w) _ fun u hu => character_localIdele_eq_one_of_congruent hρ (hV w u hu)).symm

end ArtinGaloisProofs.HalfIntegralShiftReduction

import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.InductionMatching
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k K : Fld} [NumberField k] [NumberField K]
theorem ind_main' (I : In) (h : k ≤ K) {A' : Isob K} {θ : G → ℂ}
    (hφ : ∀ u ∈ Gal K, ∀ g, restrictConjCharacter (Gal K) 1 θ (u⁻¹ * g * u) = restrictConjCharacter (Gal K) 1 θ g) (m : MatchesAlmostEverywhere₂ A' θ) :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, 0 ∉ t ∧ eulerPolynomial₂ t = CMBaseChange.inducedEulerFactor h A' (PolarisedDeformation.pt k P hP).v ∧
      ∀ g ∈ WW k P, induceCharacter (Gal k) (Gal K) (restrictConjCharacter (Gal K) 1 θ) g = (t.map (· ^ (-deg k P g))).sum := by
  obtain ⟨u, Bm, hBm⟩ := m
  obtain ⟨Bs, hBs⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (sph_ev I A')
  obtain ⟨n, n0, hn⟩ := CharactersWithLocalConditions.ram_finite K
  refine ⟨Bm ∪ Bs ∪ n.primeFactors, fun P hP o => ?_⟩
  have o1 : Off Bm P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_left _ m))
  have o2 : Off Bs P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_right _ m))
  have o3 : Off n.primeFactors P := fun p m => o p (Finset.mem_union_right _ m)
  choose s hs using exists_s h P hP
  have data : ∀ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, ∃ t : Multiset ℂ, 0 ∉ t ∧
      AutomorphicTensorProduct.eulerPolynomial₂ t = Polynomial.expand ℂ (AutomorphicTensorProduct.fd h w) (AutomorphicTensorProduct.eulerPolynomial₂ (satI A' w)) ∧ ∀ g ∈ WW k P,
        induceCharacter (WW k (s w • P)) (WW K (s w • P)) (restrictConjCharacter (Gal K) 1 θ) (s w * g * (s w)⁻¹) = (t.map (· ^ (-deg k P g))).sum := fun w hw => by
    obtain ⟨hsk, hsu⟩ := hs w hw
    have hQ := WeilDeligneTheory.max_smul (s w) hP
    have hyv : (PolarisedDeformation.pt K (s w • P) hQ).v = w := IsDedekindDomain.HeightOneSpectrum.ext hsu
    have oQ1 : Off Bm (s w • P) := AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o1
    have sph : SphI A' w := hyv ▸ hBs _ hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o2)
    obtain ⟨f, f0, hq', hind⟩ := ind_term (x := PolarisedDeformation.pt k (s w • P) hQ) (y := PolarisedDeformation.pt K (s w • P) hQ) ⟨h, rfl⟩
      (fun a ha => hn _ (LocalLanglandsCorrespondence.ml.off_ne n0 hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o3)) (Subgroup.mem_inf.1 ha).1)
      (restrictConjCharacter (Gal K) 1 θ) (fun d => ((satI A' w).map (· ^ (-d))).sum)
      (fun a ha g => hφ a (W_le (k := K) _ hQ ha) g)
      (fun a ha => by
        have ak : a ∈ Gal K := W_le (k := K) _ hQ ha
        rw [restrictConjCharacter_of_mem ak]
        simp only [inv_one, one_mul, mul_one]
        have := hBm _ hQ oQ1 a ha
        rw [hyv] at this
        exact this)
      (fun a ha => restrictConjCharacter_of_not_mem ha)
    have hfd : AutomorphicTensorProduct.fd h w = f := by
      have p1 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k (s w • P) hQ)
      have p2 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt K (s w • P) hQ)
      rw [← hyv, AutomorphicTensorProduct.fd, PolarisedDeformation.ka.under_place_point h _ hQ]
      have := Nat.log_pow p1.2.2.1 f
      rw [← hq', p1.2.2.2, p2.2.2.2] at this
      exact this
    obtain ⟨t, t0, te, tsum⟩ := roots_S (satI A' w) (LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I sph) f f0
    refine ⟨t, t0, by rw [hfd, te], fun g hg => ?_⟩
    have hc := WeilDeligneTheory.weil.conj (PolarisedDeformation.pt k P hP) (s w) (s w * g * (s w)⁻¹) hsk
    have hg' : s w * g * (s w)⁻¹ ∈ (PolarisedDeformation.pt k (s w • P) hQ).W := hc.1.2 (by
      have e0 : (s w)⁻¹ * (s w * g * (s w)⁻¹) * s w = g := by group
      rw [e0]; exact hg)
    have hdg : deg k (s w • P) (s w * g * (s w)⁻¹) = deg k P g := by
      refine hc.2.trans ?_
      have e0 : (s w)⁻¹ * (s w * g * (s w)⁻¹) * s w = g := by group
      rw [e0]; rfl
    have hdg' : deg (PolarisedDeformation.pt k (s w • P) hQ).k (PolarisedDeformation.pt k (s w • P) hQ).P (s w * g * (s w)⁻¹) = deg k P g := hdg
    refine (hind _ hg').trans ?_
    rw [hdg', tsum]
  choose! t ht using data
  refine ⟨∑ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, t w, fun h0 => ?_, ?_, fun g hg => ?_⟩
  · obtain ⟨w, hw, e⟩ := Multiset.mem_sum.1 h0
    exact (ht w hw).1 e
  · rw [LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum, CMBaseChange.inducedEulerFactor]
    exact Finset.prod_congr rfl fun w hw => (ht w hw).2.1
  · have gk := W_le P hP hg
    rw [induceCharacter, subgroupExtendByZero_of_mem₂ _ gk, LocalLanglandsCorrespondence.ml.sum_map_finset_sum]
    refine (decomp_f h P hP s hs _ hφ hg).trans (Finset.sum_congr rfl fun w hw => (ht w hw).2.2 g hg)
end SolubleTowers.InductionMatching
namespace DworkFamily.BrauerGaloisStep
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.InductionMatching
theorem mtI (I : AutomorphicTensorProduct.In) : MtI := fun k K _ _ h A A' θ hφ m u W => by
  obtain ⟨B, hB⟩ := ind_main' (k := k) I h hφ m
  obtain ⟨B', hB'⟩ := LocalLanglandsCorrespondence.pg.off_of_ev ((sph_ev I A).and W)
  refine ⟨u, B ∪ B', fun P hP o g hg => ?_⟩
  obtain ⟨t, t0, te, tg⟩ := hB P hP fun p m => o p (Finset.mem_union_left _ m)
  obtain ⟨s, e⟩ := hB' P hP fun p m => o p (Finset.mem_union_right _ m)
  rw [tg g hg]
  have e2 : eulerPolynomial₂ (satI A (PolarisedDeformation.pt k P hP).v) = eulerPolynomial₂ t := by rw [e, te, fin_eq]
  rw [BaseChangeAndInduction.SupportCharacterSeparation.eul_inj (LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I s) (fun a m z => t0 (z ▸ m)) e2]
end DworkFamily.BrauerGaloisStep

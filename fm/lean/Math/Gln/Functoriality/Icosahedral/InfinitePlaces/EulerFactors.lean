import Gln.Functoriality.Icosahedral.InfinitePlaces.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.SatakeBounds
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IcosahedralArtin.ArtinArchimedeanExactness.ArtinBrauerEulerFactors
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.InductionMatching
open BaseChangeAndInduction.UnitarityOfLifts (sa_spec)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem eventually_spherical (A : Isob k) : ∀ᶠ v in cofinite, SphI A v := by
  induction A using Multiset.induction_on with
  | empty => exact .of_forall fun v π m => by simp at m
  | cons π A ih =>
    rcases isEmpty_or_nonempty (AutomorphicTensorProduct.Pl k) with e | ⟨⟨v⟩⟩
    · exact .of_forall fun v => e.elim v
    filter_upwards [ih, (BaseChangeAndInduction.Main.glob k _ π.f v π.2).2.2.2.2.2.2.2.2.2.2.2.2] with v a b ρ m
    rcases Multiset.mem_cons.1 m with rfl | m
    exacts [b, a ρ m]
theorem satNe {Z : Isob k} {v : AutomorphicTensorProduct.Pl k} (hs : SphI Z v) : ∀ a ∈ satI Z v, a ≠ 0 := fun a ha => by
  obtain ⟨π, m, h⟩ := Multiset.mem_bind.1 ha
  have sp := sa_spec BaseChangeAndInduction.Main.glob π v (hs π m)
  rw [sp.2] at h
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
  exact RankinSelbergTheory.hecke_ne sp.1 i
theorem exists_eulerFactor_eq_induced_eq_sum (h : k ≤ K) {A' : Isob K} {θ : G → ℂ} (c : Chf K θ) (m : MatchesAlmostEverywhere₂ A' θ) :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, 0 ∉ t ∧ eulerPolynomial₂ t = CMBaseChange.inducedEulerFactor h A' (PolarisedDeformation.pt k P hP).v ∧
      ∀ g ∈ WW k P, induceCharacter (Gal k) (Gal K) (restrictConjCharacter (Gal K) 1 θ) g = (t.map (· ^ (-deg k P g))).sum := by
  obtain ⟨n', ρ, -, tr⟩ := c
  obtain ⟨u, Bm, hBm⟩ := m
  obtain ⟨Bs, hBs⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (eventually_spherical A')
  obtain ⟨n, n0, hn⟩ := CharactersWithLocalConditions.ram_finite K
  have hφ := res_cls tr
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
    obtain ⟨t, t0, te, tsum⟩ := roots_S (satI A' w) (satNe sph) f f0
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

theorem res_ext {H : Subgroup G} (f : H → ℂ) : restrictConjCharacter H 1 (subgroupExtendByZero₃ f) = subgroupExtendByZero₃ f := funext fun g => by
  by_cases hg : g ∈ H
  · rw [res1 hg]
  · rw [restrictConjCharacter_of_not_mem hg, subgroupExtendByZero_of_not_mem _ hg]
theorem eul_nsmul (n : ℕ) (s : Multiset ℂ) : eulerPolynomial₂ (n • s) = eulerPolynomial₂ s ^ n := by
  simp [eulerPolynomial₂, Multiset.map_nsmul, Multiset.prod_nsmul]
theorem eul_add (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by
  simp [eulerPolynomial₂, Multiset.map_add]
theorem characterFn_extendZero {χ : Gal K →* ℂˣ} (h : HasFiniteLevel₅ χ) : Chf K (subgroupExtendByZero₃ fun g => (χ g : ℂ)) := by
  obtain ⟨N, fN, hN⟩ := h
  refine ⟨1, (Matrix.scalar (Fin 1)).toMonoidHom.comp ((Units.coeHom ℂ).comp χ), ⟨N, fN, fun g hg => ?_⟩, fun g => ?_⟩
  · simp [hN g hg]
  · rw [subgroupExtendByZero_of_mem₂ _ g.2]; simp
theorem pw (f : ℂ → ℂ) (s t : Multiset ℂ) : ((s + t).map f).sum = (s.map f).sum + (t.map f).sum := by
  simp [Multiset.map_add]
theorem pwS {J : Type} [Fintype J] (f : ℂ → ℂ) (n : J → ℕ) (t : J → Multiset ℂ) :
    ((∑ i, n i • t i).map f).sum = ∑ i, (n i : ℂ) * ((t i).map f).sum := by
  have e := map_sum ((Multiset.sumAddMonoidHom (M := ℂ)).comp (Multiset.mapAddMonoidHom f)) (fun i => n i • t i) Finset.univ
  refine Eq.trans e (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_nsmul, nsmul_eq_mul]; rfl
end IcosahedralArtin.ArtinArchimedeanExactness.ArtinBrauerEulerFactors
namespace IcosahedralArtin.ArtinArchimedeanExactness
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.InductionMatching IcosahedralArtin.ArtinArchimedeanExactness.ArtinBrauerEulerFactors
theorem artEul : IcosahedralArtin.ArtinArchimedeanExactness.ArtinEulerFactors := by
  intro k _ θ A hA J _ m K _ h χ η hc hθ
  have hd : ∀ i, ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, eulerPolynomial₂ t = CMBaseChange.inducedEulerFactor (h i) (CMBaseChange.heckeCharIsobaric (η i)) (PolarisedDeformation.pt k P hP).v ∧
      ∀ g ∈ WW k P, induceCharacter (Gal k) (Gal (K i)) (subgroupExtendByZero₃ fun g => (χ i g : ℂ)) g = (t.map (· ^ (-deg k P g))).sum := fun i => by
    obtain ⟨B, hB⟩ := exists_eulerFactor_eq_induced_eq_sum (h i) (characterFn_extendZero (hc i).1) (matchesAlmostEverywhere_character SolubleTowers.art (hc i).1 (hc i).2)
    refine ⟨B, fun P hP o => ?_⟩
    obtain ⟨t, -, t1, t2⟩ := hB P hP o
    rw [res_ext] at t2
    exact ⟨t, t1, t2⟩
  choose B hB using hd
  obtain ⟨-, B0, h0⟩ := hA
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := B0 ∪ Finset.univ.biUnion B) fun P hP o => ?_
  have o0 : Off B0 P := fun p q => o p (Finset.mem_union_left _ q)
  have oi : ∀ i, Off (B i) P := fun i p q => o p (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, q⟩))
  choose t t1 t2 using fun i => hB i P hP (oi i)
  have e : satI A (PolarisedDeformation.pt k P hP).v + ∑ i, (-m i).toNat • t i = ∑ i, (m i).toNat • t i := sat_eq (k := k) P hP fun g hg => by
    rw [pw, pwS, pwS, ← h0 P hP o0 g hg, hθ g (W_le P hP hg), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [t2 i g hg]
    have c : (m i : ℂ) = (m i).toNat - (-m i).toNat := by
      have := Int.toNat_sub_toNat_neg (m i)
      exact_mod_cast this.symm
    rw [c]; ring
  have e2 := congrArg eulerPolynomial₂ e
  rw [eul_add, LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum, LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum] at e2
  simp only [eul_nsmul, t1] at e2
  exact e2
end IcosahedralArtin.ArtinArchimedeanExactness
end

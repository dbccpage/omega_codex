import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace pg
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem ex_prime (v : AutomorphicTensorProduct.Pl k) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := by
  have hn := Ideal.absNorm_mem v.asIdeal
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  generalize Ideal.absNorm v.asIdeal = n at hn h1 h0
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have pp := Nat.minFac_prime h1
    rw [hm, Nat.cast_mul] at hn
    rcases v.isPrime.mem_or_mem hn with h | h
    · exact ⟨_, pp, h⟩
    · have m0 : m ≠ 0 := fun e => h0 (by rw [hm, e, mul_zero])
      have m1 : m ≠ 1 := fun e => by
        rw [e, Nat.cast_one] at h
        exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
      exact ih m (by nlinarith [pp.two_le, Nat.pos_of_ne_zero m0]) h m1 m0
theorem off_of_ev {Q : AutomorphicTensorProduct.Pl k → Prop} (h : ∀ᶠ v in cofinite, Q v) :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → Q (PolarisedDeformation.pt k P hP).v := by
  choose p pp hp using ex_prime (k := k)
  have hf : {v | ¬ Q v}.Finite := Filter.eventually_cofinite.1 h
  refine ⟨hf.toFinset.image p, fun P hP o => ?_⟩
  by_contra q
  have m : (PolarisedDeformation.pt k P hP).v ∈ hf.toFinset := hf.mem_toFinset.2 q
  refine o _ (Finset.mem_image_of_mem p m) (pp _) ?_
  exact (LB.mem_pt (k := k) (hP := hP)).1 (hp _)
theorem place_point_of_placePoint (v : AutomorphicTensorProduct.Pl k) : (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).v = v :=
  IsDedekindDomain.HeightOneSpectrum.ext (ptV k v).ov
theorem ev_of_off {Q : AutomorphicTensorProduct.Pl k → Prop} {B : Finset ℕ} (h : ∀ P hP, Off B P → Q (PolarisedDeformation.pt k P hP).v) : ∀ᶠ v in cofinite, Q v :=
  (LB.PrimesOverFinset₂ k B).eventually_cofinite_notMem.mono fun v hv => by
    have := h _ (ptV k v).max (LB.not_mem_badPlaces_iff.1 hv)
    rwa [place_point_of_placePoint] at this
theorem satake_isobaric_singleton₂ (π : CF k) (v : AutomorphicTensorProduct.Pl k) : satI {π} v = sat (π.f.loc v) := by
  simp [satI]
theorem ne_zero_of_mem_satake_isobaric (I : In) {A : Isob k} {v : AutomorphicTensorProduct.Pl k} (s : SphI A v) : ∀ a ∈ satI A v, a ≠ 0 := fun a m => by
  obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 m
  exact BaseChangeAndInduction.SupportCharacterSeparation.sat_ne I.glob _ π.2 (s π hπ) a m
theorem real_of_weakAutInduction (I : In) (h3 : InducedEulerFactors) (c : UnitaryHeckeCharacterOver k) {A : Isob k} (u : Unit A)
    (W : IsWeakAutomorphicInduction c.le {cf c.χ.cusp one_pos} A) : Real A c.R := by
  obtain ⟨B, hB⟩ := h3 k c
  obtain ⟨B', hB'⟩ := off_of_ev ((sph_ev I A).and W)
  refine ⟨u, B ∪ B', fun P hP o g hg => ?_⟩
  obtain ⟨t, t0, -, te, tg⟩ := hB P hP fun p m => o p (Finset.mem_union_left _ m)
  obtain ⟨s, e⟩ := hB' P hP fun p m => o p (Finset.mem_union_right _ m)
  rw [tg g hg]
  have e2 : eulerPolynomial₂ (satI A (PolarisedDeformation.pt k P hP).v) = eulerPolynomial₂ t := by
    rw [e, te]
    simp only [← BaseChangeAndInduction.mem_placesOver₆, Set.mem_ofPred_eq, finprod_mem_finset_eq_prod, satake_isobaric_singleton₂]
  rw [BaseChangeAndInduction.SupportCharacterSeparation.eul_inj (ne_zero_of_mem_satake_isobaric I s) (fun a m z => t0 (z ▸ m)) e2]
theorem realises_of_weakBaseChange (h : k ≤ k') {A : Isob k} {A' : Isob k'} {Θ Θ' : Ideal Zb → G → ℂ} (W : WBC h A A') (u : Unit A')
    (R : Real A Θ) (e : ∀ P hP, Θ' P = restrictConjCharacter (PolarisedDeformation.pt k' P hP).W 1 (Θ P)) : Real A' Θ' := by
  obtain ⟨-, B, hB⟩ := R
  obtain ⟨B', hB'⟩ := off_of_ev W
  refine ⟨u, B ∪ B', fun P hP o g hg => ?_⟩
  have r := hB P hP (fun p m => o p (Finset.mem_union_left _ m))
  have s := hB' P hP fun p m => o p (Finset.mem_union_right _ m)
  obtain ⟨-, f, f0, q, d, -⟩ := LocalCoefficients.Loc.WeilGroupRankOne.weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt k' P hP) ⟨h, rfl⟩
  have fdv : fd h (PolarisedDeformation.pt k' P hP).v = f := by
    have p1 := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi (PolarisedDeformation.pt k P hP)).2.2
    have p2 := (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi (PolarisedDeformation.pt k' P hP)).2.2
    rw [fd, PolarisedDeformation.ka.under_place_point h P hP]
    exact (congrArg₂ Nat.log p1.2.symm p2.2.symm).trans (by rw [q]; exact Nat.log_pow p1.1 f)
  have ev : Θ' P g = Θ P g := by
    rw [e P hP]
    simp [restrictConjCharacter, subgroupExtendByZero₃, hg]
  rw [ev, r g ((LocalCoefficients.Loc.WeilGroupRankOne.weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt k' P hP) ⟨h, rfl⟩).1.symm ▸ hg |>.1), s, PolarisedDeformation.ka.under_place_point h P hP, fdv, show deg k P g = f * deg k' P g from d g hg, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp]
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  ring
end pg
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem real_of_weakAutInduction (I : In) (h3 : InducedEulerFactors) (c : UnitaryHeckeCharacterOver k) {A : Isob k} (u : Unit A)
    (W : IsWeakAutomorphicInduction c.le {cf c.χ.cusp one_pos} A) : Real A c.R := pg.real_of_weakAutInduction I h3 c u W
theorem realises_restrict_of_weakBaseChange (h : k ≤ k') {A : Isob k} {A' : Isob k'} {Θ Θ' : Ideal Zb → G → ℂ} (W : WBC h A A') (u : Unit A')
    (R : Real A Θ) (e : ∀ P hP, Θ' P = restrictConjCharacter (PolarisedDeformation.pt k' P hP).W 1 (Θ P)) : Real A' Θ' := pg.realises_of_weakBaseChange h W u R e
end
end LocalLanglandsCorrespondence

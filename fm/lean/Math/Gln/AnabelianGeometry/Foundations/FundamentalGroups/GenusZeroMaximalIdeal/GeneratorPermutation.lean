import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.CoherentLift

namespace PadicSections
namespace G
namespace GenusZeroMaximalIdealLemmas

open PadicSections.G.HE

noncomputable section

open Classical

variable {K : Type} [Field K]

namespace In

variable (I : In K)

section

variable (h3 : I.O3) {l : ℕ} {Km : ℕ → IntermediateField K (Cl K)} (hk : I.IsFixingGaloisTower l Km)
  (xs : ℕ → I.UnionResidueField) (s0 : Finset I.UnionResidueField)

def generatorPermutation (g : GK K) (i : ℕ) (v : I.stableOrbitFinset h3 hk xs s0 i) : I.stableOrbitFinset h3 hk xs s0 i :=
  ⟨I.unionTransport h3 g v, I.unionTransport_mem_stableOrbitFinset h3 hk xs s0 g v.2⟩

theorem orbitPolynomialEval_rename_generatorPermutation (g : GK K) (i : ℕ) (Q : MvPolynomial (I.stableOrbitFinset h3 hk xs s0 i) ℤ) :
    I.orbitPolynomialEval h3 hk xs s0 i (MvPolynomial.rename (I.generatorPermutation h3 hk xs s0 g i) Q) =
      I.unionTransport h3 g (I.orbitPolynomialEval h3 hk xs s0 i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp [orbitPolynomialEval]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    simp [orbitPolynomialEval, generatorPermutation]

theorem galois_smul_quotient_mk (g : GK K) (a : I.UnionSubring) :
    (letI := I.unionResidueFieldMulSemiringAction h3; g • Ideal.Quotient.mk I.mm a) =
      Ideal.Quotient.mk I.mm (I.unionTransport h3 g a) := rfl

theorem galois_smul_orbitPolynomialEval (g : GK K) (i : ℕ) (Q : MvPolynomial (I.stableOrbitFinset h3 hk xs s0 i) ℤ) :
    (letI := I.unionResidueFieldMulSemiringAction h3; g • Ideal.Quotient.mk I.mm (I.orbitPolynomialEval h3 hk xs s0 i Q)) =
      Ideal.Quotient.mk I.mm (I.orbitPolynomialEval h3 hk xs s0 i
        (MvPolynomial.rename (I.generatorPermutation h3 hk xs s0 g i) Q)) := by
  rw [orbitPolynomialEval_rename_generatorPermutation]; rfl

theorem galois_smul_mem_stageSubring (g : GK K) (i : ℕ) {x : I.UnionResidueField} (hx : x ∈ I.stageSubring h3 hk xs s0 i) :
    (letI := I.unionResidueFieldMulSemiringAction h3; g • x) ∈ I.stageSubring h3 hk xs s0 i := by
  obtain ⟨Q, rfl⟩ := I.exists_mk_orbitPolynomialEval_eq h3 hk xs s0 i hx
  rw [galois_smul_orbitPolynomialEval]
  exact I.mk_orbitPolynomialEval_mem_stageSubring h3 hk xs s0 i _

def stageLevel₂ (m : ℕ) : ℕ := Nat.find (I.exists_level_forall_mem_finset h3 (I.stableOrbitFinset h3 hk xs s0 m))

theorem mem_level_stageLevel (m : ℕ) : ∀ a ∈ I.stableOrbitFinset h3 hk xs s0 m,
    (a : I.U → Cl K) ∈ I.DF (I.stageLevel₂ h3 hk xs s0 m) :=
  Nat.find_spec (I.exists_level_forall_mem_finset h3 (I.stableOrbitFinset h3 hk xs s0 m))

theorem stageLevel_monotone : Monotone (I.stageLevel₂ h3 hk xs s0) := by
  intro m m' hmm
  exact Nat.find_mono fun n hn a ha => hn a (I.stableOrbitFinset_mono h3 hk xs s0 hmm ha)

theorem stageGenerators_subset_levelImage (m : ℕ) : I.stageGenerators h3 hk xs s0 m ⊆ I.levelImage₂ h3 (I.stageLevel₂ h3 hk xs s0 m) := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, I.mem_level_stageLevel h3 hk xs s0 m a ha, a.2, rfl⟩

end

end In
end
end GenusZeroMaximalIdealLemmas
end G
end PadicSections

namespace PadicSections
namespace G
namespace GenusZeroMaximalIdealLemmas

open PadicSections.G.HE

noncomputable section

open Classical

variable {K : Type} [Field K]

namespace In

variable (I : In K)

section

variable (h3 : I.O3) {l : ℕ} {Km : ℕ → IntermediateField K (Cl K)} (hk : I.IsFixingGaloisTower l Km)
  (xs : ℕ → I.UnionResidueField) (s0 : Finset I.UnionResidueField)

theorem coherentLift_apply_mem_constants {p : ℕ} (hc : I.Consts p) (hxs : Function.Surjective xs) (x : I.UnionResidueField) (u : I.U) :
    (I.coherentLift h3 hk xs s0 hxs x : I.U → Cl K) u ∈ kSet (K := K) p := by
  obtain ⟨m, hm⟩ := (I.mem_unionSubring h3).1 (I.coherentLift h3 hk xs s0 hxs x).2
  exact hc m _ hm u

theorem sixD_evalDefinableFunction (hxs : Function.Surjective xs) (i : ℕ) :
    ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ u, below (I.pl u) ∉ S →
      (I.coherentLift h3 hk xs s0 hxs 1 : I.U → Cl K) u = 1 ∧
      (∀ x ∈ I.stageSubring h3 hk xs s0 i, ∀ y ∈ I.stageSubring h3 hk xs s0 i,
        (I.coherentLift h3 hk xs s0 hxs (x + y) : I.U → Cl K) u =
          (I.coherentLift h3 hk xs s0 hxs x : I.U → Cl K) u + (I.coherentLift h3 hk xs s0 hxs y : I.U → Cl K) u ∧
        (I.coherentLift h3 hk xs s0 hxs (x * y) : I.U → Cl K) u =
          (I.coherentLift h3 hk xs s0 hxs x : I.U → Cl K) u * (I.coherentLift h3 hk xs s0 hxs y : I.U → Cl K) u) ∧
      (∀ (g : GK K), ∀ x ∈ I.stageSubring h3 hk xs s0 i,
        (I.coherentLift h3 hk xs s0 hxs (letI := I.unionResidueFieldMulSemiringAction h3; g • x) : I.U → Cl K) (I.act g u) =
          g ((I.coherentLift h3 hk xs s0 hxs x : I.U → Cl K) u)) := by
  obtain ⟨S, hS, hw⟩ := I.coherentLift_eq_orbitPolynomialEval_off_finite h3 hk xs s0 hxs i
  refine ⟨S, hS, fun u hu => ⟨?_, ?_, ?_⟩⟩
  · rw [hw 1 1 (by rw [map_one, map_one]) u hu, map_one]; rfl
  · intro x hx y hy
    obtain ⟨Qx, rfl⟩ := I.exists_mk_orbitPolynomialEval_eq h3 hk xs s0 i hx
    obtain ⟨Qy, rfl⟩ := I.exists_mk_orbitPolynomialEval_eq h3 hk xs s0 i hy
    refine ⟨?_, ?_⟩
    · rw [hw _ (Qx + Qy) (by rw [map_add, map_add]) u hu, hw _ Qx rfl u hu, hw _ Qy rfl u hu,
        map_add]; rfl
    · rw [hw _ (Qx * Qy) (by rw [map_mul, map_mul]) u hu, hw _ Qx rfl u hu, hw _ Qy rfl u hu,
        map_mul]; rfl
  · intro g x hx
    obtain ⟨Q, rfl⟩ := I.exists_mk_orbitPolynomialEval_eq h3 hk xs s0 i hx
    rw [hw _ _ (I.galois_smul_orbitPolynomialEval h3 hk xs s0 g i Q).symm (I.act g u) (by rwa [below_place_act_eq]),
      orbitPolynomialEval_rename_generatorPermutation, coe_unionTransport, functionTransport_apply_act, hw _ Q rfl u hu]

end

end In
end
end GenusZeroMaximalIdealLemmas
end G
end PadicSections

namespace PadicSections
namespace G
namespace GenusZeroMaximalIdealLemmas

open PadicSections.G.HE

noncomputable section

open Classical

namespace In

theorem o6_holds {K : Type} [Field K] (I : PadicSections.G.GenusZeroMaximalIdealLemmas.In K) (p l : ℕ) : I.O6 p l := by
  intro hU h2 h3 h4 hc Km hk h hcount
  letI := I.residueFieldStructure h
  obtain ⟨hcnt, s0, hs0⟩ := hcount
  obtain ⟨xs, hxs⟩ := exists_surjective_nat I.UnionResidueField
  letI := I.unionResidueFieldMulSemiringAction h3
  have hs0g : (s0 : Set I.UnionResidueField) ⊆ I.stageGenerators h3 hk xs s0 0 := fun x hx =>
    ⟨_, I.unionResidueLift_mem_stableOrbitFinset_of_mem h3 hk xs s0 hx 0, I.mk_unionResidueLift x⟩
  refine ⟨@HE.Datum.mk K _ I.UnionResidueField (I.residueFieldStructure h) (I.unionResidueFieldMulSemiringAction h3) (Set.range I.pl) (fun m => Subfield.closure (I.stageGenerators h3 hk xs s0 m))
    (fun m => Km (I.stageLevel₂ h3 hk xs s0 m)) (I.stageSubring h3 hk xs s0) (I.coherentLiftEvalAtPlace h3 hk xs s0 hxs),
    RingEquiv.refl _, rfl, ?om, ?ev,
    ⟨I.stageLevel₂ h3 hk xs s0, I.stageLevel_monotone h3 hk xs s0, fun m => rfl, ?lift⟩, ?evl, ?actl⟩
  case om =>
    refine ⟨fun a => I.prim_roots l hU h3 h4 a, fun m m' hmm =>
      Subfield.closure_mono (I.stageGenerators_mono h3 hk xs s0 hmm), fun x => ?_, ?_, fun m =>
      ⟨(I.stableOrbitFinset h3 hk xs s0 m).image (fun a => Ideal.Quotient.mk I.mm a), by
        rw [Finset.coe_image]; rfl⟩, ?_, hk.1.comp (I.stageLevel_monotone h3 hk xs s0),
      fun m => hk.2.1 _, ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := hxs x
      exact ⟨k, Subfield.subset_closure (I.seq_mem_stageGenerators h3 hk xs s0 k)⟩
    · intro m g x hx
      have hle : Subfield.closure (I.stageGenerators h3 hk xs s0 m) ≤
          (Subfield.closure (I.stageGenerators h3 hk xs s0 m)).comap (I.residueFieldGaloisAction₂ h3 g) := by
        refine Subfield.closure_le.2 ?_
        rintro _ ⟨a, ha, rfl⟩
        exact Subfield.subset_closure ⟨_, I.unionTransport_mem_stableOrbitFinset h3 hk xs s0 g ha, rfl⟩
      exact hle hx
    · intro m x _
      obtain ⟨P, hP, hcf, he⟩ := hs0 x
      exact ⟨P, hP, fun i => Subfield.closure_mono hs0g (hcf i), he⟩
    · intro m g hg x hx
      have hle : Subfield.closure (I.stageGenerators h3 hk xs s0 m) ≤
          (I.residueFieldGaloisAction₂ h3 (g : GK K)).eqLocusField (RingHom.id _) := by
        refine Subfield.closure_le.2 ?_
        rintro _ ⟨a, ha, rfl⟩
        show Ideal.Quotient.mk I.mm (I.unionTransport h3 g a) = Ideal.Quotient.mk I.mm a
        exact congrArg _ (Subtype.ext (hk.2.2.2 _ g hg a (I.mem_level_stageLevel h3 hk xs s0 m a ha)))
      exact hle hx
    · obtain ⟨z, hz, hzp⟩ := hk.2.2.1
      exact ⟨z, hk.1 (Nat.zero_le _) hz, hzp⟩
  case ev =>
    refine ⟨I.stageSubring_monotone h3 hk xs s0, I.exists_mem_stage_of_surjective h3 hk xs s0 hxs,
      fun i g x hx => I.galois_smul_mem_stageSubring h3 hk xs s0 g i hx, fun i =>
      ⟨(I.stableOrbitFinset h3 hk xs s0 i).image (fun a => Ideal.Quotient.mk I.mm a), by
        rw [Finset.coe_image]; rfl⟩, fun i => ?_⟩
    obtain ⟨S, hS, hP⟩ := I.sixD_evalDefinableFunction h3 hk xs s0 hxs i
    refine ⟨S, hS, ?_⟩
    rintro _ ⟨u, rfl⟩ hu
    obtain ⟨h1, hadd, hact⟩ := hP u hu
    dsimp only
    refine ⟨by rw [coherentLiftEvalAtPlace_place]; exact h1, fun x hx y hy => ?_, fun x _ => ?_,
      fun j _ x _ => rfl, fun g x hx => ?_⟩
    · simp only [coherentLiftEvalAtPlace_place]; exact hadd x hx y hy
    · rw [coherentLiftEvalAtPlace_place]; exact I.coherentLift_apply_mem_constants h3 hk xs s0 hc hxs x u
    · rw [← I.place_act, coherentLiftEvalAtPlace_place, coherentLiftEvalAtPlace_place]; exact hact g x hx
  case lift =>
    intro m x hx
    have hle : Subfield.closure (I.stageGenerators h3 hk xs s0 m) ≤
        I.levelImageSubfield h2 h3 h (I.stageLevel₂ h3 hk xs s0 m) :=
      Subfield.closure_le.2 (I.stageGenerators_subset_levelImage h3 hk xs s0 m)
    obtain ⟨ta, hta, hta', he⟩ := hle hx
    exact ⟨ta, hta, hta', he⟩
  case evl =>
    intro i x _ ta hta
    have hm : I.coherentLift h3 hk xs s0 hxs x - ta ∈ I.mm := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, I.mk_coherentLift, hta]
      exact sub_self _
    obtain ⟨S, hS, hz⟩ := hm
    refine ⟨S, hS, fun u hu => ?_⟩
    dsimp only
    rw [coherentLiftEvalAtPlace_place]
    have := hz u hu
    simpa [sub_eq_zero] using this
  case actl =>
    intro g x ta hta
    refine ⟨I.unionTransport h3 g ta, rfl, ?_⟩
    have hx : x = Ideal.Quotient.mk I.mm ta := hta.symm
    subst hx
    rfl

end In
end
end GenusZeroMaximalIdealLemmas
end G
end PadicSections

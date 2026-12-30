import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.UniversalRing
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.JacobianCriterion.ObstructionVanishing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {E : PField p}

theorem jacobian {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hN : ¬ p ∣ n + 1)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S) (hg : Good S₀.1 S y) (hl : S.L1) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) (hf : IsPowerSeriesPoint y (uSol c S) f)
    (hm : ∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) :
    Jacobian (algebraMap L (U c S)) (RingHom.ker f) := by
  classical
  have hne : solIdeal c S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  obtain ⟨-, hres, hsol⟩ := univ L c hc S hne
  obtain ⟨m, π, hπ, hπC⟩ := Smo.exists_pres (algebraMap L (U c S)) fun u => by
    obtain ⟨a, ha⟩ := hres u
    exact ⟨a, (mem_maximalIdeal _).2 ha⟩
  have hPr : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have : Nontrivial (U c S ⧸ RingHom.ker f) := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top f)
  have : IsDomain (U c S ⧸ RingHom.ker f) := Ideal.Quotient.isDomain _
  have : ArtinSoluble.CA.IsCNL (U c S ⧸ RingHom.ker f) :=
    ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  refine Smo.of_weak (φ := Ideal.Quotient.mk (RingHom.ker f)) Ideal.Quotient.mk_surjective Ideal.mk_ker π hπ hπC ?_
  intro t ht
  obtain ⟨u, hu, d, hder, hC, hK⟩ := ArtinAllFieldsProofs.JacobianObstructionVanishing.obstruction S₀ hN hj hy hS hSA hg hl L c hc hd f hf hm π hπ hπC ht
  exact ⟨u, hu, d, hder, hC, hK⟩

end ArtinAllFieldsProofs.EventuallyVersal

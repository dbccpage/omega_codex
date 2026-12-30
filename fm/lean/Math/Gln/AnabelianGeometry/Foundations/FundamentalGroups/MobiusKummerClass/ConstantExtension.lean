import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldFiniteExtension

open Polynomial

theorem finite_alg (F K M : Type) [Field F] [Finite F] [Field K] [Field M] [Algebra F K]
    [Algebra K M] [Algebra F M] [IsScalarTower F K M] [FiniteDimensional K M]
    (hK : ∀ a : K, IsAlgebraic F a → a ∈ Set.range (algebraMap F K)) :
    {y : M | IsAlgebraic F y}.Finite := by
  have hd : ∀ y : M, IsAlgebraic F y → (minpoly F y).natDegree ≤ Module.finrank K M := by
    intro y hy
    have hyF : IsIntegral F y := hy.isIntegral
    have hyK : IsIntegral K y := Algebra.IsIntegral.isIntegral y
    have hdvd := minpoly.dvd_map_of_isScalarTower F K y
    have hc : ∀ i, (minpoly K y).coeff i ∈ Set.range (algebraMap F K) := fun i =>
      hK _ (Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hyF) (minpoly.monic hyK)
        hdvd i).isAlgebraic
    obtain ⟨g, hgmap, hgdeg, hgmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      ((Polynomial.lifts_iff_coeff_lifts _).2 hc) (minpoly.monic hyK)
    have hg0 : Polynomial.aeval y g = 0 := by
      rw [← Polynomial.aeval_map_algebraMap K, hgmap, minpoly.aeval]
    calc (minpoly F y).natDegree ≤ g.natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd F y hg0) hgmon.ne_zero
      _ = (minpoly K y).natDegree := hgdeg
      _ ≤ Module.finrank K M := minpoly.natDegree_le y
  set n := Module.finrank K M + 1
  have hS : ((Polynomial.degreeLT F n : Submodule F F[X]) : Set F[X]).Finite := by
    have : Module.Finite F (Polynomial.degreeLT F n) :=
      Module.Finite.equiv (Polynomial.degreeLTEquiv F n).symm
    have : Finite (Polynomial.degreeLT F n) := Module.finite_of_finite F
    exact Set.toFinite _
  refine (hS.biUnion fun g _ => Polynomial.rootSet_finite g M).subset ?_
  intro y hy
  have hyF : IsIntegral F y := (show IsAlgebraic F y from hy).isIntegral
  refine Set.mem_biUnion (x := minpoly F y) ?_ ?_
  · rw [SetLike.mem_coe, Polynomial.mem_degreeLT,
      Polynomial.degree_eq_natDegree (minpoly.ne_zero hyF)]
    exact_mod_cast Nat.lt_succ_of_le (hd y hy)
  · rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hyF, minpoly.aeval F y⟩

end FunctionFieldFiniteExtension
end G
end PadicSections

namespace PadicSections
namespace G

open FunctionFieldFiniteExtension in
theorem constantExtensionIsFunctionField_holds : PadicSections.G.ConstantExtensionIsFunctionField := by
  intro p _ F K' _ _ _ _ _ hK E₁ _ _ ι hι
  let M : IntermediateField K' (HE.Cl K') := IntermediateField.adjoin K' (Set.range ι)
  have hMfd : FiniteDimensional K' M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hMle : M ≤ IntermediateField.adjoin K' (HE.kSet (K := K') p) :=
    IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨a, rfl⟩; exact hι a)
  letI algE : Algebra E₁ M :=
    (ι.codRestrict M (fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)).toAlgebra
  let ka : IntermediateField F M := algebraicClosure F M
  have hkaFin : Finite ka := by
    have := finite_alg F K' M hK.2.2
    exact (this.subset fun y hy => (mem_algebraicClosure_iff.1 hy)).to_subtype
  have hFun : B.IsFunField ka M := by
    refine ⟨?_, ?_, ?_⟩
    · haveI : Algebra.EssFiniteType F K' := IntermediateField.fg_top_iff.1 hK.1
      haveI : Algebra.EssFiniteType F M := Algebra.EssFiniteType.comp F K' M
      haveI : Algebra.EssFiniteType ka M := Algebra.EssFiniteType.of_comp F ka M
      exact IntermediateField.fg_top ka M
    · obtain ⟨x₀, hx₀, hx₀alg⟩ := hK.2.1
      refine ⟨algebraMap K' M x₀, ?_, ?_⟩
      · intro h
        apply hx₀
        have h' : IsAlgebraic F (algebraMap K' M x₀) := h.restrictScalars F
        exact (isAlgebraic_algebraMap_iff (algebraMap K' M).injective).1 h'
      · set x := algebraMap K' M x₀ with hxdef
        set A := IntermediateField.adjoin ka {x}
        set L₀ := IntermediateField.adjoin F {x₀}
        have h1 : L₀.map (IsScalarTower.toAlgHom F K' M) ≤ A.restrictScalars F := by
          rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
            Set.singleton_subset_iff]
          exact IntermediateField.subset_adjoin ka {x} rfl
        have hmem : ∀ y : L₀, algebraMap L₀ M y ∈ A := fun y => by
          rw [IsScalarTower.algebraMap_apply L₀ K' M]
          exact h1 ((IntermediateField.mem_map _).2 ⟨y, y.2, rfl⟩)
        have hLM : Algebra.IsAlgebraic L₀ M := Algebra.IsAlgebraic.trans L₀ K' M
        let f : L₀ →+* A := RingHom.codRestrict (algebraMap L₀ M) A hmem
        refine ⟨fun m => ?_⟩
        obtain ⟨q, hq0, hq⟩ := hLM.isAlgebraic m
        refine ⟨q.map f, (Polynomial.map_ne_zero_iff f.injective).2 hq0, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact hq
    · intro a ha
      have haF : IsAlgebraic F a := ha.restrictScalars F
      exact ⟨⟨a, mem_algebraicClosure_iff.2 haF⟩, rfl⟩
  obtain ⟨φ, hφ, Φ, hc, -, hcompat⟩ := galois_group_transport K' M M (RingEquiv.refl M)
  exact ⟨M, inferInstance, algE, ka, inferInstance, hkaFin, inferInstance, hFun, M,
    RingEquiv.refl M, φ, hφ, fun a => rfl, hMle, hMfd, Φ, hc, hcompat⟩

end G
end PadicSections

import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.HodgeGeneratesIdentityComponent

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed Rep Corresponds)
open Subgroup (connectedComponentOfOne)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

namespace Fixed
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem restrict (E : IntermediateField K M) [IsGalois K E] (Q : Pl M) (g : Gal(M/K)) (h : IsFr Q (Ideal.absNorm (Q.under (𝓞 K)).asIdeal) g) :
    ModelCorollaries.Statement.IsArtin (Q.under (𝓞 K)) (AlgEquiv.restrictNormalHom E g) := by
  refine ⟨Q.asIdeal.under (𝓞 E), inferInstance, ⟨(Ideal.under_under _).symm⟩, fun x => ?_⟩
  rw [Ideal.mem_comap, map_sub, map_pow]
  convert h (algebraMap _ _ x) using 2
  exact Subtype.ext (g.restrictNormal_commutes E x)

theorem isChar {Γ : Type} [Group Γ] [TopologicalSpace Γ] {d : ℕ} (ρ : Rep Γ d) : Automorphic.IsChar d fun x => (ρ x).1.trace :=
  ⟨(Submonoid.subtype _).comp ρ.1, continuous_subtype_val.comp ρ.2, fun x => (ρ x).2, fun _ => rfl⟩
end Fixed

theorem s_field : ForLabels fun Λ _ => St_field Λ := by
  intro K _ _ L _ _ Θ Z N ι hE hA hι Λ B _ _ _ _ ψ
  have := GaussianFoundations.Lie.IsLie.of_discrete (G := B)
  obtain ⟨d, ρ, inj⟩ := Hodge.exists_rep B
  obtain ⟨a, c⟩ := ModelCorollaries.Statement.exists_corresponds (ρ.comp ψ)
  obtain ⟨r', fin, pol⟩ := I.isArtin (FiniteCoverTheory.Main.artin hE hA hι K Λ d _ a (c.mono fun _ => And.right) ((Set.finite_range ρ).subset (Set.range_comp_subset_range ψ ρ)))
  obtain ⟨M, _, _, _, _, s, -, -, -, fits⟩ := LanglandsGroupStatements.s_fac unitarization_by_averaging s_abs s_fr K d r' fin 1 one_pos
  let e := IsGalois.normalAutEquivQuotient s.ker
  let r : Rep Gal(IntermediateField.fixedField s.ker/K) d := ⟨(QuotientGroup.kerLift s).comp e.symm, continuous_of_discreteTopology⟩
  have ri : Function.Injective r := (QuotientGroup.kerLift_injective s).comp e.symm.injective
  refine ⟨IntermediateField.fixedField s.ker, _, inferInstance, _, inferInstance, fun γ us => ⟨?_, fun w => ?_⟩⟩
  · exact MonoidHom.range_eq_top.1 (MainTheorems₃.eq_top γ.1.range ((c.and us).mono fun v ⟨⟨⟨u, fr⟩, _⟩, h⟩ => ⟨_, ⟨u, rfl⟩, h u fr⟩))
  have tr := ModelCorollaries.Statement.chebotarev (Fixed.isChar (r.comp γ)) (Fixed.isChar (ρ.comp ψ)) (by
    filter_upwards [c, us, pol, fits, ModelCorollaries.Statement.eventually_isConj_artin (E := K) (IntermediateField.fixedField s.ker)] with v c us pol fits cj u fr
    obtain ⟨Q, rfl⟩ := (s_fr K M).onto v
    obtain ⟨g, hg⟩ := (s_fr K M).ex Q
    have : r (AlgEquiv.restrictNormalHom _ g) = s g := congrArg (QuotientGroup.kerLift s) (e.symm_apply_apply g)
    rw [LFunctionPoles₂.trace_eq_sum, LFunctionPoles₂.trace_eq_sum, c.2 u fr, ← (fits _ pol Q rfl g).2 hg, ← this]
    exact congrArg _ (ModelCorollaries.Statement.roots_of_isConj (((Submonoid.subtype _).comp r.1).map_isConj (cj _ _ (us u fr) (Fixed.restrict _ Q g hg))))) w
  change (r (γ w)).1.trace = (ρ (ψ w)).1.trace at tr
  exact ⟨fun h => (map_eq_one_iff ρ inj).1 (ST.eq_one_of_trace _ (by simp [← tr, h])), fun h => (map_eq_one_iff r ri).1 (ST.eq_one_of_trace _ (by simp [tr, h]))⟩

end GeneralLinearForms.Link.SatoTateComponents

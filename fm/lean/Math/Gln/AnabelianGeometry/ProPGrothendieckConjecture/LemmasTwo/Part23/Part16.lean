import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PuncturedLineGroups.CurveData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ArithmeticGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.FixedField

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.MarkedSurfaceGroups ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurvesBelowTowersStatements AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
open AbsoluteGrothendieck.L0 (Qb)
theorem inertia_generator_cyclotomic_power {p : ℕ} [Fact p.Prime] {C : FunctionFieldGaloisData} {P : Type} [Group P] [TopologicalSpace P] [Pf P] (hP : IsProPGroup₃ p P) {S : Finset (Place C.k C.M)} {π : C.H →* P} (hπ : Grp p S π)
    (st : ∀ γ V V', carriesPlace₅ (C := C) γ V V' → V ∈ S → V' ∈ S) {V : Place C.k C.M} {O : ValuationSubring C.Ω} {δ : C.H} (hI : Ine V O δ) :
    π δ = 1 ∨ ∃ (c : Multiplicative ℤ_[p] →ₜ* P) (μ : C.H) (t : _), π δ = c t ∧ c (ofAdd 1) = π μ ∧
      ∀ᶠ γ in 𝓝 (1 : C.G), ∀ δ', geometricGaloisInclusion₃ C δ' = γ * geometricGaloisInclusion₃ C μ * γ⁻¹ → IsConj (c (ofAdd (cy p C.L C.Ω γ : ℤ_[p]))) (π δ') := by
  classical
  by_cases hV : V ∈ S
  swap
  · exact .inl ((inertia_image_eq_one_of_notMem hπ hI.1 hV).le ⟨δ, hI, rfl⟩)
  obtain ⟨⟨ε, hε⟩, -, gx⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S
  obtain ⟨μ, hμ⟩ := (gx P π hπ).2 ε hε V O hI.1
  obtain ⟨c, hc⟩ := ((padicPowersInProPGroups_holds p).2.2 P hP (π μ)).exists
  obtain ⟨t, ht⟩ := (image_inertia_eq_range_oneParameter hP hπ.1 hε hμ c.toMonoidHom c.continuous hc).le ⟨δ, hI, rfl⟩
  refine .inr ⟨c, μ, t, ht.symm, hc, ?_⟩
  choose z hz using fun W : Place C.k C.M => show ∃ z, (z ∈ V.1 ↔ z ∈ W.1) → V = W by
    by_contra! o
    exact (o 0).2 (Subtype.ext (SetLike.ext fun z => (o z).1))
  have op : IsOpen {γ : C.G | ∀ W ∈ S, γ (algebraMap C.M C.Ω (z W)) = algebraMap C.M C.Ω (z W)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun W _ => AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq _ _
  filter_upwards [op.mem_nhds fun _ _ => rfl] with γ hγ δ' e
  obtain ⟨W, hW⟩ := exists_carriesPlace₂ γ V
  obtain rfl := hz W (hW _ _ (hγ W (st γ V W hW hV)))
  exact isConj_cyclotomic_map_conj_inertia_generator hP hπ.1 hε ⟨O, hμ⟩ ⟨O, hμ⟩ hW e c (hc ▸ IsConj.refl _)
theorem eventually_exists_lift_padicAbsGaloisGroup {p : ℕ} [Fact p.Prime] {k : IntermediateField ℚ_[p] (Qb p)} [FiniteDimensional ℚ_[p] k] {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {M : IntermediateField k Ω}
    {C : Set (ValuationSubring M)} (hC : Cv M C) (θ : Qb p →ₐ[k] Ω) {A : Set (Ω ≃ₐ[M] Ω)} (hA : A ∈ 𝓝 1) : ∀ᶠ σ in 𝓝 (1 : padicAbsGaloisGroup p), ∃ s ∈ A, ∀ y, θ (σ y) = s (θ y) := by
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have := compactSpace_Ge M
  obtain ⟨t, tc, ht⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := M) θ.toRingHom fun c => ⟨algebraMap k M (algebraMap _ k c), (θ.commutes _).symm⟩
  replace ht : ∀ s y, θ (t s y) = s (θ y) := ht
  have o : IsOpen (t.range : Set (padicAbsGaloisGroup p)) := Subgroup.isOpen_mono (fun σ m => by
    obtain ⟨s, hs⟩ := restrictToConstants_surjective₂ M hC.2.2.1 ((ι.symm.trans (k.fixingSubgroupEquiv ⟨σ, m⟩)).trans ι)
    refine ⟨s, AlgEquiv.ext fun y => θ.injective ?_⟩
    show θ _ = θ _
    rw [ht, ← hι, ← hι, ← restrictToConstants_apply, hs]
    exact congrArg (fun z => (ι (σ z) : Ω)) (ι.symm_apply_apply y)) k.fixingSubgroup_isOpen
  refine mem_of_superset (map_one t ▸ (wd_open t tc o).image_mem_nhds hA) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, hs, ht s⟩
end ProPGrothendieck.MotivicMarkedExtensions.W

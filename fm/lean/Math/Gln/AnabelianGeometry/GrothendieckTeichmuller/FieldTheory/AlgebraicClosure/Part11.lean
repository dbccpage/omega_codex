import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private theorem as_range_zero_one : AuxiliaryComplexSetCondition (Set.range a01.1) := by
  refine ⟨Set.finite_range _, ?_⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · simp [a01]
  · simp [a01]

theorem joinFirstImplication_holds : joinFirstImplication := by
  intro hNL hFreeFundamentalGroup hAV hPI j
  obtain ⟨-, -, -, -, -, hj, -, -⟩ := hAV
  obtain ⟨-, J, hJ⟩ := hj j
  obtain ⟨⟨x, π0, hπ0⟩, hrest⟩ := hPI J (Set.range a01.1) as_range_zero_one
  have hrange : Set.range π0 = P x x := (hrest x π0 hπ0).1
  obtain ⟨⟨b, γ, δ, hstd⟩, hbij⟩ := hFreeFundamentalGroup
  have hb := hbij b γ δ hstd
  have : PathConnectedSpace (Lf (Set.range a01.1)) := (hNL _ (Set.finite_range _)).2
  obtain ⟨ε, hε⟩ : ∃ ε, ε ∈ P b x := ⟨cls (PathConnectedSpace.somePath b x), cls_mem _⟩
  set e := ev (cls γ) (cls δ) with he
  have hinj : Function.Injective e := fun u v h => hb.injOn trivial trivial h
  have hmem : ∀ a, ε⁻¹ * π0 a * ε ∈ P b b := fun a => by
    have h1 : π0 a ∈ P x x := hrange ▸ Set.mem_range_self a
    rw [mul_assoc]
    exact P.mul (P.inv hε) (P.mul h1 hε)
  have hex : ∀ a, ∃ w, e w = ε⁻¹ * π0 a * ε := fun a => by
    obtain ⟨w, -, hw⟩ := hb.surjOn (hmem a)
    exact ⟨w, hw⟩
  choose f hf using hex
  have hf1 : f 1 = 1 := hinj (by rw [hf, map_one, map_one]; group)
  have hfm : ∀ a c, f (a * c) = f a * f c := fun a c => hinj (by
    rw [map_mul, hf, hf, hf, map_mul]; group)
  have hemb : Topology.IsEmbedding e := (e.continuous.isClosedEmbedding hinj).isEmbedding
  have hfc : Continuous f := by
    rw [hemb.continuous_iff]
    have : (e ∘ f) = fun a => ε⁻¹ * π0 a * ε := funext hf
    rw [this]
    exact (continuous_const.mul π0.continuous).mul continuous_const
  let π : GeometricGaloisGroup₂ →ₜ* F2 :=
    { toFun := f, map_one' := hf1, map_mul' := hfm, continuous_toFun := hfc }
  refine ⟨π, b, γ, δ, ⟨hstd, J, x, π0, hJ, hπ0, ε, hε, fun a => ?_⟩, fun w => ?_⟩
  · change π0 a = ε * e (f a) * ε⁻¹
    rw [hf]; group
  · have h1 : e w ∈ P b b := hb.mapsTo trivial
    have h2 : ε * e w * ε⁻¹ ∈ P x x := by
      rw [mul_assoc]
      exact P.mul hε (P.mul h1 (P.inv hε))
    rw [← hrange] at h2
    obtain ⟨a, ha⟩ := h2
    refine ⟨a, hinj ?_⟩
    change e (f a) = e w
    rw [hf, ha]; group

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

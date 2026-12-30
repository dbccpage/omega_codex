import Gln.Functoriality.Icosahedral.InfinitePlaces.Defs
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
open NumberField
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IcosahedralArtin.ArtinArchimedeanExactness
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.D ClassFieldsTheory.G Finset
theorem brG : IcosahedralArtin.ArtinArchimedeanExactness.BrG := by
  intro k _ n ρ hρ
  obtain ⟨N₀, h0, h⟩ := hρ
  obtain ⟨N, hN, hn, l1, l2⟩ := exists_normal_gal_le_gal h0 (inferInstance : FiniteDimensional ℚ k)
  have := gal_fi hN
  let U := (Gal N).subgroupOf (Gal k)
  let ρ' : Gal k ⧸ U →* Mat n ℂ := QuotientGroup.lift U ρ fun g hg => h g (l1 hg)
  obtain ⟨I, hI, m, H, χ, e⟩ := WeilDeligneTheory.brauer (Gal k ⧸ U) n ρ'
  choose L nf y1 y2 using fun i => exists_sub hN (((H i).comap (QuotientGroup.mk' U)).map (Gal k).subtype)
    (Subgroup.map_subtype_le _) fun g hg => ⟨⟨g, l2 hg⟩, by
      have : (QuotientGroup.mk' U) ⟨g, l2 hg⟩ = 1 := (QuotientGroup.eq_one_iff _).2 hg
      exact Subgroup.mem_comap.2 (this ▸ one_mem _), rfl⟩
  have hj : ∀ i (g : Gal k), (g : G) ∈ Gal (L i) ↔ QuotientGroup.mk' U g ∈ H i := fun i g => by
    rw [y2]
    exact ⟨fun ⟨a, b, c⟩ => (Subtype.ext c : a = g) ▸ b, fun a => ⟨_, a, rfl⟩⟩
  let c : ∀ i, Gal (L i) →* ℂˣ := fun i => (χ i).comp
    (((QuotientGroup.mk' U).comp (Subgroup.inclusion (Gal_anti (y1 i)))).codRestrict _ fun g => (hj i _).1 g.2)
  have hc : ∀ i, SolubleTowers.HasFiniteLevel₅ (c i) := fun i => ⟨N, hN, fun g b =>
    (congrArg (χ i) (Subtype.ext ((QuotientGroup.eq_one_iff (N := U) ⟨g, Gal_anti (y1 i) g.2⟩).2 b))).trans (map_one _)⟩
  refine ⟨I, hI, m, L, nf, c, fun i => ⟨y1 i, hc i⟩, fun g hg => ?_⟩
  have a := fun i => ind_quot (QuotientGroup.mk'_surjective U) (hj i) (χ i) (c i) (fun _ _ _ => rfl) ⟨g, hg⟩
  have e' := e (QuotientGroup.mk' U ⟨g, hg⟩)
  simp only [← a] at e'
  rw [ch, subgroupExtendByZero_of_mem₂ _ hg]
  exact e'.symm
end IcosahedralArtin.ArtinArchimedeanExactness
end

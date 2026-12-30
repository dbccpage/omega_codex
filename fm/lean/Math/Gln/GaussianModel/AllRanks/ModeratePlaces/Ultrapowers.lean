import Gln.GaussianModel.AllRanks.ModeratePlaces.OperatorField
import Gln.GaussianModel.AllRanks.ModeratePlaces.RankOneSubspace

noncomputable section

namespace Grand.Place

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op Products OpField UltraPower)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} {I K : Type} [Countable I] {𝒰 : Ultrafilter I} {B : SubField (FieldUltrapower 𝒰 Ω)}
  [OpField K] [Variety.Consts K (Op Ω)]

theorem dist_ultralimit_graph (c c' : I → Op Ω) :
    dist (ulim 𝒰 fun i => (c i).graph) (ulim 𝒰 fun i => (c' i).graph) = 2 * ‖UltraPower.mk 𝒰 c - UltraPower.mk 𝒰 c'‖ :=
  tendsto_nhds_unique (tendsto_dist_ultralimit ..) (by simpa [Op.dist_graph] using (UltraPower.tendsto_rank 𝒰 (c - c')).const_mul 2)

theorem exists_inPower (O : Operators (k.upow 𝒰) B) (r : k.Rich) (const : ∀ a : Op Ω, k a.graph → ∃ c, Variety.emb K (Op Ω) c = a) :
    ∃ j : InPower K (Op Ω) O.L 𝒰, ∀ {b c}, UltraPower.mk 𝒰 c = j.hom b ↔ (ulim 𝒰 fun i => (c i).graph) = (O.map b).graph := by
  have rep {k : SubField Ω} (r : k.Rich) (b) (m : k.upow 𝒰 (O.map b).graph) :
      ∃ c : I → Op Ω, (∀ i, k (c i).graph) ∧ (ulim 𝒰 fun i => (c i).graph) = (O.map b).graph := by
    obtain ⟨f, _, m, e⟩ := exists_ultralimitMap (fun _ => r) m
    obtain ⟨c, rfl⟩ := mapOf_surjective.comp_left f
    exact ⟨c, by simpa using m, by rw [← e, ← ultralimit_graph]; simp⟩
  choose c _ e using fun b => rep Products.out.rich b (by simp [SubField.upow])
  have same {b x} : UltraPower.mk 𝒰 x = UltraPower.mk 𝒰 (c b) ↔ (ulim 𝒰 fun i => (x i).graph) = (O.map b).graph := by
    rw [← e, ← dist_eq_zero (x := ulim ..), dist_ultralimit_graph]; simp [sub_eq_zero]
  simp only [O.graph_map] at e
  let j : O.L →+* UltraPower (Op Ω) 𝒰 := .mk' ⟨⟨fun b => UltraPower.mk 𝒰 (c b),
    ((same (x := 1)).2 (by simp [O.graph_map, Op.graph_one, -_root_.map_one, _root_.map_one O.ops])).symm.trans (_root_.map_one _)⟩,
    fun a b => ((same (x := c a * c b)).2 (by rw [O.graph_map]; simp [Op.graph_mul, e])).symm.trans (map_mul ..)⟩
    fun a b => ((same (x := c a + c b)).2 (by rw [O.graph_map]; simp [Op.graph_add, e])).symm.trans (map_add ..)
  refine ⟨⟨⟨j, fun g b => ((same (x := g • c b)).2 (by rw [O.graph_smul, O.graph_map]; simp [e])).symm.trans (mk_copy ..), fun b => ?_⟩, fun {b} m => ?_⟩, same⟩
  · have := dist_ultralimit_graph (𝒰 := 𝒰) (c b) (c 0)
    rw [same.1 rfl, same.1 rfl, O.dist_graph, show UltraPower.mk 𝒰 (c 0) = 0 from map_zero j, sub_zero, sub_zero] at this
    exact mul_left_cancel₀ two_ne_zero this.symm
  obtain ⟨x, m, e⟩ := rep r b (O.const.1 m)
  choose y h using fun i => const _ (m i)
  exact ⟨y, same.2 (by simpa [h] using e)⟩

end Grand.Place

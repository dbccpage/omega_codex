import Gln.GaussianModel.AllRanks.Volume.SystemsNearUnits
import Gln.GaussianModel.AllRanks.CountingFunctions.Heights

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Grand.Volume Grand.Toric Filter Topology
open scoped Pointwise Grand.Volume

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I E : Type} [AddCommGroup E] [Module ℚ E] {φ : Scaling k} {H : Count.Sizes k}
  {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {u : E → I → InvertibleMatrixClass Ω} {d : ℕ} {P : Val E → ℝ} {ε : ℝ}

theorem exists_fraction (U : IsUnits φ H 𝒰 u) (𝓢 : Stable φ H 𝒰 d) (p : IsPolytope P) (z : 0 ≤ P) (pos : 0 < vol (U.numbers 𝓢) P) (e : 0 < ε) (g : Op Ω) :
    ∃ t > (0 : ℚ), ∃ σ β : I → Op Ω, (U.monos 𝓢).Below (single σ) (points ((t : ℝ) • P)) ∧ (U.monos 𝓢).Below (single β) (points ((t : ℝ) • P)) ∧
      IsUnit σ ∧ ∀ᶠ n in 𝒰, ‖Variety.ev g * Variety.od (σ n) - β n‖ ≤ ε := by
  obtain ⟨δ, q, move⟩ := U.exists_move 𝓢 p z pos e
  obtain ⟨f, same⟩ := ofMap_surjective g
  obtain ⟨Y, r⟩ := Lower.exists_spans (Exact.rich k) ![1, f]
  have o := (r.cost_over_top_and_sys_eq_rels (Exact.rich k) (b := 0) isUnit_one).1
  obtain ⟨a, l⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (H.eventually_tilt_le o q)).exists
  obtain ⟨V, fill, one, -, h⟩ := move a (fun _ => Y) (1 ⊔ single fun _ => g) 1 (fun _ => by convert Rep.of_spans r; ext; simp [same, eq_comm, or_comm]) le_sup_left
    (.of_forall fun _ => ⟨o, by simpa [mul_comm] using l⟩)
  obtain ⟨S, m, h⟩ := h.exists_mem
  have this (n : I) : ∃ σ ∈ sp (Op k.lin) (V n), ∃ β ∈ sp (Op k.lin) (V n), IsUnit σ ∧ g ⫫ σ ∧ (n ∈ S → ‖g * σ - β‖ ≤ ε) := by
    by_cases m : n ∈ S
    · obtain ⟨σ, m, unit, s, y, l, sub⟩ := h n m
      obtain ⟨β, i, _, ⟨t, rfl⟩, eq⟩ := Submodule.mem_sup.1 (sub (Submodule.subset_span (Finset.mul_mem_mul (a := g) (b := σ) (by simp) (by simp))))
      exact ⟨σ, m, β, i, unit, s g (by simp) σ (by simp), fun _ => by grw [← eq, add_sub_cancel_left, rank_mul_le_left, l]⟩
    · exact ⟨1, Submodule.subset_span (Finset.one_subset.1 (one n)), 0, zero_mem _, isUnit_one, Apart.one.symm, m.elim⟩
  choose σ x β y unit apart near using this
  have below := fill.below
  rw [← points_smul (by positivity)] at below
  choose j a b using fun n => Sep.exists_halves (S := {g}) (T := {σ n}) (by simpa [Volume.Sep] using apart n)
  refine ⟨_, by positivity, σ, j • β, below.of_mem x, copy_single j β ▸ (below.of_mem y).copy j, Pi.isUnit_iff.2 unit, mem_of_superset m fun n m => ?_⟩
  rw [Set.mem_ofPred, ← a n g (by simp), ← b n _ (by simp), Pi.smul_apply', ← smul_mul', ← smul_sub, rank_smul]; exact near n m

end FormsAsCovers.Summit.Diagonal.Layers

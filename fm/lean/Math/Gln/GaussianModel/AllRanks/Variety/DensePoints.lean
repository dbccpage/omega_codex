import Gln.GaussianModel.AllRanks.Volume.StableMultiplicities
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section

namespace Grand.Variety

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Filter Topology
open Volume (Exact ofMap)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {I : Type} {𝒰 : Ultrafilter I}

theorem hasPoints_of_emb (σ : SitedFieldEmbedding Ω (FieldUltrapower 𝒰 k.lin)) (c : ∀ C : k.lin.Sub (Unit ⊕ Unit), σ (k.incl C) = udiag 𝒰 _ C) : HasPoints (Op k.lin) (Op Ω) := by
  have this (s : Op Ω) : ∃ x : I → Op k.lin, HasLim (fun i => (x i).graph) ∧ ulim 𝒰 (fun i => (x i).graph) = σ s.graph := by
    obtain ⟨s, rfl⟩ := Volume.ofMap_surjective s
    obtain ⟨f, l, -, e⟩ := exists_ultralimitMap (𝒰 := 𝒰) (F := fun _ => ⊤) (fun _ => (Products.out (L := k.lin)).rich) (φ := σ.onMap s) (by simp)
    exact ⟨fun i => ofMap (f i), by simpa, by simp [e]⟩
  choose x lim e using this
  have key s (y : I → Op k.lin) (_ : HasLim fun i => (y i).graph) (h : σ s.graph = ulim 𝒰 fun i => (y i).graph) : Tendsto (fun i => x s i - y i) 𝒰 (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Op.dist_graph_eq, dist_eq_norm] using (ultralimit_eq_iff.1 ((e s).trans h)).div_const 2
  refine ⟨I, 𝒰, fun i s => x s i, fun a => key _ _ inferInstance (by simp [← c, show emb (Op k.lin) (Op Ω) = .ofFEmb k.incl from rfl]), fun s t => key _ _ ?_ ?_, fun s t => key _ _ ?_ ?_,
    fun g s => key _ _ ?_ ?_, fun s => let ⟨S, n, o⟩ := HasLim.exists_on fun i => (x s i).graph
      ⟨S, Set.subset_univ _, n, fun _ f => funext fun i => (Op.lies_iff.2 (o i)).fixed f⟩⟩ <;>
    simp only [Op.graph_add, Op.graph_mul, Op.graph_smul] <;> first | infer_instance | simp [e]

end Grand.Variety

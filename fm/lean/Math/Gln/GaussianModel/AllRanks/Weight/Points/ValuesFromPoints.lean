import Gln.GaussianModel.AllRanks.Weight.Image
import Gln.GaussianModel.AllRanks.Weight.Points.Reduction

namespace Grand.FunField

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms

variable {E E' : Type} [VField E] [OpField E'] {G : Maass.HaarGroup} (F : FunField (lin E) G)

theorem exists_point_of_values (φ : E →ₒ E') (f : F.K.Sub Unit → (lin E').Sub Unit) (rank : ∀ B, F.var.Subbundle₃ B → rk (f B) = rk B)
    (copy : ∀ g B, F.var.Subbundle₃ B → f (perm g B) = perm g (f B))
    (le : ∀ c A B a, F.var.Subbundle₃ A → F.var.Subbundle₃ B → imageBy F.emb c A ≤ B → ran a ≤ f A → ran (φ c * a) ≤ f B) :
    ∃ x : Point F.K (lin E'), (∀ {ι : Type} [Finite ι] (X : (lin E).Sub ι), x (F.emb X) = linEmb φ X) ∧ ∀ B, F.var.Subbundle₃ B → x B = f B := by
  have d : Dense {B : F.K.Sub Unit | F.var.Subbundle₃ B} := fun B => Metric.mem_closure_iff.2 fun _ => F.var.exists_subbundle_dist_lt₃ (F.field B)
  replace le c {A B} (a : F.var.Subbundle₃ A) (b : F.var.Subbundle₃ B) (l : imageBy F.emb c A ≤ B) : imageBy (linEmb φ) c (f A) ≤ f B := by
    obtain ⟨u, e⟩ := ran_surjective (f A)
    simpa [← e] using le c A B u a b l e.le
  have lip {A B} (a : F.var.Subbundle₃ A) (b : F.var.Subbundle₃ B) : exc (f A) (f B) ≤ exc A B := by
    have i := F.var.Subbundle₃.inf a b
    have := rk_mono (le_inf (le 1 i a (by simp)) (le 1 i b (by simp)))
    rw [imageBy_one, rank _ i] at this
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, rank _ a]; linarith
  obtain ⟨f', c, e⟩ : ∃ f' : F.K.Sub Unit → _, Continuous f' ∧ ∀ B, F.var.Subbundle₃ B → f' B = f B :=
    have u : UniformContinuous fun B : {B | F.var.Subbundle₃ B} => f B := LipschitzWith.uniformContinuous <| .mk_one fun A B => by
      simpa only [Subtype.dist_eq, dist_eq_excess_add_excess] using add_le_add (lip A.2 B.2) (lip B.2 A.2)
    ⟨_, (d.uniformContinuous_extend u).continuous, fun B b => d.extend_of_ind u ⟨B, b⟩⟩
  have key u : ∀ p : F.K.Sub Unit × F.K.Sub Unit, imageBy (linEmb φ) u (f' p.1) ≤ f' (imageBy F.emb u p.1 ⊔ p.2) := by
    refine (d.prod d).induction (fun p ⟨a, b⟩ => ?_) (isClosed_le (by unfold imageBy; fun_prop) (by unfold imageBy; fun_prop))
    have := F.var.Subbundle₃.sup (bdl_imageBy_emb a u) b
    rw [e _ a, e _ this]; exact le u a this le_sup_left
  let op {K : Lin} [Tensor K] (j : SitedFieldEmbedding (lin E) K) : E →ᵣ Op K := ⟨opOver j, fun g a => Op.graph_inj.1 (by simp [graph_opOver])⟩
  obtain ⟨x, h, k⟩ := Pack.exists_point_of_unit (op F.emb) (op (linEmb φ)) (Pack.hasUnits E) f'
    (d.induction (fun B b => e B b ▸ rank B b) (isClosed_eq (by fun_prop) (by fun_prop)))
    (fun g => d.induction (fun B b => by rw [e B b, e _ ((F.var.subbundle_perm g).2 b), copy g B b]) (isClosed_eq (by fun_prop) (by fun_prop)))
    fun u A B l _ m => by
      have := key u (A, B)
      rw [sup_of_le_right ((imageBy_le_iff _).2 fun y => l (y ()))] at this
      exact (imageBy_le_iff _).1 this _ m
  exact ⟨x, point_eq_linEmb (x := x.comp F.emb.toPoint) fun a => by simpa [op, graph_opOver] using k a, fun B b => (h B).trans (e B b)⟩

end Grand.FunField

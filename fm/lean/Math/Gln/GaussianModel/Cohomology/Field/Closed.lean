import Gln.GaussianModel.Cohomology.Field.Ultraproduct
import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.Main
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
noncomputable section
namespace GaussianCohomology
open Filter Topology GaussianFoundations GaussianFoundations.Laurent Maass
open GaussianFoundations.Galois (IsClosure SubField)
variable {ι L : Type} [Countable ι] {R : ι → Type} [∀ i, OpField (R i)] [OpField L] {U : Ultrafilter ι} [Unbounded (U : Filter ι)]

theorem Fields.separablyClosed_iff {K : Lin} [Tensor K] [Complete K] [Products K] : Nullstellensatz.SeparablyClosed K ↔ AlgClosed (Op K) := by
  rw [algClosed_op]
  refine ⟨fun h => ⟨Galois.isGalois_top.top, fun Ω _ _ σ F g ι _ X x => ?_⟩, fun c E g _ _ X => ?_⟩
  · obtain ⟨i, e⟩ := F.incl.exists_lift σ fun _ _ X => F.range_incl.ge (g.le ⟨X, trivial, rfl⟩)
    obtain ⟨X, rfl⟩ := F.exists_incl x
    obtain ⟨X, rfl⟩ := h ⟨F.lin, i⟩ (by convert (Galois.isGaloisExt_iff.1 g).2; ext _ _ Y; simp [← F.incl.eq_iff, e]) X
    exact ⟨X, trivial, (e X).symm⟩
  · exact E.j.range_apply.1 (c.2 E.Ω E.j ⊤ g.top (X := X) trivial)

theorem IsFieldProd.algClosed [∀ i, AlgClosed (R i)] {π : (∀ i, R i) →+* L} (h : IsFieldProd U π) : AlgClosed L := by
  have rich (i : ι) := (Products.out (L := lin (R i))).rich
  let Λ : GaussianFoundations.Ultra U (fun i => lin (R i)) (FieldUltraproduct U fun i => lin (R i)) :=
    ⟨ulim U, fun Y => (exists_ultralimit_eq Y).imp fun _ h => ⟨trivial, h.2⟩, fun _ _ => ultralimit_inf .., fun _ _ _ => ultralimit_map₂ .., fun _ _ _ => ultralimit_comap ..,
      fun _ => tendsto_rk_ultralimit ..⟩
  have : Λ.Termwise := ⟨fun _ _ _ => (ultralimit_perm ..).symm⟩
  have := products_ultra Λ rich
  have := Fields.separablyClosed_iff.1 <| Nullstellensatz.theorem89Closed U _ rich _ (FieldUltraproduct.ultra U fun i => lin (R i)) fun i =>
    Fields.separablyClosed_iff.2 (.of_surjective (toOp_surjective (R := R i)))
  obtain ⟨ψ, e⟩ : ∃ ψ : (∀ i, R i) →+* Op (FieldUltraproduct U fun i => lin (R i)), ∀ x, (ψ x).graph = ulim U fun i => (toOp _ (x i)).graph :=
    RamanujanBound.exists_action_lim Λ (fun i => (toOp _).toRingHom.comp (Pi.evalRingHom R i)) fun _ => trivial
  let _ : MulSemiringAction Laurent.Sym (∀ i, R i) := { smul_one g := funext fun _ => smul_one g, smul_mul g _ _ := funext fun _ => smul_mul' g _ _ }
  obtain ⟨φ, q⟩ := OpHom.exists_extension (i := π) h.surjective.denseRange h.map_copy ψ
    (fun g x => Op.graph_inj.1 (by rw [Op.graph_smul, e, e, ← ultralimit_perm]; simp [-ultralimit_perm])) fun x => by
      refine tendsto_nhds_unique ?_ (h.tendsto x)
      convert tendsto_rk_ultralimit U fun i => (toOp _ (x i)).graph.map .snd using 2 with i
      exacts [((toOp _).rank_map _).symm, by rw [ultralimit_map₂, ← e]; rfl]
  have onto : Function.Surjective φ := fun y => by
    suffices ∀ X : Lin.Sub _ (Unit ⊕ Unit), (φ.comp (ofOp L)).toSitedFieldEmbedding.range X by
      obtain ⟨x, r⟩ := (range_graph_iff _).1 (this y.graph); exact ⟨ofOp L x, by simpa using r⟩
    intro X
    obtain ⟨X, -, rfl⟩ := exists_ultralimit_eq X
    choose A a using fun i => Op.exists_null (X i)
    have : ulim U X = Op.null fun a b => ψ fun i => ofOp _ (A i a b) := by
      simp only [← funext a, Op.null, ultralimit_inter, ultralimit_relPreimage, ultralimit_comap, e, toOp_ofOp, Lin.Sub.ker, ultralimit_bot]
    exact this ▸ Op.null_mem fun a b => (range_graph_iff _).2 ⟨toOp L (π fun i => ofOp _ (A i a b)), by simp [q]⟩
  obtain ⟨χ, -, r⟩ := φ.exists_inverse onto
  exact .of_surjective (φ := χ) fun x => ⟨φ x, DFunLike.congr_fun r x⟩

instance instAlgClosedUltraPower [AlgClosed L] : AlgClosed (UltraPower L U) := (isFieldProd_ultraPower U).algClosed
instance [∀ i, AlgClosed (R i)] : AlgClosed (FieldProd R U) := (FieldProd.isFieldProd R U).algClosed

end GaussianCohomology

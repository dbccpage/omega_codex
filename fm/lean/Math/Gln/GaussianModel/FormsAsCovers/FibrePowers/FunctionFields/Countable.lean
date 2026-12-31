import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.StabilisingOperators
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Square
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Defs
import Gln.GaussianModel.AllRanks.Descent.GenericLine
import Gln.GaussianModel.AllRanks.Variety.Ultrapowers
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Main
import Mathlib.MeasureTheory.Measure.SeparableMeasure

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent QuaternionForms TopologicalSpace
open Grand.Variety (Consts Serves emb)
open Grand.Volume (Exact)

theorem exists_generated (K) {F : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] (S : Set F) :
    ∃ (G : Type) (_ : OpField G) (j : G →ₒ F), Set.range j = {s | Generated K S s} := by
  let R : NSubring F :=
    { carrier := {s | Generated K S s}, zero_mem' := by simpa using Generated.const (K := K) (S := S) 0, one_mem' := by simpa using Generated.const (K := K) (S := S) 1
      neg_mem' := fun h => by simpa using (Generated.const (K := K) (S := S) (-1)).mul h, add_mem' := .add, mul_mem' := .mul, smul_mem' := fun g _ => .copy g }
  let c := (emb K F).toNHom.codRestrict R .const
  have s : c.Serves := fun g T x t f => let ⟨θ, u, l, e⟩ := Serves.out (K := K) g T (x · |>.1) t f; ⟨θ, u, l, fun n => Subtype.ext (e n)⟩
  have r : Set.range R.incl = R := Subtype.range_coe
  have inv (a : F) (m : a ∈ R) : Ring.inverse a ∈ R := by
    by_cases u : IsUnit a
    exacts [Generated.inv m (Ring.inverse_mul_cancel a u), Ring.inverse_non_unit a u ▸ R.zero_mem']
  let C := SubAux.cField s R.incl Subtype.val_injective (r ▸ IsSeqClosed.isClosed fun _ _ => Generated.lim) fun a => r ▸ inv _ a.2
  exact ⟨_, C.toOpField, ⟨R.incl.toRingHom, fun _ _ => rfl, fun _ => rfl⟩, r⟩

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω}

variable (k) in
def HasGenerators : Prop := ∃ s : Set (Ω.Sub Unit), s.Countable ∧ ∀ G : SubField Ω, k ≤ G → (∀ A ∈ s, G A) → ⊤ ≤ G

theorem HasGenerators.of_separable {s : Set (Ω.Sub Unit)} (c : IsSeparable s) (h : ∀ G : SubField Ω, k ≤ G → (∀ A ∈ s, G A) → ⊤ ≤ G) : HasGenerators k :=
  c.imp fun _ => .imp_right fun sub G le mem => h G le fun _ m => closure_minimal mem (G.closed Unit) (sub m)

theorem Compositum.exists_generates [Complete Ω] [Products Ω] [Exact k] {J : Type} [Countable J] {𝓕 : J → Factor} {φ : Flow k} (𝓚 : Compositum 𝓕 φ)
    (h : ∀ j, HasGenerators (𝓕 j).k) (top : k ⊔ ⨆ j, (𝓚.emb j).range = ⊤) :
    ∃ S : ∀ j, Set (Op (𝓕 j).F), (∀ j, (S j).Countable) ∧ Generates (Op k.lin) (⋃ j, OpHom.ofFEmb (𝓚.emb j) '' S j) := by
  choose s count gen using h
  choose x _ _ range using fun j (A : (𝓕 j).F.Sub Unit) => Products.out.exists_proj (show (⊤ : SubField _) A from trivial)
  refine ⟨fun j => x j '' s j, fun j => (count j).image _, fun y => ?_⟩
  obtain ⟨G, _, i, e⟩ := exists_generated (Op k.lin) (⋃ j, OpHom.ofFEmb (𝓚.emb j) '' (x j '' s j))
  obtain ⟨σ, eq⟩ : ∃ σ : SitedFieldEmbedding (Laurent.lin G) Ω, Set.range (OpHom.ofFEmb σ) = Set.range i :=
    ⟨(i.comp (ofOp G)).toSitedFieldEmbedding, by rw [OpHom.ofFEmb_toFEmb]; exact ofOp_surjective.range_comp i⟩
  rw [e] at eq
  have const : k ≤ σ.range := by
    obtain ⟨ψ, e⟩ := Variety.exists_lift (OpHom.ofFEmb σ) (Variety.emb (Op k.lin) (Op Ω)) fun a => eq.ge (.const a)
    have : σ.comp ψ.toSitedFieldEmbedding = k.incl := OpHom.ofFEmb_bijective.1 (by rw [OpHom.ofFEmb_comp, OpHom.ofFEmb_toFEmb]; exact OpHom.ext e)
    exact k.range_incl.ge.trans ((SitedFieldEmbedding.range_le _).2 fun _ _ X => this ▸ σ.range_self _)
  refine eq.le ((range_graph_iff σ).1 (top.ge.trans (sup_le const (iSup_le fun j => ?_)) trivial))
  refine (SitedFieldEmbedding.range_le _).2 fun _ _ X => (gen j (σ.range.preimage (𝓚.emb j)) (fun _ _ _ m => const (𝓚.const j m)) (fun A m => ?_) (X := X) trivial :)
  obtain ⟨z, e⟩ := eq.ge (Generated.mem (Set.mem_iUnion.2 ⟨j, _, ⟨A, m, rfl⟩, rfl⟩))
  exact ⟨z.range, trivial, by simpa [range] using congrArg Op.range e⟩

variable {L : Lin} [World L]

theorem isSeparable_of_dist_le {α X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [SecondCountableTopology Y] {f : α → X} (g : α → Y) (C : ℝ)
    (h : ∀ a b, dist (f a) (f b) ≤ C * dist (g a) (g b)) : IsSeparable (Set.range f) := by
  let _ : PseudoMetricSpace α := .induced g inferInstance
  have : SecondCountableTopology α := secondCountableTopology_induced α Y g
  exact isSeparable_range (LipschitzWith.of_dist_le' h).continuous

theorem dist_model_le [Arith L] {n : ℕ} [HasField n] [NeZero n] (x : GenericPoint (matrices L) n) (l l') :
    dist (Sht.model (matrices L) n 1 l) (Sht.model (matrices L) n 1 l') ≤ dist (x.model 1 l) (x.model 1 l') := le_of_forall_pos_le_add fun ε e => by
  classical
  obtain ⟨Θ, p, h⟩ := x.isGeneric.exists_turn_model 1 {l, l'} (half_pos e)
  grw [← x.emb.dist_eq, dist_triangle4 _ (turn Θ (x.model 1 l)) (turn Θ (x.model 1 l')), dist_comm (x.emb _), GaussianFoundations.Galois.dist_turn p]
  linarith [h l (by simp), h l' (by simp)]

open MeasureTheory in
theorem hasGenerators_shtuka [Arith L] (n : ℕ) [HasField n] [NeZero n] : HasGenerators (Sht.consts (matrices L) n) := by
  obtain ⟨x⟩ : Nonempty (GenericPoint (matrices L) n) := inferInstance
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨s, count, dense⟩ := isSeparable_of_dist_le (f := Sht.model (matrices L) n 1)
    (fun l => ((l.1.continuous.integrable_of_hasCompactSupport (μ := volume) l.1.hasCompactSupport).toL1, l.2)) 2 fun l l' => by
      rw [two_mul]
      refine (dist_model_le x l l').trans <| (le_of_tendsto_of_tendsto' (tendsto_dist_ultralimit ..)
        (((Far.tendsto_degree |l.1 - l'.1|).comp ((Far.tendsto_lattice _).comp x.tendsto)).const_add |l.2 - l'.2|) fun i => ?_).trans
        (add_le_add (le_max_right ..) (le_max_of_le_left (le_of_eq ?_)))
      · exact ((x.pt i).dist_frame_le _ one_pos (by simp) (by simp)).trans_eq (div_one _)
      · simp [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
  have := count.to_subtype
  refine .of_separable (isSeparable_iUnion.2 fun A : s => isSeparable_range (Sht.continuous_flow A.1)) fun G le mem => ?_
  have h := Sht.isGeneric (matrices L) n
  have alike (w : Far.Pos) : Alike (Sht.model (matrices L) n w) fun l => Sht.flow _ n w.1.log (Sht.model (matrices L) n 1 (w.1⁻¹ • l)) := by
    have e : Far.Pos.exp w.1.log = w := Subtype.ext (Real.exp_log w.2)
    simpa [← h.emb_flow, FarModel.scale, e, Real.exp_log w.2, smul_inv_smul₀ w.2.ne'] using ((h.scale w.1.log).alike_model 1).comp fun l : Far.Cond n => w.1⁻¹ • l
  intro ι _ X _
  have := (h.of_alike alike).emb_mem X
  rw [← h.emb_alike X _ alike, Sht.emb_model] at this
  refine invariants_le (fun C => le (SitedFieldEmbedding.range_self _ C)) (fun w l => ?_) this
  exact closure_minimal (t := {A | G (Sht.flow (matrices L) n w.1.log A)}) (fun A m => mem _ (Set.mem_iUnion.2 ⟨⟨A, m⟩, _, rfl⟩))
    ((G.closed Unit).preimage (Sht.flow (matrices L) n w.1.log).isometry.continuous) (dense ⟨_, rfl⟩)

namespace CoverField
variable [Arith L] {Z : GaussianFoundations.Flow} {F : CoverField L}

theorem hasGenerators (N : Integers.Cover (thetaCode L) Z) (dim : FiniteDim Z) : HasGenerators (of N).consts := by
  obtain ⟨A, a, gen, -⟩ := Cover.exists_cells N dim (z := fun j => Z.real j) fun _ => Z.pos_real _
  choose B e using fun i u => (of N).field.exists_incl (N.act.mem u (a i).1)
  refine .of_separable (isSeparable_iUnion.2 fun i => isSeparable_range (f := B i)
    ((of N).incl.isometry.comp_continuous_iff.1 ((N.act.continuous (a i).1).congr fun u => (e i u).symm))) fun G le mem ι _ X _ => ?_
  suffices N.field ≤ G.image (of N).incl from (SubField.preimage_image (of N).incl).le (this ((of N).field.incl_mem X))
  refine gen.trans (iSup_le fun i => Integers.fieldOf_le.2 ⟨fun _ _ X n => ?_, fun u => ⟨B i u, mem _ (Set.mem_iUnion.2 ⟨i, u, rfl⟩), e i u⟩⟩)
  obtain ⟨X, rfl⟩ := (of N).field.exists_incl ((of N).constants_le n)
  exact ⟨X, le ((of N).consts_iff.2 n), rfl⟩

theorem hasGenerators_sq : HasGenerators F.consts → HasGenerators F.sqConsts
  | ⟨s, c, h⟩ => ⟨_, (c.image (F.leg₁ ·)).union (c.image (F.leg₂ ·)), fun G le mem _ _ X _ => mem_of_legs
    (fun _ _ X => (h (G.preimage F.leg₁) ((SitedFieldEmbedding.range_le _).2 fun _ _ C => le ⟨C, trivial, rfl⟩) (fun A m => mem _ (.inl ⟨A, m, rfl⟩)) (X := X) trivial :))
    (fun _ _ X => (h (G.preimage F.leg₂) ((SitedFieldEmbedding.range_le _).2 fun _ _ C => le ⟨C, trivial, (F.leg₂_const C).symm⟩) (fun A m => mem _ (.inr ⟨A, m, rfl⟩)) (X := X) trivial :)) X⟩

end CoverField
end FormsAsCovers.Powers

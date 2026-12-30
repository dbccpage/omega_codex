import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Bounded
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Countable
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Ratio

noncomputable section
namespace FormsAsCovers.Powers.Points
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology
open Shtuka Grand.Count
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late Consts)
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n u : ℕ} [HasField n] {J : Type} {𝓕 : J → Factor}

namespace Ground
variable {G : Ground L n} (Q : ∀ j, G.Part (𝓕 j))

def Generated : Prop := ∃ S : ∀ j, Set (Op (𝓕 j).F), (∀ j, (S j).Countable) ∧ Generates (Op G.consts.lin) (⋃ j, OpHom.ofFEmb ((compositum Q).emb j) '' S j)

variable {Q} [Fintype J] [DecidableEq J]

theorem Generated.bounded (h : Generated Q) (X : Sys G.F) (x : X.Over G.consts ⊤) : (compositum Q).smallness.Bounded late fun _ => X :=
  have ⟨_, c, gen⟩ := h
  Generates.bounded _ gen (Set.countable_iUnion fun j => (c j).image _) (fun _ m => (Set.mem_iUnion.1 m).imp fun _ => .imp fun _ => And.right) x

theorem Generated.exists_ratios (h : Generated Q) {d} (Y : Numbers _ d) : ∃ S : Set (Σ j, Finset (Op (𝓕 j).F)), S.Countable ∧ ∀ B : (compositum Q).Model Y,
    (∀ N ∈ S, IsRatio B.X.toPads (Variety.emb (Op G.F) B.X.F '' ((compositum Q).op N.1 '' N.2))) → ∀ c, IsRatio B.X.toPads {Variety.emb (Op G.F) _ c} := by
  obtain ⟨S, c, gen⟩ := h
  refine ⟨⋃ j, (⟨j, {·}⟩) '' S j, Set.countable_iUnion fun j => (c j).image _, fun B all a => ?_⟩
  simpa using gen.ratio (X := B.X) (Variety.emb (Op G.F) B.X.F) B.covers.adjoins.tower
    (fun _ i => by obtain ⟨j, x, m, rfl⟩ := Set.mem_iUnion.1 i; simpa using all _ (Set.mem_iUnion.2 ⟨j, x, m, rfl⟩)) (Set.finite_singleton a)

namespace Power
variable [NeZero n] {𝓖 : Setting L n} (sees : 𝓖.SeesLegs) (P : G.Power u)

instance : Consts (Op P.top.consts.lin) (Op P.emb.range.lin) := ⟨.ofFEmb (SubField.inclusion P.consts_le)⟩

theorem tower (a) : Variety.emb (Op P.emb.range.lin) (Op P.top.F) (Variety.emb (Op P.top.consts.lin) _ a) = Variety.emb _ _ a :=
  Op.graph_inj.1 <| show (OpHom.ofFEmb P.emb.range.incl (OpHom.ofFEmb (SubField.inclusion P.consts_le) a)).graph = (OpHom.ofFEmb P.top.consts.incl a).graph by simp

variable (Q) in
def fibration : Fibration (𝓕 := factors u 𝓕 𝓖) .inl (compositum Q) (P.total Q sees) (P.fibre Q sees) where
  σ := P.emb
  const := by rintro _ _ _ ⟨C, -, rfl⟩; exact ⟨C, trivial, (P.const C).symm⟩
  same _ _ _ _ := rfl
  emb_eq := rfl
  flow_eq := rfl
  flow t _ A := P.flow A t
  range := SitedFieldEmbedding.range_apply _
  le := P.consts_le
  of_const m := have ⟨_, mem, e⟩ := P.onto _ m; P.emb.isometry.injective e ▸ mem

end Power
end Ground

theorem generated_surface {F : CoverField L} (gen : HasGenerators F.consts) (𝓜 : F.Moderate) (𝓣 : F.Two) {𝓗 : Setting L (base n)} (sees : 𝓗.SeesLegs) :
    Ground.Generated (surface 𝓜 𝓣 sees) :=
  (Ground.compositum (surface 𝓜 𝓣 sees)).exists_generates (Bool.rec (hasGenerators_shtuka _) (CoverField.hasGenerators_sq gen)) <| top_unique <|
    cover_generated.ge.trans (le_sup_of_le_right (sup_le (le_iSup_of_le false le_rfl) (le_iSup_of_le true le_rfl)))

theorem exists_nonempty_tie_of_lie_cover [NeZero n] {Z} (N : Integers.Cover (thetaCode L) Z) (lie : Z.Lie) (two : 2 ≤ frank n) (u : ℕ) :
    ∃ (F : CoverField L) (_ : N.field ≤ F.field) (P : (cover n F).Power (u + 1)) (E E' E'' : Type) (_ : AddCommGroup E) (_ : AddCommGroup E') (_ : AddCommGroup E'')
      (_ : Module ℚ E) (_ : Module ℚ E') (_ : Module ℚ E'') (B : Grand.Variety (Op P.top.consts.lin) E 2)
      (Y : Grand.Variety (Op P.emb.range.lin) E' ((u + 1) * (2 * frank n - 2))) (X : Grand.Variety (Op P.top.consts.lin) E'' (2 + (u + 1) * (2 * frank n - 2))),
        Nonempty (Sheaf.Same.TotalSpaceStructure B Y X) := by
  obtain ⟨_, M, lie, le, -, ⟨𝓜⟩, ⟨𝓣⟩⟩ := CoverField.exists_factor n N lie
  obtain ⟨⟨𝓖, -, sees⟩, 𝓗, legs⟩ := And.intro (exists_seesLegs L two ∅) (exists_seesLegs_one L n)
  obtain ⟨P, h⟩ := (cover n (.of M)).exists_independent 𝓖 two u
  have gen := generated_surface (CoverField.hasGenerators M (.of_lie lie)) 𝓜 𝓣 legs
  have d := surface_two 𝓗 𝓜 𝓣
  obtain ⟨R⟩ : Nonempty (∀ j, (Ground.factors (u + 1) (surfaceFactors 𝓗 𝓜 𝓣) 𝓖 j).Ruler) := inferInstance
  obtain ⟨𝓢⟩ := ((Ground.compositum (surface 𝓜 𝓣 legs)).isRuler fun j => R (.inl j)).nonempty_stable
  obtain ⟨S, count, ratios⟩ := gen.exists_ratios (Compositum.numbers _ 𝓢 (dim_surface 𝓜 𝓣 legs 𝓢))
  obtain ⟨_, Y, X, _, B, _, T, -⟩ := (P.fibration (surface 𝓜 𝓣 legs) sees).exists_model_of_base_isFixed (R := R) (i := true) 𝓢 Classical.ofNonempty Classical.ofNonempty (dim_surface 𝓜 𝓣 legs 𝓢)
    (h.dim_total d _) (h.dim_fibre d _) two_pos (Nat.mul_pos u.succ_pos (by omega)) (d true) (P.hasBase _ sees d true) P.tower gen.bounded count ratios ∅
  exact ⟨.of M, le, P, _, _, _, _, _, _, _, _, _, B, Y.X, X.X, ⟨T⟩⟩

end FormsAsCovers.Powers.Points

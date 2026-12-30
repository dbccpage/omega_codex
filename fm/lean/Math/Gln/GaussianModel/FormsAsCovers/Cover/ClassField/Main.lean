import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.FiniteDimension
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.Fibration
import Gln.GaussianModel.AllRanks.AmbientModel.Existence
import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.Main

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.Count Filter Topology Powers Powers.Points Powers.Shtuka
open GaussianFoundations.Laurent (Op)
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {F : CoverField L} {Z : GaussianFoundations.Flow}

namespace Receives
variable (h : Receives n F) (𝓜 : F.Moderate) (𝓣 : F.Two)

theorem coverSquare_emb (X : Lin.Sub _ ι) : coverSquare n F (h.emb X) = coverOne n F X :=
  cover_ext ((incl_coverSquare _).trans ((h.toPow_emb X).trans (incl_coverOne X).symm))

include h in
theorem range_coverSquare : (coverSquare n F).range = ⊤ :=
  top_unique (cover_generated.ge.trans (sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, trivial, h.coverSquare_emb X⟩) le_rfl))

abbrev ground : Ground L n where
  F := F.Sq
  const := F.sqConst
  φ := F.sqScaling
  into := ⟨_, _, CoverField.toPow_const (le_bar F) graphs.far⟩
  one := h.emb
  one_const := h.emb_const
  one_flow := h.emb_flow

def part : h.ground.Part (𝓜.sqFactor 𝓣) where
  emb := .id _
  const := id
  flow _ _ := rfl
  sharp := 𝓜.isSharp_sq 𝓣
  legs := ⟨_, 𝓜.legs 𝓣 (Z := SubField.inclusion F.int_le (mark L)) (by simpa using (mark_spec L).1) (by simpa using (mark_spec L).2), by
    have z := Ground.mark_mem L (base n)
    simp only [Fin.forall_fin_two, Ground.legs, sysMap_sys, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← SubField.incl_inclusion F.int_le] at z ⊢
    rw [h.emb_leg₁ z, h.emb_leg₂ z]; simp⟩

theorem generated (gen : HasGenerators F.consts) : Ground.Generated fun _ : Unit => h.part 𝓜 𝓣 :=
  (Ground.compositum fun _ : Unit => h.part 𝓜 𝓣).exists_generates (fun _ => CoverField.hasGenerators_sq gen)
    (top_unique (le_sup_of_le_right (le_iSup_of_le () fun _ _ X _ => ⟨X, trivial, rfl⟩)))

include 𝓜 𝓣 in
theorem exists_tie_fibre_power [NeZero n] (gen : HasGenerators F.consts) (two : 2 ≤ frank n) (u : ℕ) :
    ∃ (P : h.ground.Power (u + 1)) (_ : P.Independent) (E E' E'' : Type) (_ : AddCommGroup E) (_ : AddCommGroup E') (_ : AddCommGroup E'')
      (_ : Module ℚ E) (_ : Module ℚ E') (_ : Module ℚ E'') (B : Grand.Variety (Op P.top.consts.lin) E 2)
      (Y : Grand.Variety (Op P.emb.range.lin) E' ((u + 1) * (2 * frank n - 2))) (X : Grand.Variety (Op P.top.consts.lin) E'' (2 + (u + 1) * (2 * frank n - 2))),
        Nonempty (Sheaf.Same.TotalSpaceStructure B Y X) := by
  obtain ⟨𝓖, -, sees⟩ := exists_seesLegs L two ∅
  obtain ⟨P, free⟩ := h.ground.exists_independent 𝓖 two u
  let Q (_ : Unit) := h.part 𝓜 𝓣
  replace gen : Ground.Generated Q := h.generated 𝓜 𝓣 gen
  let _ := (fun G : Ground L n => (inferInstance : Algebra ℚ (Op G.F))) h.ground
  have d (_ : Unit) : (𝓜.sqFactor 𝓣).d = 2 := rfl
  obtain ⟨R⟩ : Nonempty (∀ j, (Ground.factors (u + 1) (fun _ : Unit => 𝓜.sqFactor 𝓣) 𝓖 j).Ruler) := inferInstance
  obtain ⟨𝓢⟩ := ((Ground.compositum Q).isRuler fun j => R (.inl j)).nonempty_stable
  have dim : 𝓢.D = (2 : ℕ) := le_antisymm ((Compositum.dim_le_total (Q · |>.legs) 𝓢).trans (by simp))
    (Shtuka.le_dim (Q · |>.sharp) 𝓢 () fun C m => ⟨C, m, rfl⟩)
  obtain ⟨S, count, ratios⟩ := gen.exists_ratios (Compositum.numbers _ 𝓢 dim)
  obtain ⟨_, Y, X, _, B, _, T, -⟩ := (P.fibration Q sees).exists_model_of_base_isFixed (R := R) (i := ()) 𝓢 Classical.ofNonempty Classical.ofNonempty dim
    (free.dim_total d _) (free.dim_fibre d _) two_pos (Nat.mul_pos u.succ_pos (by omega)) rfl (P.hasBase _ sees d ()) P.tower gen.bounded count ratios ∅
  exact ⟨P, free, _, _, _, _, _, _, _, _, _, B, Y.X, X.X, ⟨T⟩⟩

end Receives

variable (n) in
theorem exists_base [Subsingleton (NumberField.InfinitePlace (Fld n))] (N : Integers.Cover (thetaCode L) Z) (lie : Z.Lie) :
    ∃ (Y : GaussianFoundations.Flow) (M : Integers.Cover (thetaCode L) Y), M.field = (classField L n).field ⊔ N.field ∧ FiniteDim Y ∧ Receives n (.of M) ∧
      Nonempty (CoverField.of M).Moderate ∧ Nonempty (CoverField.of M).Two ∧ HasGenerators (CoverField.of M).consts := by
  obtain ⟨Y, M, e⟩ := Legs.ReciprocityClassField.ClassField.exists_compositum (E := (cond · (classGroup L n).N.field N.field))
    (Bool.rec N.isGaloisExt (classGroup L n).N.isGaloisExt) (Bool.rec (Legs.eventually_le_covers N) (Legs.eventually_le_covers _))
  rw [iSup_bool_eq, Bool.cond_true, Bool.cond_false, sup_of_le_right (le_sup_of_le_right N.le), Weil.eq] at e
  have dim := finiteDim_sup M N lie e
  have h : Receives n (.of M) := receives_iff.2 (le_sup_left.trans e.ge)
  exact ⟨Y, M, e, dim, h, CoverField.moderate_of_finiteDim M dim, (CoverField.exists_two _ h.leg_le).nonempty, CoverField.hasGenerators M dim⟩

theorem exists_model_of_hypotheses (K : Type) [Field K] [NumberField K] [one : Subsingleton (NumberField.InfinitePlace K)] (k : ℕ) :
    ∃ (L : Lin) (_ : World L) (_ : Arith L) (n : ℕ) (_ : HasField n) (_ : NeZero n) (F : CoverField L),
      Fld n = K ∧ frank n = k + 1 ∧ Receives n F ∧ Nonempty F.Moderate ∧ Nonempty F.Two ∧ HasGenerators F.consts := by
  obtain ⟨L, _, ⟨_⟩⟩ := exists_arith
  let field : HasField ((k + 1) * Module.finrank ℚ K) := ⟨K, k + 1, k.succ_pos, rfl⟩
  obtain ⟨_, _, N, lie, -⟩ := (absolute L).N.exists_lie (X := (⊤ : L.Sub Unit)) (Class.top _) one_pos
  obtain ⟨_, M, -, -, h⟩ := @exists_base L _ _ _ field _ one N lie
  exact ⟨L, _, _, _, field, HasField.neZero _, _, rfl, rfl, h⟩

end FormsAsCovers.Cover.ClassField

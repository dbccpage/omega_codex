import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.IndependentCopies
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.RankOneSurface

noncomputable section
namespace FormsAsCovers.Powers.Points
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology
open Shtuka Grand.Count
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late)
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n u : ℕ} [HasField n] {ι : Type} [Finite ι]

namespace Ground
variable (G : Ground L n)

instance : Algebra ℚ (Op G.F) := Variety.algebraAlong ℚ ((OpHom.ofFEmb G.one).comp (Variety.emb (Sht.Ground L (base n)) (Op (Sht (matrices L) (base n)))))

abbrev flow : Powers.Flow G.consts := .ofScaling G.φ

def legs (i : Fin 2) : Sys G.F := letI Z := (intField L).incl (mark L); sysMap G.one (sys ⊤ (![Sht.leg₂ L (base n) Z, Sht.leg₁ L (base n) Z] i))

structure Part (𝓕 : Factor) where
  emb : SitedFieldEmbedding 𝓕.F G.F
  const {ι : Type} [Finite ι] {X : 𝓕.F.Sub ι} : 𝓕.k X → G.consts (emb X)
  flow {ι : Type} [Finite ι] (X : 𝓕.F.Sub ι) (t) : emb (𝓕.φ.emb t X) = G.φ.emb t (emb X)
  sharp : 𝓕.IsSharp
  legs : ∃ M, 𝓕.Legs M ∧ ∀ i, sysMap emb (M i) = G.legs i

variable (L n) in
theorem mark_mem [NeZero n] : legField L n ((intField L).incl (mark L)) := intField_le_legField L n ((intField L).incl_mem (mark L))

def onePart {𝓗 : Setting L (base n)} (h : 𝓗.SeesLegs) : G.Part 𝓗.factor := ⟨G.one, by rintro _ _ _ ⟨C, -, rfl⟩; exact ⟨C, trivial, (G.one_const C).symm⟩,
  G.one_flow, 𝓗.isSharp, _, h.legs (mark_mem L _) (mark_spec L).1 (mark_spec L).2, fun _ => rfl⟩

variable {G} {J : Type} {𝓕 : J → Factor} (Q : ∀ j, G.Part (𝓕 j))

def compositum : Compositum 𝓕 G.flow := ⟨(Q · |>.emb), (Q · |>.const), fun j _ _ t _ X => (Q j).flow X t⟩

variable [NeZero n] {𝓖 : Setting L n} (sees : 𝓖.SeesLegs)

def Copy.part (c : G.Copy) : G.Part 𝓖.factor := ⟨c.emb, c.mem, c.flow, 𝓖.isSharp, _, sees.legs (mark_mem L n) (mark_spec L).1 (mark_spec L).2, by
  simp only [Fin.forall_fin_two, Ground.legs, sysMap_sys, Matrix.cons_val_zero, Matrix.cons_val_one, c.legs (mark_mem L n)]; simp⟩

variable (𝓕 𝓖 u) in
abbrev factors : J ⊕ Fin u → Factor := fun | .inl j => 𝓕 j | .inr _ => 𝓖.factor

namespace Power
variable (P : G.Power u)

def parts : ∀ j, P.top.Part (factors u 𝓕 𝓖 j)
  | .inr i => (P.copy i).part sees
  | .inl j => ⟨P.emb.comp (Q j).emb, fun m => have ⟨C, _, e⟩ := (Q j).const m; ⟨C, trivial, (P.const C).symm.trans (congrArg _ e)⟩,
      fun X t => (congrArg _ ((Q j).flow X t)).trans (P.flow _ t), (Q j).sharp, (Q j).legs.imp fun M ⟨l, e⟩ => ⟨l, fun i => by
        refine Eq.trans ?_ ((congrArg (sysMap P.emb) (e i)).trans (by simp only [legs, sysMap_sys, P.one]))
        rw [← (M i).sys_source]; simp only [sysMap_sys]; rfl⟩⟩

def baseFlow : Powers.Flow P.emb.range := { P.top.flow with emb_mem := by rintro _ _ t _ - ⟨X, -, rfl⟩; exact ⟨_, trivial, P.flow X t⟩ }

abbrev total : Compositum (factors u 𝓕 𝓖) P.top.flow := compositum (P.parts Q sees)

def fibre : Compositum (factors u 𝓕 𝓖) P.baseFlow := ⟨(P.total Q sees).emb, fun j _ _ _ m => P.consts_le ((P.total Q sees).const j m), (P.total Q sees).flow⟩

theorem total_inl (j) (X : (𝓕 j).F.Sub ι) : (P.total Q sees).emb (.inl j) X = P.emb ((compositum Q).emb j X) := rfl

variable [Fintype J] [DecidableEq J] (two : ∀ j, (𝓕 j).d = 2)

theorem cast_dim : (u * (2 * frank n - 2) : ℕ) = (u * (2 * frank n - 2) : ℝ) := by
  have := fieldRank_pos n
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp

include two

theorem sum_dim : ∑ j, ((factors u 𝓕 𝓖 j).d - 2 : ℝ) = (u * (2 * frank n - 2) : ℕ) := by rw [cast_dim, Fintype.sum_sum_type]; simp [factors, two, mul_sub]

theorem hasBase (i : J) : (P.total Q sees).HasBase (.inl i) (u * (2 * frank n - 2)) :=
  Compositum.hasBase (P.parts Q sees · |>.legs) _ (by rw [Finset.sum_erase _ (by simp [two]), sum_dim two])

variable {P Q sees} (h : P.Independent)
include h

omit two in
theorem Independent.exists_run : ∃ N : tame (P.parts Q sees · |>.sharp), ∃ q > 1, letI X a := (P.total Q sees).prod fun j => (factors u 𝓕 𝓖 j).φ.run (N.1 j) q a
    Fast P.top.consts X (((2 + u * (2 * frank n - 2) : ℕ) - 1 / 2) * q.log) ∧ Fast P.emb.range X (((u * (2 * frank n - 2) : ℕ) - 1 / 2) * q.log) := by
  obtain ⟨V, v, q, q1, fast⟩ := h
  refine ⟨⟨fun | .inl _ => 1 | .inr _ => V, fun | .inl j => (Q j).sharp.one | .inr _ => v⟩, q, q1, ?_⟩
  simp only [Nat.cast_add, cast_dim, Compositum.prod_apply, Fintype.prod_sum_type]
  simpa only [Scaling.run, map_one, Finset.prod_const_one, one_mul] using! fast

theorem Independent.dim_total [Nonempty J] {R} (𝓢 : (P.total Q sees).smallness.Stable late ((P.total Q sees).ruler R)) : 𝓢.D = (2 + u * (2 * frank n - 2) : ℕ) :=
  let ⟨N, _, q1, fast, _⟩ := h.exists_run (Q := Q) (sees := sees)
  Base.dim_eq_of_near 𝓢 (le_dim_of_fast _ 𝓢 N q1 fast) ((Compositum.dim_le_total (P.parts Q sees · |>.legs) 𝓢).trans (by rw [sum_dim two]; simp))

theorem Independent.dim_fibre [Nonempty J] {R} (𝓢 : (P.fibre Q sees).smallness.Stable late ((P.fibre Q sees).ruler R)) : 𝓢.D = (u * (2 * frank n - 2) : ℕ) := by
  obtain ⟨N, q, q1, -, fast⟩ := h.exists_run (Q := Q) (sees := sees)
  refine Base.dim_eq_of_near 𝓢 (le_dim_of_fast _ 𝓢 N q1 fast) ((Compositum.dim_le_fibre (P.parts Q sees · |>.legs) 𝓢 fun i => ?_).trans (sum_dim two).le)
  obtain ⟨M, l, e⟩ := (P.parts Q sees (.inl Classical.ofNonempty)).legs
  have pos : 0 < (P.top.legs i).rank := by rw [← e, rank_sysMap]; exact (l.size i).choose_spec.over.pos
  refine ⟨?_, ?_, pos⟩ <;> simp only [legs, sysMap_sys, Sys.source_mem_sys, Sys.kernel_mem_sys, ← P.one] <;> exact SitedFieldEmbedding.range_self ..

theorem Independent.exists_models [Nonempty J] (pos : 0 < u * (2 * frank n - 2)) {R} (𝓢₀ : (P.total Q sees).smallness.Stable late ((P.total Q sees).ruler R))
    (𝓢 : (P.fibre Q sees).smallness.Stable late ((P.fibre Q sees).ruler R)) (s : Finset (∀ j, (factors u 𝓕 𝓖 j).E)) :
    (∃ M : (P.total Q sees).Model (Compositum.numbers _ 𝓢₀ (h.dim_total two 𝓢₀)), ↑s ⊆ Set.range M.f) ∧
      ∃ M : (P.fibre Q sees).Model (Compositum.numbers _ 𝓢 (h.dim_fibre two 𝓢)), ↑s ⊆ Set.range M.f :=
  ⟨Compositum.exists_model _ 𝓢₀ _ (by omega) s, Compositum.exists_model _ 𝓢 _ pos s⟩

end Power
end Ground

variable (L n) in
theorem exists_seesLegs_one : ∃ 𝓗 : Setting L (base n), 𝓗.SeesLegs := by
  classical
  obtain ⟨⟨H, small⟩, ⟨μ⟩⟩ := And.intro (Growth.exists_isSmall L (base n)) (inferInstance : Nonempty (Mirror (matrices L) (base n)))
  obtain ⟨𝓗, sub, -⟩ := Graph.exists_setting (L := L) (n := base n) {.second H, .first μ H} Set.countable_empty
  exact ⟨𝓗, H, μ, small, sub (by simp), sub (by simp)⟩

def graphs : Base := ⟨hyperfilter ℕ, _, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩

variable (n) (F : CoverField L)

def coverField : SubField (graphs.Field L) := (rankOne L n graphs).emb.range ⊔ (CoverField.toPow (G := Kbar L) F.le_closure graphs.far).range

theorem flow_mem (t : ℝ) : coverField n F ≤ (coverField n F).preimage ((graphs.flow L).emb t) := sup_le
  ((SitedFieldEmbedding.range_le _).2 fun _ _ X => SubField.sup_left ⟨_, trivial, (rankOne L n graphs).emb_flow X t⟩)
  ((SitedFieldEmbedding.range_le _).2 fun _ _ X => SubField.sup_right ⟨_, trivial, CoverField.toPow_flow _ _ t X⟩)

def coverOne : SitedFieldEmbedding (Sht (matrices L) (base n)) (coverField n F).lin := (rankOne L n graphs).emb.codRestrict _ fun _ _ X => SubField.sup_left (SitedFieldEmbedding.range_self _ X)

def coverSquare : SitedFieldEmbedding F.Sq (coverField n F).lin := (CoverField.toPow (G := Kbar L) F.le_closure graphs.far).codRestrict _ fun _ _ X => SubField.sup_right (SitedFieldEmbedding.range_self _ X)

def coverFlow (t : ℝ) : SitedFieldEmbedding (coverField n F).lin (coverField n F).lin :=
  (((graphs.flow L).emb t).comp (coverField n F).incl).codRestrict _ fun _ _ X => flow_mem n F t (SubField.incl_mem _ X)

variable {n F}

theorem incl_coverOne (X : Lin.Sub _ ι) : (coverField n F).incl (coverOne n F X) = (rankOne L n graphs).emb X := SitedFieldEmbedding.incl_codRestrict ..
theorem incl_coverSquare (X : Lin.Sub _ ι) : (coverField n F).incl (coverSquare n F X) = CoverField.toPow (G := Kbar L) F.le_closure graphs.far X := SitedFieldEmbedding.incl_codRestrict ..
theorem incl_coverFlow (t) (X : Lin.Sub _ ι) : (coverField n F).incl (coverFlow n F t X) = (graphs.flow L).emb t ((coverField n F).incl X) := SitedFieldEmbedding.incl_codRestrict ..
theorem cover_ext {X Y : (coverField n F).lin.Sub ι} (e : (coverField n F).incl X = (coverField n F).incl Y) : X = Y := (coverField n F).incl.isometry.injective e

variable (n F) in
def cover : Ground L n where
  F := (coverField n F).lin
  const := (coverOne n F).comp (Sht.const _ _)
  φ.emb := coverFlow n F
  φ.emb_one X := cover_ext (by rw [incl_coverFlow, Flow.emb_one])
  φ.emb_mul p q X := cover_ext (by simp only [incl_coverFlow, Flow.emb_mul _ p q])
  φ.emb_const := by
    rintro _ _ t _ ⟨C, -, rfl⟩
    exact cover_ext (by rw [incl_coverFlow, SitedFieldEmbedding.comp_apply, incl_coverOne, ← Base.Point.emb_flow, Scaling.emb_const _ _ (SitedFieldEmbedding.range_self ..)])
  into := ⟨_, (coverField n F).incl, fun C => (incl_coverOne _).trans (Base.Point.emb_const _ C)⟩
  one := coverOne n F
  one_const _ := rfl
  one_flow X t := cover_ext (by simp only [incl_coverFlow, incl_coverOne, Base.Point.emb_flow])

theorem cover_generated : (coverOne n F).range ⊔ (coverSquare n F).range = ⊤ := top_unique fun _ _ X _ => by
  have le : coverField n F ≤ ((coverOne n F).range ⊔ (coverSquare n F).range).image (coverField n F).incl := sup_le
    ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, SubField.sup_left (SitedFieldEmbedding.range_self _ X), incl_coverOne X⟩)
    ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, SubField.sup_right (SitedFieldEmbedding.range_self _ X), incl_coverSquare X⟩)
  obtain ⟨Y, m, e⟩ := le (SubField.incl_mem _ X)
  exact cover_ext e ▸ m

variable (𝓗 : Setting L (base n)) (𝓜 : F.Moderate) (𝓣 : F.Two)

def squarePart : (cover n F).Part (𝓜.sqFactor 𝓣) where
  emb := coverSquare n F
  const := by
    rintro _ _ _ ⟨C, -, rfl⟩
    exact ⟨C, trivial, cover_ext ((incl_coverOne _).trans ((Base.Point.emb_const _ C).trans ((incl_coverSquare _).trans (CoverField.toPow_const ..)).symm))⟩
  flow X t := cover_ext ((incl_coverSquare _).trans (((graphs.square 𝓜 𝓣).flow t X).trans ((incl_coverFlow ..).trans (congrArg _ (incl_coverSquare X))).symm))
  sharp := 𝓜.isSharp_sq 𝓣
  legs := ⟨_, 𝓜.legs 𝓣 (Z := SubField.inclusion F.int_le (mark L)) (by simpa using (mark_spec L).1) (by simpa using (mark_spec L).2), by
    have z := Ground.mark_mem L (base n)
    have e : (intField L).incl (mark L) = (Kbar L).incl (SubField.inclusion (show F.field ≤ (Kbar L).field from F.le_closure) (SubField.inclusion F.int_le (mark L))) := by
      simp only [SubField.incl_inclusion]
    simp only [Fin.forall_fin_two, Ground.legs, sysMap_sys, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e] at z ⊢
    constructor <;> refine (sysMap_sys (coverSquare n F) _ _).trans <| congrArg₂ sys (show coverSquare n F (⊤ : Lin.Sub _ Unit) = coverOne n F ⊤ by simp)
      (cover_ext ((incl_coverSquare _).trans (Eq.trans ?_ (incl_coverOne _).symm)))
    exacts [(CoverField.toPow_leg₂ ..).trans (Base.Point.emb_leg₂ _ z).symm, (CoverField.toPow_leg₁ ..).trans (Base.Point.emb_leg₁ _ z).symm]⟩

abbrev surfaceFactors : Bool → Factor := fun | true => 𝓜.sqFactor 𝓣 | false => 𝓗.factor

theorem surface_two (j) : (surfaceFactors 𝓗 𝓜 𝓣 j).d = 2 := by cases j <;> rfl

variable {𝓗} (sees : 𝓗.SeesLegs)

def surface : ∀ j, (cover n F).Part (surfaceFactors 𝓗 𝓜 𝓣 j) | true => squarePart 𝓜 𝓣 | false => (cover n F).onePart sees

theorem dim_surface {R} (𝓢 : (Ground.compositum (surface 𝓜 𝓣 sees)).smallness.Stable late ((Ground.compositum (surface 𝓜 𝓣 sees)).ruler R)) : 𝓢.D = (2 : ℕ) :=
  le_antisymm ((Compositum.dim_le_total (surface 𝓜 𝓣 sees · |>.legs) 𝓢).trans (by simp only [surface_two]; simp))
    (Shtuka.le_dim (surface 𝓜 𝓣 sees · |>.sharp) 𝓢 false (by rintro _ ⟨C, -, rfl⟩; exact ⟨_, ⟨C, trivial, rfl⟩, rfl⟩))

end FormsAsCovers.Powers.Points

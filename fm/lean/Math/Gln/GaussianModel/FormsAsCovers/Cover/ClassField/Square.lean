import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.Descent

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology Powers Powers.Points
open CoverField (toPow ext_legs mem_of_legs)
open FormsAsCovers.Graph (base)
open Shtuka (Kbar)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {F F' : CoverField L}

theorem isFree_inclusion (le : F.field ≤ F'.field) : F.IsFree (F'.leg₁.comp (SubField.inclusion le)) (F'.leg₂.comp (SubField.inclusion le)) :=
  fun _ _ X Y => (F'.isFree_legs _ _).congr fun t => by rw [← (SubField.inclusion le).rk_eq, Hom.map_inf, CoverField.inclusion_flow]

def sqMap (le : F.field ≤ F'.field) : SitedFieldEmbedding F.Sq F'.Sq := (isFree_inclusion le).lift

@[simp] theorem sqMap_leg₁ (le : F.field ≤ F'.field) (X : F.lin.Sub ι) : sqMap le (F.leg₁ X) = F'.leg₁ (SubField.inclusion le X) := (isFree_inclusion le).lift_leg₁ X

@[simp] theorem sqMap_leg₂ (le : F.field ≤ F'.field) (X : F.lin.Sub ι) : sqMap le (F.leg₂ X) = F'.leg₂ (SubField.inclusion le X) := (isFree_inclusion le).lift_leg₂ X

namespace Weil
variable (G : Weil F)

theorem exists_restrict (G' : Weil F') (le : F.field ≤ F'.field) : ∃ f : G'.Z →ₜ* G.Z, Function.Surjective f ∧ (∀ z, G.Z.pos (f z) = G'.Z.pos z) ∧
    ∀ {ι : Type} [Finite ι] (z) (X : F.lin.Sub ι), SubField.inclusion le (G.act (f z) X) = G'.act z (SubField.inclusion le X) :=
  (Legs.exists_restricts G'.N G.N (by rwa [G.eq, G'.eq])).imp fun _ h => ⟨h.surjective, h.pos_eq, fun z X => F'.incl.eq_iff.1 (by simpa using h.act_eq z (G.mem X))⟩

theorem isFree_act (z) {a b : SitedFieldEmbedding F.lin Ω} (h : F.IsFree a b) : F.IsFree a (b.comp (G.act z)) := fun _ _ X Y => by
  let _ : HasField 1 := ⟨ℚ, 1, one_pos, by simp⟩
  obtain ⟨S⟩ : Nonempty (Stage L 1) := inferInstance
  obtain ⟨f, onto, -, res⟩ := G.exists_restrict (absolute L) (le_bar F)
  obtain ⟨z, rfl⟩ := onto z
  have free := (CoverField.isFree_comp (S.j.comp (Both.sq L 1))).2 (isFree_inclusion (le_bar F))
  convert free X Y using 2
  rw [← (S.ρ z).rk_eq, Hom.map_inf]
  simpa only [SitedFieldEmbedding.comp_apply, res, S.const z (S.leg₁ _), S.leg₂] using tendsto_nhds_unique (h X (G.act (f z) Y)) (free _ _)

def pair (y z : G.Z) : SitedFieldEmbedding F.Sq F.Sq := (G.isFree_act z (G.isFree_act y F.isFree_legs.symm).symm).lift

@[simp] theorem pair_leg₁ (y z) (X : F.lin.Sub ι) : G.pair y z (F.leg₁ X) = F.leg₁ (G.act y X) := CoverField.IsFree.lift_leg₁ _ X

@[simp] theorem pair_leg₂ (y z) (X : F.lin.Sub ι) : G.pair y z (F.leg₂ X) = F.leg₂ (G.act z X) := CoverField.IsFree.lift_leg₂ _ X

theorem pair_pair (y z y' z') (A : F.Sq.Sub ι) : G.pair y' z' (G.pair y z A) = G.pair (y * y') (z * z') A :=
  ext_legs ((G.pair y' z').comp (G.pair y z)) _ (by simp [Action.mul_apply]) (by simp [Action.mul_apply]) A

def second : Action G.Z F.Sq where
  toFun := G.pair 1
  one_apply := ext_legs _ (.id _) (by simp [Action.one_apply]) (by simp [Action.one_apply])
  mul_apply := by simp [pair_pair]
  continuous A := (PartialFieldEmb.continuity_apply.1 (mem_of_legs (G := PartialFieldEmb.continuity fun z => (G.pair 1 z).toPartialFieldEmb ⊤) (by simp [continuous_const])
    (fun _ _ X => by simpa [Function.comp_def] using F.leg₂.continuous.comp (G.act.continuous X)) A)).2

theorem second_eq (z) : G.second z = G.pair 1 z := rfl

@[simp] theorem second_leg₁ (z) (X : F.lin.Sub ι) : G.second z (F.leg₁ X) = F.leg₁ X := by simp [second_eq, Action.one_apply]

@[simp] theorem second_leg₂ (z) (X : F.lin.Sub ι) : G.second z (F.leg₂ X) = F.leg₂ (G.act z X) := G.pair_leg₂ ..

variable {D : SubField F.Sq} (legs : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.lin.Sub ι⦄, intField L (F.incl X) → D (F.leg₁ X) ∧ D (F.leg₂ X))
include legs

include G in
theorem isGaloisExt : IsGaloisExt D ⊤ := by
  have rich : D.Rich := rich_of_le (k := F.sqConsts) ((SitedFieldEmbedding.range_le _).2 fun _ _ C => (legs ((G.fixed_gal (F.const C)).1 (by simp))).1)
  convert ← ((G.hasRoots F.leg₁ fun _ _ _ m => (legs m).1).isGaloisExt rich.packings).sup rich ((G.hasRoots F.leg₂ fun _ _ _ m => (legs m).2).isGaloisExt rich.packings) using 1
  rw [← sup_sup_distrib_left, F.legs_sup, sup_top_eq]

theorem exists_pair (τ : PartialFieldEmb D Ω) (σ : SitedFieldEmbedding F.Sq Ω)
    (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.lin.Sub ι⦄, intField L (F.incl X) → τ (F.leg₁ X) = σ (F.leg₁ X) ∧ τ (F.leg₂ X) = σ (F.leg₂ X)) :
    ∃ y z : G.Z.ker, ∀ {ι : Type} [Finite ι] {A : F.Sq.Sub ι}, D A → τ A = σ (G.pair y z A) := by
  obtain ⟨_, _, _, j, υ, e⟩ := (G.isGaloisExt legs).extend
    (rich_of_le (k := F.sqConsts) ((SitedFieldEmbedding.range_le _).2 fun _ _ C => (legs ((G.fixed_gal (F.const C)).1 (by simp))).1)) τ
  obtain ⟨y, a⟩ := G.conjugate (j.comp (σ.comp F.leg₁)) (υ.total.comp F.leg₁) fun _ _ _ m => (e (legs m).1).trans (congrArg _ (h m).1)
  obtain ⟨z, b⟩ := G.conjugate (j.comp (σ.comp F.leg₂)) (υ.total.comp F.leg₂) fun _ _ _ m => (e (legs m).2).trans (congrArg _ (h m).2)
  exact ⟨y, z, fun m => j.eq_iff.1 ((e m).symm.trans (ext_legs υ.total (j.comp (σ.comp (G.pair y z))) (fun _ _ X => by simpa using a X) (fun _ _ X => by simpa using b X) _))⟩

theorem mem_of_fixed {A : F.Sq.Sub ι} (h : ∀ y z : G.Z.ker, (∀ ⦃ι : Type⦄ [Finite ι] ⦃B : F.Sq.Sub ι⦄, D B → G.pair y z B = B) → G.pair y z A = A) : D A := by
  obtain ⟨_, _, _, _, _, _, ⟨E⟩⟩ := G.isGaloisExt legs
  refine E.fixed_iff.2 ⟨trivial, fun g => ?_⟩
  obtain ⟨y, z, e⟩ := G.exists_pair (D := ⊤) (by simp) (E g) (.id _) fun _ _ _ m => (legs m).imp (E.fixes g) (E.fixes g)
  exact (e trivial).trans (h y z fun _ _ _ m => (e trivial).symm.trans (E.fixes g m))

end Weil

variable (F n) in
structure Receives : Prop where
  leg_le : legField L (base n) ≤ F.field
  mem ⦃ι : Type⦄ [Finite ι] (X : (RankOneShtuka L n).Sub ι) : (toPow (le_bar F) graphs.far).range ((rankOne L n graphs).emb X)

variable (L n) in
theorem receives_bar : Receives n (Kbar L) := ⟨legField_le_closure L _, fun _ _ X => by
  obtain ⟨A, e⟩ := (SitedFieldEmbedding.range_apply _).1 (Both.range_sq.ge (X := Both.one L n X) trivial)
  exact (SitedFieldEmbedding.range_apply _).2 ⟨A, by rw [← Both.incl_sq (n := n), e, incl_coverOne]⟩⟩

theorem toPow_sqMap (le : F.field ≤ F'.field) (B : Shtuka.Base) (A : F.Sq.Sub ι) : toPow (le_bar F') B.far (sqMap le A) = toPow (le_bar F) B.far A := by
  have {ι : Type} [Finite ι] (X : F.lin.Sub ι) : toBar F' (SubField.inclusion le X) = toBar F X := (Kbar L).incl.eq_iff.1 (by simp only [SubField.incl_inclusion])
  refine ext_legs ((toPow (le_bar F') B.far).comp (sqMap le)) _ (fun _ _ X => ?_) (fun _ _ X => ?_) A <;>
    simp only [SitedFieldEmbedding.comp_apply, sqMap_leg₁, sqMap_leg₂, CoverField.toPow_leg₁, CoverField.toPow_leg₂, this]

namespace Receives
variable (h : Receives n F) (G : Weil F) (X : (RankOneShtuka L n).Sub ι)

def emb : SitedFieldEmbedding (RankOneShtuka L n) F.Sq := (SitedFieldEmbedding.exists_lift _ _ h.mem).choose

theorem toPow_emb : toPow (le_bar F) graphs.far (h.emb X) = (rankOne L n graphs).emb X := (SitedFieldEmbedding.exists_lift _ _ h.mem).choose_spec X

theorem emb_eq {X : (RankOneShtuka L n).Sub ι} {A} (e : (rankOne L n graphs).emb X = toPow (le_bar F) graphs.far A) : h.emb X = A :=
  (toPow (le_bar F) graphs.far).eq_iff.1 ((h.toPow_emb X).trans e)

include h in
theorem mono (le : F.field ≤ F'.field) : Receives n F' := ⟨h.leg_le.trans le, fun _ _ X => ⟨_, trivial, (toPow_sqMap le ..).trans (h.toPow_emb X)⟩⟩

theorem sqMap_emb (h' : Receives n F') (le : F.field ≤ F'.field) : sqMap le (h.emb X) = h'.emb X := (h'.emb_eq (by rw [toPow_sqMap, toPow_emb])).symm

@[simp] theorem emb_const (C : (Const L).Sub ι) : h.emb (Sht.const _ _ C) = F.sqConst C := h.emb_eq (by rw [Shtuka.Base.Point.emb_const, CoverField.toPow_const])

theorem emb_flow (t : ℝ) : h.emb ((Sht.scaling _ _).emb t X) = F.sqScaling.emb t (h.emb X) :=
  h.emb_eq (by rw [Shtuka.Base.Point.emb_flow, CoverField.toPow_flow, toPow_emb]; rfl)

theorem emb_leg₁ {Z : F.lin.Sub ι} (m : legField L (base n) (F.incl Z)) : h.emb (Sht.leg₁ L _ (F.incl Z)) = F.leg₁ Z := by
  rw [← SubField.incl_inclusion (le_bar F)] at m ⊢
  exact h.emb_eq (by rw [Shtuka.Base.Point.emb_leg₁ _ m, CoverField.toPow_leg₁])

theorem emb_leg₂ {Z : F.lin.Sub ι} (m : legField L (base n) (F.incl Z)) : h.emb (Sht.leg₂ L _ (F.incl Z)) = F.leg₂ Z := by
  rw [← SubField.incl_inclusion (le_bar F)] at m ⊢
  exact h.emb_eq (by rw [Shtuka.Base.Point.emb_leg₂ _ m, CoverField.toPow_leg₂])

variable {G} in
theorem pair_diag {g} (m : g ∈ G.overLeg (base n)) : G.pair g g (h.emb X) = h.emb X := by
  obtain ⟨f, onto, -, res⟩ := G.exists_restrict (absolute L) (le_bar F)
  obtain ⟨w, e⟩ := onto g
  refine (h.emb_eq (.trans ?_ (ext_legs ((((absolute L).act w).upow _).comp (toPow (le_bar F) graphs.far)) ((toPow (le_bar F) graphs.far).comp (G.pair g g))
    (fun _ _ Z => ?_) (fun _ _ Z => ?_) (h.emb X)))).symm <;>
    simp only [SitedFieldEmbedding.comp_apply, Weil.pair_leg₁, Weil.pair_leg₂, CoverField.toPow_leg₁, CoverField.toPow_leg₂, ← ulim_const_eq_ultrapowerDiagonal, ultrapower_ultralimit, ← e, res, Weil.act_flow, toPow_emb, rankOne_eq]
  congr 1; funext i
  obtain ⟨Z, eq⟩ := F.field.exists_incl (h.leg_le (legField_value X (graphs.ξ i)))
  rw [← eq]; exact .trans (by rw [e, Weil.mem_overLeg.1 m (eq ▸ legField_value _ _)]; rfl) (res w Z)

variable {G} in
theorem pair_emb {g} (m : g ∈ G.overLeg (base n)) (z) : G.pair g z (h.emb X) = G.second (g.1⁻¹ * z) (h.emb X) := by
  nth_rw 2 [← h.pair_diag X m]; simp [Weil.second_eq, Weil.pair_pair]

theorem exists_second (τ : SitedFieldEmbedding (RankOneShtuka L n) Ω) (σ : SitedFieldEmbedding F.Sq Ω) (legs : ∀ ⦃ι : Type⦄ [Finite ι] ⦃Z : F.lin.Sub ι⦄, legField L (base n) (F.incl Z) →
    τ (Sht.leg₁ L _ (F.incl Z)) = σ (F.leg₁ Z) ∧ τ (Sht.leg₂ L _ (F.incl Z)) = σ (F.leg₂ Z)) :
    ∃ g ∈ G.overLeg (base n), ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), τ X = σ (G.second g (h.emb X)) := by
  have le := intField_le_legField L (base n)
  obtain ⟨y, z, e⟩ := G.exists_pair (D := h.emb.range) (fun _ _ _ m => ⟨⟨_, trivial, h.emb_leg₁ (le m)⟩, _, trivial, h.emb_leg₂ (le m)⟩) (h.emb.transfer τ) σ
    fun _ _ _ m => by simpa only [← h.emb_leg₁ (le m), ← h.emb_leg₂ (le m), SitedFieldEmbedding.transfer_apply] using legs (le m)
  replace e {ι : Type} [Finite ι] (X : Lin.Sub _ ι) := (h.emb.transfer_apply τ).symm.trans (e (h.emb.range_self X))
  have a : y ∈ G.overLeg (base n) := Weil.mem_overLeg.2 fun _ _ _ m => by simpa [e, h.emb_leg₁ m] using (legs m).1
  have b : z ∈ G.overLeg (base n) := Weil.mem_overLeg.2 fun _ _ _ m => by simpa [e, h.emb_leg₂ m] using (legs m).2
  exact ⟨_, mul_mem (inv_mem a) b, fun X => (e X).trans (congrArg _ (h.pair_emb X a z))⟩

theorem exists_point {B : Shtuka.Base} (x : B.Point L (base n)) :
    ∃ g ∈ G.overLeg (base n), ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), x.emb X = toPow (le_bar F) B.far (G.second g (h.emb X)) :=
  h.exists_second G _ _ fun _ _ Z m => by
    rw [← SubField.incl_inclusion (le_bar F)] at m ⊢
    exact ⟨by rw [x.emb_leg₁ m, CoverField.toPow_leg₁], by rw [x.emb_leg₂ m, CoverField.toPow_leg₂]⟩

theorem exists_shift (c) :
    ∃ g ∈ G.overLeg (base n), ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), h.emb (shift L n c X) = F.flows 0 (Ideles.pos c) (G.second g (h.emb X)) :=
  h.exists_second G (h.emb.comp (shift L n c)) _ fun _ _ Z m => by
    simp only [SitedFieldEmbedding.comp_apply, shift_leg₁ c m, shift_leg₂ c m, ← F.incl_flow]
    rw [h.emb_leg₁ m, h.emb_leg₂ (F.incl_flow _ Z ▸ legField_frob m _)]; simp

end Receives
end FormsAsCovers.Cover.ClassField

import Gln.GaussianModel.AllRanks.AmbientModel.Codes.Main
import Gln.GaussianModel.AllRanks.Growth.Entropy
import Gln.GaussianModel.AllRanks.Heights.Limit
import Gln.GaussianModel.AllRanks.ShtukaField.FarPoints
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Integers (constants)
open Grand.Far (Const)
variable {L Ω Ω' : Lin} [World L] [Arith L] [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {Z : Flow}

theorem exists_tendsto_frob {X Y : L.Sub ι} (x : intClosure L X) (y : intClosure L Y) :
    ∃ r, Tendsto (fun ξ => rk (X ⊓ frob L ξ Y)) (cocompact ℝ) (𝓝 r) := by
  obtain ⟨Z, N, m⟩ := exists_cover_of_mem ((intClosure L).toClass.prod x y)
  have a : N.field X := by simpa using N.field.toClass.map (f := .fst) m
  have b : N.field Y := by simpa using N.field.toClass.map (f := .snd) m
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := Integers.CoversAreCurves.out N
  obtain ⟨y, h⟩ := (Rules.distant_inf R.curve (R.alg a) (R.alg b)).exists
  choose _ z pos e using exists_act_frob N
  have t : Tendsto z (cocompact ℝ) (cocompact Z) :=
    (tendsto_comap_iff.2 (by simp only [Function.comp_def, pos]; exact tendsto_id)).mono_right (comap_cocompact_le Z.continuous_pos)
  exact ⟨_, (h.comp t).congr fun ξ => by rw [Function.comp_apply, R.tr_ext b, e ξ b, ← Hom.map_inf, Emb.rk_eq]⟩

variable (L) in
structure CoverField where
  field : SubField L
  int_le : intField L ≤ field
  le_closure : field ≤ intClosure L
  frob_mem {ι : Type} [Finite ι] (t) {X : L.Sub ι} : field X → field (frob L t X)

namespace CoverField

@[simps] def of (N : Integers.Cover (thetaCode L) Z) : CoverField L :=
  ⟨N.field, N.le, (exists_act_frob N 0).1, fun t _ m => let ⟨z, _, e⟩ := (exists_act_frob N t).2; e m ▸ N.act.mem z m⟩

variable (F : CoverField L)

abbrev lin : Lin := F.field.lin
abbrev incl : SitedFieldEmbedding F.lin L := F.field.incl

theorem closure_incl (X : F.lin.Sub ι) : intClosure L (F.incl X) := F.le_closure (F.field.incl_mem X)
theorem constants_le : constants L ≤ F.field := (thetaCode L).constants_le.trans F.int_le

def const : SitedFieldEmbedding (Const L) F.lin := SubField.inclusion F.constants_le
abbrev consts : SubField F.lin := F.const.range

def flow (t : ℝ) : SitedFieldEmbedding F.lin F.lin :=
  ((frob L t).after F.incl fun _ _ => F.closure_incl).codRestrict F.field fun _ _ X => F.frob_mem t (F.field.incl_mem X)

@[simp] theorem incl_const (C : (Const L).Sub ι) : F.incl (F.const C) = (constants L).incl C := SubField.incl_inclusion ..
@[simp] theorem incl_flow (t) (X : F.lin.Sub ι) : F.incl (F.flow t X) = frob L t (F.incl X) := SitedFieldEmbedding.incl_codRestrict ..

theorem consts_iff {X : F.lin.Sub ι} : F.consts X ↔ Neutral (F.incl X) := by
  refine ⟨by rintro ⟨C, -, rfl⟩; rw [incl_const]; exact (constants L).incl_mem C, fun n => ?_⟩
  obtain ⟨C, e⟩ := (constants L).exists_incl n
  exact ⟨C, trivial, F.incl.isometry.injective ((F.incl_const C).trans e)⟩

@[simp] theorem flow_zero (X : F.lin.Sub ι) : F.flow 0 X = X :=
  F.incl.isometry.injective ((F.incl_flow ..).trans ((closedFlow L).zero (F.closure_incl X)))

@[simp] theorem flow_flow (s t) (X : F.lin.Sub ι) : F.flow s (F.flow t X) = F.flow (s + t) X :=
  F.incl.isometry.injective (by simp only [incl_flow]; exact ((closedFlow L).add s t (F.closure_incl X)).symm)

@[simp] theorem flow_const (t) (C : (Const L).Sub ι) : F.flow t (F.const C) = F.const C :=
  F.incl.isometry.injective (by simp only [incl_flow, incl_const]; exact (closedFlow L).neutral t ((constants L).incl_mem C))

@[simps] def scaling : Scaling F.consts where
  emb t := F.flow t.log
  emb_one := by simp
  emb_mul p q X := by rw [Real.log_mul p.ne' q.ne', flow_flow]
  emb_const := by rintro _ _ t _ ⟨C, -, rfl⟩; exact F.flow_const _ C

def IsFree (a b : SitedFieldEmbedding F.lin Ω) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (X Y : F.lin.Sub ι), Tendsto (fun ξ => rk (X ⊓ F.flow ξ Y)) (cocompact ℝ) (𝓝 (rk (a X ⊓ b Y)))

theorem rk_flow_inf (s t) (X Y : F.lin.Sub ι) : rk (F.flow s X ⊓ F.flow t Y) = rk (X ⊓ F.flow (t - s) Y) := by
  rw [← (F.flow s).rk_eq (X ⊓ _), Hom.map_inf, flow_flow, add_sub_cancel]

variable {F} {a b : SitedFieldEmbedding F.lin Ω}

theorem IsFree.of_tendsto {I : Type*} {l : Filter I} [l.NeBot] {ξ : I → ℝ} (t : Tendsto ξ l (cocompact ℝ))
    (h : ∀ ⦃ι : Type⦄ [Finite ι] (X Y : F.lin.Sub ι), Tendsto (fun i => rk (F.incl X ⊓ frob L (ξ i) (F.incl Y))) l (𝓝 (rk (a X ⊓ b Y)))) :
    F.IsFree a b := fun ι _ X Y => by
  obtain ⟨r, k⟩ := exists_tendsto_frob (F.closure_incl X) (F.closure_incl Y)
  rw [tendsto_nhds_unique (h X Y) (k.comp t)]
  exact k.congr fun ξ => by rw [← incl_flow, ← Hom.map_inf, Emb.rk_eq]

theorem IsFree.symm (h : F.IsFree a b) : F.IsFree b a := fun ι _ X Y => by
  rw [inf_comm]
  refine ((h Y X).comp (Homeomorph.neg ℝ).map_cocompact.le).congr fun ξ => ?_
  simpa [inf_comm] using (F.rk_flow_inf ξ 0 Y X).symm

theorem IsFree.flow (h : F.IsFree a b) (s t) : F.IsFree (a.comp (F.flow s)) (b.comp (F.flow t)) := fun ι _ X Y =>
  ((h (F.flow s X) (F.flow t Y)).comp (Homeomorph.addRight (s - t)).map_cocompact.le).congr fun ξ => by
    simp only [Function.comp_apply, flow_flow, rk_flow_inf, Homeomorph.coe_addRight]; ring_nf

theorem isFree_comp (σ : SitedFieldEmbedding Ω Ω') : F.IsFree (σ.comp a) (σ.comp b) ↔ F.IsFree a b := by
  simp only [IsFree, SitedFieldEmbedding.comp_apply, ← Hom.map_inf, Emb.rk_eq]

variable (F)

theorem isFree_ulim_flow {𝒰 : Ultrafilter ℕ} {ξ : ℕ → ℝ} (t : Tendsto ξ 𝒰 (cocompact ℝ)) : F.IsFree (udiag 𝒰 F.lin) (.ulim 𝒰 fun i => F.flow (ξ i)) :=
  .of_tendsto t fun ι _ X Y => by
    have := HasLim.fEmb (X := fun _ : ℕ => Y) fun i => F.flow (ξ i)
    simp only [← incl_flow, ← Hom.map_inf, Emb.rk_eq]
    rw [SitedFieldEmbedding.ultralimit_apply, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]; exact tendsto_rk_ultralimit ..

theorem tendsto_past : Tendsto (fun i : ℕ => (-i : ℝ)) (hyperfilter ℕ) atBot :=
  (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop

def past : SitedFieldEmbedding F.lin (FieldUltrapower (hyperfilter ℕ) F.lin) := .ulim _ fun i => F.flow (-i)

def sqField : SubField (FieldUltrapower (hyperfilter ℕ) F.lin) := (udiag _ F.lin).range ⊔ F.past.range

def Sq : Lin := F.sqField.lin

instance : Tensor F.Sq := inferInstanceAs (Tensor F.sqField.lin)
instance : Complete F.Sq := inferInstanceAs (Complete F.sqField.lin)

def slices : SitedFieldEmbedding F.Sq (FieldUltrapower (hyperfilter ℕ) F.lin) := F.sqField.incl

def leg₁ : SitedFieldEmbedding F.lin F.Sq := (udiag _ F.lin).codRestrict F.sqField fun _ _ X => SubField.sup_left (SitedFieldEmbedding.range_self _ X)
def leg₂ : SitedFieldEmbedding F.lin F.Sq := F.past.codRestrict F.sqField fun _ _ X => SubField.sup_right (SitedFieldEmbedding.range_self _ X)

@[simp] theorem slices_leg₁ (X : F.lin.Sub ι) : F.slices (F.leg₁ X) = udiag _ F.lin X := SitedFieldEmbedding.incl_codRestrict ..
@[simp] theorem slices_leg₂ (X : F.lin.Sub ι) : F.slices (F.leg₂ X) = F.past X := SitedFieldEmbedding.incl_codRestrict ..

theorem isFree_legs : F.IsFree F.leg₁ F.leg₂ := (isFree_comp F.slices).1 fun ι _ X Y => by
  simpa only [SitedFieldEmbedding.comp_apply, slices_leg₁, slices_leg₂, past] using F.isFree_ulim_flow (tendsto_past.mono_right atBot_le_cocompact) X Y

theorem legs_sup : F.leg₁.range ⊔ F.leg₂.range = ⊤ := by
  refine top_unique fun ι _ A _ => ?_
  have l : F.sqField ≤ (F.leg₁.range ⊔ F.leg₂.range).image F.slices := sup_le
    ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, SubField.sup_left (F.leg₁.range_self X), F.slices_leg₁ X⟩)
    ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, SubField.sup_right (F.leg₂.range_self X), F.slices_leg₂ X⟩)
  exact (SubField.preimage_image F.slices).le (l (F.sqField.incl_mem A))

variable {F}

theorem mem_of_legs {G : SubField F.Sq} (a : ∀ ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι), G (F.leg₁ X))
    (b : ∀ ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι), G (F.leg₂ X)) (A : F.Sq.Sub ι) : G A :=
  F.legs_sup.ge.trans (sup_le ((SitedFieldEmbedding.range_le _).2 a) ((SitedFieldEmbedding.range_le _).2 b)) trivial

theorem ext_legs (σ τ : SitedFieldEmbedding F.Sq Ω) (a : ∀ ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι), σ (F.leg₁ X) = τ (F.leg₁ X))
    (b : ∀ ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι), σ (F.leg₂ X) = τ (F.leg₂ X)) (A : F.Sq.Sub ι) : σ A = τ A := by
  simpa using mem_of_legs (G := .equalizer σ τ) (by simpa using a) (by simpa using b) A

namespace IsFree
variable [Complete Ω] (h : F.IsFree a b)
include h

theorem exists_lift : ∃ σ : SitedFieldEmbedding F.Sq Ω, ∀ ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι), σ (F.leg₁ X) = a X ∧ σ (F.leg₂ X) = b X := by
  obtain ⟨τ, p, q⟩ := (F.leg₁.transfer a).exists_sup (F.leg₂.transfer b) (by
    rintro _ _ _ _ ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩; simpa using tendsto_nhds_unique (h.symm X Y) (F.isFree_legs.symm X Y))
  exact ⟨τ.after (.id _) fun _ _ _ => F.legs_sup.ge trivial, fun _ _ X => by simp [p (F.leg₁.range_self X), q (F.leg₂.range_self X)]⟩

def lift : SitedFieldEmbedding F.Sq Ω := h.exists_lift.choose

@[simp] theorem lift_leg₁ (X : F.lin.Sub ι) : h.lift (F.leg₁ X) = a X := (h.exists_lift.choose_spec X).1
@[simp] theorem lift_leg₂ (X : F.lin.Sub ι) : h.lift (F.leg₂ X) = b X := (h.exists_lift.choose_spec X).2

end IsFree

variable (F)

def swap : SitedFieldEmbedding F.Sq F.Sq := F.isFree_legs.symm.lift

def flows (s t : ℝ) : SitedFieldEmbedding F.Sq F.Sq := (F.isFree_legs.flow s t).lift

def sqConst : SitedFieldEmbedding (Const L) F.Sq := F.leg₁.comp F.const
abbrev sqConsts : SubField F.Sq := F.sqConst.range

@[simp] theorem swap_leg₁ (X : F.lin.Sub ι) : F.swap (F.leg₁ X) = F.leg₂ X := IsFree.lift_leg₁ ..
@[simp] theorem swap_leg₂ (X : F.lin.Sub ι) : F.swap (F.leg₂ X) = F.leg₁ X := IsFree.lift_leg₂ ..
@[simp] theorem flows_leg₁ (s t) (X : F.lin.Sub ι) : F.flows s t (F.leg₁ X) = F.leg₁ (F.flow s X) := IsFree.lift_leg₁ ..
@[simp] theorem flows_leg₂ (s t) (X : F.lin.Sub ι) : F.flows s t (F.leg₂ X) = F.leg₂ (F.flow t X) := IsFree.lift_leg₂ ..
@[simp] theorem leg₁_const (C : (Const L).Sub ι) : F.leg₁ (F.const C) = F.sqConst C := rfl

@[simp] theorem leg₂_const (C : (Const L).Sub ι) : F.leg₂ (F.const C) = F.sqConst C :=
  F.slices.isometry.injective (by rw [← leg₁_const, slices_leg₁]; simp [past])

@[simp] theorem swap_swap (A : F.Sq.Sub ι) : F.swap (F.swap A) = A := ext_legs (F.swap.comp F.swap) (.id _) (by simp) (by simp) A
@[simp] theorem flows_zero (A : F.Sq.Sub ι) : F.flows 0 0 A = A := ext_legs _ (.id _) (by simp) (by simp) A

@[simp] theorem flows_flows (s t s' t') (A : F.Sq.Sub ι) : F.flows s t (F.flows s' t' A) = F.flows (s + s') (t + t') A :=
  ext_legs ((F.flows s t).comp (F.flows s' t')) _ (by simp) (by simp) A

theorem swap_flows (s t) (A : F.Sq.Sub ι) : F.swap (F.flows s t A) = F.flows t s (F.swap A) :=
  ext_legs (F.swap.comp (F.flows s t)) ((F.flows t s).comp F.swap) (by simp) (by simp) A

@[simp] theorem swap_const (C : (Const L).Sub ι) : F.swap (F.sqConst C) = F.sqConst C := (F.swap_leg₁ _).trans (F.leg₂_const C)
@[simp] theorem flows_const (s t) (C : (Const L).Sub ι) : F.flows s t (F.sqConst C) = F.sqConst C := by rw [← leg₁_const, flows_leg₁, flow_const]

@[simps] def sqScaling : Scaling F.sqConsts where
  emb t := F.flows t.log t.log
  emb_one := by simp
  emb_mul p q X := by rw [Real.log_mul p.ne' q.ne', flows_flows]
  emb_const := by rintro _ _ t _ ⟨C, -, rfl⟩; exact F.flows_const _ _ C

end CoverField
end FormsAsCovers.Powers

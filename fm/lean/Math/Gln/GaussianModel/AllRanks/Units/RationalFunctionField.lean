import Gln.GaussianModel.AllRanks.Units.SymmetryComposite
import Gln.GaussianModel.AllRanks.Units.FarHeights
import Gln.GaussianModel.AllRanks.Descent.Symmetry
import Gln.GaussianModel.AllRanks.Theta.GeneralPointsExtension

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Filter Topology Maass Function HaarGroup Descent Far Matrix

section
variable {k k₀ : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k₀] [Complete k₀] [IsRich k₀] {G : HaarGroup} {P P₀ : Type} [MulAction G P] [Points G P]
  [MulAction G P₀] [Points G P₀]

structure Above (C : Maass.Curve k G P) (x : P) where
  {field : Lin}
  [tensor : Tensor field]
  [complete : Complete field]
  [rich : IsRich field]
  {Pt : Type}
  [action : MulAction G Pt]
  [points : Points G Pt]
  {curve : Maass.Curve field G Pt}
  [line : curve.IsLine]
  ext : C.Ext curve
  var : curve.Var
  isOver : IsOver ext var
  base : var.base = ext.pt x
  full : curve.IsFull

attribute [instance] Above.tensor Above.complete Above.rich Above.action Above.points Above.line

theorem nonempty_above [Divisible G] (C : Maass.Curve k G P) [C.IsLine] (f : C.IsFull) (x : P) : Nonempty (Above C x) := by
  obtain ⟨Ω, _, _, _, Q, _, _, D, e, v, _, f, o⟩ := exists_over C f
  let F : D.Ground := ⟨v.const, e.pt x, v.rich, fun w => let ⟨T, m, l, h⟩ := v.wide w; ⟨T, m, l, o.rational x T ⟨m, h⟩⟩⟩
  obtain ⟨T, m, l, h⟩ := v.wide 1
  have r := (F.adjoin_le.1 (F.adjoin_le_of_frame ⟨m, o.rational x T ⟨m, h⟩⟩ (by linarith) le_rfl h)).2
  exact ⟨e, ⟨F, v.pt, fun ι _ T ψ X m => v.generic ι T ψ X fun i => ⟨(m i).1, r _ (m i)⟩⟩, ⟨o.const_eq, fun T m => ⟨e.mem m, o.rational x _ (o.frames T m)⟩,
    fun y T m => o.rational y T ⟨m.1, r T m⟩⟩, rfl, f⟩

namespace Above
variable {C₀ : Maass.Curve k₀ G P₀} {C : Maass.Curve k G P} {x₀ : P₀} {x : P} (S : Above C₀ x₀) (O : Above C x)

theorem isGround {M : Lin} [World M] {C : Maass.Curve M G P} (O : Above C x) : O.ext.IsGround O.var := ⟨O.isOver.const_eq, O.isOver.rational⟩

theorem onto {ι : Type} [Finite ι] {X : O.field.Sub ι} (c : O.var.const X) : ∃ Y, O.ext.emb Y = X := O.ext.emb.range_apply.1 (O.isOver.const_eq ▸ c)

theorem free (h : Injective fun g : G => g • x) : Injective fun g : G => g • O.var.base := fun _ _ e => h (O.ext.injective (by simpa [O.base] using e))

theorem exists_frame (f : C₀.IsFull) (φ : C₀.Hom C) (ρ : S.var.Hom O.var φ.level) (d : φ.level.dom = ⊤) (pt : φ.pt x₀ = x) (t : ρ.Takes S.var.base O.var.base)
    (c : ∀ X : k₀.Sub Unit, ρ.emb (S.ext.emb X) = O.ext.emb (φ.emb X)) {T} (m : T ∈ S.var.frames) :
    ∃ U ∈ O.var.frames, φ.level.Maps (ρ.emb ·) T S.var.pt U O.var.pt := by
  obtain ⟨V, n, w, -, -, K⟩ := Maass.Descent.exists_frame_below f S.ext m.1 (S.base ▸ S.isOver.const_eq ▸ m.2)
  obtain ⟨U, u, maps⟩ := φ.exists_frame n
  have mem := O.isOver.frames U u
  have origin : φ.level.Maps (ρ.emb ·) T S.var.base (O.ext.frame U) O.var.base := ⟨by rw [O.ext.width_eq u, (maps x₀).width, w], fun ψ => by
    rw [S.base, O.base, ← K, c, O.ext.K_about u]; exact congrArg _ (((maps x₀).K ψ).trans (by rw [pt]))⟩
  refine ⟨_, mem, origin.width, fun ψ => eq_of_orbit (ρ.field (S.var.field_K m ψ)) (O.var.field_K mem _) O.var.base fun g => ?_⟩
  have a := S.var.field_K m ψ
  rw [O.var.val_K _ mem, ← (origin.smul (g := g) (d ▸ trivial)).K, ← O.var.val_tr _ _ (ρ.field a), ρ.tr_eq (d ▸ trivial) a, t.val_eq _ (S.var.field_tr _ a),
    S.var.val_tr _ _ a, S.var.val_K _ m]

end Above
end

variable {τ : Scale} {L : Lin} [World L] [IsRich L] [HasCopies L] [Motives.HasReadings L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

variable (W n) in
abbrev Stage := Above (Sht.line W n) 0

instance : Nonempty (Stage W n) := nonempty_above _ (Sht.isGeneric W n).isFull_line _

namespace Stage
variable (S : Stage W n) (ξ : ℝ) {g : GL (Fin n) 𝔸} (lin : g ∈ linearGL n)

theorem takes_flow : (S.isOver.flow ξ).Takes S.var.base S.var.base := ⟨S.var.rational_base, fun _ a => S.base ▸ S.isOver.val_flow ξ a 0⟩

theorem takes_act : (S.isOver.act lin).Takes S.var.base S.var.base := ⟨S.var.rational_base, fun _ a => by rw [S.base, S.isOver.val_act lin a, mulVec_zero]⟩

theorem frame_flow {T} (m : T ∈ S.var.frames) : ∃ U ∈ S.var.frames, (flowLevel n ξ).Maps ((S.isOver.flow ξ).emb ·) T S.var.pt U S.var.pt :=
  Above.exists_frame S S (Sht.isGeneric W n).isFull_line (Sht.flowHom W n ξ) (S.isOver.flow ξ) rfl rfl (S.takes_flow ξ) (S.isOver.flow_emb ξ) m

theorem frame_log {t : ℝ} (p : 0 < t) {T} (m : T ∈ S.var.frames) :
    ∃ U ∈ S.var.frames, (Level.ofEquiv (.refl _) t p).Maps ((S.isOver.flow t.log).emb ·) T S.var.pt U S.var.pt := by
  convert S.frame_flow t.log m using 5; rw [Real.exp_log p]

@[simps emb] def flow : Base.Flow S.var where
  neutral := (Sht.consts W n).image S.ext.emb
  rich := (Sht.rich_shtuka_constants W n).image _
  le_const := by rintro _ _ _ ⟨X, -, rfl⟩; exact S.isOver.const X
  le_old := S.isOver.const_eq ▸ le_baseConstants_of_swaps ((Sht.swaps W n).image S.ext.emb)
  emb t := (S.isOver.flow t.log).emb
  emb_one a := by rw [Real.log_one, S.isOver.flow_zero a]
  emb_mul p q a := by rw [Real.log_mul p.ne' q.ne', S.isOver.flow_flow a]
  emb_neutral := by rintro _ _ t _ - ⟨_, ⟨X, -, rfl⟩, rfl⟩; exact (S.isOver.flow_emb ..).trans (congrArg _ (Sht.flow_const X _))
  const _ := (S.isOver.flow _).const
  wide p w := let ⟨T, m, l, o⟩ := S.var.wide w; let ⟨U, u, h⟩ := S.frame_log p ⟨m, o⟩; ⟨T, ⟨m, o⟩, U, u, l, h⟩

theorem pointed : S.flow.Pointed := fun t _ => ⟨S.var.rational_base, (S.takes_flow t.log).val_eq⟩

theorem free : Injective fun g : FarGroup n => g • S.var.base := Above.free S (Translates.smul_injective 0)

theorem isSymmetry_flow : S.flow.IsSymmetry (S.isOver.flow ξ) where
  frame := S.frame_flow ξ
  comm _ a := by rw [flow_emb, S.isOver.flow_flow a, S.isOver.flow_flow a, add_comm]
  neutral := by rintro _ _ _ ⟨_, ⟨X, -, rfl⟩, rfl⟩; exact (S.isOver.flow_emb ..).trans (congrArg _ (Sht.flow_const X _))
  takes := S.takes_flow ξ
  onto a := ⟨_, (S.isOver.flow (-ξ)).field a, by rw [S.isOver.flow_flow a, add_neg_cancel, S.isOver.flow_zero a]⟩

theorem ext_val {A B : S.field.Sub ι} (a : S.var.field A) (b : S.var.field B) (h : ∀ u, S.var.val (S.ext.pt u) A = S.var.val (S.ext.pt u) B) : A = B :=
  eq_of_orbit a b (S.ext.pt 0) fun _ => by rw [← map_smul, h]

theorem isSymmetry_act : S.flow.IsSymmetry (S.isOver.act lin) where
  frame := Above.exists_frame S S (Sht.isGeneric W n).isFull_line (Sht.actHom W lin) (S.isOver.act lin) rfl (mulVec_zero g.1) (S.takes_act lin) (S.isOver.act_emb lin)
  comm {t A} _ a := S.ext_val ((S.isOver.act lin).field ((S.isOver.flow t.log).field a)) ((S.isOver.flow t.log).field ((S.isOver.act lin).field a)) fun u => by
    obtain ⟨X, e⟩ := S.isOver.exists_val a (g⁻¹.1 *ᵥ u)
    rw [flow_emb, S.isOver.val_act _ ((S.isOver.flow _).field a), S.isOver.val_flow _ a, S.isOver.val_flow _ ((S.isOver.act lin).field a), S.isOver.val_act _ a, ← e]
    simp [Sht.act_flow]
  neutral := by rintro _ _ _ ⟨_, ⟨X, -, rfl⟩, rfl⟩; exact (S.isOver.act_emb ..).trans (congrArg _ (Sht.act_const X _))
  takes := S.takes_act lin
  onto a := have b := (S.isOver.act (inv_mem lin)).field a; ⟨_, b, S.ext_val ((S.isOver.act lin).field b) a fun u => by
    obtain ⟨X, e⟩ := S.isOver.exists_val a u
    rw [S.isOver.val_act _ b, S.isOver.val_act _ a, inv_inv, mulVec_mulVec, g.mul_inv, one_mulVec, ← e]; simp⟩

variable {M : Lin} [World M] [IsRich M] {Q : Type} [MulAction (FarGroup n) Q] [Points (FarGroup n) Q] {A : Maass.Curve M (FarGroup n) Q} {o : Q}
  (x : (Sht.line W n).Ext A) (O : Above A o) {Y : S.field.Sub ι}

@[irreducible] def hom : S.var.Hom O.var (.refl _) := (S.isOver.exists_hom O.isOver x.hom (a := .refl _) (p := one_pos) rfl 0).choose

@[simp] theorem hom_emb (X : (Sht W n).Sub ι) : (S.hom x O).emb (S.ext.emb X) = O.ext.emb (x.emb X) := by
  rw [hom]; exact (S.isOver.exists_hom O.isOver x.hom (a := .refl _) (p := one_pos) rfl 0).choose_spec.1 X

theorem val_hom (a : S.var.field Y) (u) : O.var.val (O.ext.pt (x.pt u)) ((S.hom x O).emb Y) = (S.hom x O).emb (S.var.val (S.ext.pt u) Y) := by
  rw [hom, show u = shift u • 0 by simp, map_smul x.pt]
  exact (S.isOver.exists_hom O.isOver x.hom (a := .refl _) (p := one_pos) rfl 0).choose_spec.2 a (shift u)

variable (zero : x.pt 0 = o)
include zero

theorem takes_hom : (S.hom x O).Takes S.var.base O.var.base := ⟨O.var.rational_base, fun _ a => by rw [S.base, O.base, ← S.val_hom x O a, zero]⟩

@[reducible] def view (μ : Mean Q) (le : μ.filter ≤ far (FarGroup n) Q) (neutral : ∀ {ι : Type} [Finite ι] (X : (Const L).Sub ι), Neutral (x.emb (Sht.const W n X))) :
    Base.View S.flow where
  height := .ofExt O.isGround μ le
  hom := S.hom x O
  neutral := by
    rintro _ _ _ ⟨_, ⟨X, -, rfl⟩, rfl⟩
    exact (congrArg (Neutral ·) ((congrArg _ (S.hom_emb x O _)).trans (General.ofExt_emb O.isGround μ le _))).mpr (neutral X)
  exists_frame p T m := by
    obtain ⟨U, u, a⟩ := S.frame_log p m
    obtain ⟨V, v, b⟩ : ∃ V ∈ O.var.frames, (Level.refl _).Maps ((S.hom x O).emb ·) U S.var.pt V O.var.pt :=
      Above.exists_frame S O (Sht.isGeneric W n).isFull_line x.hom (S.hom x O) rfl zero (S.takes_hom x O zero) (S.hom_emb x O) u
    exact ⟨V, v, by simp [b.width, a.width], fun ψ => (congrArg _ (a.K ψ)).trans ((b.K _).trans (by simp))⟩

theorem view_toWorld_ext_emb (μ le neutral) (X : (Sht W n).Sub ι) : (S.view x O zero μ le @neutral).rationalConstantsEmbedding (S.ext.emb X) = x.emb X :=
  (congrArg _ (S.hom_emb x O _)).trans (General.ofExt_emb O.isGround μ le _)

end Stage
end Grand

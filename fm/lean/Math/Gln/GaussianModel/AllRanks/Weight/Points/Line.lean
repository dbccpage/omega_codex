import Gln.GaussianModel.AllRanks.Weight.Points.Basic
import Gln.GaussianModel.AllRanks.Weight.Points.Compact
import Gln.GaussianModel.AllRanks.Line.GroupLaw

noncomputable section

namespace Grand.FunField

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Filter Topology
open Maass (HaarGroup PPoint Profile)

variable {k : Lin} [Tensor k] {E E' ι : Type} [VField E] [VField E'] [Finite ι] {G : HaarGroup}

class Line (F : FunField k G) where
  [group : AddCommGroup F.P]
  [module : Module ℚ F.P]
  [translates : Translates G F.P]
  [isLine : F.curve.IsLine]
  [isAffine : F.curve.IsAffine]
  full : F.curve.IsFull
  base : F.var.base = 0
  all : F.var.HasAllPoints

attribute [instance_reducible, instance] Line.group Line.module
attribute [instance] Line.translates Line.isLine Line.isAffine

theorem rational_zero (F : FunField k G) [F.Line] : F.var.Rational 0 := Line.base (F := F) ▸ F.var.rational_base

variable [NoncompactSpace G] [Divisible G]

section
variable (F : FunField k G) [F.Line]

def Rat : Submodule ℚ F.P :=
  ⟨⟨⟨{b | F.var.Rational b}, F.var.rational_add F.rational_zero⟩, F.rational_zero⟩, fun a _ => F.var.rational_smul F.rational_zero a⟩

@[simps] def tor (g : G) : F.Rat := ⟨g • 0, F.rational_zero.smul g⟩

@[simp] theorem tor_mul (g h : G) : F.tor (g * h) = F.tor g + F.tor h := Subtype.ext ((mul_smul ..).trans (Translates.smul_eq ..))
@[simp] theorem tor_one : F.tor 1 = 0 := Subtype.ext (one_smul ..)

theorem tor_injective : Function.Injective F.tor := fun _ _ e => Translates.injective (congrArg Subtype.val e)

def affine (q : ℚˣ) (b : F.Rat) : F.Aut where
  emb := ⟨(F.var.emb (F.var.generic_affine F.rational_zero q.ne_zero b.2)).compEmb (.id _) fun _ _ => F.field,
    fun g _ => (F.var.val _).map_perm g (F.field _)⟩
  const X := F.var.val_const _ (F.const_emb X)
  bdl := F.var.bounded_val_affine F.rational_zero q.ne_zero b.2
  ht B := F.var.ht_affine F.rational_zero q.ne_zero b.2 (F.field B)

theorem affine_apply (q b) (B : F.K.Sub ι) : (F.affine q b).emb B = F.var.val ((q : ℚ) • F.var.pt + b) B := rfl

@[simp] theorem val_affine (q b x) (B : F.K.Sub ι) : F.var.val x ((F.affine q b).emb B) = F.var.val ((q : ℚ) • x + b) B :=
  F.var.val_affine F.rational_zero q.ne_zero b.2 x (F.field B)

@[simp] theorem affine_one (B : F.K.Sub ι) : (F.affine 1 0).emb B = B := by simp [affine_apply, F.var.val_pt]

theorem affine_K {T} (m : T ∈ F.var.frames) (b : F.Rat) (ψ : Profile G) :
    (F.affine 1 b).emb (T.K (ψ.about F.var.pt)) = (T.plus b.1).K (ψ.about F.var.pt) := by simp [affine_apply, F.var.val_K _ m]

theorem plus_mem {T} (m : T ∈ F.var.frames) (b : F.Rat) : T.plus b.1 ∈ F.var.frames :=
  ⟨Maass.Curve.IsAffine.plus_mem m.1 _, fun ψ => by simpa [Line.base] using b.2 T m ψ⟩

end

variable (F : FunField (lin E) G) [F.Line]

def point (b : F.Rat) : F.VPoint E := rational (F.var.val b) (F.var.fixes _) fun _ _ _ => F.var.const_val b.2

def infty : F.VPoint E := rational F.var.infty F.var.fixes_infty fun _ _ _ => F.var.const_infty

abbrev zero : F.Space := (F.point 0).space
abbrev inf : F.Space := F.infty.space
abbrev shift (b : F.Rat) : C(F.Space, F.Space) := (F.affine 1 b).space
abbrev scale (q : ℚˣ) : C(F.Space, F.Space) := (F.affine q 0).space

class Closed : Prop where
  dense : Dense (insert F.inf (.range fun b => (F.point b).space))

@[simp] theorem point_hom (b) : (F.point b).hom = .id E := rfl
@[simp] theorem emb_point (b) (B : F.K.Sub ι) : F.emb ((F.point b).pt B) = F.var.val b B := emb_rational ..

omit [NoncompactSpace G] [Divisible G] in
@[simp] theorem infty_hom : F.infty.hom = .id E := rfl

omit [NoncompactSpace G] [Divisible G] in
@[simp] theorem emb_infty (B : F.K.Sub ι) : F.emb (F.infty.pt B) = F.var.infty B := emb_rational ..

@[simp] theorem affine_point (q b a) : (F.affine q b).space (F.point a).space = (F.point ((q : ℚ) • a + b)).space := by
  ext s B c
  exact congrArg (lenQuot s · (c : E)) (F.emb.eq_iff.1 (by simp only [emb_point, val_affine]; rfl))

@[simp] theorem affine_inf (q b) : (F.affine q b).space F.inf = F.inf := by
  ext s B c
  refine congrArg (lenQuot s · (c : E)) (F.emb.eq_iff.1 ?_)
  rw [emb_infty, emb_infty]; exact F.var.infty_affine F.rational_zero q.ne_zero b.2 (F.field B)

theorem affine_affine (q b q' b' x) : (F.affine q b).space ((F.affine q' b').space x) = (F.affine (q * q') ((q : ℚ) • b' + b)).space x := by
  ext s B c
  simp only [Aut.lenQuot_space]
  rw [affine_apply, val_affine, affine_apply]; simp [mul_smul, add_assoc]

theorem continuous_tor : Continuous fun g => (F.point (F.tor g)).space :=
  continuous_induced_rng.2 <| continuous_pi fun s => continuous_pi fun B => continuous_pi fun a => by
    have : Continuous fun g => (F.point (F.tor g)).pt B := F.emb.isometry.isEmbedding.continuous_iff.2 <| by
      simpa [Function.comp_def] using F.var.continuous_val (F.field B) 0
    simpa only [Function.comp_def, VPoint.lenQuot_space, point_hom, ValuedFieldHom.id_apply] using (continuous_lenQuot_left s (a : E)).comp this

theorem point_injective : Function.Injective fun b => (F.point b).space := fun a b e => by
  obtain ⟨T, m, w, -⟩ := F.var.exists_frame 1 Set.countable_empty
  have : ∀ᶠ α in Maass.thin G, ∃ g h : G, 0 < α g ∧ 0 < α h ∧ F.tor (h⁻¹ * g) = b - a := by
    filter_upwards [Maass.Values.thin_Ioo one_pos] with α ⟨p, l⟩
    have k := congrArg (F.emb ·) (((F.point a).space_eq_iff (F.point_hom b)).1 e _ (T.K (α.about F.var.pt)))
    simp only [emb_point, F.var.val_K _ m, F.var.val_const _ (b.2 T m α)] at k
    by_contra n
    have d : Disjoint (α.about a.1) (α.about b.1) := Maass.Divisor.disjoint_def.2 fun x => by
      by_contra! u'
      obtain ⟨g, u, rfl⟩ := Maass.Divisor.about_pos.1 (u'.1.lt_of_le' (by simp))
      obtain ⟨h, u', e⟩ := Maass.Divisor.about_pos.1 (u'.2.lt_of_le' (by simp))
      exact n ⟨g, h, u, u', eq_sub_of_add_eq (Subtype.ext ((Translates.smul_eq ..).symm.trans (by simp [mul_smul, ← e])))⟩
    have := congrArg rk (T.K_add d)
    simp only [k, inf_idem, T.rk_K, mul_right_inj' T.unit_pos.ne', Maass.Divisor.mass_add, Maass.Divisor.mass_about, w] at this
    grind
  obtain ⟨u, q⟩ : ∃ u, F.tor u = b - a := let ⟨_, _, _, _, _, e⟩ := this.exists; ⟨_, e⟩
  suffices u = 1 by rwa [this, tor_one, eq_comm, sub_eq_zero, eq_comm] at q
  by_contra n
  obtain ⟨V, o, h⟩ := (eventually_prod_self_iff (r := fun g h : G => h⁻¹ * g ≠ u)).1 <| nhds_prod_eq (x := (1 : G)) (y := (1 : G)) ▸
    ContinuousAt.eventually_ne (g := fun p : G × G => p.2⁻¹ * p.1) (y := u) (by fun_prop) (by simpa using Ne.symm n)
  obtain ⟨α, ⟨g, g', p, p', e⟩, s⟩ := (this.and (Maass.thin_support o)).exists
  exact h g (s (subset_tsupport _ p.ne')) g' (s (subset_tsupport _ p'.ne')) (F.tor_injective (e.trans q.symm))

variable {F}

omit [NoncompactSpace G] [Divisible G] in
theorem VPoint.space_eq_inf {x : F.VPoint E'} : x.space = F.inf ↔ F.var.IsInfty x.pp := by
  simp only [x.space_eq_iff F.infty_hom, emb_infty]; simp [Maass.Curve.Var.IsInfty]

variable (F) in
theorem point_ne_inf (b : F.Rat) : (F.point b).space ≠ F.inf := fun e => F.var.not_isInfty_val b.1 fun ι _ Y y => by
  simpa only [Point.toPPoint_apply, emb_point] using congrArg (F.emb ·) (VPoint.space_eq_inf.1 e ι Y y)

theorem VPoint.isSum (x : F.VPoint E') (b : F.Rat) : F.var.IsSum x.pp ((F.point b).push x.hom).pp ((F.affine 1 b).point x).pp :=
  Maass.Curve.Var.isSum_actual Line.base b.2 fun ι _ Y _ => ⟨by simp [← emb_point], by simp [affine_apply]⟩

theorem exists_isSum (U : Ultrafilter (F.Rat × F.Space)) {x y : F.Space} (l : U ≤ comap (fun b => (F.point b).space) (𝓝 y) ×ˢ 𝓝 x) :
    ∃ (L : Type) (_ : VField L) (p q r : F.VPoint L), p.space = x ∧ q.space = y ∧ q.hom = p.hom ∧ r.hom = p.hom ∧
      F.var.IsSum p.pp q.pp r.pp ∧ Tendsto (fun i : F.Rat × F.Space => F.shift i.1 i.2) U (𝓝 r.space) := by
  choose K _ p e using fun i : F.Rat × F.Space => i.2.exists_point
  obtain ⟨L, _, Λ, -⟩ := exists_lim U K
  refine ⟨L, _, .lim Λ p, .lim Λ fun i => (F.point i.1).push (p i).hom, .lim Λ fun i => (F.affine 1 i.1).point (p i),
    tendsto_nhds_unique (VPoint.tendsto_lim ..) ?_, tendsto_nhds_unique (VPoint.tendsto_lim ..) ?_, rfl, rfl,
    .isSum_of_ultralimit (limPoint Λ) (.of_forall fun i => (p i).isSum i.1) fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, (VPoint.tendsto_lim ..).congr fun i => ?_⟩
  · simpa only [e] using tendsto_snd.mono_left l
  · simp only [VPoint.space_push]; exact tendsto_comap.comp (tendsto_fst.mono_left l)
  · rw [Aut.space_point, e]

theorem tendsto_shift_zero (x : F.Space) :
    Tendsto (fun i : F.Rat × F.Space => F.shift i.1 i.2) (comap (fun b => (F.point b).space) (𝓝 F.zero) ×ˢ 𝓝 x) (𝓝 x) := by
  refine (tendsto_iff_ultrafilter ..).2 fun U l => ?_
  obtain ⟨L, _, p, q, r, rfl, z, a, b, s, t⟩ := exists_isSum U l
  have n : q.space ≠ F.inf := z ▸ F.point_ne_inf 0
  have := fun B => s.unique (r' := p.pp) (Y := B) (ι := Unit) (Maass.Curve.Var.isSum_actual Line.base F.rational_zero fun ι _ Y y =>
    ⟨((q.space_eq_iff (F.point_hom 0)).1 z ι Y).trans (by rw [q.pt_emb, a, ← p.pt_emb, emb_point]; rfl), by simp [F.var.val_pt]⟩)
    q.extends (mt VPoint.space_eq_inf.2 n) (F.field B)
  convert t using 2
  ext s B c; exact congrArg₂ (lenQuot s) (this B).symm (by rw [b])

theorem tendsto_shift_inf {x : F.Space} (n : x ≠ F.inf) :
    Tendsto (fun i : F.Rat × F.Space => F.shift i.1 i.2) (comap (fun b => (F.point b).space) (𝓝 F.inf) ×ˢ 𝓝 x) (𝓝 F.inf) := by
  refine (tendsto_iff_ultrafilter ..).2 fun U l => ?_
  obtain ⟨L, _, p, q, r, rfl, z, -, -, s, t⟩ := exists_isSum U l
  rwa [VPoint.space_eq_inf.2 ((s.symm.isInfty_iff p.extends (mt VPoint.space_eq_inf.2 n)).2 (VPoint.space_eq_inf.1 z))] at t

end Grand.FunField

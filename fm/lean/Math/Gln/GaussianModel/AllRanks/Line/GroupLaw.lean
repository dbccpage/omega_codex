import Gln.GaussianModel.AllRanks.Line.CompleteCurve
import Gln.GaussianModel.AllRanks.Line.VirtualPointRealisation

noncomputable section
namespace Maass.Curve
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Line Filter Topology

variable {k k' F : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k'] [Complete k'] [IsRich k'] [Tensor F] {G : HaarGroup} [NoncompactSpace G]
  {P A A' ι : Type} [Finite ι] [MulAction G P] [Points G P] [AddCommGroup A] [MulAction G A] [Translates G A] [AddCommGroup A'] [MulAction G A'] [Translates G A']

theorem IsLine.exists_completion [Divisible G] (C : Curve k G P) [C.IsLine] (o : P) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (_ : MulAction G A) (_ : Translates G A) (C' : Curve k G A) (e : C.Ext C'),
      C'.nhd = C.nhd ∧ C'.IsLine ∧ C'.IsAffine ∧ C'.IsFull ∧ e.emb = .id k ∧ e.pt o = 0 ∧
      ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {Q : Type} [MulAction G Q] [Points G Q] {C'' : Curve Ω G Q} [C''.IsLine] (e' : C'.Ext C'') (v : C''.Var),
        v.const ≤ e'.emb.range → v.Rational (e'.pt 0) → v.HasAllPoints := by
  have := Fact.mk C.isFull_full
  obtain ⟨b, rfl⟩ := exists_origin C.full o
  obtain ⟨C', e, nhd, l, a, f, i, z, lifts⟩ := exists_complete b
  refine ⟨Vec b, _, inferInstance, _, inferInstance, C', e.comp (.ofFull C), nhd, l, a, f, i, z, fun e' v le r p fix c => or_iff_not_imp_left.2 fun n => ?_⟩
  let σ := e'.emb.invOn.restrict le
  have inv {ι : Type} [Finite ι] {X : Lin.Sub _ ι} (c : v.const X) : e'.emb (σ X) = X := by
    obtain ⟨X, -, rfl⟩ := le c; exact congrArg _ ((e'.emb.toPartialFieldEmb ⊤).symm_apply_apply (X := X) trivial)
  have all (T) (m : T ∈ v.frames) : ∃ U ∈ C.full.frames, ValueAt σ.toPPoint (e'.pt 0) b.o T U ∧ ∀ (ψ : Profile G) x, T.K (ψ.about (e'.pt x)) = e'.emb (x.pt.K U ψ) := by
    obtain ⟨U, u, rfl⟩ := (e'.comp e).exists_frame (o := b.o) C.isFull_full m.1 fun ψ => by
      change (e'.emb.comp e.emb).range (T.K (ψ.about (e'.pt (e.pt b.o)))); rw [i, z]; exact le (r T m ψ)
    have K (ψ : Profile G) (x) := (e'.K_about (e.mem u) ψ x).trans (congrArg _ ((lifts U u).K ψ x))
    exact ⟨U, u, ⟨r _ m, (Ext.width_eq _ u).symm, (Ext.unit_eq _ u).symm, (Ext.sites_eq _ u).symm, fun ψ =>
      e'.emb.eq_iff.1 ((inv (r _ m ψ)).trans ((K ψ 0).trans (by rw [Vec.zero_pt, Line.Pt.actual_K u]))).symm⟩, K⟩
  obtain ⟨ρ⟩ := Var.exists_realises σ b r fun T m => (all T m).imp fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨x, h⟩ := ρ.exists_vec (p := σ.toPPoint.comp p c) ⟨fix.le, fun c => congrArg (σ ·) (fix.eq c)⟩ fun h =>
    n fun ι _ Y y => (σ.eq_iff (c ι Y y) (c ι _ (v.const_le (v.const_infty y)))).1 (h ι Y y)
  have K (T) (m : T ∈ v.frames) (ψ : Profile G) : p (T.K (ψ.about v.pt)) = T.K (ψ.about (e'.pt x)) := by
    obtain ⟨U, u, a, K⟩ := all T m
    rw [K, Line.Pt.K, ← ρ.K m u a, h (v.field_K m ψ)]; exact (inv (c _ _ (v.field_K m ψ))).symm
  exact ⟨e'.pt x, fun T m ψ => K T m ψ ▸ c _ _ (v.field_K m ψ), fun _ _ _ => v.eq_val fix K⟩

theorem IsLine.exists_affine [Divisible G] (C : Curve k G P) [C.IsLine] (o : P) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (_ : MulAction G A) (_ : Translates G A) (C' : Curve k G A) (e : C.Ext C'),
      C'.IsLine ∧ C'.IsAffine ∧ C'.IsFull ∧ e.emb = .id k ∧ e.pt o = 0 ∧
      ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {Q : Type} [MulAction G Q] [Points G Q] {C'' : Curve Ω G Q} [C''.IsLine] (e' : C'.Ext C'') (v : C''.Var),
        v.const ≤ e'.emb.range → v.Rational (e'.pt 0) → v.HasAllPoints :=
  let ⟨A, _, _, _, _, C', e, h⟩ := exists_completion C o; ⟨A, _, ‹_›, _, ‹_›, C', e, h.2⟩

theorem IsLine.exists_functionField [Divisible G] (C : Curve k G P) [C.IsLine] (f : C.IsFull) (o : P) :
    ∃ (Ω : Lin) (_ : World Ω) (_ : IsRich Ω) (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (_ : MulAction G A) (_ : Translates G A) (Φ : C.FunctionField Ω A),
      Φ.curve.IsLine ∧ Φ.curve.IsAffine ∧ Φ.curve.IsFull ∧ Φ.ext.pt o = 0 ∧ Φ.var.base = 0 ∧ Φ.var.HasAllPoints := by
  obtain ⟨_, _, _, _, _, C₁, ⟨_, i₁, j₁, f₁, m₁, r₁⟩, n₁, _, -, -, ⟨⟩, z₁, all⟩ := exists_completion C o
  obtain ⟨b, z⟩ := exists_origin C₁ 0
  obtain ⟨A, _, _, _, _, C₂, ⟨_, i₂, j₂, f₂, m₂, r₂⟩, n₂, l, a, full, ⟨⟩, z₂, -⟩ := exists_completion b.C' b.u.base
  let e₂ : b.C'.Ext C₂ := ⟨_, i₂, j₂, f₂, m₂, r₂⟩
  let e : C.Ext C₂ := (e₂.comp b.e).comp ⟨_, i₁, j₁, f₁, m₁, r₁⟩
  let v := e₂.var b.u
  have top : v.field = ⊤ := top_unique fun _ _ X _ => (e₂.varHom b.u).field (b.field X)
  have c : v.const = e.emb.range := le_antisymm (by rintro _ _ _ ⟨X, h, rfl⟩; exact b.const_eq.le h) (by intro _ _ X h; exact ⟨X, b.const_eq.ge h, rfl⟩)
  have base : (e₂.comp b.e).pt 0 = v.base := congrArg i₂ (z ▸ b.base_eq.symm)
  have base' : e.pt o = v.base := (congrArg (e₂.comp b.e).pt z₁).trans base
  have def' {T} (m : T ∈ C.frames) (y) : (e.frame T).Over v.const (e.pt y) := fun ψ => c.ge ⟨_, trivial, (e.K_about m ψ y).symm⟩
  have mem {T} (m : T ∈ C.frames) : e.frame T ∈ v.frames := ⟨e.mem m, base' ▸ def' m o⟩
  obtain ⟨T, m, w⟩ := C.unbounded 1
  have frames : v.frames = e.frame '' C.frames :=
    Set.Subset.antisymm (fun U u => e.exists_frame (o := o) f u.1 (by rw [← c, base']; exact u.2)) (Set.image_subset_iff.2 fun _ => mem)
  let _ := Slopes.world top
  exact ⟨b.Ω', ‹_›, b.rich, A, _, ‹_›, _, ‹_›, ⟨C₂, e, v, Slopes.functionFieldOfVariable top, IsAdditive.bound_eq.trans IsAdditive.bound_eq.symm, n₂.trans (b.nhd_eq.trans n₁), c, ⟨o, base'⟩,
    fun y => Ground.rational_of_frame (mem m) (e.width_eq m ▸ one_pos.trans_le w) (def' m y), frames⟩,
    l, a, full, base'.trans z₂, z₂, all (e₂.comp b.e) v c.le (base ▸ v.rational_base)⟩

variable [Module ℚ A] [Divisible G] {C : Curve k G A} [C.IsLine] [C.IsAffine] {a : ℚ} {b c : A} {Y : k.Sub ι}

theorem exists_affine_frame (n : a ≠ 0) : ∃ e, C.HasDilates e ∧ ∀ T ∈ C.frames, ∀ b, ∀ U ∈ C.full.frames, KernelsCorrespond e b 0 T U →
    ∀ (ψ : Profile G) x, U.K (ψ.about x) = T.K ((ψ.image e).about (a • x + b)) := by
  have := Fact.mk C.isFull_full
  have mem {T} (m : T ∈ C.frames) : T ∈ C.full.frames := ⟨T, m, .refl T⟩
  obtain ⟨o, z⟩ := exists_origin C.full 0
  obtain ⟨e, p, pow⟩ := Divisible.out (G := G) (m := a.num) (by simpa)
  obtain ⟨e', p', pow'⟩ := Divisible.out (G := G) (m := a.den) (by simp)
  let f : A →+ Vec o := .mk' (Vec.of o) fun x y => let ⟨T, m, l⟩ := C.unbounded 1
    Vec.ext <| Line.Pt.eq_of_K (mem m) (one_pos.trans_le l) fun ψ => by
      have u := mem (IsAffine.plus_mem m y)
      rw [Vec.add_K (mem m) u ⟨rfl, rfl, rfl, by simp [z, Line.Pt.actual_K (mem m)]⟩]; simp [Line.Pt.actual_K (mem m), Line.Pt.actual_K u]
  refine ⟨e.trans e'.symm, .trans (.of_pow p pow) (.symm (.of_pow p' pow')), fun T m b U u d ψ x => ?_⟩
  have t := mem (IsAffine.plus_mem m b)
  have := Vec.qsmul_K (a := a) (e := e.trans e'.symm) (fun g => by rw [← pow', ← pow]; simp) t u ⟨d.1, by simp [z, d.K]⟩ (f x) ψ
  rw [← map_rat_smul] at this
  simpa [f, Line.Pt.actual_K t, Line.Pt.actual_K u] using this.symm

namespace Var
section
variable (v : C.Var) (z : v.Rational 0)
include z

theorem rational_add (r : v.Rational b) (s : v.Rational c) : v.Rational (b + c) := fun T m ψ => by
  simpa using r _ ((Ground.mem_frames_iff z).2 ⟨IsAffine.plus_mem m.1 c, fun ψ => by simpa using s T m ψ⟩) ψ

theorem exists_affine (n : a ≠ 0) (r : v.Rational b) : ∃ τ : PartialFieldEmb v.field k, ∀ {ι : Type} [Finite ι] {Y : k.Sub ι}, v.field Y → v.val (a • v.pt + b) Y = τ Y ∧
    v.field (τ Y) ∧ v.h0 (τ Y) = v.h0 Y ∧ v.infty (τ Y) = v.infty Y ∧ ∀ x, v.val x (τ Y) = v.val (a • x + b) Y := by
  obtain ⟨e, h, K⟩ := exists_affine_frame (C := C) n
  obtain ⟨τ, f, t⟩ := v.exists_endo h r z
  have key (x) {ι : Type} [Finite ι] {Y : k.Sub ι} (y : v.field Y) : v.val x (τ Y) = v.val (a • x + b) Y := by
    refine v.eq_val (p := (v.val x).comp τ.toPPoint fun _ _ _ y => (t y).1) ⟨f.le, fun c => (congrArg _ (f.eq c)).trans (v.val_const x c)⟩ (fun T m ψ => ?_) y
    obtain ⟨U, u, d⟩ := h.out b 0 T ⟨T, m.1, .refl T⟩
    obtain ⟨ψ, rfl⟩ : ∃ φ : Profile G, φ.image e = ψ := ⟨ψ.image e.symm, by ext; simp⟩
    obtain ⟨g, val⟩ := v.val_K_full z u (fun ψ => d.K ψ ▸ r T m _) ψ
    rw [← K T m.1 b U u d, ← val]
    refine congrArg (v.val x ·) (eq_of_orbit (y := 0) v (t (v.field_K m _)).1 g fun g => ?_)
    rw [PartialFieldEmb.toPPoint_apply, (t (v.field_K m _)).2.2.2, v.val_K _ m, val, ← Divisor.about_about, ← Divisor.about_about, d.K]; congr 2; ext; simp
  exact ⟨τ, fun y => ⟨(key v.pt y).symm.trans (v.val_pt (t y).1), (t y).1, (t y).2.1, (t y).2.2.1, (key · y)⟩⟩

theorem rational_smul (a : ℚ) (r : v.Rational b) : v.Rational (a • b) := by
  obtain rfl | n := eq_or_ne a 0
  · rwa [zero_smul]
  obtain ⟨τ, h⟩ := v.exists_affine z n z
  exact fun T m ψ => by simpa [(h (v.field_K m ψ)).2.2.2.2, v.val_K _ m] using v.const_val r (h (v.field_K m ψ)).2.1

variable (n : a ≠ 0) (r : v.Rational b)
include n r

theorem generic_affine : v.Generic (a • v.pt + b) := let ⟨τ, h⟩ := v.exists_affine z n r
  v.generic_iff.2 fun _ _ _ _ x y => by rw [(h x).1, (h y).1, τ.exc_apply_apply x y]

theorem field_affine (y : v.field Y) : v.field (v.val (a • v.pt + b) Y) := let ⟨_, h⟩ := v.exists_affine z n r; (h y).1 ▸ (h y).2.1
theorem h0_affine (y : v.field Y) : v.h0 (v.val (a • v.pt + b) Y) = v.h0 Y := let ⟨_, h⟩ := v.exists_affine z n r; (h y).1 ▸ (h y).2.2.1
theorem infty_affine (y : v.field Y) : v.infty (v.val (a • v.pt + b) Y) = v.infty Y := let ⟨_, h⟩ := v.exists_affine z n r; (h y).1 ▸ (h y).2.2.2.1

theorem val_affine (x : A) (y : v.field Y) : v.val x (v.val (a • v.pt + b) Y) = v.val (a • x + b) Y :=
  let ⟨_, h⟩ := v.exists_affine z n r; (h y).1 ▸ (h y).2.2.2.2 x

theorem ht_affine (y : v.field Y) : v.ht (v.val (a • v.pt + b) Y) = v.ht Y := by simp only [ht, v.h0_affine z n r y, PSpec.rk_eq _ y]

theorem bounded_val_affine (y : v.Subbundle₃ Y) : v.Subbundle₃ (v.val (a • v.pt + b) Y) := ⟨v.field_affine z n r y.1, by simpa only [v.h0_affine z n r y.1, PSpec.rk_eq _ y.1] using y.2⟩

end

variable {v : C.Var} {p q r p' : PPoint v.field F} (z : v.base = 0)
include z

theorem isSum_actual {b : A} (s : v.Rational b) (e : ∀ (ι : Type) [Finite ι] (Y : k.Sub ι), v.field Y → q Y = p (v.val b Y) ∧ r Y = p (v.val (v.pt + b) Y)) :
    v.IsSum p q r := have o := z ▸ v.rational_base
  isSum_of_values (v.val b) (v.val ((1 : ℚ) • v.pt + b)) (v.fixes b) fun ι _ Y y => ⟨⟨v.const_val s y, (e ι Y y).1⟩, ⟨v.field_affine o one_ne_zero s y, by simpa using (e ι Y y).2⟩,
    fun g => by rw [v.val_affine o one_ne_zero s _ y, v.val_tr _ _ y, one_smul, z, ← Translates.smul_eq]⟩

theorem IsSum.neg (h : v.IsSum p q r) (e : ∀ (ι : Type) [Finite ι] (Y : k.Sub ι), v.field Y → p' Y = p (v.val (-v.pt) Y)) : v.IsSum p' r q :=
  have o := z ▸ v.rational_base
  h.reflect (v.val ((-1 : ℚ) • v.pt + 0)) fun ι _ Y y => ⟨v.field_affine o (by simp) o y, by simpa using e ι Y y,
    fun g => by rw [v.val_affine o (by simp) o _ y, z, Translates.inv_zero]; simp⟩

end Var
end Maass.Curve

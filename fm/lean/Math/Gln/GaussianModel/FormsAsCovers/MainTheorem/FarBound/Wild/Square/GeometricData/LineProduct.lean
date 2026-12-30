import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.AlignedAtlasData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.NumericalDimension

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Robustness Robustness.Polytopes Counted Diagonal.True OpHom
open Grand.Variety (emb late)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open Kept (port exponents Outline)
open Robustness.Whole (Charts)
open scoped Pointwise Grand.Volume

variable {P ι : Type} [Divisors P] [Fintype ι] {d n : ℕ} {X : Summit.Model P d} {E D : P → ℝ}

abbrev _root_.FormsAsCovers.Summit.Robustness.Whole.Charts.line (C : Charts X) : Charts X.line :=
  letI Y := C.model.line; @Charts.mk _ _ _ _ Y.E Y.group Y.module Y.chart Y.val Y.unit Y.mono Y.dense Y.vol_eq

structure Sends (C : Charts X) (l : Filter ℕ) (φ : X.F →ₒ X.F) (ρ : P → P) : Prop where
  hom : ∃ g : C.model.EventualHom X (· ∘ ρ), (∀ᶠ k in l, (g.change k).hom = φ) ∧ ∀ k a, (g.change k).j a = a
  const (a) : φ (emb X.k _ a) = emb X.k _ a
  maps (k) : ∃ m f, (C.model.chart k).Maps (X.chart m) φ f ∧ ∀ p ψ, X.val m p (f ψ) = C.model.val k (ρ p) ψ

namespace Sends
variable {C : Charts X} {l : Filter ℕ} {φ : X.F →ₒ X.F} {ρ : P → P} (h : Sends C l φ ρ)
include h

theorem line : Sends C.line l (onLine φ) (Prod.map ρ id) :=
  have spec := onLine_spec φ
  let ⟨g, eq, const⟩ := h.hom
  ⟨⟨g.line, eq.mono fun k e => e ▸ Whole.onLine_eq (X := X) (Line.Rational.lift_hom_emb _ _ (g.change k)) (Line.Rational.lift_x _ _ (g.change k)),
      fun k a => by simpa [Summit.Model.EventualHom.line] using! const k a⟩,
    fun a => (congrArg _ (const_compatibility X a).symm).trans ((spec.1 _).trans ((congrArg _ (h.const a)).trans (const_compatibility X a))), fun k => (h.maps k).imp fun m ⟨f, maps, val⟩ =>
    ⟨f.prodMap (.id ℚ), ⟨fun (ψ : _ × ℚ) => (map_mul ..).trans (congrArg₂ (· * ·) (spec.2 ψ.2) ((spec.1 _).trans (congrArg _ (maps.x ψ.1)))),
      ((X.slow m).tendsto_emb_image_sections.comp maps.base).congr fun _ => (image_comm spec.1).symm⟩, fun p (ψ : _ × ℚ) => congrArg (· + ψ.2 * p.2) (val p.1 ψ.1)⟩⟩

theorem scales : C.model.Scales X φ ρ 1 := ⟨one_pos, fun a => ⟨a, (h.const a).symm⟩, h.hom.choose.weak, by simpa only [one_mul] using h.maps⟩

theorem exists_shift : ∃ e : Summit.Model.Shift C.model.self X.self ρ, (∀ᶠ k in l, ∀ s, e.ring s k = UltraPower.map late φ (s k)) ∧
    (∀ a, e.ring (C.model.self.const a) = X.self.const a) ∧ ∀ (γ : Laurent.Sym) s, e.ring (γ • s) = γ • e.ring s := by
  obtain ⟨g, eq, const⟩ := h.hom
  let _ : Variety.Consts C.model.k X.self.F := X.consts
  let _ : Variety.HasPoints C.model.k X.self.F := X.points
  exact ⟨g.shift X.self C.model.self.change ⟨(g.change · |>.hom), fun k a => ((g.change k).const a).trans (congrArg _ (const k a)), fun _ _ => rfl⟩,
    eq.mono fun k e s => congrArg (UltraPower.map late · (s k)) e, Summit.Model.EventualHom.Extends.ring_const _, fun γ s => funext fun k => map_smul (UltraPower.map late _) γ (s k)⟩

end Sends

theorem Kind.slice_mem {K : Kind X} {E} (m : E ∈ K.line.cone) : (fun p => E (p, 0)) ∈ K.cone := Kind.mem_of_near (Whole.convex_zero (Kind.convex m)) fun ε z => by
  obtain ⟨Q, near, has⟩ := m
  obtain ⟨k, l⟩ := (near.3 ε z).exists
  refine ⟨k, _, (near.2 k).comp (AddMonoidHom.fst (X.E k) ℚ), fun G zero => has k _ fun (ψ : X.E k × ℚ) m => zero ψ.1 fun t => ?_, fun p => ?_⟩
  · obtain ⟨⟨b, v, q, is, e, val⟩, ⟨p⟩⟩ := And.intro (m t) (Divisors.nonempty P)
    replace val (p) (x : ℝ) : X.val k p (t • ψ.1) + (t • ψ.2 : ℚ) * x = v p + q * x := congrFun val (p, x)
    obtain rfl : t • ψ.2 = q := Rat.cast_injective (α := ℝ) (by linarith [val p 0, val p 1])
    obtain rfl : (X.chart k).x (t • ψ.1) = b := OpHom.injective _ (((Line.rational X.k X.F ℚ).x.val_isUnit _).mul_left_cancel e)
    exact (congrArg _ (funext fun p => by simpa using val p 0)).mpr is
  have e : (X.val k p).comp (AddMonoidHom.fst (X.E k) ℚ) = X.line.val k (p, 0) := AddMonoidHom.ext fun ψ => show _ = X.val k p ψ.1 + ψ.2 * 0 by simp
  exact ((congrArg (|Q k · - E (p, 0)|) e).trans_le (l (p, 0))).trans_eq (congrArg _ (show X.weak p + |0| = _ by simp))

theorem Order.line {k} (o : Order X k D) (c : IsConvex D) : Order X.line (k + 1) fun p => D p.1 + |p.2| := fun A a => by
  have low := Whole.convex_zero a
  obtain ⟨⟨M, M0, le⟩, C, o⟩ := And.intro (Whole.exists_slope a) (o low)
  refine ⟨2 * (M + 1) * C, fun T one => ?_⟩
  have cv := Divisors.add_mem low (Divisors.smul_mem (zero_le_one.trans one) c)
  have up {B : P → ℝ} (c : IsConvex B) (x y : ℝ) : IsConvex fun p : P × ℝ => max (B p.1 + x * p.2) (B p.1 + y * p.2) :=
    Divisors.sup_mem (Divisors.add_mem (X.toLine.isPull.convex c) (Line.isConvex_snd x)) (Divisors.add_mem (X.toLine.isPull.convex c) (Line.isConvex_snd y))
  refine (Summit.Free.vol_mono X.line (Divisors.add_mem a (Divisors.smul_mem (zero_le_one.trans one) ((congrArg IsConvex (funext fun _ => by grind)).mp (up c 1 (-1)))))
    (up cv (-(M + T)) (M + T)) fun p => ?_).trans ((X.vol_line_max cv cv (by linarith)).trans_le ?_)
  · obtain e | e := abs_choice p.2 <;> have := le p <;> dsimp <;> rw [e] at this ⊢
    exacts [le_max_of_le_right (by linarith), le_max_of_le_left (by linarith)]
  simp only [← add_smul, sub_add_cancel, one_smul, intervalIntegral.integral_const, sub_zero]
  exact (mul_le_mul (show _ ≤ 2 * (M + 1) * T by nlinarith) (o T one) (Summit.Free.vol_nonneg X cv) (by positivity)).trans_eq (by ring)

theorem effective_line {E Z} (c : IsConvex E) (z : 0 ≤ D) (le : ∀ p, D p.1 + max p.2 0 ≤ Z p) (h : ∃ x ≥ (0 : ℝ), X.Effective (x • D - fun p => E (p, 0))) :
    ∃ x ≥ (0 : ℝ), X.line.Effective (x • Z - E) := by
  obtain ⟨⟨x, x0, h⟩, M, M0, l⟩ := And.intro h (Whole.exists_slope c)
  refine ⟨x + 2 * M, by positivity, ((h.pull X.toLine).add (.of_convex (Line.isConvex_snd M))).mono fun p => ?_⟩
  have b : |p.2| = 2 * max p.2 0 - p.2 := by grind
  change x * D p.1 - E (p.1, 0) + M * p.2 ≤ (x + 2 * M) * Z p - E p
  grw [← le]; linarith [b ▸ l p, mul_nonneg M0 (z p.1), mul_nonneg x0 (le_max_right p.2 0)]

variable (X) in
def HasScalar (m : ℕ) (x : ℚ → X.F) (u : P → ℝ) : Prop := ∃ φ, (∀ a : ℚ, (X.chart m).x (a • φ) = x a) ∧ (X.val m · φ) = u

theorem HasScalar.line {m x u} : HasScalar X m x u → HasScalar X.line m (old X <| x ·) (u ·.1)
  | ⟨φ, x, e⟩ => ⟨X.toLine.exp m φ, fun a => (congrArg _ (map_rat_smul ..).symm).trans (((X.toLine.maps m).x _).symm.trans (congrArg (old X) (x a))), e ▸ X.toLine.val m _⟩

variable {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {turn : (ι → Special n) → P → P}

theorem lineBase_subset (B : Fibred 𝓖 X ι) {𝓐} (h : range (emb B.Ω X.F) ⊆ field 𝓐) : range (emb B.line.Ω X.line.F) ⊆ lined X 𝓐 :=
  range_subset_iff.2 (mem_field_line (Line.rational X.k B.Ω ℚ) (emb B.line.Ω X.line.F) (fun q => subset_field _ (.inr ⟨q, (B.line_new q).symm⟩))
    fun a => mem_of_eq_of_mem (B.emb_lineBase_eq_line_inclusion a) (mem_lined_of_mem_field (h ⟨a, rfl⟩)))

abbrev Kept.Outline.bottom {B : Fibred 𝓖 X ι} (G : Outline B) : Set X.F := G.low ∪ range (emb B.Ω X.F)

structure Grounds (R : Footed 𝓖 X turn) (G : Outline R.ready.B) : Prop where
  x (m φ) : R.map.change.hom ((R.model.chart m).x φ) ∈ field G.bottom
  base (m) : ∀ᶠ i in late, ∀ b ∈ (R.model.chart m).base i, R.map.change.hom b ∈ field G.bottom
  low : ∀ b ∈ G.low, ∃ m x u, HasScalar X m x u ∧ x 1 = b ∧ R.Comes u
  chart (φ) : R.Comes (X.val R.ready.B.stage · (R.ready.B.exp φ))
  box : ∃ x ≥ (0 : ℝ), X.Effective (x • R.ready.B.Z - R.size)
  inner : R.IsInner R.size
  inscribes : X.NearlyContainsPolytopes

theorem comes_line {R : Footed 𝓖 X turn} (h : R.Comes D) : R.line.Comes (D ·.1) := by simpa using h.line 0

theorem Grounds.line [NeZero d] {R : Footed 𝓖 X turn} {G} (h : Grounds R G) : Grounds R.line G.line := by
  have up {a} (m : a ∈ field G.bottom) : old X a ∈ field G.line.bottom := map_mem_field _ (by
    rintro a (m | ⟨a, rfl⟩); exacts [subset_field _ (.inl ⟨a, m, rfl⟩), subset_field _ (.inr ⟨_, R.ready.B.emb_lineBase_eq_line_inclusion a⟩)]) m
  refine ⟨fun m (φ : _ × ℚ) => mem_of_eq_of_mem (((R.line.map.maps m).x φ).trans (congrArg (new X φ.2 * old X ·) ((R.map.maps m).x φ.1).symm))
      ((field _).mul_mem (subset_field _ (.inr ⟨_, R.ready.B.line_new _⟩)) (up (h.x m φ.1))),
    fun m => (h.base m).mono fun _ k => forall_mem_image.2 fun b i => mem_of_eq_of_mem (Line.Rational.lift_hom_emb _ _ R.map.change b) (up (k b i)),
    forall_mem_image.2 fun b i => let ⟨m, _, _, a, e, c⟩ := h.low b i; ⟨m, _, _, a.line, congrArg (old X) e, comes_line c⟩, fun φ : _ × ℚ => (h.chart φ.1).line φ.2,
    effective_line R.line.comes_size.convex R.ready.B.Z_nonneg (fun p => ?_) (by simpa [R.size_line] using h.box), h.inner.size, h.inscribes.line⟩
  change _ ≤ ∑ i, max (X.lineVal R.ready.B.stage p (R.ready.B.exp.prodMap (.id ℚ) (Fin.cons (α := fun _ => R.ready.B.V × ℚ) (0, 1) (fun i => (R.ready.B.box i, 0)) i))) 0
  simp [Fin.sum_univ_succ, Diagonal.Fibration.Z, add_comm]

end FormsAsCovers.Summit.Far.Halves

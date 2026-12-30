import Gln.GaussianModel.AllRanks.Line.KernelsAtInfinity

noncomputable section
namespace Grand.Line
open GaussianFoundations GaussianFoundations.Galois Maass

variable {k : Lin} [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {v v' : ℝ}

theorem isCopy_of_image [Complete k] [IsRich k] {T U : Frame k G P} (f : k.Map Unit Unit) (w : U.width = T.width) (u : T.unit = U.unit)
    (h : ∀ E, f.image (T.K E) = U.K E) : T.IsCopy U := .of_sends w fun _ _ _ E _ p =>
  ⟨⊤, ⊤, Copying.rk_pos.1 (by simp), by rw [u], by simp, f.graph, trivial, fun j => by simpa [← h, Lin.Map.image] using p.le⟩

section
omit [Points G P]
variable [AddCommGroup P] [Translates G P] {ψ : Profile G} {A B : Divisor G P} {x y : P}

theorem le_of_isBox (b : IsBox ψ A B) (p : 0 < A y) (q : 0 < B x) : A y + B x ≤ ψ.about 0 (y - x) := by
  rw [← Divisor.plus_apply, Divisor.about_plus, zero_add]; exact b _ _ p q

theorem le_of_margin (m : Margin ψ A B) (p : 0 < ψ.about 0 y) (q : 0 < A x) : ψ.about 0 y + A x ≤ B (y + x) := by
  obtain ⟨g, z, rfl⟩ := Divisor.about_pos.1 p
  rw [Translates.about_smul, ← Translates.smul_eq]; exact m g x z q

end

variable (k G P) in
structure Polys extends Frame k G P where
  deg : ℝ → k.Sub Unit
  mono : Monotone deg
  K_zero : K 0 = ⊤
  deg_width : deg width = ⊤
  on_deg (v : ℝ) : On sites (deg v)
  rk_deg (E) {v : ℝ} : v ≤ width → rk (K E ⊓ deg v) = unit * max (v - E.mass) 0
  divide (E : Divisor G P) : ∃ f : k.Map Unit Unit, ∀ A, f.image (K (E + A)) = K A ⊓ deg (width - E.mass)

namespace Polys
variable (T T' : Polys k G P)

@[simps] def cut (l : v ≤ T.width) : Frame k G P := ⟨fun E => T.K E ⊓ T.deg v, v, T.unit, T.sites, T.unit_pos, T.countable, fun E => (On _).inf (T.on_K E) (T.on_deg v),
  (T.rk_deg · l), fun _ _ => by rw [T.K_sup, inf_inf_distrib_right]⟩

def polynomialFlaggedFrame : Flagged k G P := ⟨T.toFrame, fun e => T.deg (T.width - e), fun _ _ _ => T.mono (by linarith), by simp [T.K_zero], fun _ => T.on_deg _,
  fun p => by simpa [T.K_zero] using T.rk_deg 0 (sub_le_self _ p)⟩

structure Diagonals (o : P) (D : Profile G → ℝ → ℝ → k.Sub Unit) : Prop where
  disjoint : Disjoint T.sites T'.sites
  le {v v' : ℝ} (ψ) : v ≤ T.width → v' ≤ T'.width → D ψ v v' ≤ T.deg v ⊓ T'.deg v'
  rk_eq {v v' : ℝ} (ψ : Profile G) : v ≤ T.width → v' ≤ T'.width → rk (D ψ v v') = T.unit * T'.unit * (max (v - ψ.mass) 0 * max (v' - ψ.mass) 0)
  box {v v' : ℝ} {ψ A B} : v ≤ T.width → v' ≤ T'.width → IsBox ψ A B → D ψ v v' ≤ T.K A ⊔ T'.K B
  margin {v v' : ℝ} {α A E} : v ≤ T.width → v' ≤ T'.width → Margin α A E → α.mass < v → A.mass < v' →
    rk (D α v v' ⊔ (T.K E ⊔ T'.K A) ⊓ (T.deg v ⊓ T'.deg v')) ≤ T.unit * T'.unit * (v * v' - α.mass * A.mass)
  infinity {ψ : Profile G} {a b} : 0 ≤ a → 0 ≤ b → a + b ≤ ψ.mass → D ψ T.width T'.width ≤ T.deg (T.width - a) ⊔ T'.deg (T'.width - b)
  shear : ∃ f : k.Map Unit Unit, ∀ ψ : Profile G,
    f.image (T.K (ψ.about o) ⊓ T'.deg (T'.width - T.width)) ∈ Set.Icc (D ψ T.width (T'.width - 2 * T.width)) (D ψ T.width T'.width)

namespace Diagonals
variable [Complete k] {T T'} {o : P} {D : Profile G → ℝ → ℝ → k.Sub Unit} (h : Diagonals T T' o D)
include h

omit [Complete k] in
theorem box_cut (l : v ≤ T.width) (l' : v' ≤ T'.width) (A B) : (T.cut l).box (T'.cut l') A B = (T.K A ⊔ T'.K B) ⊓ (T.deg v ⊓ T'.deg v') := by
  simp [sup_inf_eq (T.on_K A) (T.on_deg v) (On.compl (T'.on_K B) h.disjoint) (On.compl (T'.on_deg v') h.disjoint), Frame.box, K_zero]

theorem eq_cut (l : v ≤ T.width) (l' : v' ≤ T'.width) (ψ) : D ψ v v' = (T.cut l).D (T'.cut l') ψ :=
  eq_of_le_of_rk_le ((Frame.le_D ..).2 fun A B b => h.box_cut l l' A B ▸ le_inf (h.box l l' b) (h.le ψ l l'))
    ((rk_D_le (T := T.cut l) (T' := T'.cut l') h.disjoint ψ).trans (h.rk_eq ψ l l').ge)

theorem eq (ψ) : D ψ T.width T'.width = T.D T'.toFrame ψ := eq_D h.disjoint (by simp [K_zero]) (fun _ _ => h.box le_rfl le_rfl) (h.rk_eq ψ le_rfl le_rfl).ge

theorem meet_cut (l : v ≤ T.width) (l' : v' ≤ T'.width) : Meet (T.cut l) (T'.cut l') := by
  refine ⟨h.disjoint, fun ψ => h.eq_cut l l' ψ ▸ (h.rk_eq ψ l l').ge, fun {α A E} m (a : _ < v) (b : _ < v') => ?_⟩
  grw [← h.eq_cut, h.box_cut, exc, sup_comm, h.margin l l' m a b, h.rk_eq α l l', ← mul_sub, max_eq_left (sub_pos.2 a).le]
  exact mul_le_mul_of_nonneg_left (by rw [cut_width, cut_width]; nlinarith [le_max_left (v' - α.mass) 0, sq_nonneg α.mass]) (mul_pos T.unit_pos T'.unit_pos).le

theorem meet [IsRich k] (E E') : Meet (T.sub E) (T'.sub E') :=
  have c (T : Polys k G P) (E : Divisor G P) : (T.sub E).IsCopy (T.cut (sub_le_self _ E.mass_nonneg)) := let ⟨f, e⟩ := T.divide E; isCopy_of_image f rfl rfl e
  (h.meet_cut _ _).of_copies (c T E).symm (c T' E').symm h.disjoint

theorem cross : T.polynomialFlaggedFrame.Cross T'.polynomialFlaggedFrame := ⟨fun ψ => (congrArg rk (h.eq ψ).symm).trans (h.rk_eq ψ le_rfl le_rfl), fun a b l => (h.eq _).ge.trans (h.infinity a b l)⟩

theorem bezout (f : Function.Injective fun g : G => g • o) : T.polynomialFlaggedFrame.Bezout T'.polynomialFlaggedFrame := fun ψ φ (l : _ ≤ T.width) => by
  obtain ⟨s, e⟩ := h.shear
  have w : T'.width - 2 * T.width ≤ T'.width := by linarith [(ψ ⊔ φ).mass_nonneg]
  have a : T.D T'.toFrame (ψ ⊓ φ) ⊓ T'.deg (T'.width - 2 * T.width) ≤ D (ψ ⊓ φ) T.width (T'.width - 2 * T.width) := by
    rw [h.eq_cut le_rfl w, Frame.le_D]
    exact fun A B b => by rw [h.box_cut, T.deg_width, top_inf_eq, ← h.eq]; exact inf_le_inf_right _ (h.box le_rfl le_rfl b)
  have K : T.K (ψ.about o) ⊔ T.K (φ.about o) = T.K ((ψ ⊓ φ).about o) := by
    refine eq_of_le_of_rk_le (sup_le (T.K_anti (Divisor.about_mono inf_le_left o)) (T.K_anti (Divisor.about_mono inf_le_right o))) ?_
    have r {χ : Profile G} (h : χ ≤ ψ ⊔ φ) : rk (T.K (χ.about o)) = T.unit * (T.width - χ.mass) := by simp [T.rk_K, (Divisor.mass_mono h).trans l]
    have := rk_sup_add_inf (T.K (ψ.about o)) (T.K (φ.about o))
    rw [← T.K_sup, ← about_sup f] at this
    linarith [r le_rfl, r le_sup_left, r le_sup_right, r inf_le_sup, congr(T.unit * $(ψ.mass_sup_add_inf φ))]
  have i (ψ : Profile G) := On.indep (T.on_K (ψ.about o)) (T'.on_deg (T'.width - T.width)) h.disjoint
  have := sup_inf_pow (i ψ) (i φ)
  rw [Lin.Sub.pow_unit, K] at this
  refine (a.trans (e _).1).trans ?_
  rw [this, s.image_sup]; exact sup_le_sup ((e ψ).2.trans_eq (h.eq ψ)) ((e φ).2.trans_eq (h.eq φ))

end Diagonals
end Polys

theorem exists_additive [Complete k] [IsRich k] (s : Set (Flagged k G P)) (c : ∀ g h : G, g * h = h * g) (move : ∀ T ∈ s, ∀ g, T.move g ∈ s)
    (widths : ∀ w > 0, ∃ T ∈ s, T.width = w) (h : ∀ T ∈ s, ∀ T' ∈ s, Disjoint T.sites T'.sites → (∀ E E', Meet (T.sub E) (T'.sub E')) ∧ T.Cross T' ∧ T.Bezout T') :
    ∃ C : Maass.Curve k G P, C.IsAdditive ∧ C.IsFull ∧ ∀ T ∈ s, T.toFrame ∈ C.frames ∧ ∀ e, C.KernelAtInfinity T.toFrame e = T.I e := by
  obtain ⟨C, z, f, mem⟩ := exists_curve (fun T : s => T.1.toFrame)
    (fun w => let ⟨T, m, e⟩ := widths _ (lt_max_of_lt_right (b := w) one_pos); ⟨⟨T, m⟩, (le_max_left ..).trans e.ge⟩)
    fun T T' => (Site.exists_disjoint T'.1.countable T.1.countable).imp fun g d => (h _ T.2 _ (move _ T'.2 g) d).1
  let 𝓕 : Family C := ⟨s, fun m => mem ⟨_, m⟩, move _, widths _, fun m m' d => (h _ m _ m' d).2.1⟩
  have := Family.Bezout.isAdditive (𝓕 := 𝓕) (fun _ _ m m' d => (h _ m _ m' d).2.2) c z
  exact ⟨C, this, f, fun T m => ⟨mem ⟨T, m⟩, 𝓕.kernelAtInfinity_toFrame m⟩⟩

end Grand.Line

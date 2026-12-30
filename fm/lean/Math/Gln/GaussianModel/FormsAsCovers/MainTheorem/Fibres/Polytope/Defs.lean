import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.SheafBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.ThetaVerticalPoles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Polytope
open FormsAsCovers.Summit.Transport FormsAsCovers.Summit.Transport.Frame Filter Topology
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {h k : Deg H} {E F : Y.Cx H} {t : Test H} {D : Set (P → ℝ)}
  {κ m c x K B ε : ℝ}

def IsSlim (h : Deg H) (κ m : ℝ) (E : Y.Cx H) : Prop := ∀ x ∈ Set.Ioc (0 : ℝ) 1, Transport.gauge h x E ≤ m * x ^ κ

variable (X) in
structure Tamed (t : Test H) (D : Set (P → ℝ)) (h : Deg H) (κ B ε : ℝ) : Prop where
  mem : κ ∈ Set.Ioc 0 1
  nonneg : 0 ≤ B ∧ 0 ≤ ε
  le ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m⦄ : IsFine D h E → IsSlim h κ m E → |value t E| ≤ B * size h E + ε * m

irreducible_def dominatedPolarisationConstCost (d : ℕ) (K : ℝ) : ℝ := (2 + cost d 1) * (2 * K) * (cost d K * (1 + cost d 1))

theorem dominatedPolarisationConstCost_pos (d) (p : 0 < K) : 0 < dominatedPolarisationConstCost d K := by have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d K; rw [dominatedPolarisationConstCost_def]; positivity

theorem thin_le_at (nef : h ∈ (Y.all.rich H).nef) (l : Dom (Y.all.rich H) (x • h) k) (half : x ≤ 1 / 2) (E : Y.Cx H) :
    thin (injective Y H) h k E ≤ (1 + cost d 1) * thinAt h x E := Robustness.Hodge.thin_le_thinAt nef l half E

theorem isSlim_of (nef : h ∈ (Y.all.rich H).nef) (mem : κ ∈ Set.Ioc 0 1) (one : 1 ≤ K) (top : size h E ≤ m)
    (le : ∀ x ∈ Set.Ioc (0 : ℝ) 1, thinAt h (x / K) E ≤ m * x ^ κ) : IsSlim h κ ((2 + cost d 1) * K * m) E := fun x ⟨p, l⟩ => by
  have z := (size_nonneg h E).trans top; have := cost_twist_constant_pos d 1
  have low := Real.self_le_rpow_of_le_one p.le l mem.2
  have thin : thinAt h x E ≤ (1 + cost d 1) * (m * (K * x ^ κ)) := by
    obtain small | large := le_total (K * x) 1
    · have k := le (K * x) ⟨by positivity, small⟩
      grw [mul_div_cancel_left₀ _ (by positivity), Real.mul_rpow (by positivity) p.le, Real.rpow_le_self_of_one_le one mem.2] at k
      exact k.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    refine thin_le_of (by positivity) fun s _ _ => ?_
    grw [loss_le_size nef (K := 1) (.of_abs nef (by rwa [abs_of_pos p])), top, ← low, ← large, mul_one]
  have rest : x * size h E ≤ m * (K * x ^ κ) := by grw [top, ← low, ← one]; linarith
  rw [Transport.gauge]; linarith

namespace IsSlim
variable (s : IsSlim h κ m E)
include s

theorem size : size h E ≤ m := by
  have := s 1 (by simp)
  simp only [Transport.gauge, one_mul, Real.one_rpow] at this
  linarith [show 0 ≤ thinAt h 1 E from thin_nonneg ..]

theorem nonneg : 0 ≤ m := (size_nonneg ..).trans s.size

theorem thin (l : x ∈ Set.Ioc 0 1) : thinAt h x E ≤ m * x ^ κ := (le_add_of_nonneg_right (mul_nonneg l.1.le (size_nonneg ..))).trans (s x l)

theorem mono (l : m ≤ c) : IsSlim h κ c E := fun x k => (s x k).trans (mul_le_mul_of_nonneg_right l (Real.rpow_nonneg k.1.le _))

theorem slower (l : c ≤ κ) : IsSlim h c m E := fun x k => (s x k).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge k.1 k.2 l) s.nonneg)

theorem thick (am : IsAmple (Y.all.rich H) h) (p : 0 < κ) : IsThick E := (isThick_iff am).2 <| squeeze_zero' (.of_forall fun _ => thin_nonneg ..)
  (eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun _ => s.thin)
  (((continuous_const.mul (Real.continuous_rpow_const p.le)).tendsto' 0 0 (by simp [p.ne'])).mono_left nhdsWithin_le_nhds)

theorem below (nef : h ∈ (Y.all.rich H).nef) (b : Below (Y.all.rich H) h c 1 F E) : IsSlim h κ (2 * c * m) F := fun x l => by
  have z := b.nonneg; have p := l.1; have := size_nonneg h E; have t : 0 ≤ thinAt h x E := thin_nonneg ..
  have thin : thinAt h x F ≤ c * Transport.gauge h x E := thin_le_of (mul_nonneg z (gauge_nonneg p.le)) fun y u mem => by
    grw [← one_mul (loss ..), b.loss y p.le l.2 (.refl ((Y.all.rich H).nef.smul_mem p.le nef)), loss_le_thin u mem]; rfl
  grw [Transport.gauge, thin, ← one_mul (Transport.size h F), b.size, mul_assoc, ← s x l, Transport.gauge]; nlinarith

theorem change (nef : h ∈ (Y.all.rich H).nef) (new : k ∈ (Y.all.rich H).nef) (mem : κ ∈ Set.Ioc 0 1) (one : 1 ≤ K) (dom : Dom (Y.all.rich H) (K • h) k) : IsSlim k κ (dominatedPolarisationConstCost d K * m) E := by
  have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d K; have := s.nonneg
  refine (isSlim_of (K := 2 * K) (m := cost d K * ((1 + cost d 1) * m)) new mem (by linarith) ?_ fun x ⟨p, l⟩ => ?_).mono (by rw [dominatedPolarisationConstCost_def]; linarith)
  · grw [size_le nef dom, s.size]; gcongr; exact le_mul_of_one_le_left this (by linarith)
  grw [thinAt, thin_le nef dom, thin_le_at nef (x := x / 2) ((dom.smul (x := x / (2 * K)) (by positivity)).congr (by rw [smul_smul]; field_simp) rfl) (by linarith),
    s.thin ⟨by positivity, by linarith⟩, Real.rpow_le_rpow (by positivity) (half_le_self p.le) mem.1.le]
  linarith

theorem within {F : Y'.Cx H} (nef : IsConvex h.1) (mem : κ ∈ Set.Ioc 0 1) (z : 0 ≤ c) (w : Within h c F E) : IsSlim h κ ((2 + cost d 1) * 2 * (c * m)) F :=
  isSlim_of (by exact nef) mem one_le_two (by grw [w.small, s.size]) fun x l => (w.thin x l).trans ((mul_le_mul_of_nonneg_left (s x l) z).trans (mul_assoc ..).ge)

end IsSlim

theorem Tamed.mono (b : Tamed X t D h κ B ε) (l : B ≤ K) (e : ε ≤ c) : Tamed X t D h κ K c := ⟨b.mem, ⟨b.nonneg.1.trans l, b.nonneg.2.trans e⟩, fun _ E _ f s => by
  have := s.nonneg; have := size_nonneg h E
  grw [b.le f s, l, e]⟩

theorem Tamed.more (b : Tamed X t D h κ B ε) (nef : IsConvex h.1) (l : IsConvex (k - h).1) : Tamed X t D k κ (cost d 1 * B) (dominatedPolarisationConstCost d 1 * ε) :=
  ⟨b.mem, ⟨mul_nonneg (cost_twist_constant_pos ..).le b.nonneg.1, mul_nonneg (dominatedPolarisationConstCost_pos d one_pos).le b.nonneg.2⟩, fun Y E m f s => by
    have dom : Dom (Y.all.rich H) k h := .of_nef (by exact nef) (by exact l)
    have := b.nonneg.1
    grw [b.le (f.of_subset fun _ => dom.trans) (s.change dom.nef (by exact nef) b.mem le_rfl dom.congr), size_le (K := 1) dom.nef dom.congr]; linarith⟩

end FormsAsCovers.Summit.Fibres.Polytope

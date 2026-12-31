import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.ClippedTests
import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.CuspFormWeights

namespace FormsAsCovers.Summit.Boundary
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space FormsAsCovers.Summit.Fibres Filter NumberField
open FormsAsCovers.Boundary.Good (IsRapid InTube)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (on)
open FormsAsCovers.Tube (view)

variable {P : Type} [Divisors P] {Z D D' H : P → ℝ} {d e : ℕ} [NeZero d] {a a' : ℝ} {Φ Ψ : Operator P}

variable (d Z H e D) in
def Clipped (Φ : Operator P) (a : ℝ) : Prop := ∀ᶠ T in theories P d, ∀ R ≥ (1 : ℝ), R • T.H - H ∈ T.Nef → ∀ ⦃c χ⦄, T.IsTest (T.LiesOn Z) c χ →
  ∃ s, T.IsTest (T.LiesOn Z) (a * (R ^ e * c)) s ∧ ∀ M, T.LiesOn Z M → T.LiesOn D M → Φ T χ M = s M

namespace Clipped

theorem mono (h : Clipped Z D H d e Φ a) (l : ∀ p, 0 < D' p → D' p ≤ D p) (le : a ≤ a') : Clipped Z D' H d e Φ a' :=
  Eventually.mono h fun _ h R one nef _ _ t => (h R one nef t).imp fun _ k =>
    ⟨k.1.of_le (by have := t.nonneg; gcongr), fun M x y => k.2 M x (y.mono l)⟩

theorem add (h : Clipped Z D H d e Φ a) (k : Clipped Z D H d e Ψ a') : Clipped Z D H d e (Φ + Ψ) (a + a') := by
  filter_upwards [h, k] with T h k R one nef c χ t
  obtain ⟨⟨s, x, y⟩, s', x', y'⟩ := And.intro (h R one nef t) (k R one nef t)
  exact ⟨s + s', add_mul a .. ▸ x.add x', fun M u v => congr($(y M u v) + $(y' M u v))⟩

theorem smul (h : Clipped Z D H d e Φ a) (r : ℝ) : Clipped Z D H d e (r • Φ) (|r| * a) :=
  Eventually.mono h fun _ h R one nef _ _ t => let ⟨s, x, y⟩ := h R one nef t; ⟨r • s, mul_assoc |r| .. ▸ x.smul r, fun M u v => congr(r * $(y M u v))⟩

end Clipped

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {pr : P → Pair n} {b : ℝ} {f : ℤ → Lattices n N → ℝ}

variable (d) in
theorem exists_clipped (h : IsSpecial Z N pr) (hb : 1 < b) (rapid : IsRapid b f) (short : ∀ j, ∃ σ, IsShort (f j) σ) :
    ∃ H, IsConvex H ∧ ∃ e, ∃ a ≥ (1 : ℝ), ∀ k : ℕ, ∃ C ≥ 0, ∀ j (J : ℕ), ∀ D ∈ (whole P).Div,
      (∀ p, 0 < Z p → InTube (view (pr p).chain 1) (b ^ j / b ^ J) (b ^ (-j) / b ^ J) → D p ≤ 0) →
        Clipped Z D H d e (fun T => test pr T (f j) Z) (C * a ^ j.natAbs / (b ^ J) ^ k) := by
  set K := h.charts
  obtain ⟨H', m, bounded⟩ := K.net_bounded
  obtain ⟨H, cH, eH⟩ := bounded.convex
  obtain ⟨e, E, hE, bound⟩ := Box.exists_isTest_test_eq K.net bounded (Infinity.True.Finite.const d 0)
  obtain ⟨a', ha', C', hC', decays⟩ := rapid.decays K hb e
  obtain ⟨a, ha, rapid⟩ := rapid
  refine ⟨H, cH, e, a * a', one_le_mul_of_one_le_of_one_le ha ha', fun k => ?_⟩
  obtain ⟨C, hC, rapid⟩ := rapid (2 * k)
  have := NeZero.pos n
  refine ⟨E * 2 ^ e * C * n ^ k * C', by positivity, fun j J D div misses => ?_⟩
  obtain ⟨σ, w⟩ := short j
  have meet := inf_div h.1.div div
  have x := w.rapid K
  have clip := bound (ε := C * a ^ j.natAbs * (n / b ^ J) ^ k) (h.fibre.admits K σ).choose_spec h.fibre.convexOn x (by positivity) (decays j)
    (by positivity) (on_div meet) fun i p pos q => by
      by_cases ne : f j (K.atlas.point i p) = 0
      · rw [ne, abs_zero]; positivity
      obtain ⟨x, -, e, r, hr, round, le⟩ := rapid j _ ne
      have high : b ^ J ≤ n * r := le_of_not_gt fun l => (lt_min_iff.1 pos).2.not_ge (misses p (lt_min_iff.1 pos).1 (zpow_neg b j ▸
        round.inTube (same_tube e.symm ((K.isChart i).stays q) ((K.isChart i).accurate q)).1 (zpow_pos (by positivity) j) (pow_pos (by positivity) J) l))
      grw [mul_pow, ← le, high]
      exact le_of_eq (by rw [div_mul_cancel_left₀ (by positivity), inv_pow]; field_simp; ring)
  filter_upwards [h.1.exists_inner ((eventually_inner_of_rich clip).and ((h.inner_test x.1 x.2).and (inner_mem (sup_div meet (zero_mem _))))) cH,
    eventually_theories_of_rich (eventually_inf h.1.div div)] with T inner inf R one nef c χ t
  obtain ⟨I, rfl, nef, clip, eq, mem⟩ := inner R (by positivity) nef
  obtain ⟨s, small, same⟩ := clip I.const (2 * R) c _ (by linarith) (eH ▸ nef) (I.isTest_iff.2 t)
  refine ⟨I.extend s, I.isTest_iff.1 ((I.extend_comp s).symm ▸ small.of_le (le_of_eq (by simp only [div_pow]; ring))), I.forall_iff.2 fun M k => ?_⟩
  replace k := inf _ (I.inside.mem M) k
  rw [← liesOn_sup_zero, ← I.inside.liesOn mem le_sup_right] at k
  rw [eq t, I.extend_apply]
  exact same M (I.liesOn M) (liesOn_sup_zero (T := I.T) ▸ k)

variable (d) in
theorem exists_bounded (h : IsSpecial Z N pr) {f : Lattices n N → ℝ} {σ} (w : IsShort f σ) :
    ∃ H, IsConvex H ∧ ∃ e a, Clipped Z Z H d e (fun T => test pr T f Z) a := by
  obtain ⟨H', m, bounded⟩ := h.charts.net_bounded
  obtain ⟨H, cH, eH⟩ := bounded.convex
  obtain ⟨e, E, bound⟩ := h.charts.net.exists_bound bounded (Infinity.True.Finite.const d 0)
  have x := w.rapid h.charts
  obtain ⟨K, decays⟩ := x.decays e
  refine ⟨H, cH, e, E * 2 ^ e * K, ?_⟩
  filter_upwards [h.1.exists_inner ((eventually_inner_of_rich (bound (h.fibre.admits _ σ).choose_spec h.fibre.convexOn x.1 x.2 decays)).and (h.inner_test x.1 x.2)) cH]
    with T inner R one nef c χ t
  obtain ⟨I, rfl, nef, bound, eq⟩ := inner R (by positivity) nef
  exact ⟨_, I.isTest_iff.1 ((show test pr I.S f Z χ ∘ I.ι = _ from funext (eq t)) ▸
    (bound I.const (2 * R) c _ (by linarith) (eH ▸ nef) (I.isTest_iff.2 t)).2.of_le (le_of_eq (by ring))), fun _ _ _ => rfl⟩

end FormsAsCovers.Summit.Boundary

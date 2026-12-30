import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedFlags.MarksAndTests
import Gln.GaussianModel.FiniteCovers.GenericPrime.Fibre.IndependentGenericPrimes
import Gln.GaussianModel.FiniteCovers.GenericPrime.CellTests.Defs

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Real Isolation
variable {L : Lin} [World L] {b : ℕ} {y z : L.SubspaceFlag} {ε η v : ℝ}

structure Mild (y : L.SubspaceFlag) : Prop where
  normal : IsNormal y
  norm : ‖y‖ ≤ 1

namespace Mild
variable (h : Mild y) (l : 100 ≤ b)
include h

theorem dist_bar (p : 0 < v) (n : v ≤ ‖y‖ ^ 2) (d : d2 z y ≤ ε) (t) : dist (bar b z t) (bar b y t) ≤ 3 * √(ε / v) := by
  rcases bar_step (α := L.Sub Unit) b t with e | e | ⟨s, e⟩ <;> rw [e, e]
  iterate 2 simp
  have i := inv_pos.2 p
  have := (h.1.smul v⁻¹).dist_step_le (by
    rw [Flag.norm_smul _ i.le, le_inv_mul_iff₀ p]; nlinarith [h.2, Flag.norm_nonneg y]) (v⁻¹ • z) (s * v⁻¹)
  rw [Flag.smul_apply _ i, Flag.smul_apply _ i, mul_div_cancel_right₀ _ i.ne', Flag.dist_smul _ _ i.le, ← div_eq_inv_mul, dist_comm, dist_comm y] at this
  refine this.trans ?_
  gcongr; exact (le_of_sq_le_sq (by simpa using dist_sq_le z y) (d2_nonneg ..)).trans d

include l

theorem d2_bar : d2 (bar b y) y ≤ toleranceBound b := h.1.d2_bar_le h.2 l

theorem norm_bar : ‖bar b y‖ ≤ 3 / 2 := by
  have := d2_triangle (bar b y) y 0
  simp only [d2_zero] at this; linarith [h.d2_bar l, h.2, tolerance_le_half (b := b) (by omega)]

theorem abs_pair_bar (z : L.SubspaceFlag) : |pair z (bar b y) - pair z y| ≤ ‖z‖ * toleranceBound b := by
  simp only [Flag.pair_comm z, mul_comm ‖z‖]
  exact (abs_pair_sub_le ..).trans (mul_le_mul_of_nonneg_right (h.d2_bar l) (Flag.norm_nonneg z))

theorem abs_pair (k : Mild z) : |pair (bar b y) (bar b z) - pair y z| ≤ 3 * toleranceBound b := by
  have p := tolerance_pos₂ (b := b) (by omega)
  refine (abs_sub_le _ (pair (bar b y) z) _).trans ?_
  have := h.abs_pair_bar l z
  simp only [Flag.pair_comm z] at this
  nlinarith [k.abs_pair_bar l (bar b y), h.norm_bar l, k.2]

theorem norm_sq_bar : ‖bar b y‖ ^ 2 ≤ ‖y‖ ^ 2 + 3 * toleranceBound b := by
  have := (abs_le.1 (h.abs_pair l h)).2
  simp only [pair_self] at this; linarith

theorem le_pair_ind (e : 0 ≤ ε) (s : ∀ t, -ε ≤ y.meanOn (z t)) (t) : -(ε + toleranceBound b) ≤ pair (ind (bar b z t)) (bar b y) := by
  have a : -ε ≤ y.meanOn (bar b z t) := by rcases bar_step (α := L.Sub Unit) b t with k | k | ⟨u, k⟩ <;> simp [k, e, h.1.mean, s]
  have n : ‖ind (bar b z t)‖ ≤ 1 := le_of_sq_le_sq (by simpa [← pair_self] using rk_le_one _) zero_le_one
  have := (abs_le.1 (h.abs_pair_bar l (ind (bar b z t)))).1
  rw [Flag.pair_comm _ y, pair_ind] at this; nlinarith [tolerance_pos₂ (b := b) (by omega)]

theorem le_pair (k : Mild z) (s : ∀ t, -ε ≤ y.meanOn (z t)) : -(2 * b * ε + 2 * toleranceBound b) ≤ pair (bar b z) (bar b y) := by
  have : NeZero (2 * b ^ 9) := ⟨by positivity⟩
  have a := Finset.le_expect Finset.univ_nonempty fun i _ => s (threshold b i)
  have := (abs_le.1 (h.abs_pair_bar l (bar b z))).1
  rw [Flag.pair_comm _ y, pair_bar y, h.1.mean] at this
  nlinarith [tolerance_pos₂ (b := b) (by omega), k.norm_bar l, b.cast_nonneg (α := ℝ)]

end Mild

variable [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {T : Cost.Target P} {S : Finset Nat.Primes} {c : Comb} {R ε₁ : ℝ}
  {𝓕 𝓕' 𝓣 : Z → ℕ → L.SubspaceFlag} {m m' : Mark P}

theorem Fitted.d2_sq_le {u F F'} {b : ℝ} (h : Fitted P S b η u y F) (k : Fitted P S b η u z F') (l : ∀ q ∈ S, d2 (F q) (F' q) ≤ ε) :
    d2 y z ^ 2 ≤ ε ^ 2 + 256 * b ^ 2 * η := by
  have e (y z : L.SubspaceFlag) : d2 y z ^ 2 = pair y y + pair z z - pair y z - pair y z := by simp only [pair_self, d2_sq]; ring
  have := avg_le (f := fun q => d2 (F q) (F' q) ^ 2) h.nonempty fun q m => pow_le_pow_left₀ (d2_nonneg ..) (l q m) 2
  simp only [e, avg_sub, avg_add] at this ⊢
  linarith [(abs_le.1 (h.abs_pair h)).2, (abs_le.1 (k.abs_pair k)).2, (abs_le.1 (h.abs_pair k)).1]

structure Negligible (b : ℕ) (y ε η : ℝ) : Prop where
  large : 100 ≤ b
  pos : 0 < η
  fits : 128 * b ^ 2 * η < toleranceBound b
  meets : 4 * b ^ 2 * η < ε
  norms : η < y / 2
  gates : 3 * √(η / (y / 2)) + 16 * η < ε

theorem Negligible.le_tol_of_negligible {y} (n : Negligible b y ε η) : 8 * b * η ≤ toleranceBound b ∧ η ≤ toleranceBound b ∧ 100 * toleranceBound b ≤ b * toleranceBound b := by
  have l : (100 : ℝ) ≤ b := mod_cast n.large
  have p := n.pos
  have : η ≤ b * η := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [n.fits, tolerance_pos₂ (b := b) (by linarith [n.large])]

theorem Carries.mono (h : Carries T S c R ε 𝓕 m) (l : ε ≤ η) : Carries T S c R η 𝓕 m :=
  ⟨fun z => (h.tidy z).imp fun _ t => t.mono le_rfl l, h.zero, fun i => (h.fitted i).mono l, fun i => (h.nearBoundedHeightCellFlag i).imp fun _ k => ⟨k.1.trans l, k.2⟩⟩

theorem Carries.isMark {y} (h : Carries T S c R ε 𝓕 m) (l : ε ≤ η) (n : Negligible c.b y ε₁ η) (g : ∀ z q, Mild (𝓕 z q)) : IsMark c R ε m := by
  have k := h.mono l
  have half := tolerance_le_half c.two_le
  refine ⟨fun z => (k.tidy z).elim fun _ t => t.bar_eq, fun z s => (k.tidy z).elim fun _ t => ⟨(t.2 s).bdl, by linarith [t.3 s, n.le_tol_of_negligible.2.1]⟩,
    fun p => (Comb.exists_of_profile p).elim fun i o => ((k.fitted o).abs_mean_le fun q _ => (g _ q).1.mean_bar _).trans n.le_tol_of_negligible.1, fun z => ?_, h.nearBoundedHeightCellFlag⟩
  by_cases p : c.profile z = 0
  · simp [h.zero p]
  obtain ⟨i, o⟩ := Comb.exists_of_profile p
  exact le_of_sq_le_sq (((k.fitted o).norm_sq_le fun q _ => pow_le_pow_left₀ (Flag.norm_nonneg _) ((g z q).norm_bar n.large) 2).trans
    (by linarith [n.fits])) zero_le_two

theorem isTest_of_families {x y h : ℝ} {S' U A B Γ u τ i} {p : Nat.Primes} {E : Finset Nat.Primes} (n : Negligible c.b y ε η) (hx : 0 ≤ x) (hh : 0 ≤ h)
    (f : Families η x y S' U A B Γ 𝓕 𝓕' 𝓣) (s : ∀ q ∈ S, q.1 ∈ S') (inU : ∀ z, c.profile z ≠ 0 → z ∈ U) (gates : ∀ γ ∈ Γ, γ ∈ P.Gate)
    (g : ∀ z q, Mild (𝓕 z q)) (g' : ∀ z q, Mild (𝓕' z q)) (gτ : ∀ z, ∀ q ∈ S, Mild (𝓣 z q)) (hm : Carries T S c R η 𝓕 m)
    (hm' : Carries T S c R η 𝓕' m') (t : Twists T S c.b 1 η (Z.pos ⁻¹' Ioo (c.ξ i + log p) (c.ξ i + log p + c.ℓ)) 𝓣 u τ)
    (cheap : P.IsTest (2 * c.b + 2) h (c.ξ i + log p) c.ℓ η fun z => onFibre P (2 * c.b + 2) (τ z))
    (quiet : ∀ q ∈ P.good, q ∉ E → ∀ θ z, IsConj (P.cls q) θ → c.profile z ≠ 0 → Z.pos (z * θ) - log p ∈ c.interval i → θ ∈ B) :
    IsTest c i p E {θ ∈ A | Z.pos θ = log p} h (c.b * toleranceBound c.b) ε x y m m' τ := by
  obtain ⟨l₁, l₂, l₃⟩ := n.le_tol_of_negligible
  obtain ⟨big, pos, l₄, l₅, l₆, l₇⟩ := n
  have light (z) := (t.tidy z).light le_rfl
  have mem {z} (o : Z.pos z ∈ c.interval i) := inU z (Comb.profile_ne o)
  have fit {z} (o : Z.pos z - log p ∈ c.interval i) := t.fitted z ⟨by linarith [o.1], by linarith [o.2]⟩
  have own {z θ} (o : Z.pos z ∈ c.interval i) (e : Z.pos θ = log p) := fit (z := z * θ) (by rwa [Z.pos_mul, e, add_sub_cancel_right])
  have lower {A F u u' z} (a : Fitted P S c.b η u A F) (k : Fitted P S c.b η u' (τ z) fun q => bar c.b (𝓣 z q))
      (l : ∀ q ∈ S, ∀ q' ∈ S, -(3 * toleranceBound c.b) ≤ pair (F q) (bar c.b (𝓣 z q'))) : ∃ κ ≥ -(c.b * toleranceBound c.b), Meets P A (τ z) κ ε := by
    obtain ⟨κ, me, d⟩ := a.meets k (light z)
    have := le_avg (f := fun q' => avg S fun q => pair (F q) (bar c.b (𝓣 z q'))) a.nonempty fun q' o => le_avg a.nonempty fun q m => l q m q' o
    exact ⟨κ, by linarith [(abs_le.1 d).1], me.mono l₅.le⟩
  refine ⟨t.stepwise, fun z => ((t.tidy z).mono le_rfl (by linarith [tolerance_le_half c.two_le])).light le_rfl, fun z => ?_, fun z => ?_, ?_, ?_,
    fun {z} o => ?_, fun {z} o θ a => ?_, fun {z} o θ a => ?_, fun z θ => (z ∈ T.H, z * θ ∈ T.H), fun z z₀ o o₀ θ a θ₀ a₀ e => ?_⟩
  · refine (em _).elim (fun o => ?_) fun o => t.zero z o ▸ by rw [mean_zero]; linarith
    have := (t.fitted z o).abs_mean_le fun q m => (gτ z q m).1.mean_bar _
    linarith [le_abs_self (τ z).mean]
  · refine (em _).elim (fun o => ?_) fun o => t.zero z o ▸ by rw [Flag.norm_zero]; linarith
    exact ((t.fitted z o).norm_sq_le (c := y + 4 * toleranceBound c.b) fun q m => by
      linarith [(gτ z q m).norm_sq_bar big, (abs_le.1 (f.norm_test z q (s q m))).2]).trans (by linarith)
  · have le : η ≤ ε := by linarith [sqrt_nonneg (η / (y / 2))]
    exact isTest_mono cheap hh le
  · rintro q good out θ z conj o probe k hk r
    have b := quiet q good out θ z conj o probe
    obtain ⟨j, oj⟩ := Comb.exists_of_profile o
    have one : (1 : ℝ) ≤ c.b := mod_cast (by omega : 1 ≤ c.b)
    rcases hk with rfl | rfl
    · exact lower ((hm.fitted oj).ind one r) (fit probe) fun q m q' m' => le_trans (by linarith)
        ((gτ _ q' m').le_pair_ind big pos.le (f.silent z (inU z o) θ b q (s q m) q' (s q' m')) r)
    · exact lower ((hm'.fitted oj).ind one r) (fit probe) fun q m q' m' => le_trans (by linarith)
        ((gτ _ q' m').le_pair_ind big pos.le (f.silent_next z (inU z o) θ (.inr b) q (s q m) q' (s q' m')) r)
  · refine ⟨((hm.fitted o).norm_sq_le (c := x + y + 4 * toleranceBound c.b) fun q m => ?_).trans (by linarith),
      ((hm'.fitted o).norm_sq_le (c := x + 4 * toleranceBound c.b) fun q m => ?_).trans (by linarith),
      le_trans (by linarith) ((hm.fitted o).le_pair (c := x - 4 * toleranceBound c.b) (hm'.fitted o) fun q m => ?_)⟩
    · linarith [(g z q).norm_sq_bar big, (abs_le.1 (f.norm_mark z (mem o) q (s q m))).2]
    · linarith [(g' z q).norm_sq_bar big, (abs_le.1 (f.norm_next z (mem o) q (s q m))).2]
    · linarith [(abs_le.1 ((g z q).abs_pair big (g' z q))).1, f.pair_next z (mem o) q (s q m)]
  · exact lower (hm'.fitted o) (own o a.2) fun q m q' m' => le_trans (by linarith)
      ((gτ _ q' m').le_pair big (g' z q) (f.silent_next z (mem o) θ (.inl a.1) q (s q m) q' (s q' m')))
  · obtain ⟨κ, me, d⟩ := (hm.fitted o).meets (own o a.2) (light _)
    have ne := (hm.fitted o).nonempty
    have := avg_le (c := 4 * toleranceBound c.b - y) (f := fun q' => avg S fun q => pair (bar c.b (𝓕 z q)) (bar c.b (𝓣 (z * θ) q'))) ne fun q' m' =>
      avg_le ne fun q m => by linarith [(abs_le.1 ((g z q).abs_pair big (gτ (z * θ) q' m'))).2, f.audible z (mem o) θ a.1 q (s q m) q' (s q' m')]
    exact ⟨κ, by linarith [(abs_le.1 d).2], me.mono l₅.le⟩
  · obtain ⟨γ, hγ, near⟩ := f.gates z (mem o) θ a.1 z₀ (mem o₀) θ₀ a₀.1
    obtain ⟨e, e'⟩ := Prod.mk.inj e
    have half : 0 < y / 2 := by linarith
    refine ⟨γ, gates γ hγ, fun r => ⟨((((hm.fitted o₀).agrees r).gate (gates γ hγ)).dist_le (e ▸ (hm.fitted o).agrees r) fun q m => ?_).trans l₇.le,
      ((((own o₀ a₀.2).agrees r).gate (gates γ hγ)).dist_le (e' ▸ (own o a.2).agrees r) fun q m => ?_).trans l₇.le⟩⟩
    all_goals rw [← Aut.smul_apply, bar, Aut.smul_comp]
    · exact (g z q).dist_bar half (by linarith [(abs_le.1 (f.norm_mark z (mem o) q (s q m))).1]) (near q (s q m)).1 r
    · exact (gτ _ q m).dist_bar half (by linarith [(abs_le.1 (f.norm_test (z * θ) q (s q m))).1]) (near q (s q m)).2 r

end FiniteCoverTheory.Generic

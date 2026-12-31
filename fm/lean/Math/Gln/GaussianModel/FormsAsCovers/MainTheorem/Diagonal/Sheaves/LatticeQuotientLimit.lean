import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.RegularLatticeLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.LatticeQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Seeds PartialClassEmbedding PartialClassEmbedding.Test
open LatticeTranslates (spanned_mono spanned_keeps IsPair moved)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P κ : Type} [Divisors P] {d : ℕ} {X : Model P d} {h : (convex P).Convex} {T : Test (X.self.all.axes h)} {n N K : ℕ} {δ θ t x : ℝ} {m m' η ζ : ℝ≥0} {g : κ → Deg h} {U : P → ℝ}
  {β : Set (X.self.Fn →ₒ X.self.Fn)}

local notation "𝐡" => Tests.Space.polar h

theorem MatrixSequenceModule.Full.even {A : MatrixSequenceModule X} {Z} (k : A.Full Z) : A.even.Full Z := fun c => by simpa only [map_ev] using! k (ev c)

theorem MatrixSequenceModule.TranslatesApproximateTest.even {A : MatrixSequenceModule X} {H Γ Γ' ℓ a} (k : A.TranslatesApproximateTest T H β K δ m η Γ ℓ a) (plain : T.IsPlain) (le : Γ ≤ Γ') : A.even.TranslatesApproximateTest T H β K δ m η Γ' ℓ a := fun g o =>
  (k g o).imp fun Z ⟨fits, full, into⟩ => ⟨by convert fits.move plain TestsBoundedBy.even using 1; exact RingHom.ext fun s => congrArg A.y (move_hom (raise.comp g) _ s),
    fun D => (full D).even, fun s m => by simpa only [← move_hom] using! (into (move TestsBoundedBy.even s) (smul_mem_sections₃ _ m)).trans (Submodule.comap_mono le)⟩

namespace Native
variable [NeZero d] {A : Native X} {Γ Z : Deg h → A.Sub}

variable (A) in
structure Quotient (T : Test (X.self.all.axes h)) (g : κ → Deg h) (N : ℕ) (δ : ℝ) (m η ζ : ℝ≥0) (Γ Z : Deg h → A.Sub) (x : ℝ) : Prop where
  tame : ∃ a, A.Tame T N δ m η Γ (x + a) ∧ A.Tame T N δ m η Z a
  le : Z ≤ Γ
  kills (j D) : Γ (D - g j) ≤ Z D
  size : ∀ n ∈ Finset.Icc 1 N, 𝔤 (Γ ((n : ℝ) • 𝐡)) (Z ((n : ℝ) • 𝐡)) ≤ ζ

def lengths (Z : Deg h → A.Sub) (n : ℕ) : ℝ≥0 := (𝔤 (Z ((n + 3 * d : ℝ) • 𝐡)) ⊥).toNNReal

irreducible_def latticeLimitConstantCost (d N K : ℕ) [NeZero d] : ℝ≥0 := next d K * (after d 2 K * after d 3 K + 1) + ((d + 2) ^ N + 1) + 1

theorem Tame.limit_translate_bound (k : A.Tame T N δ m η Z x) (L : A.Limit) (big : X.IsBig h) (keeps : ∀ D, L.Keeps (Z D)) (pos : 0 ≤ δ) (far : K + 3 * d ≤ N) {H D} {ρ : _ → P → P} {b : _ → ℝ} {e f : ℝ≥0}
    (error : e + ((d + 2) ^ N + 1) * η ≤ f) (room : ∀ g ∈ β, θ • H + (2 * d : ℝ) • h.1 ∘ ρ g ≤ D) (fits : ∀ g ∈ β, letI Λ := L.hull (Z (d • 𝐡))
      Fits T K θ m' e (moved g L.w) (fun D => Λ ((D.1 + (2 * d : ℝ) • h.1) ∘ ρ g)) (fun n => (𝔤 (Λ ((n + 2 * d : ℝ) • h.1)) ⊥).toNNReal) (b g)) :
    L.host.TranslatesApproximateTest T H β K θ m' f (L.hull (Z (d • 𝐡)) D) (lengths Z) b := fun g o => by
  rw [show L.host.y.comp (raise.comp g).toRingHom = moved g L.w from RingHom.ext fun _ => L.y_raise _]
  have w := (fits g o).weaken (le_self_add.trans error)
  refine ⟨_, ⟨w.1, w.2, fun n l => ?_, w.4, w.5, w.6⟩, fun _ c => spanned_keeps (by simpa using! wild_const c), fun s mem => ?_⟩
  · have fin := (Gauge.mono_left 𝔤 (Y := ⊥) (k.hull_le L big 0 (t := n + 2 * d) (lt_add_one _))).trans ((Gauge.closure_left ..).trans_le (L.gauge_bot _))
    rw [Submodule.coe_zero, sub_zero] at fin
    grw [lengths, ENNReal.coe_toNNReal_le_self, k.len_le L big keeps pos (by omega), ← ENNReal.coe_toNNReal (ne_top_of_le_ne_top (k.finite _) fin), (fits g o).large n l, ← error]
    exact le_of_eq (by push_cast; ring)
  · rw [L.y_raise]; exact spanned_keeps (mem_sections_iff_termwise.1 (sections_mono₂ (le_sub_iff_add_le.2 (by simpa using! room g o)) mem))

namespace Quotient
variable (q : A.Quotient T g N δ m η ζ Γ Z x) (L : A.Limit) (big : X.IsBig h)
include q

omit [NeZero d] in
theorem top : A.Quotient T g N δ m η ζ Γ Γ 0 := ⟨q.tame.elim fun _ k => ⟨_, (zero_add (x + _)).symm ▸ k.1, k.1⟩, le_rfl, fun j D => (q.kills j D).trans (q.le D), by simp⟩

omit [NeZero d] in
theorem shorten (up : 0 ≤ h.1) (le : K ≤ N) : A.Quotient T g K δ m η ζ Γ Z x :=
  ⟨q.tame.imp fun _ => .imp (·.shorten up le) (·.shorten up le), q.le, q.kills, fun n o => q.size n (Finset.Icc_subset_Icc_right le o)⟩

theorem keeps (k : ∀ D, L.Keeps (Γ D)) (D) : L.Keeps (Z D) := fun _ l => k D _ (l.trans (q.le D))

include big

theorem hull_short (pos : 0 < δ) (l : n + 3 * d ≤ N) :
    𝔤 (L.hull (Γ (d • 𝐡)) ((n + 2 * d : ℝ) • h.1)) (L.hull (Z (d • 𝐡)) ((n + 2 * d : ℝ) • h.1)) ≤ ↑(ζ + (η + ((d + 2) ^ N + 1) * η)) := by
  obtain ⟨a, u, v⟩ := q.tame
  have o : n + 3 * d ∈ Finset.Icc 1 N := Finset.mem_Icc.2 (by have := NeZero.pos d; omega)
  obtain ⟨i, j, k⟩ := And.intro (u.hull_le L big 0 (t := n + 2 * d) (θ := n + 3 * d + δ) (by linarith)) (And.intro (u.margin _ o) (q.size _ o))
  simp only [Submodule.coe_zero, sub_zero] at i; push_cast at j k
  refine (Gauge.mono_left _ i).trans ?_
  grw [Gauge.closure_left, Gauge.triangle _ _ (L.lim (Z ((n + 3 * d + δ) • 𝐡))), v.close L (Finset.mem_Icc.1 o).2, L.gauge,
    ← v.mono (a := (n + 3 * d : ℝ) • 𝐡) (c := (n + 3 * d + δ) • 𝐡) (smul_le_smul_of_nonneg_right (by linarith) big.nonneg), Gauge.triangle _ _ (Γ ((n + 3 * d : ℝ) • 𝐡)), j, k]
  exact le_of_eq (by push_cast; ring)

theorem hull_kills (pos : 0 < θ) (lt : θ < δ) (l : n + 3 * d ≤ N) :
    𝔤 (⨆ z ∈ Set.range (g · |>.1), L.hull (Γ (d • 𝐡)) ((n + 2 * d + θ) • h.1 - z)) (L.hull (Z (d • 𝐡)) ((n + 2 * d + θ) • h.1)) ≤ ↑(((d + 2) ^ N + 1) * η) := by
  obtain ⟨a, u, v⟩ := q.tame
  rw [iSup_range]
  refine (Gauge.mono_left _ (iSup_le fun j => (u.hull_le L big (g j) (t := n + 2 * d + θ) (θ := n + 3 * d + δ) (by linarith)).trans (Gauge.closure_mono _ (L.mono (q.kills j _))))).trans ?_
  rw [Gauge.closure_left]
  exact (v.close L l).trans' (Gauge.anti_right _ (spanned_mono (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right pos.le) big.nonneg)))

theorem exists_isPair (keeps : ∀ D, L.Keeps (Γ D)) (plain : T.IsPlain) (pos : 0 < θ) (lt : θ < δ) (small : 8 * d * θ ≤ 1) (thin : 8 * d * θ * m ≤ η) (bound : m ≤ m' * η)
    (far : after d 3 K + next d K + K + 3 * d + 2 ≤ N) : ∃ a : Bool → ℝ, a true - a false = x ∧ IsPair L.w T (.range (g · |>.1)) (2 * d) θ K m' (latticeLimitConstantCost d N K * η)
      (ζ + latticeLimitConstantCost d N K * η) (fun k => L.lim (cond k Γ Z (d • 𝐡))) a := by
  obtain ⟨a, u, v⟩ := q.tame
  have cost : η + ((d + 2) ^ N + 1) * η ≤ latticeLimitConstantCost d N K * η := (le_add_self (b := next d K * (after d 2 K * after d 3 K + 1) * η)).trans_eq (by rw [latticeLimitConstantCost_def]; ring)
  have one := le_self_add.trans cost
  have tame : ∀ k, A.Tame T N δ m η (cond k Γ Z) (cond k (x + a) a) := Bool.forall_bool.2 ⟨v, u⟩
  have error : next d K * (after d 2 K * (after d 3 K * η) + η) + ((d + 2) ^ N + 1) * η ≤ latticeLimitConstantCost d N K * η := (le_self_add (b := η)).trans_eq (by rw [latticeLimitConstantCost_def]; ring)
  refine ⟨(cond · (x + a) a), add_sub_cancel_right x a, L.mono (q.le _), fun k => ?_, fun k => ?_, fun {n} l => ?_, fun {n} l => ?_⟩
  · exact (tame k).margins (θ := 2 * θ) (K := K) (m' := m') (e := latticeLimitConstantCost d N K * η) L big (by positivity) (by linarith) (by omega) (bound.trans (mul_le_mul_right one _))
      (le_trans (by linarith) (NNReal.coe_le_coe.2 one))
  · exact ((tame k).has_hull (b := K) L big (k.rec (q.keeps L keeps) keeps) plain (pos.trans lt) (by omega)).mono le_rfl error
  · exact (q.hull_short (n := n) L big (pos.trans lt) (by omega)).trans (ENNReal.coe_le_coe.2 (add_le_add le_rfl cost))
  · exact (q.hull_kills (n := n) L big pos lt (by omega)).trans (ENNReal.coe_le_coe.2 (le_add_self.trans cost))

end Quotient

variable (Γ Z g U) in
def Limit.killed (L : A.Limit) (H E : Deg h) (a : ℝ × ℝ) : L.host.Sub := L.fat Z H E 0 U a ⊔ ⨆ j, L.fat Γ H E (g j) U a

theorem Limit.killed_le (L : A.Limit) (big : X.IsBig h) (k : A.Lattice Γ) (up : ∀ j, 0 ≤ (g j).1) {H E : Deg h} {j s a} (mem : s ∈ secs X (t • E.1 - g j)) :
    L.killed g U Γ Γ H E a ≤ (L.killed g U Γ Z H E ((0, t) + a)).comap (L.w (termwise X s)) := by
  have key (z : Deg h) (p : 0 ≤ z.1) : L.fat Γ H E z U a ≤ (L.fat Γ H E (g j) U ((0, t) + a)).comap (L.w (termwise X s)) := by
    have deg (D : P → ℝ) : termwise X s ∈ X.self.wideSec ((0 + a.1) • H.1 + (t + a.2) • E.1 + (D - g j) - (a.1 • H.1 + a.2 • E.1 + (D - z))) :=
      mem_sections_iff_termwise.1 (sections_mono₂ ((le_add_of_nonneg_right p).trans_eq (by module)) mem)
    exact sup_le (fun v o => Submodule.mem_sup_left ((IsAction.keeps _).1 ((L.isLimit k).keeps_wide big) _ (by exact deg _) v o))
      fun v o => Submodule.mem_sup_right (spanned_keeps (deg _) o)
  exact (sup_le (key 0 le_rfl) (iSup_le fun j => key _ (up j))).trans (Submodule.comap_mono (le_sup_of_le_right (le_iSup_of_le j le_rfl)))

theorem Quotient.gap [Fintype κ] {H E : Deg h} (q : A.Quotient T g N δ m η ζ Γ Z x) (L : A.Limit) (big : X.IsBig h) (eq : H + E = 𝐡) (cv : IsConvex H.1 ∧ IsConvex E.1)
    (up : 0 ≤ H.1 ∧ 0 ≤ E.1) (under : ∀ j, IsConvex (E - g j).1 ∧ 0 ≤ (g j).1 ∧ (g j).1 ≤ E.1) (pos : 0 < θ) (small : 4 * d * θ ≤ 1) (thin : (Fintype.card κ + 1) * (4 * d * θ * m) ≤ η)
    (le : (2 * d : ℝ) • H.1 ≤ U) (shrinks : Shrinks X U ((2 * d + θ) • H.1) (θ / N)) (one : δ ≤ 1) (far : n + 3 * d + 1 ≤ N) (mem : t ∈ Set.Ico 0 (n + δ)) :
    𝔤 (L.killed g U Γ Z H E (t, t)) (L.lim (Z ((n + 3 * d : ℝ) • 𝐡))) ≤ ↑(η + η) := by
  obtain ⟨a, u, v⟩ := q.tame
  have top : n + 3 * d + δ ≤ N := by grw [one]; exact mod_cast far
  have lt : t + 3 * d < n + 3 * d + δ := by linarith [mem.2]
  rw [ENNReal.coe_add]
  refine (Gauge.triangle _ _ (L.lim (Z ((n + 3 * d + δ) • 𝐡))) _).trans (add_le_add ?_
    ((L.gauge ..).trans (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using! v.margin (n + 3 * d) (Finset.mem_Icc.2 (by have := NeZero.pos d; omega)))))
  have first := v.enlargement_small (g := 0) L big eq ⟨cv.1, cv.2, by simpa using cv.2⟩ ⟨up.1, le_rfl, up.2⟩ pos small le shrinks mem.1 lt top
  rw [sub_zero] at first
  grw [Limit.killed, Gauge.sup_le_add, Gauge.iSup_le_sum, first, Finset.sum_le_sum fun j _ => (Gauge.anti_right _ (L.mono (q.kills j _))).trans
    (u.enlargement_small L big eq ⟨cv.1, cv.2, (under j).1⟩ ⟨up.1, (under j).2⟩ pos small le shrinks mem.1 lt top)]
  rw [Finset.sum_const, ← succ_nsmul', ← ENNReal.ofReal_nsmul]; exact ENNReal.ofReal_le_of_le_toReal (by simpa using thin)

end Native

end FormsAsCovers.Summit.Diagonal

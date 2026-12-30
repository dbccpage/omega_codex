import Gln.GaussianModel.Arakelov.GradedModules.Index
import Gln.GaussianModel.Arakelov.GradedModules.HereditaryClosures

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod Arakelov.Graded.Axes Filter Topology
open GaussianVarieties (Qbar)
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal NNReal

section
variable {G A Λ ι : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r w : ℕ} {x : 𝒜.Axes r} {μ : Gauge Λ} {𝒦 : Set (𝒜.Mod Λ)} {T : 𝒜.Mod Λ} {a e : G}

@[simps] def toCentral (s : Subring.center A) (h : s.1 ∈ 𝒜.deg e) : 𝒜.Central := ⟨e, s, h, (Subring.mem_center_iff.1 s.2 · |>.symm)⟩

theorem exists_killed (k : Stable 𝒦) (t : T ∈ x.torsion μ 𝒦 w) (s : ι → 𝒜.Central) (h : ∀ j, ∀ a ∈ x.ball (w + r + 1), ∀ z, T.act (a - (s j).deg) a (s j).val z = 0) :
    ∃ S ∈ x.torsion μ 𝒦 w, (∀ j, S.Kills .univ (s j).deg (s j).val) ∧ ∀ a ∈ x.ball w, S.length μ a = T.length μ a := by
  obtain ⟨I, e⟩ : ∃ I : T.Sub, ∀ a, I a = ⨆ j, (times T (s j) a).range := ⟨⨆ j, (times T (s j)).range, by simp⟩
  have bij (a i) : Bijective (I.proj a) := ⟨LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans ((e a).trans (iSup_eq_bot.2 fun j =>
    (range_times (sub_add_cancel ..)).trans (LinearMap.range_eq_bot.2 (LinearMap.ext (h j a i)))))), Submodule.mkQ_surjective _⟩
  have eq (a) (i : a ∈ x.ball w) : I.quot.length μ a = T.length μ a := (μ.congr (.ofBijective _ (bij a (widen i)))).symm
  exact ⟨I.quot, ⟨k.quotient t.1 I, (Regular.congr _ fun _ i V => have := card_le V; bij _ (move i #V)).1 t.2.1, fun a i => (eq a i).trans_ne (t.2.2 a i)⟩,
    fun j a _ b q => Quot.ind fun z => (Submodule.Quotient.mk_eq_zero _).2 ((e b).ge (Submodule.mem_iSup_of_mem j ((range_times q).ge ⟨z, rfl⟩))), eq⟩
end

variable (R : Type) [Ring R] [Algebra Qbar R] [Theta.Multipliers R] (r w : ℕ)

theorem supports : ∃ (n : ℕ) (C : ℝ≥0) (κ : Fin (r + 1) → ℝ), ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (x : 𝒜.Axes r)
    (ρ : x.Room R) (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) {J : ℕ} (s : Fin J → Subring.center A) (D : Fin J → G), x.IsRegular → ρ.Closed 𝒦 →
    (∀ j, (s j).1 ∈ 𝒜.deg (D j) ∧ ρ.copy (s j) = s j) → x.Narrow D → ∀ T ∈ x.torsion μ 𝒦 n, ∃ S : Option (Fin J) → 𝒜.Mod Λ,
    (∀ j, S j ∈ x.torsion μ 𝒦 (w + r)) ∧ (∀ j, (S (some j)).Kills .univ (D j) (s j)) ∧
    (∀ a ∈ x.ball w, T.len μ a = ∑ i, κ i * ∑ j, (S j).len μ (a + i.1 • x.unit)) ∧
    ∀ a ∈ x.ball (w + r), ∑ j, (S j).length μ a ≤ C * T.size μ (x.near n {a}) ∧
      (S none).length μ a ≤ C * ⨆ b ∈ x.near n {a}, μ (T.act (b - ∑ j, D j) b (∏ j, s j).1).range ⊥ := by
  obtain ⟨c, ends⟩ := Theta.exists_ends R r
  obtain ⟨k, N, chain⟩ := exists_chain r c (w + r + r + 1)
  obtain ⟨K, lin, ends⟩ := ends N
  obtain ⟨κ, n, _, product⟩ := exists_product lin (N + w + r + k)
  refine ⟨n, (r + 1) * card (K.cx.V 1), κ, fun {G A Λ _ _ _ 𝒜} x ρ μ 𝒦 J s D reg closed mem ⟨e, cone, sum⟩ T t => ?_⟩
  obtain ⟨H, her⟩ := ends x ρ reg
  obtain ⟨reg, len⟩ := product H t.2.1
  replace len := len μ t.2.2
  obtain ⟨M, anti, reg, all⟩ := chain (fun j => if h : j < J then central H (toCentral _ (mem ⟨j, h⟩).1) else 1) (fun j => if h : j < J then e ⟨j, h⟩ else 0) J
    (hereditary her) (reg.mono window_mono) (fun j => by split; exacts [cone _, by simp]) (by simpa [sum_range] using sum)
  have st := closed.stable.back (H := H)
  have fin {a} (i : a ∈ x.ball (w + r)) (I J : Submodule Λ (H.mod T a)) : μ I J ≠ ⊤ := ne_top_of_le_ne_top (len a (widen i)).1 (μ.mono le_top bot_le)
  choose S tor kills eq using fun j : Fin J => exists_killed (x := x) (μ := μ) (w := w + r) (T := back H ((M j).layer (M (j + 1)))) closed.stable
    ⟨st.quotient (st.mod (mem_back closed t.1) _) _, regular_back (((reg _).layer (reg _) (anti (by simp))).mono (window_mono (x := H.axes))),
      fun a i => (Sub.length_layer μ (M j) _).trans_ne (fin i _ _)⟩ (fun _ : Unit => toCentral _ (mem j).1) fun _ a i => Quot.ind fun z => by
      rw [back_act (toCentral _ (mem j).1).maps]; exact (Submodule.Quotient.mk_eq_zero _).2 (by
        have := (all a i).2.1 j j.2; rw [dite_eq_left j.2] at this; exact this ⟨z.1, z.2, rfl⟩)
  let S' (j : Option (Fin J)) := j.elim (back H (M J).mod) S
  replace tor : ∀ j, S' j ∈ x.torsion μ 𝒦 (w + r) := Option.rec ⟨st.mod (mem_back closed t.1) _, regular_back ((reg _).mono (window_mono (x := H.axes))),
    fun a i => (Sub.length_mod μ (M J)).trans_ne (fin i _ _)⟩ tor
  have total (a) (i : a ∈ x.ball (w + r)) : ∑ j, (S' j).length μ a = (H.mod T).length μ a := by
    rw [Fintype.sum_option, Mod.length.eq_1 (H.mod T), ← (all a (widen (x := x) i)).1, ← μ.add_of_le (anti J.zero_le a) bot_le, ← μ.sum_chain (X := (M · a)) fun _ _ l => anti l a,
      sum_range, add_comm]
    exact congrArg₂ _ (sum_congr rfl fun j _ => (eq j a i).trans (Sub.length_layer μ (M j) _)) (Sub.length_mod μ (M J))
  refine ⟨S', tor, (kills · ()), fun a i => (len a (widen i)).2.trans (sum_congr rfl fun j _ => congrArg _ ?_), fun a i => ?_⟩
  · exact (congrArg _ (total _ (move i j)).symm).trans (ENNReal.toReal_sum fun _ _ => (tor _).2.2 _ (move i j))
  push_cast; rw [total a i, mul_assoc, mul_assoc]
  refine ⟨le_mul_of_one_le_of_le le_add_self ((length_le μ).trans (mul_le_mul_right (length_le_size μ (mem_near (Set.mem_singleton a) _ rfl)) _)),
    (Sub.length_mod μ (M J)).trans_le (((all a (widen (x := x) i)).2.2 μ).trans (mul_le_mul_right ?_ _))⟩
  have m (t) := prod_mem (t := t) fun j _ => (mem j).1
  have prod (t) : ∏ j ∈ t, central H (toCentral _ (mem j).1) = central H (toCentral _ (m t)) := by
    induction t using Finset.cons_induction with
    | empty => ext <;> simp
    | cons j t n ih => rw [prod_cons, ih]; ext <;> simp [-cons_eq_insert]
  rw [show ∏ j ∈ range J, _ = central H (toCentral _ (m univ)) by simpa [prod_range] using prod univ, range_times (sub_add_cancel ..)]
  refine (rank_le μ (toCentral _ (m univ)).maps).trans (mul_le_mul_right (le_iSup₂_of_le (a + k • x.unit + K.tw 1 • x.unit)
    (mem_near (Set.mem_singleton a) (k + K.tw 1) (by module)) (congrArg₂ (rank · _ T μ ·) (sub_add_eq_add_sub ..) ?_).le) _)
  exact prod_induction s (fun f => ρ.copy f = f) (by simp +contextual) (by simp) fun j _ => (mem j).2

theorem pieces : ∃ (n : ℕ) (C : ℝ≥0) (κ : Fin (r + 1) → ℝ), ∀ {G A Λ ι : Type} [AddCommGroup G] [Ring A] [Ring Λ] [Fintype ι] {𝒜 : Graded G A}
    (x : 𝒜.Axes r) (ρ : x.Room R) (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) (s : ι → Subring.center A) (D : ι → G), x.IsRegular → ρ.Closed 𝒦 →
    (∀ j, (s j).1 ∈ 𝒜.deg (D j) ∧ ρ.copy (s j) = s j ∧ D j ∈ x.ball w) → ∀ {S T : 𝒜.Mod Λ} (φ : S.Hom T),
    S ∈ x.torsion μ 𝒦 n → T ∈ x.torsion μ 𝒦 n → ∃ P ∈ x.torsion μ 𝒦 (w + r), ∃ Q ∈ x.torsion μ 𝒦 (w + r),
    (∀ j, P.Kills .univ (D j) (s j) ∧ Q.Kills .univ (D j) (s j)) ∧ ∀ a ∈ x.ball w,
    ‖T.len μ a - S.len μ a - ∑ i, κ i * (Q.len μ (a + i.1 • x.unit) - P.len μ (a + i.1 • x.unit))‖ₑ ≤ C * ∑ j, ⨆ b ∈ x.near n {a},
      μ ((φ (b - D j)).ker.map (S.act _ b (s j))) ⊥ + μ (T.act (b - D j) b (s j)).range (φ b).range := by
  obtain ⟨c, ends⟩ := Theta.exists_ends R r
  obtain ⟨k, n₁, killing⟩ := exists_killing r c (w + r + r + 1)
  obtain ⟨n₂, C, two⟩ := exists_two r c (n₁ + w + r)
  obtain ⟨K, lin, ends⟩ := ends (n₁ + n₂)
  obtain ⟨κ, n, _, product⟩ := exists_product lin (n₂ + w + r + k)
  refine ⟨n, (∑ i, ‖κ i‖₊) * ((r + 1) * (C * (card (K.cx.V 1) + card (K.cx.V 2)))), κ, fun {G A Λ ι _ _ _ _ 𝒜} x ρ μ 𝒦 s D reg closed mem S T φ t₁ t₂ => ?_⟩
  obtain ⟨H, her⟩ := ends x ρ reg
  obtain ⟨r₁, l₁⟩ := product H t₁.2.1; replace l₁ := l₁ μ t₁.2.2
  obtain ⟨r₂, l₂⟩ := product H t₂.2.1; replace l₂ := l₂ μ t₂.2.2
  obtain ⟨P, Q, eq, all⟩ := two (H.hom φ) (hereditary her) (r₁.mono window_mono) (r₂.mono window_mono)
  have st := closed.stable.back (H := H)
  have key (X) (m : X ∈ [P, Q]) : ∃ Y ∈ x.torsion μ 𝒦 (w + r), (∀ j, Y.Kills .univ (D j) (s j)) ∧ ∀ a ∈ x.ball w, ∀ i : Fin (r + 1), X.length μ (a + i.1 • x.unit) ≠ ⊤ ∧
      ∃ v, X.length μ (a + i.1 • x.unit) = v + Y.length μ (a + i.1 • x.unit) ∧ v ≤ (r + 1) * ∑ j, C * ((card (K.cx.V 1) + card (K.cx.V 2)) * ⨆ b ∈ x.near n {a},
        μ ((φ (b - D j)).ker.map (S.act _ b (s j))) ⊥ + μ (T.act (b - D j) b (s j)).range (φ b).range) := by
    obtain ⟨reg, cl, bound⟩ := all X m
    have fin (a) (i : a ∈ x.ball (w + r)) : X.length μ a ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (iSup_ne_top fun b j => ?_)) (le_of_eq_of_le (by rw [sub_zero, rank_one]) (bound μ a 0 1))
      have j : b ∈ x.ball (n₂ + w + r + k) := near_subset (Set.singleton_subset_iff.2 i) (by omega) j
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(l₁ b j).1, (l₂ b j).1⟩) (add_le_add (μ.mono_left le_top) (μ.mono le_top bot_le))
    obtain ⟨M, u, h⟩ := killing (central H <| toCentral _ <| mem · |>.1) (hereditary her) (reg.mono window_mono) fun j => widen (x := x) (mem j).2.2
    obtain ⟨Y, tor, kills, eq⟩ := exists_killed (x := x) (μ := μ) (w := w + r) (T := back H M.quot) closed.stable
      ⟨st.quotient (cl _ st (mem_back closed t₁.1) (mem_back closed t₂.1)) _, regular_back ((u.mono (window_mono (x := H.axes))).quot (reg.mono window_mono)),
        fun a i => (ENNReal.add_ne_top.1 (((M.short a).length μ).symm.trans_ne (fin a i))).2⟩ (toCentral _ <| mem · |>.1) fun j a i => Quot.ind fun z => by
        rw [back_act (toCentral _ (mem j).1).maps]; exact (Submodule.Quotient.mk_eq_zero _).2 ((h a i).1 j ⟨z, rfl⟩)
    refine ⟨Y, tor, kills, fun a m i => ⟨fin _ (move m i), _, ((M.short _).length μ).trans (congrArg _ (eq _ (move m i)).symm),
      (M.length_mod μ).trans_le (((h _ (move (x := x) m i)).2 μ).trans (mul_le_mul_right (sum_le_sum fun j _ => (bound ..).trans (mul_le_mul_right (iSup₂_le ?_) _)) _))⟩⟩
    intro b o
    replace o : b ∈ x.near (r + k + n₂) {a} := near_near (x := x) (m := r + k) (Set.singleton_subset_iff.2 (mem_near (Set.mem_singleton a) (i + k) (by simp; module))) le_rfl o
    have d : (s j).1 ∈ 𝒜.deg (b - (b - D j)) := cast (mem j).1
    rw [add_mul]
    refine add_le_add ((map_act_le μ d (J := (φ _).ker) fun z e => congrFun (congrArg (entries H T _) e)).trans (mul_le_mul_right ?_ _))
      ((generate_le μ (T.act (b - D j + K.tw 2 • x.unit) _ (ρ.copy (s j))).range (φ _).range ?_ fun y k => ?_).trans (mul_le_mul_right ?_ _))
    · rw [(mem j).2.1, sub_add_eq_add_sub]
      exact le_iSup₂_of_le _ (near_near (n := (K.tw 1).natAbs) le_rfl (by omega) (mem_near o (K.tw 1) rfl)) le_self_add
    · rintro _ ⟨z, rfl⟩; obtain ⟨z, rfl⟩ := generate_surjective z; exact ⟨_, fun i => ⟨z i, rfl⟩, (act_generate d z).symm⟩
    · choose z e using k; exact ⟨_, (hom_generate φ z).trans (congrArg _ (funext e))⟩
    · rw [(mem j).2.1, sub_add_eq_add_sub]
      exact le_iSup₂_of_le _ (near_near (n := (K.tw 2).natAbs) le_rfl (by omega) (mem_near o (K.tw 2) rfl)) le_add_self
  obtain ⟨P', p, kp, hp⟩ := key P (by simp)
  obtain ⟨Q', q, kq, hq⟩ := key Q (by simp)
  refine ⟨P', p, Q', q, fun j => ⟨kp j, kq j⟩, fun a m => ?_⟩
  rw [(l₁ a (widen m)).2, (l₂ a (widen m)).2, ENNReal.coe_mul, mul_assoc]
  simp only [← sum_sub_distrib, ← mul_sub]
  refine enorm_sum_mul fun i _ => ?_
  obtain ⟨f, u, e, b⟩ := hp a m i
  obtain ⟨f', v, e', b'⟩ := hq a m i
  refine le_of_eq_of_le (congrArg _ ?_) ((enorm_sub_toReal b' b).trans_eq (by simp only [← mul_sum]; push_cast; ring))
  have o : a + i.1 • x.unit ∈ x.ball (w + r) := move m i
  have : (H.mod T).length μ (a + i.1 • x.unit) + P.length μ (a + i.1 • x.unit) = (H.mod S).length μ (a + i.1 • x.unit) + Q.length μ (a + i.1 • x.unit) := by
    rw [Mod.length.eq_1 (H.mod T), Mod.length.eq_1 (H.mod S), ← μ.range_add_ker (H.hom φ _), ← μ.add_of_le (le_top (a := (H.hom φ _).range)) bot_le, add_right_comm, eq μ _ (widen (x := x) o)]; ring
  replace this := congrArg ENNReal.toReal this
  rw [ENNReal.toReal_add (l₂ _ (widen o)).1 f, ENNReal.toReal_add (l₁ _ (widen o)).1 f'] at this
  rw [e, ENNReal.add_ne_top] at f; rw [e', ENNReal.add_ne_top] at f'
  rw [e, e', ENNReal.toReal_add f.1 f.2, ENNReal.toReal_add f'.1 f'.2] at this
  simp only [len]; linear_combination this

theorem count_le : ∃ (n : ℕ) (C : ℝ≥0), ∀ {G A Λ ι : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (x : 𝒜.Axes r)
    (ρ : x.Room R) (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) {J : ℕ} (s : Fin J → Subring.center A) (D : Fin J → G) (c : G →₀ ℝ) (grid : Finset ι) (g : ι → G) (α : ℝ≥0∞),
    x.IsRegular → ρ.Closed 𝒦 → (∀ j, (s j).1 ∈ 𝒜.deg (D j) ∧ ρ.copy (s j) = s j) → x.Narrow D → ↑c.support ⊆ x.ball w → (∀ a ∈ grid, g a ∈ x.ball w) →
    (∀ j, ∀ S ∈ x.torsion μ 𝒦 w, S.Kills .univ (D j) (s j) → ‖S.count μ c 0‖ₑ ≤ α * ∑ a ∈ grid, S.length μ (g a)) → ∀ T ∈ x.torsion μ 𝒦 n,
    ‖T.count μ c 0‖ₑ ≤ C * (α * ∑ a ∈ grid, T.size μ (x.near n {g a}) + ∑ a ∈ c.support, ‖c a‖ₑ * ⨆ b ∈ x.near n {a}, rank (b - ∑ j, D j) b T μ (∏ j, s j).1) := by
  obtain ⟨n, C, κ, h⟩ := supports R r w
  refine ⟨r + n, (∑ i, ‖κ i‖₊) * C, fun {G A Λ ι _ _ _ 𝒜} x ρ μ 𝒦 J s D c grid g α reg closed mem narrow supp ball hyp T t => ?_⟩
  obtain ⟨S, tor, kills, len, le⟩ := h x ρ μ 𝒦 s D reg closed mem narrow T ⟨t.1, t.2.1.mono window_mono, fun a i => t.2.2 a (widen i)⟩
  have : T.count μ c 0 = ∑ i, κ i * ∑ j, ((S j).twist (i.1 • x.unit)).count μ c 0 := by
    simp only [mul_sum] at len ⊢
    rw [sum_comm]; simp only [← sum_twists]; rw [sum_comm]
    exact sum_congr rfl fun a i => by rw [← mul_sum, sum_comm, ← len a (supp i)]; simp
  rw [this, ENNReal.coe_mul, mul_assoc]
  refine enorm_sum_mul fun i _ => ?_
  have sub (a) : x.near n {i.1 • x.unit + a} ⊆ x.near (r + n) {a} := near_near (m := r) (Set.singleton_subset_iff.2 (mem_near (Set.mem_singleton a) i (by module)))
  rw [Fintype.sum_option, add_comm, mul_add, mul_left_comm, mul_sum, mul_sum c.support]
  refine enorm_add_le_of_le ((enorm_sum_le_of_le _ fun j _ => hyp j _ (twist_mem closed.stable (tor _) i) fun a _ b e => kills j _ trivial _ (by rw [← e, add_assoc])).trans ?_)
    (enorm_sum_le_of_le _ fun a m => ?_)
  · rw [← mul_sum, sum_comm]
    exact mul_le_mul_right (sum_le_sum fun a m => le_trans (by rw [Fintype.sum_option]; exact le_add_self)
      ((le _ (move (ball a m) i (by module))).1.trans (mul_le_mul_right (size_mono μ (sub _)) _))) _
  · rw [enorm_mul, mul_left_comm, zero_add, Real.enorm_of_nonneg (len_nonneg μ)]
    exact mul_le_mul_right (ENNReal.ofReal_toReal_le.trans ((le _ (move (supp m) i (by module))).2.trans (mul_le_mul_right (biSup_mono (sub a)) _))) _

theorem count_le_of_tendsto : ∃ (n : ℕ) (C : ℝ≥0), ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (x : 𝒜.Axes r)
    (ρ : x.Room R) (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) {J : ℕ} (s : Fin J → Subring.center A) (D : Fin J → G) (c : G →₀ ℝ) (grid : Finset G) (α : ℝ≥0),
    x.IsRegular → ρ.Closed 𝒦 → (∀ j, (s j).1 ∈ 𝒜.deg (D j) ∧ ρ.copy (s j) = s j) → x.Narrow D → ∑ j, D j = 0 → ↑c.support ⊆ x.ball w → ↑grid ⊆ x.ball w →
    (∀ j, ∀ S ∈ x.torsion μ 𝒦 w, S.Kills .univ (D j) (s j) → ‖S.count μ c 0‖ₑ ≤ α * ∑ a ∈ grid, S.length μ a) →
    ∀ T ∈ x.torsion μ 𝒦 n, (∀ a ∈ x.ball n, Tendsto (fun k : ℕ => μ (T.act a a ((∏ j, s j).1 ^ k)).range ⊥) atTop (𝓝 0)) →
      ‖T.count μ c 0‖ₑ ≤ C * α * ∑ a ∈ grid, T.size μ (x.near n {a}) := by
  obtain ⟨m, B, inner⟩ := count_le R r w
  obtain ⟨n, C, outer⟩ := count_le R r (w + m)
  refine ⟨w + m + n, C * B * #(Icc (-m : ℤ) m), fun {G A Λ _ _ _ 𝒜} x ρ μ 𝒦 J s D c grid α reg closed mem narrow zero supp ball hyp T t lim => ?_⟩
  have mono {T m n} (t : T ∈ x.torsion μ 𝒦 n) (l : m ≤ n) : T ∈ x.torsion μ 𝒦 m := ⟨t.1, t.2.1.mono window_mono, fun a i => t.2.2 a (widen i)⟩
  have key (k) := outer x ρ μ 𝒦 (fun _ : Fin k => ∏ j, s j) 0 c (grid ×ˢ Icc (-m : ℤ) m) (fun p => p.1 + p.2 • x.unit) (B * α) reg closed
    (fun _ => ⟨cast (prod_mem fun j _ => (mem j).1) zero, prod_induction s (fun f => ρ.copy f = f) (by simp +contextual) (by simp) fun j _ => (mem j).2⟩)
    ⟨0, by simp [x.unit_mem]⟩ (supp.trans window_mono) (fun p i => have ⟨i, j⟩ := mem_product.1 i; have := mem_Icc.1 j; move (ball i) p.2) (fun _ S t kills => by
      have this (b) : rank (b - ∑ j, D j) b S μ (∏ j, s j).1 = 0 := μ.eq_zero fun _ ⟨z, e⟩ => e ▸ kills _ trivial b (by simp [zero]) z
      refine (inner x ρ μ 𝒦 s D c grid id α reg closed mem narrow supp ball hyp S (mono t (by omega))).trans ?_
      simp only [this, ENNReal.iSup_zero, mul_zero, sum_const_zero, add_zero, mul_assoc, sum_product]
      gcongr; exact iSup_le_sum) T (mono t (by omega))
  simp only [Pi.zero_apply, sum_const_zero, sub_zero, prod_const, card_fin] at key
  refine (ge_of_tendsto' (x := atTop) (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (tendsto_finsetSum _ fun a i => ENNReal.Tendsto.const_mul (b := 0) ?_ (.inr enorm_ne_top)))
    (.inr ENNReal.coe_ne_top)) key).trans ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ bot_le fun _ => iSup_le_sum
    exact sum_const_zero (M := ℝ≥0∞) (s := Icc (-n : ℤ) n) ▸ tendsto_finsetSum _ fun j k => have := mem_Icc.1 k; lim _ (move (supp i) j)
  simp only [mul_zero, sum_const_zero, add_zero, sum_product]
  grw [sum_le_sum fun a _ => sum_le_card_nsmul (Icc (-m : ℤ) m) _ (T.size μ (x.near (w + m + n) {a})) fun j k =>
    size_mono μ (near_near (m := m) (n := n) (Set.singleton_subset_iff.2 (mem_near (Set.mem_singleton a) j rfl (mem_Icc.1 k))))]
  simp only [nsmul_eq_mul, ← mul_sum]; push_cast; exact Eq.le (by ring)

end Arakelov.Layers.Inner

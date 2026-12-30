import Gln.GaussianModel.AllRanks.LefschetzLift.SheafLift

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Set Chow
open GaussianFoundations.TestsBoundedBy (odd)

variable {U K A ι α : Type} [AddCommGroup U] {𝒜 : ToricAlg U} [OpField K] [Ring A] {S T : Set Site}

def HasPivots (ρ : ι → A →+* K) : Prop :=
  ∀ z : K, Lies (range odd) z → ∃ e, e * e = e ∧ Lies (range odd) e ∧ ‖e‖ = ‖z‖ ∧ ‖e * z‖ = ‖z‖ ∧ ∀ i a, Commute e (ρ i a)

theorem exists_odd {γ : Type} [MulAction 𝔖 γ] [Nominal γ] (c : S.Countable) (l : S ⊆ range odd) (x : γ) :
    ∃ g : 𝔖, (∀ t ∈ S, g t = t) ∧ Lies (range odd) (g • x) := by
  obtain ⟨w, fix, out⟩ := exists_fix c countable_empty
  obtain ⟨T, d, o⟩ := exists_lies x
  obtain ⟨g, e⟩ := GaussianFoundations.Site.exists_extend (c.union d) w.injective.injOn
  refine ⟨g, by grind, (o.image g).mono (image_subset_iff.2 fun t m => ?_)⟩
  rw [mem_preimage, e t (.inr m)]; by_cases n : t ∈ S; exacts [(fix t n).symm ▸ l n, (out t n).1]

theorem img_eq_of_norm {x y : K} (d : x ∣ y) (h : ‖x‖ ≤ ‖y‖) : QuaternionForms.img y = QuaternionForms.img x :=
  Gauge.Closed.eq_of_le (saturated_iff_fg.2 (Submodule.fg_span_singleton y)) (img_le_img.2 d) bot_le
    ((Rk_img x).trans_le ((ENNReal.ofReal_le_ofReal h).trans (Rk_img y).ge)) (Rk_ne_top (Submodule.fg_span_singleton y) _)

theorem HasPivots.exists {ρ : ι → A →+* K} (h : HasPivots ρ) (c : S.Countable) (l : S ⊆ range odd) {N : Submodule Kᵐᵒᵖ (ι → K)} {F : Finset ι}
    (fg : N.FG) (fix : Fixed S N) (seen : Seen N F) :
    ∃ e : ι → K, (∀ i, e i * e i = e i ∧ Lies (range odd) (e i) ∧ ∀ k a, Commute (e i) (ρ k a)) ∧ ∑ i ∈ F, ‖e i‖ = (Rk N ⊥).toReal ∧
      (∀ ξ ∈ N, (∀ i ∈ F, e i * ξ i = 0) → ξ = 0) ∧ ∀ x : ι → K, ∃ ξ ∈ N, ∀ i ∈ F, e i * ξ i = e i * x i := by
  classical
  induction F using Finset.induction generalizing N with
  | empty => obtain rfl : N = ⊥ := bot_unique fun ξ m => seen ξ m (by simp); exact ⟨0, by simp⟩
  | insert i F n ih =>
    let f : (ι → K) →ₗ[Kᵐᵒᵖ] K := .proj i
    have fg' : (N ⊓ f.ker).FG := Saturated.fg_inf (saturated_bot.comap f) fg
    obtain ⟨e, good, sum, inj, onto⟩ := ih fg' (fun g k ξ m => ⟨fix g k ξ m.1, (congrArg (g • ·) m.2).trans (smul_zero g)⟩)
      fun ξ m z => seen ξ m.1 (Finset.forall_mem_insert .. |>.2 ⟨m.2, z⟩)
    obtain ⟨z, o, im⟩ : ∃ z, Lies (range odd) z ∧ N.map f = QuaternionForms.img z := by
      obtain ⟨z, e⟩ := exists_eq_img (fg.map f)
      obtain ⟨g, k, o⟩ := exists_odd c l z
      obtain ⟨ξ, m, rfl⟩ := e.ge (self_mem_img z)
      exact ⟨_, o, e.trans (img_eq_of_norm (QuaternionForms.mem_img.1 (e.le ⟨_, fix g k ξ m, rfl⟩)) (rank_smul g _).ge).symm⟩
    obtain ⟨p, idem, o, a, b, comm⟩ := h z o
    have up (k) (m : k ∈ F) : Function.update e i p k = e k := Function.update_of_ne (by grind) ..
    refine ⟨Function.update e i p, fun k => ?_, ?_, fun ξ m zero => ?_, fun x => ?_⟩
    · rw [Function.update_apply]; split; exacts [⟨idem, o, comm⟩, good k]
    · rw [← Rk.map_add_ker f, ENNReal.toReal_add (Rk_ne_top (fg.map f) _) (Rk_ne_top fg' _), ← sum, im]
      simp +contextual [n, up, a]
    · exact inj ξ ⟨m, eq_zero_of_norm b (im.le ⟨ξ, m, rfl⟩) (by simpa [f] using zero i)⟩ fun k m => up k m ▸ zero k (by simp [m])
    obtain ⟨y, k⟩ := (img_eq_img.1 (img_eq_of_norm (dvd_mul_right p z) (a.trans b.symm).le)).2
    obtain ⟨ξ, m, v : ξ i = _⟩ := im.ge (mul_mem_img z (y * x i))
    obtain ⟨η, m', w⟩ := onto (x - ξ)
    refine ⟨ξ + η, add_mem m m'.1, Finset.forall_mem_insert .. |>.2 ⟨?_, by simp +contextual [up, mul_add, w, mul_sub]⟩⟩
    simp [v, show η i = 0 from m'.2, ← mul_assoc, ← k]

theorem exists_pack [DecidableEq α] (s : Finset α) {g : α → K} (idem : ∀ i ∈ s, g i * g i = g i) (o : ∀ i, Lies (range odd) (g i)) (sum : ∑ i ∈ s, ‖g i‖ = 1) :
    ∃ a b : α → K, Lies (range odd) (a, b) ∧ (∀ i k, a i * b k = if i = k ∧ k ∈ s then g k else 0) ∧ ∑ i ∈ s, b i * a i = 1 := by
  obtain ⟨a, b, p, q, -⟩ := Mx.exists_equivalent (p := .diagonal fun i : s => g i) (q := (1 : Matrix Unit Unit K)) (by simp [idem]) (by simp)
    (by simpa [Finset.sum_attach s (‖g ·‖)] using sum)
  obtain ⟨S, l, c, o⟩ := (lies_pi (x := fun i : s => g i).2 (o ·)).exists_countable
  obtain ⟨h, fix, on⟩ := exists_odd c l (a, b)
  refine ⟨fun i => if m : i ∈ s then (h • a) ⟨i, m⟩ () else 0, fun i => if m : i ∈ s then (h • b) () ⟨i, m⟩ else 0, on.of fun k e => ?_, fun i k => ?_, ?_⟩
  · ext i <;> by_cases m : i ∈ s <;> simp [m]; exacts [congr(($e).1 _ _), congr(($e).2 _ _)]
  · by_cases m : i ∈ s <;> by_cases n : k ∈ s <;> simp only [m, n, dite_true, dite_false]; swap; simp; swap; grind; swap; simp
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, (o.apply ⟨i, m⟩).fixed fix] using congr(h • $p ⟨i, m⟩ ⟨k, n⟩).trans (b := h • _) (c := if i = k then g k else 0)
      (by obtain rfl | e := eq_or_ne i k <;> simp [*, (o.apply ⟨i, m⟩).fixed fix])
  · rw [← Finset.sum_attach]; simpa [Matrix.mul_apply, Finset.smul_sum] using congr(h • $q () ())

theorem exists_cover {u v : K} (i : u * u = u) (j : v * v = v) {m : ℕ} (l : ‖u‖ ≤ m * ‖v‖) : ∃ c d : ℕ → K, ∑ k ∈ .range m, d k * (v * c k) = u := by
  obtain ⟨q, qq, p, -, r⟩ := Mx.exists_part (p := .diagonal fun _ : Fin m => v) (by simp [j]) (norm_nonneg u) (by simpa using l)
  obtain ⟨a, b, e, -, -, k⟩ := Mx.exists_equivalent (p := .diagonal fun _ : Unit => u) (by simp [i]) qq (by simp [r])
  refine ⟨Function.extend Fin.val (b · ()) 0, Function.extend Fin.val (a ()) 0, ?_⟩
  rw [← k, ← p, Matrix.mul_assoc, k] at e
  replace e := congr($e () ())
  rw [Matrix.mul_apply] at e
  simpa [Finset.sum_range, Fin.val_injective.extend_apply] using e

def IsSum (S : Set Site) (ρ : ι → A →+* K) (σ : A →+* K) : Prop :=
  ∃ (s : Finset (ℕ × ι)) (a b : ℕ × ι → K), (∀ p, Lies S (a p) ∧ Lies S (b p)) ∧ ∑ p ∈ s, b p * a p = 1 ∧ ∑ p ∈ s, ‖a p * b p‖ = 1 ∧
    (∀ p, b p * (a p * b p) = b p) ∧ ∀ p x, b p * ρ p.2 x = σ x * b p ∧ a p * σ x = ρ p.2 x * a p

structure Boxed {ρ : ι → 𝒜.A →+* K} (N : Source S ρ) (J : ℕ) (Q : ℕ → Val U → ℝ) (w : ℕ → ℝ) (m : ℕ → ℕ) (t : ℝ) where
  T : Set Site
  countable : T.Countable
  subset : S ⊆ T
  odd : T ⊆ range odd
  σ : 𝒜.A →+* K
  sum : IsSum T ρ σ
  small : Source T ρ
  chi : small.chi = t • N.chi
  F : Finset ι
  π : ℕ → ι → K
  lies (k i) : Lies T (π k i)
  comm (k a i) : π k i * ρ i a = σ a * π k i
  parts {j} : j < J → Parts (small.sec (Q j)) F π (j.pair (m j))
  β : ℕ → (ι → K) →ₗ[Kᵐᵒᵖ] K
  β_act (j a ξ) : β j (fun i => ρ i a * ξ i) = σ a * β j ξ
  β_smul (j ξ) {c : K} : Lies Tᶜ c → β j (c • ξ) = c * β j ξ
  size {j P} : j < J → IsPolytope P → Rk.real ((N.sec P).map (β j)) ⊥ ≤ w j / N.chi (ch (Q j)) * N.chi (ch P)
  onto (j) : (N.sec (Q j)).map (β j) = (β j).range
  cover : ⨆ j < J, (β j).range = ⊤

theorem HasPivots.boxed {ρ : ι → 𝒜.A →+* K} (h : HasPivots ρ) (N : Source S ρ) (c : S.Countable) (l : S ⊆ range odd)
    (sites : ∀ i a, Lies (S ∪ (range odd)ᶜ) (ρ i a)) {J : ℕ} {Q : ℕ → Val U → ℝ}
    {w : ℕ → ℝ} {n : ℕ → ℕ} {t : ℝ} (q : ∀ j, IsPolytope (Q j)) (ht : t ∈ Icc 0 1) (one : ∑ j ∈ .range J, w j = 1)
    (hw : ∀ j < J, 0 < w j ∧ w j ≤ N.chi (ch (Q j)) ∧ t * N.chi (ch (Q j)) ≤ n j * w j) : Nonempty (Boxed N J Q w n t) := by
  classical
  choose F seen using fun j => N.seen (q j)
  choose e good sum inj onto using fun j => h.exists c l (N.fg (q j)) (N.fixed (q j)) (seen j)
  obtain ⟨s, mem, split⟩ : ∃ s : Finset (ℕ × ι), (∀ p, p ∈ s ↔ p.1 < J ∧ p.2 ∈ F p.1) ∧ ∀ f : ℕ × ι → ℝ, ∑ p ∈ s, f p = ∑ j ∈ .range J, ∑ i ∈ F j, f (j, i) :=
    ⟨(Finset.range J).biUnion fun j => {j} ×ˢ F j, by grind, fun f => Finset.sum_finset_product _ _ _ (by grind)⟩
  obtain ⟨T, sub, cT, oe⟩ := (lies_pi (x := fun p : s => e p.1.1 p.1.2).2 fun _ => (good ..).2.1).exists_countable
  obtain ⟨m, o⟩ := exists_spare K (c.union cT)
  have off (x) : Lies Sᶜ (m x) := (o x).mono (by grind)
  have me (x p) (k : p ∈ s) : m x ⫫ e p.1 p.2 := (o x).apart (oe.apply ⟨p, k⟩) (by grind)
  have pos {j} (l : j < J) := (hw j l).1.trans_le (hw j l).2.1
  choose! v vv size using fun j (l : j < J) => exists_idempotent K (div_pos (hw j l).1 (pos l)).le (div_le_one_of_le₀ (hw j l).2.1 (pos l).le)
  obtain ⟨u, uu, rfl⟩ := exists_idempotent K ht.1 ht.2
  choose! x y cover using fun j (l : j < J) => exists_cover (m := n j) uu (vv j l) (by rw [size j l, ← mul_div_assoc, le_div_iff₀ (pos l)]; exact (hw j l).2.2)
  obtain ⟨g, hg⟩ : ∃ g : ℕ × ι → K, ∀ p, g p = if p ∈ s then m (v p.1) * e p.1 p.2 else 0 := ⟨_, fun _ => rfl⟩
  have total : ∑ p ∈ s, ‖m (v p.1) * e p.1 p.2‖ = 1 := by
    rw [Finset.sum_congr rfl fun p k => (me _ p k).rank_mul, split, ← one]
    refine Finset.sum_congr rfl fun j k => ?_
    rw [Finset.mem_range] at k
    simp [← Finset.mul_sum, sum, N.rank (q j), size j k, (pos k).ne']
  obtain ⟨a, b, on, ab, ba⟩ := exists_pack s (fun p k => IsIdempotentElem.mul_of_commute (me _ p k).commute (.map (vv _ ((mem p).1 k).1) m) (good ..).1)
    (fun _ => lies_mul ((o _).mono sdiff_subset) (good ..).2.1) total
  simp only [ite_and, ← hg] at ab
  have bg (p) : b p * g p = b p := by simpa +contextual [Finset.sum_mul, mul_assoc, ab, hg] using congr($ba * b p)
  have ga (p) : g p * a p = a p := by simpa +contextual [Finset.mul_sum, ← mul_assoc, ab, hg] using congr(a p * $ba)
  have mρ (x i a) : Commute (m x) (ρ i a) := commute_spare (o x) ((sites i a).mono (by grind))
  have gρ (p i a) : Commute (g p) (ρ i a) := by rw [hg]; split; exacts [(mρ ..).mul_left ((good ..).2.2 ..), .zero_left _]
  obtain ⟨σ, comm⟩ : ∃ σ : 𝒜.A →+* K, ∀ p x, b p * ρ p.2 x = σ x * b p ∧ a p * σ x = ρ p.2 x * a p := by
    let f (x) := ∑ p ∈ s, b p * ρ p.2 x * a p
    have (p) (x : 𝒜.A) : b p * ρ p.2 x = f x * b p ∧ a p * f x = ρ p.2 x * a p := by
      constructor
      · conv_lhs => rw [← bg, (gρ ..).right_comm]
        simp +contextual [f, Finset.sum_mul, mul_assoc, ab, hg]
      · conv_rhs => rw [← ga, ← (gρ ..).left_comm]
        simp +contextual [f, Finset.mul_sum, ← mul_assoc, ab, hg]
    refine ⟨.mk' ⟨⟨f, by simpa [f]⟩, fun x y => ?_⟩ (by simp [f, mul_add, add_mul, Finset.sum_add_distrib]), this⟩
    exact .trans (Finset.sum_congr rfl fun p _ => by simp [← mul_assoc, (this p x).1]) (Finset.mul_sum ..).symm
  obtain ⟨T', sub', cT', on⟩ := (lies_pair on (lies_pair ((o u).mono sdiff_subset)
    (lies_pi (x := fun k : ℕ × ℕ => m (x k.1 k.2)).2 fun _ => (o _).mono sdiff_subset))).exists_countable
  replace on := on.mono (subset_union_right (s := S))
  simp only [lies_prod] at on
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → (ι → K) →ₗ[Kᵐᵒᵖ] K, ∀ j ξ, β j ξ = ∑ i ∈ s.image Prod.snd, b (j, i) * ξ i :=
    ⟨fun j => ∑ i ∈ s.image Prod.snd, b (j, i) • .proj i, by simp⟩
  refine ⟨S ∪ T', c.union cT', subset_union_left, union_subset l sub', σ,
    ⟨s, a, b, fun p => ⟨on.1.1.apply p, on.1.2.apply p⟩, ba, by simpa +contextual [ab, hg], by simp [ab, bg], comm⟩,
    N.scale off on.2.1 subset_union_left uu (mρ u), rfl, s.image Prod.snd, fun k i => b (k.unpair.1, i) * m (x k.unpair.1 k.unpair.2),
    fun k i => lies_mul (on.1.2.apply _) (on.2.2.apply k.unpair), fun k a i => by rw [(mρ ..).right_comm, (comm (_, i) a).1, mul_assoc], ?_, β,
    fun j a ξ => by simp [hβ, Finset.mul_sum, ← mul_assoc, ← (comm _ a).1],
    fun j ξ c k => by simp [hβ, Finset.mul_sum, ((on.1.2.apply _).apart k disjoint_compl_right).commute.left_comm], fun {j P} l p => ?_,
    fun j => LinearMap.map_le_range.antisymm ?_, RIdeal.eq_top_iff.2 (ba ▸ sum_mem fun p k => ?_)⟩
  · rintro j l _ ⟨ξ, k, rfl⟩ z
    have (r) (lt : r ∈ Finset.range (n j)) : m (v j * x j r) • m u • ξ = 0 := inj j _ (N.smul_mem (q j) (off _) _ (N.smul_mem (q j) (off _) _ k)) fun i f => by
      have ji := (mem (j, i)).2 ⟨l, f⟩
      have := congr(a (j, i) * $(z _ (Nat.pair_lt_pair_right j (Finset.mem_range.1 lt))))
      simpa [Finset.mul_sum, ← mul_assoc, ab, hg, ji, Finset.mem_image_of_mem Prod.snd ji, -Finset.mem_image, (me (v j) _ ji).commute.eq] using this
    change m u • ξ = 0
    nth_rw 1 [← uu, ← cover j l, map_mul, mul_smul, map_sum, Finset.sum_smul]
    exact Finset.sum_eq_zero fun r lt => by rw [map_mul, mul_smul, this r lt, smul_zero]
  · have : β j = β j ∘ₗ DistribSMul.toLinearMap Kᵐᵒᵖ _ (m (v j)) := LinearMap.ext fun ξ => by
      simp only [LinearMap.comp_apply, hβ]; congr! 1 with i
      rw [← bg, hg]; split_ifs with k; swap; simp
      simp [(me _ _ k).commute.eq, mul_assoc, ← mul_assoc (m _) (m _), ← map_mul, vv j l]
    rw [this, Submodule.map_comp, ← size j l, ← N.rank p, ← ENNReal.toReal_ofReal_mul _ _ (norm_nonneg _), ← N.Rk_smul p off]
    exact ENNReal.toReal_mono (Rk_ne_top ((N.fg p).map _) _) (Submodule.map_bot (β j) ▸ Rk.map_le ..)
  · rintro _ ⟨z, rfl⟩
    refine (onto j z).imp fun ξ h => ⟨h.1, ?_⟩
    simp only [hβ]; congr! 1 with i
    rw [← bg, hg]; split_ifs with k; swap; simp
    simp [mul_assoc, h.2 i ((mem _).1 k).2]
  exact Submodule.mem_iSup_of_mem p.1 (Submodule.mem_iSup_of_mem ((mem p).1 k).1 ⟨Pi.single p.2 (a p), by
    simp [hβ, Pi.single_apply, Finset.mem_image_of_mem Prod.snd k, -Finset.mem_image]⟩)

end Grand.Lift

import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.Denominators
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.DerivationKernel

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Finset Matrix
variable {κ A R : Type} {g : ℕ} [CommRing A] [CommRing R]

def cup {L : Subring A} (ph : κ → Fin g → A) (N : Mat L g) (i j : κ) : A := ∑ k, ∑ l, N k l * ph i k * (ph i l - ph j l)
def ChartCochainCondition (L : Subring A) (B : Set κ → Subring A) (ph : κ → Fin g → A) (y : κ → κ → A) : Prop :=
  ∃ (N : Mat L g) (v : κ → A), Nᵀ = -N ∧ ∀ i j, y i j - (v i - v j + cup ph N i j) ∈ B {i, j}
def T2 (L : Subring A) (B : Set κ → Subring A) (ph : κ → Fin g → A) (q : ℕ) : Prop :=
  ∀ y : κ → κ → A, (∀ i j k, y j k - y i k + y i j ∈ B {i, j, k}) → ChartCochainCondition L B ph (fun i j => q * y i j) → ChartCochainCondition L B ph y

variable {L : Subring A} {B : Set κ → Subring A} {ph : κ → Fin g → A} {q : ℕ}
lemma skew_at {N : Mat L g} (h : Nᵀ = -N) (k l) : (N l k : A) = -N k l := congrArg Subtype.val (congrFun (congrFun h k) l)
lemma reduction_condition_of_map_injective {f : A →+* R} (hf : Function.Injective f) (o : κ) (h : T2 (L.map f) (fun s => (B s).map f) (fun i k => f (ph i k)) q) : T2 L B ph q := by
  rintro y hy ⟨N, v, h1, h2⟩
  obtain ⟨N', v', h3, h4⟩ := h (fun i j => f (y i j)) (fun i j k => ⟨_, hy i j k, by simp⟩)
    ⟨of fun k l => ⟨f (N k l), _, (N k l).2, rfl⟩, fun i => f (v i), Matrix.ext fun k l => Subtype.ext (by simp [skew_at h1 k l]),
      fun i j => ⟨_, h2 i j, by simp [cup, map_sum]⟩⟩
  choose a a1 a2 using fun k l => Subring.mem_map.1 (N' k l).2
  choose w w1 w2 using fun i => Subring.mem_map.1 (h4 i o)
  refine ⟨of fun k l => ⟨a k l, a1 k l⟩, fun i => y i o - w i - cup (L := L) ph (of fun k l => ⟨a k l, a1 k l⟩) i o,
    Matrix.ext fun k l => Subtype.ext (hf (by simp [a2, skew_at h3 k l])), fun i j => (mem_inj hf).1 ?_⟩
  convert h4 i j using 1
  simp only [cup, of_apply, map_sub, map_add, map_sum, map_mul, a2, w2]; ring

def et (ph : κ → Fin g → A) (p : Fin g × Fin g) (i j : κ) : A := ph i p.1 * (ph i p.2 - ph j p.2) - ph i p.2 * (ph i p.1 - ph j p.1)
lemma sum_et (a : Fin g × Fin g → A) (i j) : ∑ p, a p * et ph p i j = ∑ k, ∑ l, (a (k, l) - a (l, k)) * ph i k * (ph i l - ph j l) := by
  simp only [et, mul_sub (a _), sub_mul (a _), sub_mul (a _ * _), sum_sub_distrib, Fintype.sum_prod_type, mul_assoc]
  rw [sum_comm (f := fun k l => a (l, k) * _)]

theorem t2_of [Fintype κ] [LinearOrder κ] {x : κ → Aˣ} {Q : Subring A} (hQ : L ≤ Q) {u : A} (hu : u ∈ Q) (h2 : u * (2 * q) = 1)
    (hz : ∀ i j k, ph i k - ph j k ∈ chB L (uu x) {i, j})
    (h : ∀ F, Up L x 2 F → Lo Q x 2 (fun p => c2 (et ph p)) F → Lo L x 2 (fun p => c2 (et ph p)) F) : T2 L (chB L (uu x)) ph q := by
  rintro y hy ⟨N, v, h3, h4⟩
  obtain ⟨a, G, e⟩ := h (c2 y) (fun s c => by
    obtain ⟨i, j, k, a, b, rfl⟩ := card_three c
    rw [cechCoboundary_triple _ a b, c2_two _ a, c2_two _ b, c2_two _ (a.trans b)]
    exact mem3.2 (hy i j k)) ⟨fun p => ⟨u * N p.1 p.2, mul_mem hu (hQ (N _ _).2)⟩, c1 fun i => -(2 * u * v i), fun s c => by
      obtain ⟨i, j, a, rfl⟩ := card_two c
      simp only [c2_two _ a, coboundary_pair _ a, c1_one, sum_et]
      convert mem2.2 (mul_mem (le_chartRing _ _ _ (mul_mem (natCast_mem Q 2) hu)) (chB_mono hQ _ le_rfl (h4 i j))) using 1
      have : ∑ k, ∑ l, (u * N k l - u * N l k) * ph i k * (ph i l - ph j l) = 2 * u * cup ph N i j := by
        simp only [cup, mul_sum]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [skew_at h3 k l]; ring
      rw [this]
      push_cast
      linear_combination -y i j * h2⟩
  let N' : Mat L g := of fun k l => a (k, l) - a (l, k)
  have h5 : ∀ i j, i < j → y i j - (-G {i} - -G {j} + cup ph N' i j) ∈ chB L (uu x) {i, j} := fun i j c => by
    have := mem2.1 (e _ (card_pair c.ne))
    simp only [c2_two _ c, coboundary_pair _ c, sum_et] at this
    convert this using 1
    simp only [cup, N', of_apply, AddSubgroupClass.coe_sub]; ring
  have h6 : ∀ i j, y i i ∈ chB L (uu x) {i, j} := fun i j => chB_mono (s := {i, i, i}) le_rfl _ (by intro; simp; tauto) (by simpa only [sub_self, zero_add] using hy i i i)
  refine ⟨N', fun i => -G {i}, Matrix.ext fun k l => by simp [N'], fun i j => ?_⟩
  rcases lt_trichotomy i j with c | rfl | c
  · exact h5 i j c
  · simpa [cup] using h6 i i
  · have h7 := h5 j i c
    rw [Set.pair_comm] at h7
    have h8 : cup ph N' i j + cup ph N' j i ∈ chB L (uu x) {i, j} := by
      simp only [cup, ← sum_add_distrib]
      refine sum_mem fun k _ => sum_mem fun l _ => ?_
      convert mul_mem (mul_mem (le_chartRing _ _ _ (N' k l).2) (hz i j k)) (hz i j l) using 1
      ring
    convert sub_mem (sub_mem (add_mem (chB_mono le_rfl _ (by intro; simp; tauto) (hy i j i)) (h6 i j)) h7) h8 using 1
    ring

lemma mem_q {S : Subring A} {x : A} : Ideal.Quotient.mk (Ideal.span {(q : A)}) x ∈ S.map (Ideal.Quotient.mk _) ↔ ∃ y, x - q * y ∈ S := by
  constructor
  · rintro ⟨b, hb, e⟩
    obtain ⟨y, e⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 e.symm)
    exact ⟨y, by rw [mul_comm, e, sub_sub_cancel]; exact hb⟩
  · rintro ⟨y, h⟩
    exact ⟨_, h, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨-y, by ring⟩)⟩

theorem coh_q (hm : Monotone B) (hL : ∀ s, L ≤ B s) (hs : ∀ s (x : A), s.Nonempty → q * x ∈ B s → x ∈ B s)
    (hz : ∀ i j k, ph i k - ph j k ∈ B {i, j}) {u : L} (hu : (u : A) * 2 = 1) (hC : Coh L B ph) (hT : T2 L B ph q) :
    let π := Ideal.Quotient.mk (Ideal.span {(q : A)}); Coh (L.map π) (fun s => (B s).map π) fun i k => π (ph i k) := by
  intro π
  have πq : π q = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have k1 : ∀ (a : Fin g → L) (e : A) (v : κ → A), (∀ i, e + ∑ k, a k * ph i k - q * v i ∈ B {i}) →
      ∃ (a' : Fin g → L) (e' : A), (∀ k, (a k : A) = q * a' k) ∧ e - q * e' ∈ L := by
    intro a e v h
    obtain ⟨a', e', h'⟩ := hC.2.1 v fun i j => hs _ _ ⟨i, by simp⟩ (by
      convert add_mem (sub_mem (hm (by simp) (h j)) (hm (by simp) (h i)))
        (sum_mem (t := univ) fun k _ => mul_mem (hL {i, j} (a k).2) (hz i j k)) using 1
      simp only [mul_sub, sum_sub_distrib]; ring)
    have h1 : ∀ i, e - q * e' + ∑ k, (a k - q * a' k : L) * ph i k ∈ B {i} := fun i => by
      convert add_mem (h i) (mul_mem (natCast_mem _ q) (h' i)) using 1
      push_cast
      simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]; ring
    have h2 := congrFun (hC.2.2.1 _ _ h1)
    exact ⟨a', e', fun k => congrArg Subtype.val (sub_eq_zero.1 (h2 k)), hC.1 _ fun i => by simpa [h2] using h1 i⟩
  have k2 : ∀ (N : Mat L g) (v : κ → A) (y : κ → κ → A), Nᵀ = -N → (∀ i j, v i - v j + cup ph N i j - q * y i j ∈ B {i, j}) →
      ∃ (N' : Mat L g) (v' : κ → A), (∀ k l, (N k l : A) = q * N' k l) ∧ ∀ i j, (v i - q * v' i) - (v j - q * v' j) ∈ B {i, j} := by
    intro N v y hN h
    obtain ⟨N', v', h1, h2⟩ := hT y (fun i j k => hs _ _ ⟨i, by simp⟩ (by
      have : cup ph N j k - cup ph N i k + cup ph N i j ∈ B {i, j, k} := by
        simp only [cup, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_mem fun a _ => sum_mem fun b _ => ?_
        convert mul_mem (mul_mem (hL {i, j, k} (N a b).2) (hm (by intro; simp; tauto) (hz j i a))) (hm (by intro; simp; tauto) (hz j k b)) using 1
        ring
      convert sub_mem this (add_mem (sub_mem (hm (by intro; simp; tauto) (h j k)) (hm (by intro; simp; tauto) (h i k)))
        (hm (by intro; simp; tauto) (h i j))) using 1
      ring)) ⟨N, v, hN, fun i j => by rw [← neg_sub]; exact neg_mem (h i j)⟩
    have h3 : ∀ i j, (v i - q * v' i) - (v j - q * v' j) + cup ph (N - (q : L) • N') i j ∈ B {i, j} := fun i j => by
      have : cup ph (N - (q : L) • N') i j = cup ph N i j - q * cup ph N' i j := by
        simp only [cup, mul_sum, ← sum_sub_distrib, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by push_cast; ring
      convert add_mem (h i j) (mul_mem (natCast_mem _ q) (h2 i j)) using 1
      rw [this]; ring
    have h4 := hC.2.2.2 _ (fun i => v i - q * v' i) (by rw [transpose_sub, transpose_smul, hN, h1, smul_neg]; abel) h3
    exact ⟨N', v', fun k l => congrArg Subtype.val (congrFun (congrFun (sub_eq_zero.1 h4) k) l), fun i j => by rw [h4] at h3; simpa [cup] using h3 i j⟩
  refine ⟨fun x hx => ?_, fun v hv => ?_, fun a e he => ?_, fun N v hN hv => ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    choose y hy using fun i => mem_q.1 (hx i)
    obtain ⟨-, e, -, h⟩ := k1 0 x y (by simpa using hy)
    exact mem_q.2 ⟨e, h⟩
  · choose w hw using fun i => Ideal.Quotient.mk_surjective (v i)
    choose y hy using fun i j => (mem_q (x := w i - w j)).1 (by rw [map_sub, hw, hw]; exact hv i j)
    obtain ⟨-, v', -, h⟩ := k2 0 w y (by simp) (by simpa [cup] using hy)
    obtain ⟨a, e, he⟩ := hC.2.1 _ h
    refine ⟨fun k => ⟨π (a k), _, (a k).2, rfl⟩, π e, fun i => ⟨_, he i, ?_⟩⟩
    simp only [map_sub, map_sum, map_mul, πq, zero_mul, sub_zero, ← hw]; rfl
  · obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
    choose a' h1 h2 using fun k => Subring.mem_map.1 (a k).2
    choose y hy using fun i => (mem_q (x := e + ∑ k, a' k * ph i k)).1 (by
      have := he i
      simp only [← h2, ← map_mul, ← map_sum] at this
      rw [map_add]; exact this)
    obtain ⟨b, -, h, -⟩ := k1 (fun k => ⟨a' k, h1 k⟩) e y hy
    exact funext fun k => Subtype.ext (by rw [← h2, show a' k = _ from h k, map_mul, πq, zero_mul]; rfl)
  · choose w hw using fun i => Ideal.Quotient.mk_surjective (v i)
    choose a' h1 h2 using fun k l => Subring.mem_map.1 (N k l).2
    let N' : Mat L g := of fun k l => u * (⟨a' k l, h1 k l⟩ - ⟨a' l k, h1 l k⟩)
    have h3 : ∀ k l, π (N' k l) = N k l := fun k l => by
      show π (u * (a' k l - a' l k)) = _
      rw [map_mul, map_sub, h2, h2, skew_at hN k l, sub_neg_eq_add, ← two_mul, ← mul_assoc, ← map_ofNat π 2, ← map_mul, hu, map_one, one_mul]
    choose y hy using fun i j => (mem_q (x := w i - w j + cup ph N' i j)).1 (by
      have := hv i j
      simp only [← h3, ← map_mul, ← map_sum, ← map_sub] at this
      rw [map_add, map_sub, hw, hw]; exact this)
    obtain ⟨b, -, h, -⟩ := k2 N' w y (Matrix.ext fun k l => by simp only [N', transpose_apply, of_apply, Matrix.neg_apply]; ring) hy
    exact Matrix.ext fun k l => Subtype.ext (by rw [← h3, h, map_mul, πq, zero_mul]; rfl)

lemma sat_univ {n : ℕ} {X : Dat A n g κ} (hG : X.Gen) (hR : X.Rules) (h0 : ∀ m : ℕ, m ≠ 0 → ∀ x : A, m * x = 0 → x = 0) (hq : q ≠ 0) {x : A}
    (hx : q * x ∈ X.B Set.univ) : x ∈ X.B Set.univ := by
  obtain ⟨o⟩ := hR.coc.1
  obtain ⟨P, -, rfl⟩ := M.ex_poly le_rfl _ (M.gtop hG hR o x)
  have h1 := M.coef_mem (d := fun k => X.d (wi k)) (fun k y hy => M.gw hG hR _ hy k) (fun k l => (hR.dph o k l).1) ⊥
    (fun k y h => by rw [Ideal.mem_bot.1 h, map_zero]; exact zero_mem _) (fun N y h => h0 (N + 1) N.succ_ne_zero y (by exact_mod_cast h))
    (MvPolynomial.C (q : X.B Set.univ) * P - MvPolynomial.C ⟨_, hx⟩) (by rw [map_sub, map_mul, M.ev_C, M.ev_C]; exact sub_self _)
  have := M.ev_sub _ (X.ph o) ⊥ P fun a ha => by
    have := h1 a
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C, if_neg ha.symm, sub_zero] at this
    rw [h0 q hq _ this, zero_mul]; exact zero_mem _
  rw [sub_eq_zero.1 this]
  exact Subtype.prop _

end MumfordTateTateForms.LG.LevelRing.P

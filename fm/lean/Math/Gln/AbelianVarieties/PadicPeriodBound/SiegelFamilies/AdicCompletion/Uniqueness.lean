import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.DegreeParts
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.DerivationKernel
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.Localisation

open Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
open Amb
variable {q n n' g : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] {Y : Amb q n g κ} {Y' : Amb q n' g κ}

omit [Fintype κ] in
theorem derivation_const_mul (δ : Derivation ℤ Y.A Y.A) {a : Y.A} (ha : δ a = 0) (x) : δ (a * x) = a * δ x := by
  rw [Derivation.leibniz, ha, smul_zero, add_zero, smul_eq_mul]
omit [Fintype κ] in
theorem tupleOperator_add (a b : Fin (g + g) → Y.A) : dM (a + b) = dM a + dM b := by ext s t; simp [dM]
omit [Fintype κ] in
theorem tupleOperator_sub (a b : Fin (g + g) → Y.A) : dM (a - b) = dM a - dM b := by ext s t; simp [dM]

variable (h : Y.Ok)
include h
theorem dcont (s) : Continuous (Y.X.d s) := cont _ fun x => (h.bd x).1 s
theorem satB {s : Set κ} {i} (hi : i ∈ s) : Y.Sat (Y.X.B s) := (h.sat.2 s ⟨i, hi⟩).1
theorem B_mono {s s' : Set κ} (e : s ⊆ s') : Y.X.B s ≤ Y.X.B s' := by
  rw [(h.gen s).1, (h.gen s').1]; exact closure_mono (chB_mono _ _ e)
theorem dwB {s x} (hx : x ∈ Y.X.B s) (k) : Y.X.d (wi k) x = 0 :=
  B.B_le h (V := derivationKernel₂ fun _ : Unit => Y.X.d (wi k)) (by
    convert isClosed_eq (dcont h (wi k)) (continuous_const (y := 0)) using 1
    exact Set.ext fun x => ⟨fun e => e (), fun e _ => e⟩) (fun x hx _ => h.rules.1.base.1 _ x hx) (fun i _ j _ => (h.rules.1.du i j k).1) hx ()
theorem dB (i t) (x) (hx : x ∈ Y.X.B {i}) : Y.X.d t x ∈ Y.X.B {i} := by
  have c := (satB h (Set.mem_singleton i)).1
  refine (B.B_le h (V := dst (Y.X.d t) _ _ le_rfl) (c.inter (c.preimage (dcont h t)))
    (fun x hx => ⟨B.localisation_L_le_B h _ hx, by rw [h.rules.1.base.1 _ x hx]; exact zero_mem _⟩) ?_ hx).2
  rintro _ rfl j
  refine ⟨B.uB h (Set.mem_singleton _) j, ?_⟩
  induction t using Fin.addCases with
  | left k => exact (h.rules.1.du _ j k).2.2
  | right k => rw [(h.rules.1.du _ j k).1]; exact zero_mem _
theorem derivation_phi_mem_chartRing (i t k) : Y.X.d t (Y.X.ph i k) ∈ Y.X.B {i} := by
  induction t using Fin.addCases with
  | left l => exact (h.rules.1.dph _ l k).2.2
  | right l => rw [(h.rules.1.dph _ l k).1]; split_ifs; exacts [neg_mem (one_mem _), zero_mem _]
theorem derivation_sum_mul_primitive (a : Fin g → Y.A) (ha : ∀ k, a k ∈ Y.X.L) (i l) : Y.X.d (wi l) (∑ k, a k * Y.X.ph i k) = -a l := by
  rw [map_sum, Finset.sum_congr rfl fun k _ => by rw [derivation_const_mul _ (h.rules.1.base.1 _ _ (ha k)), (h.rules.1.dph i l _).1]]
  simp
theorem norm_primitive_le_one (i k) : ‖Y.X.ph i k‖ ≤ 1 := (B.satG h i).2.1 _ (B.pG h (Set.mem_singleton i) k)

theorem glob {m : Y.A} (hm : ∀ j, m ∈ Y.X.G {j}) (ha : ∀ t, Y.X.d t m ∈ Y.X.L) (t) : Y.X.d t m = 0 := by
  have h1 : ∀ j, m + ∑ k, Y.X.d (wi k) m * Y.X.ph j k ∈ Y.X.B {j} := fun j => (h.sat.2 {j} ⟨j, rfl⟩).2.2 _
    (add_mem (hm j) (sum_mem fun k _ => mul_mem (B.localisation_B_le_G h _ (B.localisation_L_le_B h _ (ha _))) (B.pG h (Set.mem_singleton j) k))) fun l => by
      rw [map_add, derivation_sum_mul_primitive h _ fun k => ha _, add_neg_cancel]
  have h2 := h.rules.2.2.2.2.1 (fun k => ⟨_, ha (wi k)⟩) m h1
  exact h.rules.1.base.1 _ _ (h.rules.2.2.1 m fun j => (h.sat.2 {j} ⟨j, rfl⟩).2.2 _ (hm j) fun k => congrArg Subtype.val (congrFun h2 k))

theorem fr_mem {F : κ → Hm Y Y} (hF : Fr F) {s : Set κ} {i} (hi : i ∈ s) : Y.X.G s ≤ (Y.X.B s).comap (F i) := by
  have c := (satB h hi).1
  have c' : IsClosed ((Y.X.B s).comap (F i) : Set Y.A) := c.preimage (cont _ (hF.1 i).1.1)
  have le := B_mono h (Set.singleton_subset_iff.2 hi)
  have h1 : ∀ k, F i (Y.X.u i k) ∈ Y.X.B s := fun k => le ((hF.2 i).2.1 _ (B.uB h (Set.mem_singleton i) k))
  have hL : Y.X.L ≤ (Y.X.B s).comap (F i) := fun x hx => B.localisation_L_le_B h _ ((hF.1 i).1.2 x hx)
  have hu : ∀ j ∈ s, ∀ k, Y.X.u j k ∈ (Y.X.B s).comap (F i) := fun j hj k => by
    rw [← h.rules.1.coc.2.2 j i k]
    refine mul_mem ?_ (h1 k)
    have h7 : F i (Y.X.u i j) * F i (Y.X.u j i) = 1 := by rw [← map_mul, uu h.rules.1, map_one]
    have h8 : Y.X.u i j ^ q * Y.X.u j i ^ q = 1 := by rw [← mul_pow, uu h.rules.1, one_pow]
    have h9 := pow_mem (B.uB h hj i) q
    have := B.inv_mem c (mul_mem (h1 j) h9) (w' := F i (Y.X.u j i) * Y.X.u i j ^ q) (by
      rw [norm_sub_rev, ← h8, ← sub_mul]
      exact mul_lt1 ((hF.2 i).2.2 _ (B.uB h (Set.mem_univ _) j)) ((satB h hi).2.1 _ h9)) (by
      linear_combination (Y.X.u i j ^ q * Y.X.u j i ^ q) * h7 + h8)
    have := mul_mem this h9
    rwa [mul_assoc, h8, mul_one] at this
  refine B.G_le h c' hL hu fun j hj k => ?_
  have := B.B_le h c' hL hu (zeta_mem h.rules.1 le (B.uB h hj i) k)
  rwa [Subring.mem_comap, map_sub, (hF.2 i).1, sub_zero] at this
theorem G_mono {s s' : Set κ} {i} (hi : i ∈ s') (e : s ⊆ s') : Y.X.G s ≤ Y.X.G s' :=
  B.G_le h (h.sat.2 s' ⟨i, hi⟩).2.1.1 ((B.localisation_L_le_B h _).trans (B.localisation_B_le_G h _)) (fun _ hj k => B.localisation_B_le_G h _ (B.uB h (e hj) k)) fun _ hj k => B.pG h (e hj) k

end MumfordTateTateForms.LG.LevelRing.M

namespace MumfordTateTateForms.LG.LevelRing
open M Amb
theorem uniRow_of (hA : AddRow) (hT : TayRow) : UniRow := by
  intro q n n' g _ κ _ Y Y' ok ok' α i V F F' T T' h h' hc s s' cg w w'
  have A := hA q n n' g κ Y Y' ok ok'
  have Ty := fun a => hT q n n' g κ Y Y' ok ok' (F a) (F' a) (i a) (V a) (s a).1 (s' a).1 (hc.2.1 a) fun x hx => ⟨(s a).2.1 x hx, (s' a).2.1 x hx⟩
  choose t ht tV using fun a => (Ty a).1 (cg a)
  obtain ⟨a⟩ := hc.1
  have h1 : T + dM (h a) + dM (t a) = T' + dM (h' a) :=
    (hT q n n' g κ Y Y' ok ok' (F' a) (F' a) (i a) (V a) (s' a).1 (s' a).1 (hc.2.1 a) fun x hx => ⟨(s' a).2.1 x hx, (s' a).2.1 x hx⟩).2.1.unique
      ((A _ _ _ (s a).1 (ht a)).2.2 _ (w.2 a).2.1) (w'.2 a).2.1
  have h2 : ∀ b, h a + t a - h' a = h b + t b - h' b := fun b => by
    have := (A _ _ _ (s a).1 ((A _ _ _ (s a).1 ((w.2 a).2.2 b)).1 _ _ (ht b))).2.1 _ ((A _ _ _ (s a).1 (ht a)).1 _ _ ((w'.2 a).2.2 b))
    linear_combination this
  have h3 : dM (h a + t a - h' a) = T' - T := by rw [tupleOperator_sub, tupleOperator_add]; rw [← sub_eq_iff_eq_add.2 h1]; abel
  have h4 : ∀ s t', Y'.X.d t' ((h a + t a - h' a) s) = T' s t' - T s t' := fun s t' => congrFun (congrFun h3 s) t'
  ext u v
  refine (sub_eq_zero.1 ((h4 u v).symm.trans (glob ok' (hc.2.2 _ fun b => ?_) (fun t' => ?_) v))).symm
  · rw [h2 b]; exact sub_mem (add_mem ((w.2 b).1 u) (tV b u)) ((w'.2 b).1 u)
  · rw [h4]; exact sub_mem (w'.1 _ _) (w.1 _ _)

theorem exRow_of (hA : AddRow) (hT : TayRow) : ExRow := by
  intro q n n' g _ κ _ Y _ ok _ F hF
  have A := hA q n n g κ Y Y ok ok
  have mp := fun i => (hF.1 i).1
  have hd : Dis q Y.A := ok.odd.2.2
  have l1 : ∀ i j : κ, i ∈ ({i, j} : Set κ) := fun _ _ => by simp
  have l2 : ∀ i j : κ, j ∈ ({i, j} : Set κ) := fun _ _ => by simp
  choose t ht tV using fun i j => (hT q n n g κ Y Y ok ok (F i) (F j) i (Y.X.B {j, i}) (mp i) (mp j) (satB ok (l1 j i)) fun x hx =>
    have := G_mono ok (l1 j i) (Set.singleton_subset_iff.2 (l2 j i)) hx
    ⟨fr_mem ok hF (l2 j i) this, fr_mem ok hF (l1 j i) this⟩).1 ((hF.1 i).2.2 j)
  obtain ⟨o⟩ := ok.rules.1.coc.1
  have co : ∀ i j, t o j - t o i = t i j := fun i j => by
    rw [(A _ _ _ (mp o) ((A _ _ _ (mp o) (ht o i)).1 _ _ (ht i j))).2.1 _ (ht o j), add_sub_cancel_left]
  have c1 : ∀ s i j, t o i s - t o j s ∈ Y.X.B {i, j} := fun s i j => by
    rw [← Pi.sub_apply, co]; exact tV j i s
  have mG : ∀ (a : Fin g → Y.X.L) i x, x - ∑ k, a k * Y.X.ph i k ∈ Y.X.B {i} → x ∈ Y.X.G {i} := fun a i x hx => by
    simpa using add_mem (B.localisation_B_le_G ok _ hx) (sum_mem (t := Finset.univ) fun k _ => mul_mem (B.localisation_B_le_G ok _ (B.localisation_L_le_B ok _ (a k).2)) (B.pG ok (Set.mem_singleton i) k))
  have h1 : ∀ s, ∃ (a : Fin g → Y.X.L) (e : Y.A), (∀ i, t o i s - e - ∑ k, a k * Y.X.ph i k ∈ Y.X.B {i}) ∧
      ∀ k, s = zi k → (∀ l, ‖(a l).1‖ < 1) ∧ ∀ i, ‖t o i s - e‖ < 1 := fun s => by
    by_cases hs : ∃ k, s = zi k
    · obtain ⟨k, rfl⟩ := hs
      choose v hv e using fun i => hd.div ((ht o i).1.2 k)
      obtain ⟨a, c, hc⟩ := ok.rules.2.2.2.1 v fun i j => (satB ok (l1 i j)).2.2 _ (ultrametric_norm_sub_le₉ (hv i) (hv j)) (by rw [mul_sub, ← e, ← e]; exact c1 _ i j)
      refine ⟨fun l => q * a l, q * c, fun i => ?_, fun _ _ => ⟨fun l => norm_prime_mul_lt_one (ok.sat.1.2.1 _ (a l).2), fun i => ?_⟩⟩
      · convert mul_mem (natCast_mem _ q) (hc i) using 1
        simp [e, mul_sub, Finset.mul_sum, mul_assoc]
      · rw [e, ← mul_sub]; exact norm_prime_mul_lt_one ((B.satG ok i).2.1 _ (mG a i _ (hc i)))
    · obtain ⟨a, c, hc⟩ := ok.rules.2.2.2.1 (fun i => t o i s) (c1 s)
      exact ⟨a, c, hc, fun k hk => absurd ⟨k, hk⟩ hs⟩
  choose a e h1 h2 using h1
  have Ty := fun i => (hT q n n g κ Y Y ok ok (F i) (F i) i (Y.X.B {i}) (mp i) (mp i) (satB ok (Set.mem_singleton i)) fun x hx =>
    ⟨fr_mem ok hF (Set.mem_singleton i) hx, fr_mem ok hF (Set.mem_singleton i) hx⟩).2
  obtain ⟨M, hM, uM⟩ := (Ty o).1
  have h3 : ∀ s k, M s (wi k) = 0 := fun s k => by
    have h4 : ∀ x ∈ Y.X.G Set.univ, ∀ u, Y.X.d u (F o x) = ∑ s, F o (Y.X.d s x) * Fin.addCases (fun k => M s (zi k)) (fun _ => 0) u := fun x hx u => by
      induction u using Fin.addCases with
      | left k => simpa using hM x (zi k)
      | right k => simpa only [Fin.addCases_right, mul_zero, Finset.sum_const_zero] using dwB ok (fr_mem ok hF (Set.mem_univ o) hx) k
    have := uM (of fun s u => Fin.addCases (fun k => M s (zi k)) (fun _ => 0) u) (B.jac_gen ok ok (mp o)
      (fun i j => h4 _ (B.localisation_B_le_G ok _ (B.uB ok (Set.mem_univ _) j))) fun i k => h4 _ (B.pG ok (Set.mem_univ _) k))
    rw [← this, of_apply, Fin.addCases_right]
  have h4 : ∀ i, Jac (F i) (M - dM (t o o - e) + dM (t o i - e)) := fun i => by
    convert (A _ _ _ (mp o) (ht o i)).2.2 _ hM using 1
    rw [sub_add, ← tupleOperator_sub, sub_sub_sub_cancel_right, sub_eq_add_neg, tupleOperator_sub, neg_sub, ← tupleOperator_sub, co]
  have h5 : ∀ s k, (M - dM (t o o - e)) s (wi k) = a s k := fun s k => by
    have := dwB ok (h1 s o) k
    rw [map_sub, derivation_sum_mul_primitive ok _ fun l => (a s l).2] at this
    change M s (wi k) - Y.X.d (wi k) (t o o s - e s) = _
    rw [h3]; linear_combination -this
  refine ⟨M - dM (t o o - e), fun i => t o i - e, ⟨fun s u => ok.rules.2.2.1 _ fun i => ?_, fun i => ⟨fun s => mG _ _ _ (h1 s i), h4 i, fun j => ?_⟩⟩,
    fun k l => h5 _ _ ▸ (h2 _ k rfl).1 l, fun i => ⟨⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => (B.satG ok i).2.1 _ (mG _ _ _ (h1 s i)),
      fun k => (h2 _ k rfl).2 i⟩, fun s => by simp only [h5]; exact h1 s i⟩⟩
  · have h6 : Y.X.d u (t o i s - e s) ∈ Y.X.B {i} := by
      have h7 : Y.X.d u (∑ k, a s k * Y.X.ph i k) ∈ Y.X.B {i} := by
        rw [map_sum]
        exact sum_mem fun k _ => by
          rw [derivation_const_mul _ (ok.rules.1.base.1 _ _ (a s k).2)]; exact mul_mem (B.localisation_L_le_B ok _ (a s k).2) (derivation_phi_mem_chartRing ok i u k)
      have := add_mem (dB ok i u _ (h1 s i)) h7
      rwa [← map_add, sub_add_cancel] at this
    have h8 : (M - dM (t o o - e)) s u + Y.X.d u (t o i s - e s) ∈ Y.X.B {i} := (Ty i).2 _ (h4 i) (dB ok i) s u
    exact (add_mem_cancel_right h6).1 h8
  · rw [sub_sub_sub_cancel_right, co]; exact ht i j
end MumfordTateTateForms.LG.LevelRing

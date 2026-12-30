import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Polynomial
section
variable {F : Type} [Field F]
theorem gm_sum (v : AbsoluteValue F ℝ) (n : IsNonarchimedean v) {ι : Type} (s : Finset ι) (x : ι → F) {B : ℝ} (B0 : 0 ≤ B) (h : ∀ i ∈ s, v (x i) ≤ B) : v (∑ i ∈ s, x i) ≤ B :=
  Finset.sum_induction x (fun y => v y ≤ B) (fun _ _ a b => (n _ _).trans (max_le a b)) (v.map_zero.trans_le B0) h
theorem gm_frob (v : AbsoluteValue F ℝ) (n : IsNonarchimedean v) {p : ℕ} (hp : p.Prime) (a : ℕ) {x y : F} {r : ℝ} (hx : v x ≤ r) (hy : v y ≤ r) :
    v ((x + y) ^ p ^ a - x ^ p ^ a - y ^ p ^ a) ≤ v p * r ^ p ^ a := by
  have r0 := (v.nonneg x).trans hx
  rw [(Commute.all x y).add_pow_prime_pow_eq' hp a, show ∀ A B C : F, A + B + C - A - B = C from fun _ _ _ => by ring, map_mul]
  refine mul_le_mul_of_nonneg_left (gm_sum v n _ _ (pow_nonneg r0 _) fun k hk => ?_) (v.nonneg _)
  rw [map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ r ^ k * r ^ (p ^ a - k) * 1 := by
        gcongr
        exact (CompatibilityTheory.IsNonarchimedean.apply_natCast_le_one n)
    _ = _ := by rw [mul_one, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ioo.1 hk).2.le]
theorem gm_bd (v : AbsoluteValue F ℝ) {R : ℝ} {m : ℕ} (x : Fin m → F) (hx : ∀ i, v (x i) ≤ R) : v (∏ i, x i) ≤ R ^ m := by
  rw [map_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hx i).trans_eq (by simp)
theorem gm_prod (v : AbsoluteValue F ℝ) (n : IsNonarchimedean v) {R ε : ℝ} (e0 : 0 ≤ ε) {m : ℕ} (x y : Fin m → F) (hx : ∀ i, v (x i) ≤ R) (hy : ∀ i, v (y i) ≤ R)
    (h : ∀ i, v (x i - y i) ≤ ε * R) : v (∏ i, x i - ∏ i, y i) ≤ ε * R ^ m := by
  induction m with
  | zero => simpa using e0
  | succ m ih =>
    have r0 := (v.nonneg _).trans (hx 0)
    have a := ih (fun i => x i.succ) (fun i => y i.succ) (fun _ => hx _) (fun _ => hy _) fun _ => h _
    have b := gm_bd v (fun i : Fin m => y i.succ) fun _ => hy _
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show ∀ A B C D : F, A * B - C * D = A * (B - D) + (A - C) * D from fun _ _ _ _ => by ring]
    refine (n _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_mul (hx 0) a (v.nonneg _) r0).trans_eq (by ring)
    · exact (mul_le_mul (h 0) b (v.nonneg _) (mul_nonneg e0 r0)).trans_eq (by ring)
variable {p : ℕ} (hp : p.Prime) {J : Type} (v : J → AbsoluteValue F ℝ) (n : ∀ j, IsNonarchimedean (v j)) (r : J → ℝ)
def gmP (S : AddSubgroup F) (b : ∀ x ∈ S, ∀ j, v j x ≤ r j) (a : ℕ) (ε : ℝ) (e : ∀ j, v j p ≤ ε) : AddSubgroup F :=
  AddSubgroup.ofSub {z | ∃ μ ∈ S, ∀ j, v j (μ ^ p ^ a - z) ≤ ε * r j ^ p ^ a}
    ⟨0 ^ p ^ a, 0, S.zero_mem, fun j => by
      rw [sub_self, map_zero]
      exact mul_nonneg (((v j).nonneg _).trans (e j)) (pow_nonneg (((v j).nonneg _).trans (b 0 S.zero_mem j)) _)⟩ <| by
    rintro x ⟨μ, h, k⟩ y ⟨ν, h', k'⟩
    refine ⟨μ - ν, S.sub_mem h h', fun j => ?_⟩
    have f := gm_frob (v j) (n j) hp a (b _ (S.sub_mem h h') j) (b _ h' j)
    rw [sub_add_cancel] at f
    have f' := f.trans (mul_le_mul_of_nonneg_right (e j) (pow_nonneg (((v j).nonneg _).trans (b 0 S.zero_mem j)) _))
    rw [show (μ - ν) ^ p ^ a - (x + -y) = -(μ ^ p ^ a - (μ - ν) ^ p ^ a - ν ^ p ^ a) + ((μ ^ p ^ a - x) + -(ν ^ p ^ a - y)) by ring]
    refine (n j _ _).trans (max_le ?_ ((n j _ _).trans (max_le (k j) ?_))) <;> rw [(v j).map_neg]
    exacts [f', k' j]
include hp n in
theorem gm_one (S S' : AddSubgroup F) (b : ∀ x ∈ S, ∀ j, v j x ≤ r j) (b' : ∀ x ∈ S', ∀ j, v j x ≤ r j) (ε : ℝ) (e : ∀ j, v j p ≤ ε)
    (g : ∀ x ∈ S, ∀ y ∈ S, ∃ μ ∈ S', ∀ j, v j (μ ^ p - x ^ (p - 1) * y) ≤ ε * r j ^ p) (η : Fin p → F) (m : ∀ i, η i ∈ S) :
    ∃ μ ∈ S', ∀ j, v j (μ ^ p - ∏ i, η i) ≤ ε * r j ^ p := by
  have := Fact.mk hp
  obtain ⟨k, w⟩ : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.wilsons_lemma, Nat.cast_one, neg_add_cancel]
  have z : (p : F) * ∏ i, η i ∈ gmP hp v n r S' b' 1 ε e := ⟨0, S'.zero_mem, fun j => by
    rw [pow_one, zero_pow hp.ne_zero, zero_sub, (v j).map_neg, map_mul]
    exact mul_le_mul (e j) (gm_bd _ η fun i => b _ (m i) j) ((v j).nonneg _) (((v j).nonneg _).trans (e j))⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.2 hp.pos
  have t := CurveTowers.F.gm_pol S (gmP hp v n r S' b' 1 ε e) q (monomial q (η 0)) (natDegree_monomial_le _) (fun x a => by
    rw [eval_monomial, mul_comm]
    obtain ⟨μ, h, l⟩ := g x a _ (m 0)
    exact ⟨μ, h, by rw [pow_one]; exact l⟩) (fun i => η i.succ) fun i => m _
  rw [coeff_monomial_same, mul_assoc, mul_comm _ (η 0), ← Fin.prod_univ_succ] at t
  have u := sub_mem (nsmul_mem z k) t
  have w' : ((q.factorial : ℕ) : F) + 1 = ((q + 1 : ℕ) : F) * k := by
    rw [← Nat.cast_mul, ← w, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [nsmul_eq_mul, ← mul_assoc, mul_comm (k : F), ← w', ← sub_mul, add_sub_cancel_left, one_mul] at u
  obtain ⟨μ, h, l⟩ := u
  exact ⟨μ, h, by rw [pow_one] at l; exact l⟩
theorem le_iterate_and_iterate_lt_one (g : ℝ → ℝ) (g1 : ∀ c < 1, g c < 1) (g2 : ∀ c, c ≤ g c) (a : ℕ) : ∀ c < 1, c ≤ g^[a] c ∧ g^[a] c < 1 := by
  induction a with
  | zero => exact fun c h => ⟨le_rfl, h⟩
  | succ a ih => exact fun c h => ⟨(g2 c).trans (ih _ (g1 c h)).1, (ih _ (g1 c h)).2⟩
include hp n in
theorem gm_ind (X : ℝ → AddSubgroup F) (b : ∀ c, ∀ x ∈ X c, ∀ j, v j x ≤ r j) (g : ℝ → ℝ) (g1 : ∀ c < 1, g c < 1) (g2 : ∀ c, c ≤ g c)
    (G : ∀ c < 1, ∀ x ∈ X c, ∀ y ∈ X c, ∃ μ ∈ X (g c), ∀ j, v j (μ ^ p - x ^ (p - 1) * y) ≤ g c * r j ^ p) (a : ℕ) :
    ∀ c < 1, (∀ j, v j p ≤ c) → ∀ ξ : Fin (p ^ a) → F, (∀ i, ξ i ∈ X c) → ∃ μ ∈ X (g^[a] c), ∀ j, v j (μ ^ p ^ a - ∏ i, ξ i) ≤ g^[a] c * r j ^ p ^ a := by
  have r0 j := ((v j).nonneg _).trans (b 0 0 (zero_mem _) j)
  induction a with
  | zero =>
    refine fun c _ e ξ m => ⟨ξ ⟨0, by simp⟩, m _, fun j => ?_⟩
    rw [show ξ ⟨0, by simp⟩ ^ p ^ 0 = ∏ i, ξ i from (pow_one _).trans (Fin.prod_univ_one (f := ξ)).symm, sub_self, map_zero]
    exact mul_nonneg (((v j).nonneg _).trans (e j)) (pow_nonneg (r0 j) _)
  | succ a ih =>
    intro c h e ξ m
    have e' j := (e j).trans (g2 c)
    choose μ s t using fun l : Fin (p ^ a) => gm_one hp v n r _ _ (b c) (b _) _ e' (G c h) (fun i => ξ (finProdFinEquiv (l, i))) fun _ => m _
    obtain ⟨ν, u, w⟩ := ih _ (g1 c h) e' μ s
    refine ⟨ν, u, fun j => ?_⟩
    have i0 := (le_iterate_and_iterate_lt_one g g1 g2 a _ (g1 c h)).1
    have c0 := ((v j).nonneg _).trans (e' j)
    have A := gm_prod (v j) (n j) (c0.trans i0) (fun _ : Fin p => ν ^ p ^ a) (fun _ => ∏ i, μ i) (R := r j ^ p ^ a)
      (fun _ => by rw [map_pow]; exact pow_le_pow_left₀ ((v j).nonneg _) (b _ _ u j) _) (fun _ => gm_bd _ _ fun i => b _ _ (s i) j) fun _ => w j
    have B := gm_prod (v j) (n j) c0 (fun l => μ l ^ p) _ (R := r j ^ p)
      (fun l => by rw [map_pow]; exact pow_le_pow_left₀ ((v j).nonneg _) (b _ _ (s l) j) _) (fun _ => gm_bd _ _ fun i => b _ _ (m _) j) fun l => t l j
    rw [Fin.prod_const, Fin.prod_const, ← Finset.prod_pow, ← pow_mul, ← pow_mul, ← pow_succ] at A
    rw [← pow_mul, ← pow_succ', (Fintype.prod_prod_type fun j : Fin (p ^ a) × Fin p => ξ (finProdFinEquiv j)).symm.trans (Equiv.prod_comp finProdFinEquiv ξ)] at B
    rw [← sub_add_sub_cancel _ (∏ l, μ l ^ p)]
    exact (n j _ _).trans (max_le A (B.trans (mul_le_mul_of_nonneg_right i0 (pow_nonneg (r0 j) _))))
end
theorem gm_mono {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover (AbsoluteGrothendieck.L0.Qb p) Q) {J : Type} (v : J → AbsoluteValue T.KK ℝ) (D ζ) {r : J → ℝ} (r0 : ∀ j, 0 < r j) (K N U : Subgroup Q)
    {c c' : ℝ} (h : c ≤ c') : KillingClassForms T v D ζ r K N U c ⊆ KillingClassForms T v D ζ r K N U c' := by
  rintro ξ ⟨O, e, a, b, k, l⟩
  exact ⟨O, e, a, b, k, fun j => ⟨(l j).1, (l j).2.1, (l j).2.2.mono fun m s y t => (s y t).trans_le (mul_le_mul_of_nonneg_right h (r0 j).le)⟩⟩
theorem gm_of (xa : TowerAuxiliaryStatement) (g2 : G2) : RootsOfClassForms := by
  intro q a c₀ h₀
  choose! f f1 f2 using g2 q
  have hm : ∀ c < (1 : ℝ), max c (1 / 2) < 1 := fun c h => max_lt h (by norm_num)
  let g : ℝ → ℝ := fun c => max (f (max c (1 / 2))) (max c (1 / 2))
  have g1 : ∀ c < 1, g c < 1 := fun c h => max_lt (f1 _ (hm c h)) (hm c h)
  have g2 : ∀ c, c ≤ g c := fun c => (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨i0, i1⟩ := le_iterate_and_iterate_lt_one g g1 g2 a _ (hm _ h₀)
  generalize hε : g^[a] (max c₀ (1 / 2)) = ε at i0 i1
  have e2 : 1 / 2 ≤ ε := (le_max_right _ _).trans i0
  have e0 : 0 ≤ ε := le_trans (by norm_num) e2
  obtain ⟨c, c1, c2, c3⟩ : ∃ c < (1 : ℝ), ε ≤ c ∧ ε ≤ c ^ q ^ a := by
    have k : (ε ^ (((q ^ a + 1 : ℕ) : ℝ))⁻¹) ^ (q ^ a + 1) = ε := Real.rpow_inv_natCast_pow e0 (Nat.succ_ne_zero _)
    have l : ε ^ (((q ^ a + 1 : ℕ) : ℝ))⁻¹ < 1 := Real.rpow_lt_one e0 i1 (by positivity)
    have m : 0 ≤ ε ^ (((q ^ a + 1 : ℕ) : ℝ))⁻¹ := Real.rpow_nonneg e0 _
    exact ⟨_, l, k.symm.trans_le (pow_le_of_le_one m l.le (Nat.succ_ne_zero _)), k.symm.trans_le (pow_le_pow_of_le_one m l.le (Nat.le_succ _))⟩
  refine ⟨c, c1, ?_⟩
  intro p _ Y T J _ v D ζ r N U s h1 h2 h3 h4 h5 hq
  subst hq
  have hp : p.Prime := Fact.out
  have xa' := xa p Y T J v D ζ r N U s h1 h2 h3 h4 h5 N le_rfl
  have r0 j := (h5 j).2.2.1
  have n j := (h5 j).1
  have vp : ∀ j, v j p ≤ 1 / 2 := fun j => by
    rw [← map_natCast (algebraMap (AbsoluteGrothendieck.L0.Qb p) T.KK), (h5 j).2.1, ← map_natCast (algebraMap ℚ_[p] (AbsoluteGrothendieck.L0.Qb p)), norm_algebraMap', Padic.norm_p, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)
  have ps : ∀ c : ℝ, max c (1 / 2) > 0 := fun c => lt_max_of_lt_right (by norm_num)
  let X : ℝ → AddSubgroup T.KK := fun c => AddSubgroup.ofSub (KillingClassForms T v D ζ r N N U (max c (1 / 2))) ⟨0, (xa' _ (ps c) _ rfl).1⟩ fun x h y k =>
    sub_eq_add_neg x y ▸ ((xa' _ (ps c) _ rfl).2 x h).2 y k
  have b : ∀ c, ∀ x ∈ X c, ∀ j, v j x ≤ r j := fun c x ⟨_, _, _, _, _, l⟩ j => (l j).1
  refine ⟨fun j => (vp j).trans (e2.trans c2), fun m ξ hξ => ?_⟩
  have A := gm_ind hp v n r X b g g1 g2 (fun d hd x hx y hy => by
    obtain ⟨μ, k, l⟩ := f2 _ (hm d hd) p Y T J v D ζ r N U s h1 h2 h3 h4 h5 rfl x hx y hy
    refine ⟨μ, gm_mono T v D ζ r0 N N U ((le_max_left _ _).trans (le_max_left _ _)) k, fun j => (l j).trans ?_⟩
    have g0 : 0 ≤ g d := (ps d).le.trans (le_max_right _ _)
    calc _ ≤ (g d * r j) ^ p := (hp.odd_of_ne_two Y.odd).strictMono_pow.monotone (mul_le_mul_of_nonneg_right (le_max_left _ _) (r0 j).le)
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_of_le_one g0 (g1 d hd).le hp.ne_zero) (pow_nonneg (r0 j).le _)) a _ (hm _ h₀) fun j => (vp j).trans (le_max_right _ _)
  rw [hε] at A
  obtain ⟨μ, k, l⟩ : ∑ i, ∏ k, ξ i k ∈ gmP hp v n r (X ε) (b ε) a ε fun j => (vp j).trans e2 :=
    sum_mem fun i _ => A (ξ i) fun k => gm_mono T v D ζ r0 N N U ((le_max_left _ _).trans (le_max_left _ _)) (hξ i k)
  refine ⟨μ, gm_mono T v D ζ r0 N N U (max_le c2 (e2.trans c2)) k, fun j => (l j).trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right c3 (pow_nonneg (r0 j).le _)
end ProPGrothendieck.CurveTowers.T.K

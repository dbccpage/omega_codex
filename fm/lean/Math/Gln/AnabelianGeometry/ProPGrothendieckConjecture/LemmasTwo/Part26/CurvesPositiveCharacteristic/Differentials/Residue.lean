import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Differentials.EulerOperator

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res PowerSeries Finsupp Matrix AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical
section
variable {k : Type} [Field k]
theorem sd_m1 {A B : LaurentSeries k} {a b : ℤ} (hA : ∀ j < a, A.coeff j = 0) (hB : ∀ j < b, B.coeff j = 0) : (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun z hz n => ?_) fun n => ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_addAntidiagonal.1 hz
    have h1 := mt (hA z.1) h1
    have h2 := mt (hB z.2) h2
    exact absurd (Prod.ext (by simp only; omega) (by simp only; omega)) n
  · by_contra c
    exact n (Finset.mem_addAntidiagonal.2 ⟨left_ne_zero_of_mul c, right_ne_zero_of_mul c, rfl⟩)
theorem sd_m0 {A B : LaurentSeries k} {a b c : ℤ} (hA : ∀ j < a, A.coeff j = 0) (hB : ∀ j < b, B.coeff j = 0) (h : c < a + b) : (A * B).coeff c = 0 := by
  have := sd_m1 (a := c - b) (fun j l => hA j (by omega)) hB
  rwa [sub_add_cancel, hA _ (by omega), zero_mul] at this
variable {Y : Fn k}
theorem coeff_laurentExpansion_smul₂ (θ : Y.F →ₐ[k] LaurentSeries k) (c : k) (a : Y.F) (j : ℤ) : (θ (c • a)).coeff j = c * (θ a).coeff j := by
  rw [Algebra.smul_def, map_mul, θ.commutes, algebraMap_laurentSeries_eq_single₂, HahnSeries.coeff_single_zero_mul]
def sd_r (θ : Y.F →ₐ[k] LaurentSeries k) : Y.F →ₗ[k] k := ⟨⟨fun a => (θ a).coeff (-1), fun a b => by simp⟩, fun c a => coeff_laurentExpansion_smul₂ θ c a _⟩
theorem sd_up {V : Place k Y.F} {m n : ℤ} {a : Y.F} (h : OrderAtPlaceBound V m a) (l : n ≤ m) : OrderAtPlaceBound V n a := h.imp_right l.trans
theorem mem_riemannRochSpace_iff_forall_ord_ge {E : Dv k Y.F} {a : Y.F} : a ∈ LL E ↔ ∀ V, OrderAtPlaceBound V (-E V) a := forall_or_left.symm
variable [IsAlgClosed k]
theorem sd_0 {V : Place k Y.F} {a : Y.F} : a ∈ V.1 ↔ OrderAtPlaceBound V 0 a := ⟨fun h => .inr ((mem_iff_ord V a).1 h), fun h => h.elim (fun e => e ▸ zero_mem _) (mem_iff_ord V a).2⟩
theorem sd_L {V : Place k Y.F} {u : Y.F} {θ : Y.F →ₐ[k] LaurentSeries k} (h : IsExpansionAtPlace V u θ) : CurveTowers.S.p2L V.1 u (sd_r θ) := by
  have o : ord V u⁻¹ = -1 := by rw [ord_inv, ord_unif V h.1]
  have i : θ u⁻¹ = HahnSeries.single (-1) 1 := by
    rw [map_inv₀, h.2.1]
    exact inv_eq_of_mul_eq_one_right (by simp [HahnSeries.single_mul_single])
  refine ⟨V.2.1, by rw [mem_iff_ord, o]; omega, fun a n => ?_, fun a m => ?_, fun a m => (h.2.2 a 0).1 (sd_0.1 m) _ (by omega), ?_, fun j => ?_⟩
  · have a0 : a ≠ 0 := fun e => n (e ▸ zero_mem _)
    rw [mem_iff_ord] at n ⊢
    rw [ord_inv, ord_mul V a0 h.1.1, ord_unif V h.1]; omega
  · obtain ⟨c, e⟩ := exists_value_thm V m
    exact ⟨c, sd_0.2 (mul_eq_zero_or_add_le_ord_mul₂ ((val_lt_one_iff V _).1 e) (.inr o.ge))⟩
  · change (θ _).coeff _ = 1
    simp [i]
  · change (θ _).coeff _ = 0
    rw [map_pow, i, HahnSeries.single_pow, HahnSeries.coeff_single_of_ne]
    simp only [nsmul_eq_mul]; omega
omit [IsAlgClosed k] in
theorem sd_ex {E : Dv k Y.F} {P : Place k Y.F} (h : dm k (LL (E - single P 1)) ≠ dm k (LL E)) : ∃ f ∈ LL E, ¬ OrderAtPlaceBound P (-E P + 1) f := by
  by_contra c
  push Not at c
  refine h (congrArg _ (Set.ext fun f => ⟨fun m => mem_riemannRochSpace_iff_forall_ord_ge.2 fun V => sd_up (mem_riemannRochSpace_iff_forall_ord_ge.1 m V) ?_, fun m => mem_riemannRochSpace_iff_forall_ord_ge.2 fun V => ?_⟩))
  · rw [Finsupp.sub_apply, Finsupp.single_apply]; split_ifs <;> omega
  · rcases eq_or_ne P V with rfl | n
    · exact sd_up (c f m) (by simp only [Finsupp.sub_apply, Finsupp.single_eq_same]; omega)
    · simpa [n.symm] using mem_riemannRochSpace_iff_forall_ord_ge.1 m V
theorem sd_R {g : ℕ} (hg : IsRiemannGenus k Y.F g) (V : Place k Y.F) (m : ℕ) (a : Y.F) (h : OrderAtPlaceBound V (-(2 * g + m)) a) : ∃ ρ, OrderAtPlaceBound V (-(2 * g)) (ρ - a) ∧ ∀ W ≠ V, ρ ∈ W.1 := by
  induction m generalizing a with
  | zero => exact ⟨0, by simpa [OrderAtPlaceBound, ord_neg] using h, fun _ _ => zero_mem _⟩
  | succ m ih =>
    obtain ⟨f, f1, f2⟩ := sd_ex (E := single V (2 * g + m + 1 : ℤ)) (P := V) fun e => by
      have h1 := riemannRoch_of_two_mul_genus_sub_one_le_deg hg (D := single V (2 * g + m + 1 : ℤ)) (by rw [deg_single]; omega)
      have h2 := riemannRoch_of_two_mul_genus_sub_one_le_deg hg (D := single V (2 * g + m + 1 : ℤ) - single V 1) (by rw [deg_sub, deg_single, deg_single]; omega)
      rw [e, h1, deg_sub, deg_single, deg_single] at h2; omega
    have f3 := mem_riemannRochSpace_iff_forall_ord_ge.1 f1 V
    simp only [OrderAtPlaceBound, Finsupp.single_eq_same, not_or] at f2 f3
    obtain ⟨c, e⟩ := ord_value V f2.1 (by have := f3.resolve_left f2.1; push_cast; omega) h
    obtain ⟨ρ, r1, r2⟩ := ih _ (sd_up e (by push_cast; omega))
    refine ⟨ρ + c • f, by convert r1 using 1; ring, fun W n => add_mem (r2 W n) ?_⟩
    rw [Algebra.smul_def]
    exact mul_mem (W.2.1 c) (sd_0.2 (by simpa [n] using mem_riemannRochSpace_iff_forall_ord_ge.1 f1 W))
theorem sd_div {d : Derivation k Y.F Y.F} {K : Dv k Y.F} (hK : IsDivisorOfDualForm d K) {V : Place k Y.F} {u : Y.F} (hu : IsUnif V u) (e : ℤ) (h : Y.F) : OrderAtPlaceBound V e (h / d u) ↔ OrderAtPlaceBound V (e - K V) h := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp [OrderAtPlaceBound]
  have := hK V u hu
  simp only [OrderAtPlaceBound, h0, div_eq_zero_iff, this.1, false_or, ord_div V h0 this.1]
  omega
theorem sd_res (hl : FunctionFieldAuxiliaryStatement) {p g : ℕ} [Fact p.Prime] [CharP k p] {d : Derivation k Y.F Y.F} {x : Y.F} (dx : d x = 1) (hg : IsRiemannGenus k Y.F g) {K : Dv k Y.F} (hK : IsDivisorOfDualForm d K) {I : Type} [Fintype I] {P : I → Place k Y.F} {u : I → Y.F}
    {θ : I → Y.F →ₐ[k] LaurentSeries k} (hP : Function.Injective P) (hL : ∀ i, IsExpansionAtPlace (P i) (u i) (θ i)) {w : Y.F} (hw : ∀ V ∉ Set.range P, OrderAtPlaceBound V (-K V) w) : ∑ i, (θ i (w / d (u i))).coeff (-1) = 0 := by
  have : ∀ V, ∃ s t, IsExpansionAtPlace V s t ∧ ∀ i, P i = V → s = u i ∧ t = θ i := fun V => by
    by_cases c : ∃ i, P i = V
    · obtain ⟨i, rfl⟩ := c
      exact ⟨_, _, hL i, fun j e => hP e ▸ ⟨rfl, rfl⟩⟩
    · obtain ⟨s, hs⟩ := exists_isUnif_thm V
      obtain ⟨t, ht⟩ := (hl p k Y d x dx V s hs).1
      exact ⟨s, t, ht, fun i e => absurd ⟨i, e⟩ c⟩
  choose s t L e using this
  have pw : ∀ V (n : ℕ) a, OrderAtPlaceBound V (-n) a → a * s V ^ n ∈ V.1 := fun V n a h =>
    sd_0.2 (sd_up (mul_eq_zero_or_add_le_ord_mul₂ h (.inr le_rfl)) (by rw [ord_pow, ord_unif V (L V).1]; omega))
  have := CurveTowers.S.p2_sum (K := ⊤) (d := d) (fun V => sd_L (L V)) (fun _ => trivial) (fun V => (hK V _ (L V).1).1) (fun V a _ m => sd_0.2 (((L V).2.2 _ 0).2 fun j l => by
      rw [(hl p k Y d x dx V _ (L V).1).2 _ (L V)]
      rcases eq_or_ne j (-1) with rfl | n
      · simp
      · rw [((L V).2.2 _ 0).1 (sd_0.1 m) _ (by omega), mul_zero]))
    (fun V a _ => ⟨(-ord V a).toNat, pw _ _ _ (.inr (by omega))⟩) (fun a _ m => const_of_regular fun V => (mem_iff_ord V a).1 (m V))
    (fun V => ⟨2 * g, fun j => by
      obtain ⟨ρ, r1, r2⟩ := sd_R hg V (j + 1) ((s V)⁻¹ ^ (j + 1)) (.inr (by rw [ord_pow, ord_inv, ord_unif V (L V).1]; omega))
      exact ⟨ρ, trivial, pw _ _ _ (by exact_mod_cast r1), r2⟩⟩)
    (Finset.univ.image P ∪ ((finite_setOf_poles₃ w).toFinset ∪ (finite_setOf_poles₃ x).toFinset)) (f := w) (g := x) trivial trivial (fun V n => by
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_or, not_not] at n
      exact n.2)
  rw [← Finset.sum_subset Finset.subset_union_left fun V _ n => (sd_L (L V)).r0 _ (sd_0.2 (by
    rw [dx, mul_one, sd_div hK (L V).1, zero_sub]; exact hw V (by simpa using n))), Finset.sum_image fun a _ b _ e => hP e] at this
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [dx, mul_one, (e _ i rfl).1, (e _ i rfl).2]
  rfl
end
theorem sd_of : HS → FunctionFieldAuxiliaryStatement → RiemannRochWithForms → PrescribedPrincipalParts := by
  intro _ hl rk p _ k _ _ _ Y d x dx g t K hg ht hK I _ P u θ n φ hP hL
  have e1 : ∀ (m : I → ℤ) j, (∑ i, single (P i) (m i) : Dv k Y.F) (P j) = m j := fun m j => by simp [Finsupp.finset_sum_apply, Finsupp.single_apply, hP.eq_iff]
  have e0 : ∀ (m : I → ℤ), ∀ V ∉ Set.range P, (∑ i, single (P i) (m i) : Dv k Y.F) V = 0 := fun m V c => by
    rw [Finsupp.finset_sum_apply]
    exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun e => c ⟨i, e.symm⟩
  have A : ∀ E, ∀ h ∈ LL (K + E), ∀ i, ∀ j < -E (P i), (θ i (h / d (u i))).coeff j = 0 := fun E h m i =>
    ((hL i).2.2 _ _).1 ((sd_div hK (hL i).1 _ _).2 (sd_up (mem_riemannRochSpace_iff_forall_ord_ge.1 m _) (by rw [Finsupp.add_apply]; omega)))
  have R : ∀ f, (∀ V ∉ Set.range P, f ∈ V.1) → ∀ h ∈ LL (K + ∑ i, single (P i) (n i)), ∑ i, (θ i (h / d (u i)) * θ i f).coeff (-1) = 0 := fun f r h m => by
    simp only [← map_mul, div_mul_eq_mul_div]
    exact sd_res hl dx hg hK hP hL fun V c => sd_up (mul_eq_zero_or_add_le_ord_mul₂ (mem_riemannRochSpace_iff_forall_ord_ge.1 m V) (sd_0.1 (r V c))) (by rw [Finsupp.add_apply, e0 _ V c]; omega)
  refine ⟨fun H => ?_, fun ⟨f, r, c⟩ h m => (Finset.sum_congr rfl fun i _ => ?_).trans (R f r h m)⟩
  swap
  · rw [← sub_eq_zero, ← HahnSeries.coeff_sub, ← mul_sub]
    exact sd_m0 (A _ h m i) (b := n i) (fun j l => by rw [HahnSeries.coeff_sub, c i j l, sub_self]) (by rw [e1]; omega)
  obtain ⟨T, m, le, hT, z⟩ : ∃ (T : ℕ) (m : I → ℤ), (∀ i, m i ≤ n i) ∧ ∑ i, (n i - m i) = T ∧ ∀ i, ∀ j < m i, (φ i).coeff j = 0 :=
    ⟨_, fun i => min (n i) (φ i).order, fun i => min_le_left _ _, (Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => sub_nonneg.2 (min_le_left _ _))).symm,
      fun i j l => HahnSeries.coeff_eq_zero_of_lt_order (l.trans_le (min_le_right _ _))⟩
  induction T generalizing m φ with
  | zero =>
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (le i)).1 hT
    exact ⟨0, fun _ _ => zero_mem _, fun i j l => by rw [z i j (by have := this i (Finset.mem_univ i); omega)]; simp⟩
  | succ T ih =>
    obtain ⟨i, -, l⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hT.trans_ne (by omega))
    have l : m i + 1 ≤ n i := by have := le i; omega
    suffices ∃ f, (∀ V ∉ Set.range P, f ∈ V.1) ∧ (∀ i, ∀ j < m i, (θ i f).coeff j = 0) ∧ (θ i f).coeff (m i) = (φ i).coeff (m i) by
      obtain ⟨f, r, f1, f2⟩ := this
      obtain ⟨f', r', c⟩ := ih (fun i => φ i - θ i f) (fun h o => by simp only [mul_sub, HahnSeries.coeff_sub, Finset.sum_sub_distrib, H h o, R f r h o, sub_self])
        (fun j => m j + if j = i then 1 else 0) (fun j => by have := le j; split_ifs with c; exacts [c ▸ l, by omega])
        (by simp only [← sub_sub, Finset.sum_sub_distrib (fun i => n i - m i), hT]; simp) fun i' j o => by
          rw [HahnSeries.coeff_sub]
          by_cases c : j < m i'
          · rw [z _ _ c, f1 _ _ c, sub_self]
          · split_ifs at o with c'
            · subst c'
              rw [show j = m i' by omega, f2, sub_self]
            · omega
      exact ⟨f' + f, fun V o => add_mem (r' V o) (r V o), fun i j o => by simp [c i j o]⟩
    have G : ∀ a e, (∀ j < e, (θ i a).coeff j = 0) → ¬ OrderAtPlaceBound (P i) (e + 1) a → (θ i a).coeff e ≠ 0 := fun a e a1 a2 a3 => a2 (((hL i).2.2 _ _).2 fun j o => by
      rcases eq_or_ne j e with rfl | c
      exacts [a3, a1 j (by omega)])
    by_cases c : dm k (LL (-∑ i, single (P i) (m i) - single (P i) 1)) = dm k (LL (-∑ i, single (P i) (m i)))
    · obtain ⟨h, h1, h2⟩ := sd_ex (E := K + (∑ i, single (P i) (m i) + single (P i) 1)) (P := P i) fun e => by
        have k1 := rk p k Y d x dx g t K hg ht hK (-∑ i, single (P i) (m i) - single (P i) 1)
        have k2 := rk p k Y d x dx g t K hg ht hK (-∑ i, single (P i) (m i))
        rw [add_sub_assoc, add_sub_cancel_right] at e
        rw [c, deg_sub, deg_single, ← neg_add', sub_neg_eq_add, ← e] at k1
        rw [sub_neg_eq_add] at k2
        omega
      have a := A _ h h1
      simp only [Finsupp.add_apply, e1, Finsupp.single_apply, hP.eq_iff, if_true] at a h2
      have s := H h (mem_riemannRochSpace_iff_forall_ord_ge.2 fun V => sd_up (mem_riemannRochSpace_iff_forall_ord_ge.1 h1 V) (by
        by_cases o : V ∈ Set.range P
        · obtain ⟨j, rfl⟩ := o
          have := le j
          simp only [Finsupp.add_apply, e1, Finsupp.single_apply, hP.eq_iff]
          split_ifs with c
          exacts [by subst c; omega, by omega]
        · simp only [Finsupp.add_apply, e0 _ V o, Finsupp.single_apply, if_neg fun e : P i = V => o ⟨i, e⟩]
          omega))
      have b := a i
      rw [if_pos rfl] at b
      rw [Finset.sum_eq_single i (fun j _ o => sd_m0 (a j) (z j) (by rw [if_neg o.symm]; omega)) (by simp), show (-1 : ℤ) = -(m i + 1) + m i by ring, sd_m1 b (z i)] at s
      refine ⟨0, fun _ _ => zero_mem _, by simp, ?_⟩
      rw [(mul_eq_zero.1 s).resolve_left (G _ _ b fun o => h2 (sd_up ((sd_div hK (hL i).1 _ _).1 o) (by omega)))]
      simp
    · obtain ⟨f, f1, f2⟩ := sd_ex c
      have a : ∀ i, ∀ j < m i, (θ i f).coeff j = 0 := fun i => ((hL i).2.2 _ _).1 (by simpa only [Finsupp.neg_apply, neg_neg, e1] using mem_riemannRochSpace_iff_forall_ord_ge.1 f1 (P i))
      rw [Finsupp.neg_apply, neg_neg, e1] at f2
      refine ⟨((φ i).coeff (m i) / (θ i f).coeff (m i)) • f, fun V o => ?_, fun i j o => by rw [coeff_laurentExpansion_smul₂, a i j o, mul_zero], by rw [coeff_laurentExpansion_smul₂, div_mul_cancel₀ _ (G _ _ (a i) f2)]⟩
      rw [Algebra.smul_def]
      exact mul_mem (V.2.1 _) (sd_0.2 (by simpa only [Finsupp.neg_apply, neg_neg, e0 _ V o] using mem_riemannRochSpace_iff_forall_ord_ge.1 f1 V))
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar

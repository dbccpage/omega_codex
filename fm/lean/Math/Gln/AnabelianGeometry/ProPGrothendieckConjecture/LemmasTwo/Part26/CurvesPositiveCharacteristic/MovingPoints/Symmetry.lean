import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.MovingPoints.FactorisationDistinctCentres

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C PowerSeries Finsupp Matrix
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical
theorem sum_symm_eq_two_mul_sum_lt {g : ℕ} (f : Fin g → Fin g → ℤ) (s : ∀ i j, f i j = f j i) (z : ∀ i, f i i = 0) : ∑ j, ∑ i, f i j = 2 * ∑ j, ∑ i, if i < j then f i j else 0 := by
  rw [two_mul]
  nth_rewrite 3 [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  obtain h | rfl | h := lt_trichotomy i j
  · simp [h, h.not_gt]
  · simp [z]
  · simp [h, h.not_gt, s i j]
theorem familyDegree_of_determinantVanishes (_ : HS) (pb : CurvePullbackStatement) (lf : LF) (rk : RiemannRochWithForms) (wd : DeterminantVanishesWhereGraphsMeet) : FamilyDegree₂ := by
  intro p _ k _ _ _ Y d x dx g t K hg ht hK T n m n0 ⟨⟨ij, ⟨w, hw, w0⟩, D, r, v, l, dD, li, hv, l0, c0, c1, _⟩, _⟩
  have dK : deg K = 2 * g - 2 := by
    have a := rk p k Y d x dx g t K hg ht hK 0
    have b := rk p k Y d x dx g t K hg ht hK K
    rw [sub_self] at b
    rw [sub_zero, deg_zero] at a
    omega
  have ds : ∀ {Z : Fn k} {J : Type} [Fintype J] (f : J → Dv k Z.F), deg (∑ j, f j) = ∑ j, deg (f j) := fun f => map_sum (AddMonoidHom.mk' deg deg_add) f _
  choose u hu using exists_isUnif_thm (k := k) (F := Y.F)
  have po := fun j τ a => (((pb k Y T).2 (m j) u hu).2.2.1 τ a).2
  choose P P1 P2 using fun j => ((pb k Y T).2 (m j) u hu).2.2.2
  have : ∀ τ : Place k T.F, ∃ a, l a ≠ 0 ∧ ∀ b, OrderAtPlaceBound τ (ord τ (l a)) (l b) := fun τ => by
    obtain ⟨a, h, o⟩ := (Finset.univ.filter fun a => l a ≠ 0).exists_min_image (fun a => ord τ (l a)) ⟨0, by simp [l0]⟩
    exact ⟨a, by simpa using h, fun b => or_iff_not_imp_left.2 fun e => o b (by simpa using e)⟩
  choose α a0 a1 using this
  obtain ⟨H, eH⟩ : ∃ H : Dv k T.F, ∀ τ, ord τ (l (α τ)) = H τ :=
    ⟨.ofSupportFinite _ ((Set.finite_iUnion fun a => ord_finite (k := k) (l a)).subset fun τ h => Set.mem_iUnion.2 ⟨α τ, h⟩), fun _ => rfl⟩
  let ν : Option (Fin g) → ℕ := fun j => j.elim 1 fun _ => n
  choose l' e1 e2 using fun τ => local_factorisation_distinct_centres lf dx hg ht hK m ν l τ (a0 τ) ij hu hv (a1 τ) fun j r h => by
    cases j with
    | none => rwa [show r = 0 from Nat.lt_one_iff.1 h]
    | some j => exact c1 j r h
  have f0 : ∀ τ, ∑ a, l' τ a • v a ≠ 0 := fun τ e => by simpa [HasValueAtPlace₉, a0, Fintype.linearIndependent_iff.1 li _ e (α τ)] using e1 τ (α τ)
  have ex : ∀ τ, PushforwardPlaceDivisor m ν τ - D = dv k (∑ a, l' τ a • v a) := fun τ => eq_of_le_of_deg (fun Q => (e2 τ Q).1.resolve_left (f0 τ)) (by
    rw [deg_principal_divisor_eq_zero₃, deg_sub, dD, PushforwardPlaceDivisor, ds]; simp [deg_single, ν]; linarith)
  refine ⟨?_, D, fun τ => QuotientAddGroup.eq.2 ⟨_, f0 τ, ?_⟩⟩
  swap
  · rw [← ex, neg_add_eq_sub, add_comm]; simp [PushforwardPlaceDivisor, ν, Finset.smul_sum]
  let I : Place k T.F → _ → _ → ℤ := fun τ i j => if (m i).π τ = (m j).π τ then ord τ ((m i).ψ (u ((m j).π τ)) - (m j).ψ (u ((m j).π τ))) else 0
  have I0 : ∀ τ i, I τ i i = 0 := fun τ i => by simp [I, ord_zero]
  have Is : ∀ τ i j, I τ i j = I τ j i := fun τ i j => by
    by_cases h : (m i).π τ = (m j).π τ
    · simp only [I, h, if_true]; rw [← ord_neg, neg_sub]
    · simp [I, h, Ne.symm h]
  let N : _ → Dv k T.F := fun j => dv k (CoefficientAlongGraph t (m j).ψ l v (ν j)) - H + P j (D + (ν j : ℤ) • K)
  have eN : ∀ j τ, N j τ = ∑ i, ν i * I τ i j := fun j τ => by
    obtain ⟨b1, b2⟩ := (e2 τ _).2.2 j _ rfl rfl
    have b3 := not_or.1 (mt b2.1 (not_or.2 ⟨f0 τ, by rw [← principalDivisor_apply₂, ← ex]; simp⟩))
    have := le_antisymm (b1.resolve_left b3.1) (Int.lt_add_one_iff.1 (not_le.1 b3.2))
    rw [po j τ (d _), eH, Finset.sum_filter] at this
    simp only [N, I, Finsupp.add_apply, Finsupp.sub_apply, principalDivisor_apply₂, P1, ← this, Finsupp.smul_apply, (hK _ _ (hu _)).2, mul_ite, mul_zero, smul_eq_mul]
    ring
  have dN : ∀ j, deg (N j) = -deg H + (m j).dg * (n * g + 1 + ν j * (2 * g - 2)) := fun j => by
    rw [deg_add, deg_sub, deg_principal_divisor_eq_zero₃, P2, deg_add, deg_smul, dD, dK, zero_sub]
  have i1 := deg_mono (D := (n : ℤ) • ∑ j, N (some j)) (E := (2 * n ^ 2 : ℤ) • (dv k (of fun i j => (m (some i)).ψ (w j)).det + ∑ j, P (some j) K) + N none) fun τ => by
    have := (wd p k Y d x dx T g (fun i => m (some i)) u K w τ hu hw).resolve_left w0
    have s := sum_symm_eq_two_mul_sum_lt (fun i j => I τ (some i) (some j)) (fun _ _ => Is _ _ _) fun _ => I0 _ _
    simp only [Finset.sum_sub_distrib, Finset.sum_filter, ite_and] at this
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, eN, P1, principalDivisor_apply₂, smul_eq_mul, Fintype.sum_option, ν, Option.elim, I0, Finset.sum_add_distrib, ← Finset.mul_sum, s, Is τ none]
    have := mul_le_mul_of_nonneg_left this (show (0 : ℤ) ≤ 2 * n ^ 2 by positivity)
    simp only [I]
    push_cast
    linarith
  have i2 : ∑ j, (ν j : ℤ) * (m j).dg + deg H ≤ 0 := by
    obtain ⟨τ⟩ := exists_place (k := k) (F := T.F)
    have := infinite_places (k := k) (F := Y.F)
    obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset ((PushforwardPlaceDivisor m ν τ).support ∪ D.support)
    simp only [Finset.mem_union, not_or, notMem_support_iff] at hQ
    choose c hc using fun a => exists_value_thm Q (g := v a) ((hv a).elim (fun e => e ▸ zero_mem _) fun h => (mem_iff_ord _ _).2 (by simpa [hQ.2] using h Q))
    have z : ∀ {Z : Fn k} (V : Place k Z.F) (y : Fin (r + 1) → Z.F) (a b : _ → k), (∀ i, HasValueAtPlace₉ V (y i) (a i)) → HasValueAtPlace₉ V (∑ i, b i • y i) (∑ i, b i * a i) := fun V y a b h => by
      rw [HasValueAtPlace₉, map_sum, ← Finset.sum_sub_distrib]
      refine V.1.valuation.map_sum_lt one_ne_zero fun i _ => ?_
      rw [Algebra.smul_def, map_mul, ← mul_sub, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right ((V.1.valuation_le_one_iff _).2 (V.2.1 _)) zero_le (h i)
    have φ0 : ∑ a, c a • l a ≠ 0 := fun e => by
      have z1 := z τ _ _ c (e1 τ)
      have z2 := z Q _ _ (l' τ) hc
      simp only [← smul_mul_assoc, ← Finset.sum_mul, e, zero_mul, HasValueAtPlace₉, zero_sub, val_lt_one_iff, ord_neg, ord_const, neg_eq_zero, _root_.map_eq_zero, mul_comm (c _)] at z1
      rw [z1.resolve_right (by omega), HasValueAtPlace₉, map_zero, sub_zero, val_lt_one_iff, ← principalDivisor_apply₂, ← ex] at z2
      simp [f0, hQ] at z2
    have := deg_mono (D := ∑ j, (ν j : ℤ) • P j (Finsupp.single Q 1) + H) (E := dv k (∑ a, c a • l a)) fun τ => by
      refine le_of_eq_of_le ?_ (((e2 τ Q).2.1 c fun a => by simpa [hQ.2, HasValueAtPlace₉] using hc a).resolve_left φ0)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, P1, eH, Finset.sum_filter, smul_eq_mul, Finsupp.single_apply]
      congr! 2 with j
      by_cases h : Q = (m j).π τ
      · simp [← h]
      · simp [h, Ne.symm h]
    simpa [deg_add, ds, deg_smul, P2, deg_principal_divisor_eq_zero₃, deg_single, -natCast_zsmul] using this
  simp only [deg_smul, deg_add, ds, dN, deg_principal_divisor_eq_zero₃, P2, dK, Fintype.sum_option, ν, Option.elim, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at i1 i2
  obtain rfl | g0 := g.eq_zero_or_pos
  · simp
  have := mul_le_mul_of_nonneg_left i2 (show (0 : ℤ) ≤ n * g - 1 by have := Nat.mul_pos (Nat.pos_of_ne_zero n0) g0; omega)
  zify
  push_cast at *
  linarith
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar

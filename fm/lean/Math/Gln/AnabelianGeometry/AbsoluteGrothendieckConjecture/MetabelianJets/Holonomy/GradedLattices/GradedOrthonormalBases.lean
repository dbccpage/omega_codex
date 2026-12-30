import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.GradedLattices.OrthonormalBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.GradedLattices.Transfer

namespace AbsoluteGrothendieck.TM.HolonomyTower.Lat
variable {K F : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] [Group F] {h : ℕ}

theorem lt_proj (W N : Subgroup F) (fin : N.FiniteIndex) (nor : ∀ v ∈ W, ∀ y ∈ N, v * y * v⁻¹ ∈ N)
    (r : F → (Fin h → K) →ₗ[K] (Fin h → K)) (hr : ∀ x ∈ W, ∀ y ∈ W, ∀ u, r (x * y) u = r y (r x u))
    (hN : ∀ x ∈ N, ∀ u, r x u = u) (D : Set K) (S : Set (Fin h → K)) (h0 : (0 : Fin h → K) ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hs : ∀ a ∈ D, ∀ x ∈ S, a • x ∈ S) (hDn : ∀ n : ℕ, (n : K)⁻¹ ∈ D)
    (hrS : ∀ x ∈ W, ∀ u ∈ S, r x u ∈ S) :
    ∃ P : (Fin h → K) →ₗ[K] (Fin h → K), (∀ w ∈ W, ∀ u, P (r w u) = P u) ∧ (∀ w ∈ W, ∀ u, r w (P u) = P u) ∧
      (∀ u, (∀ w ∈ W, r w u = u) → P u = u) ∧ (∀ u ∈ S, P u ∈ S) ∧
      ∀ Q : (Fin h → K) →+ (Fin h → K), (∀ w ∈ W, ∀ u, Q (r w u) = Q u) → ∀ u, Q (P u) = Q u := by
  have : (N.subgroupOf W).Normal := ⟨fun y hy v => nor v v.2 y hy⟩
  obtain ⟨P, h1, h2, n, s, hn, hP⟩ := lt_avg (N.subgroupOf W) (fun w : W => r w)
    (fun x y u => hr x x.2 y y.2 u) (fun x hx u => hN x hx u)
  have e : ∀ u : Fin h → K, ∑ _j : Fin n, (n : K)⁻¹ • u = u := by
    intro u
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      mul_inv_cancel₀ hn, one_smul]
  refine ⟨P, fun w hw u => h1 ⟨w, hw⟩ u, fun w hw u => h2 ⟨w, hw⟩ u, fun u hu => ?_, fun u hu => ?_,
    fun Q hQ u => ?_⟩
  · rw [hP]
    simp only [map_smul, fun j => hu (s j) (s j).2]
    exact e u
  · rw [hP]
    exact Finset.sum_induction _ (· ∈ S) (fun a b ha hb => hadd a ha b hb) h0
      fun j _ => hrS _ (s j).2 _ (hs _ (hDn n) _ hu)
  · rw [hP, map_sum]
    simp only [fun j u => hQ (s j) (s j).2 u]
    rw [← map_sum, e]

theorem lt_gr (i : ℕ) (W : ℕ → Subgroup F) (anti : Antitone W) (fin : (W i).FiniteIndex)
    (nor : ∀ v ∈ W 0, ∀ y ∈ W i, v * y * v⁻¹ ∈ W i)
    (r : F → (Fin h → K) →ₗ[K] (Fin h → K)) (hr : ∀ x ∈ W 0, ∀ y ∈ W 0, ∀ u, r (x * y) u = r y (r x u))
    (hN : ∀ x ∈ W i, ∀ u, r x u = u) (D : Set K) (hD : Dense D) (S : Set (Fin h → K)) (h0 : (0 : Fin h → K) ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hs : ∀ a ∈ D, ∀ x ∈ S, a • x ∈ S) (hDn : ∀ n : ℕ, (n : K)⁻¹ ∈ D)
    (hD1 : (-1 : K) ∈ D) (hrS : ∀ x ∈ W 0, ∀ u ∈ S, r x u ∈ S) :
    ∃ (g : ℕ) (lv : Fin g → ℕ) (c : Fin g → Fin h → K), (∀ l, lv l ≤ i) ∧
      (∀ l, c l ∈ S ∧ ∀ w ∈ W (lv l), r w (c l) = c l) ∧ LinearIndependent K c ∧
      (∀ k, k ≤ i → ∀ x ∈ S, (∀ w ∈ W k, r w x = x) →
        ∃ a : Fin g → K, x = ∑ l, a l • c l ∧ ∀ l, k < lv l → a l = 0) ∧
      ∀ B : (Fin h → K) →+ (Fin h → K), (∀ x ∈ S, B x ∈ S) → (∀ x, ‖B x‖ ≤ ‖x‖) →
        (∀ k, ∀ w ∈ W k, ∃ w' ∈ W k, ∀ x, B (r w x) = r w' (B x)) →
        (∀ k, ∀ w' ∈ W k, ∃ w ∈ W k, ∀ x, B (r w x) = r w' (B x)) →
        ∀ l, ∃ a : Fin g → K, B (c l) = ∑ j, a j • c j ∧ ∀ j, ‖a j‖ ≤ 1 ∧ (lv j ≠ lv l → a j = 0) := by
  classical
  have hle : ∀ k, W k ≤ W 0 := fun k => anti (Nat.zero_le k)
  choose P P1 P2 P3 P4 P5 using fun k => lt_proj (W k) (W i) fin (fun v hv => nor v (hle k hv)) r
    (fun x hx y hy => hr x (hle k hx) y (hle k hy)) hN D S h0 hadd hs hDn fun x hx => hrS x (hle k hx)
  let T : ℕ → Set (Fin h → K) := fun k => {u | u ∈ S ∧ (∀ w ∈ W k, r w u = u) ∧ ∀ j, k = j + 1 → P j u = 0}
  choose n e he hb hsp using fun k => lt_on D hD (T k) ⟨h0, fun _ _ => map_zero _, fun _ _ => map_zero _⟩
    (fun x hx y hy => ⟨hadd x hx.1 y hy.1, fun w hw => by rw [map_add, hx.2.1 w hw, hy.2.1 w hw],
      fun j hj => by rw [map_add, hx.2.2 j hj, hy.2.2 j hj, add_zero]⟩)
    (fun a ha x hx => ⟨hs a ha x hx.1, fun w hw => by rw [map_smul, hx.2.1 w hw],
      fun j hj => by rw [map_smul, hx.2.2 j hj, smul_zero]⟩)
  let q := (Fintype.equivFin (Σ k : Fin (i + 1), Fin (n k))).symm
  have hsum : ∀ A : (Σ k : Fin (i + 1), Fin (n k)) → K,
      ∑ l, A (q l) • e (q l).1 (q l).2 = ∑ k : Fin (i + 1), ∑ j, A ⟨k, j⟩ • e k j := by
    intro A
    rw [Equiv.sum_comp q fun t => A t • e t.1 t.2, Fintype.sum_sigma]
  have emb : ∀ k, k ≤ i → ∀ x ∈ T k, ∃ a : Fin _ → K, x = ∑ l, a l • e (q l).1 (q l).2 ∧
      ∀ l, ‖a l‖ ≤ ‖x‖ ∧ (((q l).1 : ℕ) ≠ k → a l = 0) := by
    intro k hk x hx
    obtain ⟨k, rfl⟩ : ∃ k' : Fin (i + 1), (k' : ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
    obtain ⟨a, ha⟩ := hsp k x hx
    let A : (k' : Fin (i + 1)) → Fin (n k') → K := Pi.single k a
    refine ⟨fun l => A (q l).1 (q l).2, ?_, fun l => ?_⟩
    · rw [hsum fun t => A t.1 t.2, Finset.sum_eq_single k (fun b _ hb => by simp [A, hb]) (by simp)]
      simpa [A] using ha
    · beta_reduce
      generalize q l = t
      obtain ⟨k', j⟩ := t
      by_cases hk' : k' = k
      · subst hk'
        refine ⟨?_, fun h => absurd rfl h⟩
        simp only [A, Pi.single_eq_same]
        rw [ha]; exact hb _ a j
      · simp [A, hk']
  refine ⟨_, fun l => (q l).1, fun l => e (q l).1 (q l).2, fun l => Nat.lt_succ_iff.1 (q l).1.2,
    fun l => ⟨(he _ _).1.1, (he _ _).1.2.1⟩, ?_, ?_, fun B hB hBn hB1 hB2 l => ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun a ha => ?_
    have h1 := hsum fun t => a (q.symm t)
    simp only [Equiv.symm_apply_apply] at h1
    rw [ha] at h1
    have h2 : ∀ m : ℕ, ∀ k : Fin (i + 1), (k : ℕ) = m → ∑ j, a (q.symm ⟨k, j⟩) • e k j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        rintro k rfl
        have h3 := congrArg (P k) h1
        rw [map_zero, map_sum, Finset.sum_eq_single k ?_ (by simp), P3] at h3
        · exact h3.symm
        · intro w hw
          simp only [map_sum, map_smul, fun j => (he k j).1.2.1 w hw]
        · intro b _ hbk
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hbk) with h4 | h4
          · rw [ih b h4 b rfl, map_zero]
          · obtain ⟨b', hb'⟩ : ∃ b', (b : ℕ) = b' + 1 := ⟨b - 1, by omega⟩
            have h5 := P5 b' (P k).toAddMonoidHom fun w hw u => P1 k w (anti (by omega) hw) u
            simp only [LinearMap.toAddMonoidHom_coe] at h5
            rw [← h5]
            simp only [map_sum, map_smul, fun j => (he b j).1.2.2 b' hb', map_zero, smul_zero,
              Finset.sum_const_zero]
    intro l
    have h6 := hb _ (fun j => a (q.symm ⟨(q l).1, j⟩)) (q l).2
    rw [h2 _ _ rfl, norm_zero] at h6
    simpa using h6
  · intro k
    induction k with
    | zero =>
      intro hk x hx hI
      obtain ⟨a, ha, hl⟩ := emb 0 hk x ⟨hx, hI, fun j hj => by omega⟩
      exact ⟨a, ha, fun l hl' => (hl l).2 hl'.ne'⟩
    | succ k ih =>
      intro hk x hx hI
      obtain ⟨a, ha, hl⟩ := ih (by omega) (P k x) (P4 k x hx) fun w hw => P2 k w hw x
      obtain ⟨a', ha', hl'⟩ := emb (k + 1) hk (x + (-1 : K) • P k x) ⟨hadd _ hx _ (hs _ hD1 _ (P4 k x hx)),
        fun w hw => by rw [map_add, map_smul, hI w hw, P2 k w (anti (Nat.le_succ k) hw)],
        fun j hj => by
          obtain rfl : k = j := by omega
          rw [map_add, map_smul, P3 k (P k x) fun w hw => P2 k w hw x]; simp⟩
      refine ⟨a + a', ?_, fun l hkl => ?_⟩
      · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        rw [← ha, ← ha']; simp
      · rw [Pi.add_apply, hl l (by omega), (hl' l).2 hkl.ne', add_zero]
  · have hc := he _ (q l).2
    obtain ⟨a, ha, hl⟩ := emb (q l).1 (Nat.lt_succ_iff.1 (q l).1.2) (B (e (q l).1 (q l).2)) ⟨hB _ hc.1.1,
      fun w' hw' => by
        obtain ⟨w, hw, hx⟩ := hB2 _ w' hw'
        rw [← hx, hc.1.2.1 w hw],
      fun j hj => by
        have h5 := P5 j ((P j).toAddMonoidHom.comp B) (fun w hw u => by
          obtain ⟨w', hw', hx⟩ := hB1 _ w hw
          simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
          rw [hx, P1 j w' hw']) (e (q l).1 (q l).2)
        rw [hc.1.2.2 j hj, map_zero] at h5
        exact h5.symm⟩
    exact ⟨a, ha, fun j => ⟨(hl j).1.trans ((hBn _).trans hc.2), (hl j).2⟩⟩

end AbsoluteGrothendieck.TM.HolonomyTower.Lat

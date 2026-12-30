import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.KummerCovering

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClassGroupPTorsion.C Finsupp
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
theorem lb_inj {A : Type} [AddCommGroup A] {n j : ℕ} (co : Nat.Coprime j n) {e : A} (hj : j • e = 0) (hn : n • e = 0) : e = 0 := by
  obtain ⟨a, b, h⟩ := Nat.isCoprime_iff_coprime.2 co
  have : (1 : ℤ) • e = 0 := by rw [← h, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hj, hn, smul_zero, smul_zero, add_zero]
  simpa using this
theorem lb_cnt {A : Type} [AddCommGroup A] {n : ℕ} (hn : n.Prime) {S Θ B : Set A} (hS : ∀ c, c ∈ S ↔ n • c = 0) (fin : S.Finite) (hΘ : Θ ⊆ S) (hB : B ⊆ S) {C₁ C₂ : ℕ}
    (h1 : Θ.ncard * n ^ 2 ≤ C₁ * S.ncard) (h2 : B.ncard * n ^ 2 ≤ C₂ * S.ncard) (big : 2 * (n * C₁ + C₂) < n ^ 2) {c₀ : A} (h0 : c₀ ∈ S) :
    ∃ c ∈ S, ((∀ j : ℕ, ¬ n ∣ j → j • c ∉ Θ) ∧ -c ∉ B) ∧ (∀ j : ℕ, ¬ n ∣ j → j • (c + c₀) ∉ Θ) ∧ -(c + c₀) ∉ B := by
  classical
  rw [Set.ncard_eq_toFinset_card Θ (fin.subset hΘ), Set.ncard_eq_toFinset_card S fin] at h1
  rw [Set.ncard_eq_toFinset_card B (fin.subset hB), Set.ncard_eq_toFinset_card S fin] at h2
  obtain ⟨bad, hbad⟩ : ∃ bad : Finset A, bad = ((Finset.Ico 1 n).biUnion fun j => fin.toFinset.filter fun c => j • c ∈ Θ) ∪ fin.toFinset.filter fun c => -c ∈ B := ⟨_, rfl⟩
  have c1 : ∀ j ∈ Finset.Ico 1 n, (fin.toFinset.filter fun c => j • c ∈ Θ).card ≤ (fin.subset hΘ).toFinset.card := fun j hj => by
    obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
    refine Finset.card_le_card_of_injOn (fun c => j • c) (fun c hc => (Set.Finite.mem_toFinset _).2 (Finset.mem_filter.1 hc).2) fun c hc c' hc' e => ?_
    have m := (hS c).1 ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hc).1)
    have m' := (hS c').1 ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hc').1)
    exact sub_eq_zero.1 (lb_inj (((Nat.Prime.coprime_iff_not_dvd hn).2 (Nat.not_dvd_of_pos_of_lt j1 j2)).symm) (by rw [smul_sub]; exact sub_eq_zero.2 e) (by rw [smul_sub, m, m', sub_zero]))
  have c2 : (fin.toFinset.filter fun c => -c ∈ B).card ≤ (fin.subset hB).toFinset.card :=
    Finset.card_le_card_of_injOn (fun c => -c) (fun c hc => (Set.Finite.mem_toFinset _).2 (Finset.mem_filter.1 hc).2) fun c _ c' _ e => neg_injective e
  have cb : bad.card ≤ n * (fin.subset hΘ).toFinset.card + (fin.subset hB).toFinset.card := by
    rw [hbad]
    refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_biUnion_le_card_mul _ _ _ c1).trans (Nat.mul_le_mul_right _ ?_)) c2)
    rw [Nat.card_Ico]
    omega
  have np : 0 < fin.toFinset.card := Finset.card_pos.2 ⟨c₀, (Set.Finite.mem_toFinset _).2 h0⟩
  have lt : (bad ∪ bad.image fun c => c - c₀).card < fin.toFinset.card := by
    refine lt_of_le_of_lt ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)) ?_
    have e1 : (bad.card + bad.card) * n ^ 2 ≤ 2 * (n * C₁ + C₂) * fin.toFinset.card := by nlinarith [Nat.mul_le_mul_right (n ^ 2) cb, Nat.mul_le_mul_left n h1]
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt e1 (by rw [mul_comm fin.toFinset.card]; exact Nat.mul_lt_mul_of_pos_right big np))
  obtain ⟨c, cS, cn⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  rw [Finset.mem_union, not_or] at cn
  have gd : ∀ c ∈ S, c ∉ bad → (∀ j : ℕ, ¬ n ∣ j → j • c ∉ Θ) ∧ -c ∉ B := fun c cS cb => by
    have cS' := (Set.Finite.mem_toFinset fin).2 cS
    refine ⟨fun j hj q => cb ?_, fun q => cb ?_⟩
    · have e : j • c = (j % n) • c := by
        conv_lhs => rw [← Nat.div_add_mod j n, add_smul, mul_comm, mul_smul, (hS c).1 cS, smul_zero, zero_add]
      rw [hbad]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j % n, Finset.mem_Ico.2 ⟨Nat.pos_of_ne_zero fun z => hj (Nat.dvd_of_mod_eq_zero z), Nat.mod_lt _ hn.pos⟩, Finset.mem_filter.2 ⟨cS', e ▸ q⟩⟩)
    · rw [hbad]
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨cS', q⟩)
  have cS' := (Set.Finite.mem_toFinset fin).1 cS
  exact ⟨c, cS', gd c cS' cn.1, gd _ ((hS _).2 (by rw [smul_add, (hS c).1 cS', (hS _).1 h0, add_zero])) fun q => cn.2 (Finset.mem_image.2 ⟨_, q, add_sub_cancel_right _ _⟩)⟩
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k}
theorem lb_bd (E : Dv k Y.F) : Bd (fun _ : Place k Y.F => (1 : Matrix (Fin 1) (Fin 1) Y.F)) E ↔ 0 < dm k (LL E) := by
  rw [riemannRochDim_pos_iff]
  constructor
  · rintro ⟨v, v0, h⟩
    have n0 : v 0 ≠ 0 := fun e => v0 (funext fun i => by rw [Subsingleton.elim i 0, e]; rfl)
    refine ⟨v 0, n0, fun V => ?_⟩
    have := h V 0
    rw [Matrix.one_mulVec] at this
    exact this.resolve_left n0
  · rintro ⟨f, f0, h⟩
    exact ⟨fun _ => f, fun e => f0 (congrFun e 0), fun V i => by rw [Matrix.one_mulVec]; exact Or.inr (h V)⟩
omit [IsAlgClosed k] in
theorem isBundleWithSection_one : IsBundleWithSection (fun _ : Place k Y.F => (1 : Matrix (Fin 1) (Fin 1) Y.F)) := ⟨fun _ => by simp, by simp⟩
theorem lb_e0 {g : ℕ} (hg : IsRiemannGenus k Y.F g) (g3 : 3 ≤ g) : ∃ E : Dv k Y.F, deg E = 2 ∧ dm k (LL E) = 0 := by
  obtain ⟨D, d1, d2⟩ := exists_deg_eq_genus_sub_one_dim_eq_zero hg
  obtain ⟨Q⟩ := exists_place (k := k) (F := Y.F)
  exact ⟨D - single Q ((g : ℤ) - 3), by rw [deg_sub, deg_single, d1]; ring, Nat.le_zero.1 (d2 ▸ riemannRochDim_mono (sub_le_self _ (single_nonneg.2 (by omega))))⟩
theorem dim_canonical_add_separates_two_points {g : ℕ} {K : Dv k Y.F} (rk : ∀ D : Dv k Y.F, (dm k (LL D) : ℤ) - dm k (LL (K - D)) = deg D + 1 - g) {E : Dv k Y.F} (dE : deg E = 0) (x x' : Place k Y.F)
    (h : dm k (LL (single x 1 + single x' 1 + -E)) = 0) : dm k (LL (-E)) = 0 ∧ dm k (LL (K + E - single x 1)) < dm k (LL (K + E)) ∧ dm k (LL (K + E - single x 1 - single x' 1)) < dm k (LL (K + E - single x 1)) := by
  have a1 : dm k (LL (single x 1 + -E)) = 0 := Nat.le_zero.1 (h ▸ riemannRochDim_mono (add_le_add_left (le_add_of_nonneg_right (single_nonneg.2 zero_le_one)) _))
  have a0 : dm k (LL (-E)) = 0 := Nat.le_zero.1 (a1 ▸ riemannRochDim_mono (le_add_of_nonneg_left (single_nonneg.2 zero_le_one)))
  have r0 := rk (-E)
  have r1 := rk (single x 1 + -E)
  have r2 := rk (single x 1 + single x' 1 + -E)
  rw [show K - -E = K + E by abel, a0, deg_neg, dE] at r0
  rw [show K - (single x 1 + -E) = K + E - single x 1 by abel, a1, deg_add, deg_neg, dE, deg_single] at r1
  rw [show K - (single x 1 + single x' 1 + -E) = K + E - single x 1 - single x' 1 by abel, h, deg_add, deg_add, deg_neg, dE, deg_single, deg_single] at r2
  exact ⟨a0, by omega, by omega⟩
theorem lb_ex {D : Dv k Y.F} {x : Place k Y.F} (h : dm k (LL (D - single x 1)) < dm k (LL D)) : ∃ s, s ≠ 0 ∧ (∀ V, -D V ≤ ord V s) ∧ ord x s = -D x := by
  classical
  by_contra no
  push Not at no
  have := finiteDimensional_riemannRochSpace₂ (D - single x 1)
  have le : RiemannRochSubmodule₅ D ≤ RiemannRochSubmodule₅ (D - single x 1) := fun s hs => by
    by_cases s0 : s = 0
    · exact s0 ▸ zero_mem _
    have hs' := ((mem_riemannRochSpace D s).1 hs).resolve_left s0
    refine (mem_riemannRochSpace _ s).2 (Or.inr fun V => ?_)
    rw [Finsupp.sub_apply, single_apply]
    split_ifs with e
    · have := no s s0 hs'
      have := hs' x
      rw [← e]
      omega
    · have := hs' V
      omega
  have := Submodule.finrank_mono le
  rw [← riemannRochDim_eq_finrank, ← riemannRochDim_eq_finrank] at this
  omega
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar

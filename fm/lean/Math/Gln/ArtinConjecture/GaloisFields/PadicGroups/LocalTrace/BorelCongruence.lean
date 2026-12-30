import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.ClearingEntries
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.loctrin
variable {x : LocalCorrespondence.LF} {n : ℕ}

def BorelSubgroup₂ : Subgroup (GL (Fin n) x.K) where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := fun hg hh => Matrix.BlockTriangular.mul hg hh
  inv_mem' := fun {g} hg => by
    haveI : Invertible g.val := g.isUnit.invertible
    show (g⁻¹).val.BlockTriangular id
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

theorem mem_Bor {g : GL (Fin n) x.K} : g ∈ BorelSubgroup₂ ↔ g.val.BlockTriangular id := Iff.rfl

theorem BorelSubgroup₂.zero {g : GL (Fin n) x.K} (hg : g ∈ BorelSubgroup₂) {a b : Fin n} (h : b < a) : g.val a b = 0 := hg h

theorem BorelSubgroup₂.diag_mul {g h : GL (Fin n) x.K} (hg : g ∈ BorelSubgroup₂) (hh : h ∈ BorelSubgroup₂) (a : Fin n) :
    (g * h).val a a = g.val a a * h.val a a := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a]
  · intro c _ hc
    rcases lt_or_gt_of_ne hc with h' | h'
    · rw [BorelSubgroup₂.zero hg h', zero_mul]
    · rw [BorelSubgroup₂.zero hh h', mul_zero]
  · simp

theorem BorelSubgroup₂.diag_ne {g : GL (Fin n) x.K} (hg : g ∈ BorelSubgroup₂) (a : Fin n) : g.val a a ≠ 0 := fun h => by
  have := BorelSubgroup₂.diag_mul hg (inv_mem hg) a
  rw [mul_inv_cancel, h, zero_mul, Units.val_one, Matrix.one_apply_eq] at this
  exact one_ne_zero this

theorem dg_mem_Bor (d : Fin n → x.Kˣ) : dg d ∈ BorelSubgroup₂ := Matrix.blockTriangular_diagonal _

theorem Hs_Bor {Q : Fin n → Fin n → Prop} (hQ : IsTransitiveUpperPositions Q) {M : ℕ} {e : Fin n → ℤ} {g : GL (Fin n) x.K}
    (hg : g ∈ ShiftedLevelSubgroup Q hQ M e) : g ∈ BorelSubgroup₂ := fun a b (h : b < a) =>
  (show HasShiftedLevelShape Q M e g.val from hg).2.1 a b (ne_of_gt h) fun hq => lt_asymm h (hQ.lt _ _ hq)

theorem iwasawa_decomposition₅ (g : GL (Fin n) x.K) : ∃ b ∈ BorelSubgroup₂, ∃ k ∈ PrincipalCongruenceSubgroup₈ 0, g = b * k := by
  obtain ⟨k, hk, H⟩ := SymplecticTransfer.exists_upper (F := x.F) (v := x.v) g n
  refine ⟨g * k, fun a b h => H a b h (by omega), k⁻¹, inv_mem (mem_integralGL_iff_mem_principalCongruenceSubgroup.1 ?_), (mul_inv_cancel_right g k).symm⟩
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk

def PermutationMatrix₃ (w : Equiv.Perm (Fin n)) : GL (Fin n) x.K := SymplecticTransfer.permGL x.K w

theorem mul_permutationMatrix_apply (w : Equiv.Perm (Fin n)) (g : GL (Fin n) x.K) (i j : Fin n) : (g * PermutationMatrix₃ w).val i j = g.val i (w j) :=
  SymplecticTransfer.mul_permGL w g i j
theorem Pm_inv_mul_apply₂ (w : Equiv.Perm (Fin n)) (g : GL (Fin n) x.K) (i j : Fin n) :
    ((PermutationMatrix₃ w)⁻¹ * g).val i j = g.val (w i) j := SymplecticTransfer.permGL_inv_mul w g i j
theorem permutationMatrix_val₂ (w : Equiv.Perm (Fin n)) (i j : Fin n) : (PermutationMatrix₃ w : GL (Fin n) x.K).val i j = if i = w j then 1 else 0 := by
  have := mul_permutationMatrix_apply w (1 : GL (Fin n) x.K) i j
  rwa [one_mul, Units.val_one, Matrix.one_apply] at this
theorem permutationMatrix_conj_apply (w : Equiv.Perm (Fin n)) (g : GL (Fin n) x.K) (i j : Fin n) :
    (PermutationMatrix₃ w * g * (PermutationMatrix₃ w)⁻¹).val i j = g.val (w.symm i) (w.symm j) := by
  have h : ((PermutationMatrix₃ w)⁻¹ * (PermutationMatrix₃ w * g * (PermutationMatrix₃ w)⁻¹) * PermutationMatrix₃ w).val (w.symm i) (w.symm j) = g.val (w.symm i) (w.symm j) := by
    congr 2; group
  rw [mul_permutationMatrix_apply, Pm_inv_mul_apply₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h
theorem Pm_mem_Kc_zero (w : Equiv.Perm (Fin n)) : (PermutationMatrix₃ w : GL (Fin n) x.K) ∈ PrincipalCongruenceSubgroup₈ 0 := by
  refine mem_integralGL_iff_mem_principalCongruenceSubgroup.1 ?_
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.permGL_mem (v := x.v) w

theorem v_det_le {ι : Type} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι x.K}
    (h : ∀ i j, Valued.v (X i j) ≤ 1) : Valued.v X.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ fun s _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;>
  · simp only [hs, one_smul, Units.neg_smul, Valuation.map_neg, map_prod]
    exact Finset.prod_le_one' fun a _ => h _ _

theorem v_det_congr {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι x.K} {a : ℤ}
    (hX : ∀ i j, Valued.v (X i j) ≤ 1) (hY : ∀ i j, Valued.v (Y i j) ≤ 1)
    (h : ∀ i j, Valued.v (X i j - Y i j) ≤ ee a) : Valued.v (X.det - Y.det) ≤ ee a := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun s _ => ?_
  have key : ∀ S : Finset ι, Valued.v ((∏ i ∈ S, X (s i) i) - ∏ i ∈ S, Y (s i) i) ≤ ee a := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        show X (s i) i * (∏ i ∈ S, X (s i) i) - Y (s i) i * (∏ i ∈ S, Y (s i) i) =
          (X (s i) i - Y (s i) i) * (∏ i ∈ S, X (s i) i) + Y (s i) i * ((∏ i ∈ S, X (s i) i) - ∏ i ∈ S, Y (s i) i)
          by ring]
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]; refine (mul_le_mul' (h _ _) ?_).trans (mul_one _).le
        rw [map_prod]; exact Finset.prod_le_one' fun a _ => hX _ _
      · rw [map_mul]; exact (mul_le_mul' (hY _ _) ih).trans (one_mul _).le
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;>
    simp only [hs, one_smul, Units.neg_smul, neg_sub_neg, Valuation.map_sub_swap] <;>
    first | exact key _ | (rw [Valuation.map_sub_swap]; exact key _)

theorem v_det_K0 {g : GL (Fin n) x.K} (hg : g ∈ PrincipalCongruenceSubgroup₈ 0) : Valued.v g.val.det = 1 := by
  have h1 := v_det_le (X := g.val) fun i j => ((mem_K0.1 hg).1 i j).trans valuationPower_zero.le
  have h2 := v_det_le (X := (g⁻¹).val) fun i j => ((mem_K0.1 hg).2 i j).trans valuationPower_zero.le
  refine le_antisymm h1 ?_
  have h3 : (1 : WithZero (Multiplicative ℤ)) = Valued.v g.val.det * Valued.v (g⁻¹).val.det := by
    rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
  rw [h3]; exact mul_le_of_le_one_right' h2

theorem K0_of {g : GL (Fin n) x.K} (h : ∀ i j, Valued.v (g.val i j) ≤ 1) (hd : Valued.v g.val.det = 1) :
    g ∈ PrincipalCongruenceSubgroup₈ 0 := by
  refine mem_K0.2 ⟨fun i j => (h i j).trans valuationPower_zero.ge, fun a b => ?_⟩
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv',
    map_inv₀, hd, inv_one, one_mul, Matrix.adjugate_apply, valuationPower_zero]
  refine v_det_le fun c d => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h c d

theorem lowerL {M : ℕ} (hM : 1 ≤ M) {L β k : GL (Fin n) x.K} (hd : ∀ a, L.val a a = 1)
    (hup : ∀ a b, a < b → Valued.v (L.val a b) ≤ ee M) (hβ : β ∈ BorelSubgroup₂) (hk : k ∈ PrincipalCongruenceSubgroup₈ M) (e : β * L = k) :
    EntriesValuationLe₄ (M : ℤ) (L.val - 1) := by
  have main : ∀ i : ℕ, ∀ a : Fin n, n ≤ a.val + i → ∀ b, Valued.v ((L.val - 1) a b) ≤ ee M := by
    intro i
    induction i with
    | zero => intro a h; exact absurd a.2 (by omega)
    | succ i ih =>
      intro a ha b
      rw [Matrix.sub_apply]
      obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => Valued.v (β.val a l)) ⟨a, Finset.mem_univ _⟩
      set B := Valued.v (β.val a l)
      have heq : ∀ b, k.val a b = β.val a b + ∑ l, β.val a l * (L.val - 1) l b := fun b => by
        rw [← e, Units.val_mul, Matrix.mul_apply]
        simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, add_sub_cancel]
      have hs : ∀ b, a ≤ b → Valued.v (∑ l, β.val a l * (L.val - 1) l b) ≤ B * ee M := fun b hab => by
        refine Valuation.map_sum_le _ fun c _ => ?_
        rw [map_mul]
        rcases lt_trichotomy c a with h | h | h
        · rw [BorelSubgroup₂.zero hβ h]; simp
        · refine mul_le_mul' (hl c (Finset.mem_univ _)) ?_
          subst h
          rw [Matrix.sub_apply]
          rcases eq_or_lt_of_le hab with h | h
          · subst h; rw [hd, Matrix.one_apply_eq, sub_self]; simp
          · rw [Matrix.one_apply_ne (ne_of_lt h), sub_zero]; exact hup _ _ h
        · exact mul_le_mul' (hl c (Finset.mem_univ _))
            (ih c (by have : a.val < c.val := h; omega) b)
      have hk' : ∀ b, Valued.v (k.val a b - (1 : Matrix (Fin n) (Fin n) x.K) a b) ≤ ee M := fun b => hk.2.2 a b
      have hβb : ∀ b, a ≤ b → Valued.v (β.val a b - (1 : Matrix (Fin n) (Fin n) x.K) a b) ≤ max (ee M) (B * ee M) :=
        fun b hab => by
          have : β.val a b - (1 : Matrix (Fin n) (Fin n) x.K) a b =
              (k.val a b - (1 : Matrix (Fin n) (Fin n) x.K) a b) - ∑ l, β.val a l * (L.val - 1) l b := by
            rw [heq b]; ring
          rw [this]
          exact Valuation.map_sub_le _ ((hk' b).trans (le_max_left _ _)) ((hs b hab).trans (le_max_right _ _))
      have hB : B ≤ 1 := by
        by_contra hB
        rw [not_le] at hB
        have hlt : max (ee (M : ℤ)) (B * ee M) < B := by
          refine max_lt (lt_trans (ee_lt_one_of_pos (by omega)) hB) ?_
          exact mul_lt_of_lt_one_right (lt_trans zero_lt_one hB) (ee_lt_one_of_pos (by omega))
        by_cases hla : a ≤ l
        · have h1 := hβb l hla
          have h2 : Valued.v ((β.val a l - (1 : Matrix (Fin n) (Fin n) x.K) a l) + (1 : Matrix (Fin n) (Fin n) x.K) a l) < B :=
            lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt h1 hlt) (by
              rw [Matrix.one_apply]; split_ifs <;> simp [hB, lt_trans zero_lt_one hB]))
          rw [sub_add_cancel] at h2
          exact lt_irrefl _ h2
        · have h0 := BorelSubgroup₂.zero hβ (not_le.1 hla)
          rw [show B = Valued.v (β.val a l) from rfl, h0, map_zero] at hB
          exact absurd hB (not_lt.2 zero_le')
      rcases lt_trichotomy a b with h | h | h
      · rw [Matrix.one_apply_ne (ne_of_lt h), sub_zero]; exact hup a b h
      · subst h; rw [hd, Matrix.one_apply_eq, sub_self]; simp
      · have haa : Valued.v (β.val a a) = 1 := by
          have h1 := hβb a le_rfl
          rw [Matrix.one_apply_eq] at h1
          have h2 : Valued.v (β.val a a - 1) < Valued.v (1 : x.K) := by
            rw [map_one]
            refine lt_of_le_of_lt h1 (max_lt (ee_lt_one_of_pos (by omega)) (lt_of_le_of_lt (mul_le_mul' hB le_rfl) ?_))
            rw [one_mul]; exact ee_lt_one_of_pos (by omega)
          exact (Valuation.map_eq_of_sub_lt _ h2).trans (map_one _)
        have h3 : Valued.v (β.val a a * (L.val - 1) a b) ≤ ee M := by
          have e' : β.val a a * (L.val - 1) a b = k.val a b -
              ∑ c ∈ Finset.univ.erase a, β.val a c * (L.val - 1) c b := by
            rw [heq b, BorelSubgroup₂.zero hβ h, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]; ring
          rw [e']
          refine Valuation.map_sub_le _ ?_ (Valuation.map_sum_le _ fun c hc => ?_)
          · simpa [Matrix.one_apply_ne (ne_of_gt h)] using hk' b
          · rw [map_mul]
            rcases lt_or_gt_of_ne (Finset.mem_erase.1 hc).1 with h' | h'
            · rw [BorelSubgroup₂.zero hβ h']; simp
            · exact (mul_le_mul' ((hl c (Finset.mem_univ _)).trans hB)
                (ih c (by have : a.val < c.val := h'; omega) b)).trans (one_mul _).le
        rwa [map_mul, haa, one_mul, Matrix.sub_apply] at h3
  exact fun a b => main n a (by omega) b

end ArtinGaloisProofs.loctrin

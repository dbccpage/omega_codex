import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.LocalBlockClearing
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UOperatorLatticeComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems (comp IsProd)

variable {B : Base} {D : Datum B}

def HasDivisibleLastEntries (w : RamanujanSelberg.Pl D.K) (b : GL (Fin D.N) (w.adicCompletion D.K)) : Prop :=
  ∀ j, j ≠ lastIndex₂ D →
    Valued.v (if Str D w then b.val j (lastIndex₂ D) else b.val (lastIndex₂ D) j) ≤ WithZero.exp (-1 : ℤ)

theorem hasDivisibleLastEntries_inv {w : RamanujanSelberg.Pl D.K} {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ IntegralGeneralLinear₃ D w) (h : HasDivisibleLastEntries w g) :
    HasDivisibleLastEntries w g⁻¹ := by
  intro j hj
  by_cases hS : Str D w
  · rw [if_pos hS]
    have hd : Valued.v (g.val (lastIndex₂ D) (lastIndex₂ D)) = 1 := by
      obtain ⟨k, hk⟩ := col_unit hg (lastIndex₂ D)
      by_cases hkL : k = lastIndex₂ D
      · exact hkL ▸ hk
      · have h' := h k hkL
        rw [if_pos hS, hk, ← WithZero.exp_zero, WithZero.exp_le_exp] at h'
        omega
    have hs : (g⁻¹.val * g.val) j (lastIndex₂ D) = 0 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_ne hj]
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastIndex₂ D))] at hs
    have e := congrArg Valued.v (eq_neg_of_add_eq_zero_left hs)
    rw [map_mul, hd, mul_one, Valuation.map_neg] at e
    rw [e]
    refine Valuation.map_sum_le _ fun k hk => ?_
    rw [map_mul]
    have h' := h k (Finset.ne_of_mem_erase hk)
    rw [if_pos hS] at h'
    exact (mul_le_of_le_one_left' (hg.2 j k)).trans h'
  · rw [if_neg hS]
    have hd : Valued.v (g.val (lastIndex₂ D) (lastIndex₂ D)) = 1 := by
      obtain ⟨k, hk⟩ := row_unit hg (lastIndex₂ D)
      by_cases hkL : k = lastIndex₂ D
      · exact hkL ▸ hk
      · have h' := h k hkL
        rw [if_neg hS, hk, ← WithZero.exp_zero, WithZero.exp_le_exp] at h'
        omega
    have hs : (g.val * g⁻¹.val) (lastIndex₂ D) j = 0 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_ne (Ne.symm hj)]
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastIndex₂ D))] at hs
    have e := congrArg Valued.v (eq_neg_of_add_eq_zero_left hs)
    rw [map_mul, hd, one_mul, Valuation.map_neg] at e
    rw [e]
    refine Valuation.map_sum_le _ fun k hk => ?_
    rw [map_mul]
    have h' := h k (Finset.ne_of_mem_erase hk)
    rw [if_neg hS] at h'
    exact (mul_le_of_le_one_right' (hg.2 k j)).trans h'

theorem conj_entry {w : RamanujanSelberg.Pl D.K} {cc : ℕ} {π : w.adicCompletion D.K} (hπ : IsUnif π)
    {T b : GL (Fin D.N) (w.adicCompletion D.K)} (hT : T.val = Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π))
    (hb : b ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (hsm : HasDivisibleLastEntries w b) (i j : Fin D.N) :
    Valued.v ((T⁻¹ * b * T).val i j) ≤ 1 ∧
      (Blk w i j → Valued.v ((T⁻¹ * b * T).val i j) ≤ WithZero.exp (-(cc : ℤ))) := by
  obtain ⟨hG, hB⟩ := mem_parahoric_iff_block_valuation_le.1 hb
  have hne : ∀ i, ArtinGaloisProofs.UOperatorCommutation.zd w π i ≠ 0 := ArtinGaloisProofs.UOperatorCommutation.zd_ne (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ)
  have h1 : T.val * (T⁻¹ * b * T).val = b.val * T.val := by
    rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
  have h2 := congrFun (congrFun h1 i) j
  rw [hT, Matrix.diagonal_mul, Matrix.mul_diagonal] at h2
  have h3 : (T⁻¹ * b * T).val i j = b.val i j * ArtinGaloisProofs.UOperatorCommutation.zd w π j / ArtinGaloisProofs.UOperatorCommutation.zd w π i := by
    rw [eq_div_iff (hne i), mul_comm, h2]
  rw [h3, map_div₀, map_mul]
  unfold IsUnif at hπ
  have hm : (WithZero.exp (-1 : ℤ)) ≠ (0 : WithZero (Multiplicative ℤ)) := WithZero.exp_ne_zero
  have hinv : (WithZero.exp (-1 : ℤ))⁻¹ = (WithZero.exp 1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_neg, neg_neg]
  have hge : (WithZero.exp (-1 : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have he : Valued.v (ArtinGaloisProofs.UOperatorCommutation.zd w π (lastIndex₂ D)) = 1 := by simp [ArtinGaloisProofs.UOperatorCommutation.zd]
  have hne' : ∀ k, k ≠ lastIndex₂ D → Valued.v (ArtinGaloisProofs.UOperatorCommutation.zd w π k) =
      if Str D w then WithZero.exp (-1 : ℤ) else WithZero.exp 1 := fun k hk => by
    unfold ArtinGaloisProofs.UOperatorCommutation.zd
    rw [if_neg hk]; split_ifs
    · exact hπ
    · rw [map_inv₀, hπ, hinv]
  by_cases hi : i = lastIndex₂ D <;> by_cases hj : j = lastIndex₂ D
  · subst hi hj
    rw [he, mul_one, div_one]
    exact ⟨hG.1 _ _, fun h => hB _ _ h⟩
  · subst hi
    rw [he, hne' j hj, div_one]
    have h' := hsm j hj
    by_cases hS : Str D w
    · rw [if_pos hS]
      exact ⟨(mul_le_of_le_one_right' hge).trans (hG.1 _ _), fun h => (mul_le_of_le_one_right' hge).trans (hB _ _ h)⟩
    · rw [if_neg hS] at h' ⊢
      refine ⟨(mul_le_mul_left h' _).trans ?_, fun h => ?_⟩
      · rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
      · rw [Blk, if_neg hS] at h; exact absurd rfl h.1
  · subst hj
    rw [he, mul_one, hne' i hi]
    have h' := hsm i hi
    by_cases hS : Str D w
    · rw [if_pos hS] at h' ⊢
      refine ⟨?_, fun h => ?_⟩
      · rw [div_le_iff₀ (zero_lt_iff.2 hm), one_mul]; exact h'
      · rw [Blk, if_pos hS] at h; exact absurd h.1 hi
    · rw [if_neg hS, div_eq_mul_inv, ← WithZero.exp_neg]
      exact ⟨(mul_le_of_le_one_right' hge).trans (hG.1 _ _), fun h => (mul_le_of_le_one_right' hge).trans (hB _ _ h)⟩
  · rw [hne' i hi, hne' j hj, mul_div_assoc, div_self (by split_ifs <;> simp [WithZero.exp_ne_zero]), mul_one]
    exact ⟨hG.1 _ _, fun h => hB _ _ h⟩

section lev
variable {c : Coef B} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {U' : Subgroup (FiniteAdelicGL₁₁ D)}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  (hP : IsProd D U' Uw) (hU : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
  {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w)
include hP hU hw

theorem mix {u : GL (Fin D.N) (w.adicCompletion D.K)} (hu : u ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) :
    ∃ mL ∈ Uw w, ∃ mR ∈ Uw w, HasDivisibleLastEntries w (mL * u * mR) := by
  by_cases hS : Str D w
  · obtain ⟨m, hm, h⟩ := mix_str hP hU hw hS hu
    refine ⟨m, hm, 1, (Uw w).one_mem, fun i hi => ?_⟩
    rw [if_pos hS, mul_one, h i hi, map_zero]; exact zero_le
  · obtain ⟨m, hm, h⟩ := mix_tr hP hU hw hS hu
    refine ⟨1, (Uw w).one_mem, m, hm, fun i hi => ?_⟩
    rw [if_neg hS, one_mul, h i hi, map_zero]; exact zero_le

theorem conj_lev {π : w.adicCompletion D.K} (hπ : IsUnif π) {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) {z : FiniteAdelicGL₁₁ D} (hz : z ∈ LevelSubgroup D n cc)
    (hsm : HasDivisibleLastEntries w (atW D w z)) : t⁻¹ * z * t ∈ LevelSubgroup D n cc := by
  rw [ArtinGaloisProofs.OperatorTransferNebentypus.levelSubgroup_mem]
  intro v
  by_cases hv : v = w
  · subst hv
    have h1 := (ArtinGaloisProofs.OperatorTransferNebentypus.levelSubgroup_mem.1 hz v).2.1 hw
    have h2 := (ArtinGaloisProofs.OperatorTransferNebentypus.levelSubgroup_mem.1 ((LevelSubgroup D n cc).inv_mem hz) v).2.1 hw
    rw [map_inv] at h2
    have c1 := conj_entry hπ ht.1 h1 hsm
    have c2 := conj_entry hπ ht.1 h2 (hasDivisibleLastEntries_inv h1.1 hsm)
    apply lev_P hw
    rw [map_mul, map_mul, map_inv]
    refine mem_parahoric_iff_block_valuation_le.2 ⟨⟨fun i j => (c1 i j).1, fun i j => ?_⟩, fun i j => (c1 i j).2⟩
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    exact (c2 i j).1
  · rw [map_mul, map_mul, map_inv, ht.2 v hv, inv_one, one_mul, mul_one]
    exact ArtinGaloisProofs.OperatorTransferNebentypus.levelSubgroup_mem.1 hz v

theorem loc_U' {m : GL (Fin D.N) (w.adicCompletion D.K)} (hm : m ∈ Uw w) :
    ∃ x ∈ U', atW D w x = m ∧ ∀ v, v ≠ w → atW D v x = 1 := by
  obtain ⟨x, hx⟩ := ArtinGalois.Fam.locEx_holds B D w m
  have e : atW D w x = m := Units.ext hx.1
  refine ⟨x, (ArtinGaloisProofs.OperatorTransferNebentypus.mem_U' hP hU x).2 fun v => ?_, e, hx.2⟩
  by_cases hv : v = w
  · subst hv; rw [e]; exact hm
  · rw [hx.2 v hv]; exact (Uw v).one_mem

theorem reps_z {π : w.adicCompletion D.K} (hπ : IsUnif π) {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) (hle : U' ≤ LevelSubgroup D n cc)
    (hnorm : ∀ u ∈ LevelSubgroup D n cc, ∀ x ∈ U', u * x * u⁻¹ ∈ U') :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D (LevelSubgroup D n cc) t Rs ∧
      (∀ x ∈ Rs, ∃ a ∈ U', invNebentypusAtPoint f a = 1 ∧ x = a * t) ∧
      ∀ (M : Type) [AddCommMonoid M] (F : FiniteAdelicGL₁₁ D → M), (∀ u ∈ U', ∀ g, F (g * u) = F g) →
        ∑ᶠ h ∈ MulAction.orbit U' (t : FiniteAdelicGL₁₁ D ⧸ U'), F (Quotient.out h) = ∑ y ∈ Rs, F y := by
  refine ArtinGaloisProofs.OperatorTransferNebentypus.reps_transfer _ U' t _ hle (fun u hu => ?_)
    (fun z hz hc => ArtinGaloisProofs.OperatorTransferNebentypus.conj_mem hP hU ht (ArtinGaloisProofs.UOperatorCommutation.zd_ne (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ)) hz hc) ?_
  · obtain ⟨mL, hmL, mR, hmR, hsm⟩ := mix hP hU hw ((ArtinGaloisProofs.OperatorTransferNebentypus.levelSubgroup_mem.1 hu w).2.1 hw)
    obtain ⟨xL, hxL, eL, oL⟩ := loc_U' hP hU hw hmL
    obtain ⟨xR, hxR, eR, oR⟩ := loc_U' hP hU hw hmR
    obtain ⟨l, hl⟩ := ArtinGalois.Fam.locEx_holds B D w (atW D w u)
    have hl1 : atW D w l = atW D w u := Units.ext hl.1
    have hlU : l ∈ LevelSubgroup D n cc :=
      ArtinGaloisProofs.OperatorTransferNebentypus.loc_mem hl.2 (by rw [hl1]; exact ArtinGaloisProofs.OperatorTransferNebentypus.levelSubgroup_mem.1 hu w)
    have ha : l * xR⁻¹ * l⁻¹ * xL⁻¹ ∈ U' :=
      U'.mul_mem (hnorm l hlU _ (U'.inv_mem hxR)) (U'.inv_mem hxL)
    have ha1 : ∀ v, v ≠ w → atW D v (l * xR⁻¹ * l⁻¹ * xL⁻¹) = 1 := fun v hv => by
      simp only [map_mul, map_inv, hl.2 v hv, oL v hv, oR v hv, inv_one, mul_one]
    refine ⟨_, ha, ?_, conj_lev hP hU hw hπ ht ((LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem (hle ha)) hu) ?_⟩
    · exact ((ArtinGaloisProofs.OperatorTransferNebentypus.mem_localFactor_iff_mem_localLevel hP hU w _).1 ((ArtinGaloisProofs.OperatorTransferNebentypus.mem_U' hP hU _).1 ha w)).2 _ ⟨rfl, ha1⟩
    · have e : atW D w ((l * xR⁻¹ * l⁻¹ * xL⁻¹)⁻¹ * u) = mL * atW D w u * mR := by
        simp only [map_mul, map_inv, hl1, eL, eR]; group
      rw [e]; exact hsm
  · have h6 := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc
    obtain ⟨Rs, h⟩ := ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D n cc) h6.2.1 h6.2.2 t
    exact ⟨Rs, h.1⟩

end lev
end ArtinGaloisProofs.UOperatorLatticeComparison

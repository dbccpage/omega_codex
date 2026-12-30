import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Places

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN
noncomputable section

theorem isLocallyConstant_of_eq_one_on_open₂ {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group P] (φ : G →* P)
    (U : Set G) (hU : IsOpen U) (h1 : (1 : G) ∈ U) (h : ∀ u ∈ U, φ u = 1) : IsLocallyConstant φ := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' U, hU.preimage (continuous_const.mul continuous_id), by simpa using h1, fun y hy => ?_⟩
  have := h _ hy
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this.symm

variable (p : ℕ) [Fact p.Prime]

theorem const_embedding_pow (c : Qb p) (m : ℕ) : cst p (c ^ m) = cst p c ^ m := by
  unfold cst; rw [map_pow, map_pow]

theorem const_embedding_injective {a b : Qb p} (h : cst p a = cst p b) : a = b := by
  rw [← algebraMap_eq_const, ← algebraMap_eq_const] at h
  exact (algebraMap (Qb p) (RatFuncAlgClosure p)).injective h

theorem exists_apply_eq_root_pow_mul {N : ℕ} (hN : 0 < N) {ε : Qb p} (hε : IsPrimitiveRoot ε N) {s : RatFuncAlgClosure p} (hs : s ≠ 0) (γ : RatFuncAbsGaloisGroup p)
    (hγ : γ (s ^ N) = s ^ N) : ∃ m : ℕ, γ s = cst p ε ^ m * s := by
  haveI : NeZero N := ⟨hN.ne'⟩
  have hz : (γ s / s) ^ N = 1 := by rw [div_pow, ← map_pow, hγ, div_self (pow_ne_zero _ hs)]
  obtain ⟨ζ, h1, h2⟩ := exists_root_of_unity_eq_algebraMap p hN hz
  obtain ⟨m, -, rfl⟩ := hε.eq_pow_of_pow_eq_one h1
  exact ⟨m, by rw [← const_embedding_pow, ← algebraMap_eq_const, ← h2, div_mul_cancel₀ _ hs]⟩

theorem natCast_zmod_eq_of_root_pow_eq {N : ℕ} (hN : 0 < N) {ε : Qb p} (hε : IsPrimitiveRoot ε N) {a b : ℕ}
    (h : cst p ε ^ a = cst p ε ^ b) : (a : ZMod N) = b := by
  rw [← const_embedding_pow, ← const_embedding_pow] at h
  have h1 := const_embedding_injective p h
  rw [← pow_mod_orderOf ε a, ← pow_mod_orderOf ε b, ← hε.eq_orderOf] at h1
  exact (ZMod.natCast_eq_natCast_iff' a b N).2 (hε.pow_inj (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) h1)

theorem exists_kummer_character {N : ℕ} (hN : 0 < N) {ε : Qb p} (hε : IsPrimitiveRoot ε N) {s : RatFuncAlgClosure p} (hs : s ≠ 0)
    (hf : ∀ γ : RatFuncAbsGaloisGroup p, γ (s ^ N) = s ^ N) : ∃ χ : RatFuncAbsGaloisGroup p →* Multiplicative (ZMod N), IsLocallyConstant χ ∧
      ∀ (γ : RatFuncAbsGaloisGroup p) (m : ℕ), γ s = cst p ε ^ m * s → χ γ = Multiplicative.ofAdd (m : ZMod N) := by
  choose μ hμ using fun γ : RatFuncAbsGaloisGroup p => exists_apply_eq_root_pow_mul p hN hε hs γ (hf γ)
  have key : ∀ (γ : RatFuncAbsGaloisGroup p) (m : ℕ), γ s = cst p ε ^ m * s → (μ γ : ZMod N) = m := fun γ m h =>
    natCast_zmod_eq_of_root_pow_eq p hN hε (mul_right_cancel₀ hs ((hμ γ).symm.trans h))
  let χ : RatFuncAbsGaloisGroup p →* Multiplicative (ZMod N) :=
    { toFun := fun γ => Multiplicative.ofAdd (μ γ : ZMod N)
      map_one' := by rw [key 1 0 (by simp)]; simp
      map_mul' := fun γ γ' => by
        rw [key (γ * γ') (μ γ + μ γ') (by
          rw [AlgEquiv.mul_apply, hμ γ', map_mul, map_pow, galois_fixes_const₂, hμ γ]; ring)]
        rw [Nat.cast_add, ofAdd_add] }
  refine ⟨χ, isLocallyConstant_of_eq_one_on_open₂ χ {σ : RatFuncAbsGaloisGroup p | σ s = s} (open_eval (F := RatFunc (Qb p)) s fun w => w = s) rfl fun u hu => ?_,
    fun γ m h => congrArg Multiplicative.ofAdd (key γ m h)⟩
  show Multiplicative.ofAdd (μ u : ZMod N) = 1
  rw [key u 0 (by simpa using hu)]; simp

open Classical in
theorem exists_kummer_character_inertia_value {N : ℕ} (hN : 0 < N) {ε : Qb p} (hε : IsPrimitiveRoot ε N) (b : Option (Qb p)) :
    ∃ χ : RatFuncAbsGaloisGroup p →* Multiplicative (ZMod N), IsLocallyConstant χ ∧
      ∀ (d : Option (Qb p)) (O : ValuationSubring (RatFuncAlgClosure p)) (δ : RatFuncAbsGaloisGroup p) (m : ℕ) (r : RatFuncAlgClosure p), IsPlaceOverPoint₃ p O d → Ine p O δ →
        r ^ N = un p d → δ r = cst p ε ^ m * r →
        χ δ = Multiplicative.ofAdd (((if d = b then 1 else 0) - (if d = none then 1 else 0)) * (m : ZMod N)) := by
  cases b with
  | none => exact ⟨1, IsLocallyConstant.const 1, fun d O δ m r _ _ _ _ => by simp⟩
  | some b =>
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (un p (some b)) hN
    have hne : ∀ {z : RatFuncAlgClosure p} {d : Option (Qb p)}, z ^ N = un p d → z ≠ 0 := by
      rintro z d h rfl
      rw [zero_pow hN.ne'] at h
      exact un_ne_zero₂ p d h.symm
    have hs0 := hne hs
    have hf : ∀ γ : RatFuncAbsGaloisGroup p, γ (s ^ N) = s ^ N := fun γ => by rw [hs, galois_apply_un]
    obtain ⟨χ, h1, h2⟩ := exists_kummer_character p hN hε hs0 hf
    refine ⟨χ, h1, fun d O δ m r hO hδ hr hm => ?_⟩
    have hr0 := hne hr
    cases d with
    | none =>
      obtain ⟨j, hj⟩ := exists_apply_eq_root_pow_mul p hN hε hs0 δ (hf δ)
      have ht : tt p ≠ 0 := fun h0 => un_ne_zero₂ p none (show (tt p)⁻¹ = 0 by rw [h0, inv_zero])
      have h3 : δ (s * r) = s * r := by
        refine root_fixed_of_stabilizes_place p hO.1 hδ hN (c := 1) one_ne_zero ?_ (by rw [mul_pow, map_mul, hf, hr, galois_apply_un])
        have e : (s * r) ^ N - cst p 1 = -(cst p b * un p none) := by
          rw [mul_pow, hs, hr, ← algebraMap_eq_const p 1, map_one]
          show (tt p - cst p b) * (tt p)⁻¹ - 1 = -(cst p b * (tt p)⁻¹)
          field_simp
          ring
        rw [e, Valuation.map_neg, map_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 (hO.1 b)) zero_le hO.2
      have h4 : cst p ε ^ (j + m) = cst p ε ^ 0 := by
        refine mul_right_cancel₀ (mul_ne_zero hs0 hr0) ?_
        rw [pow_zero, one_mul, ← h3, map_mul, hj, hm]
        rw [map_mul, hj, hm] at h3
        rw [h3, pow_add]
        linear_combination h3
      have h5 := natCast_zmod_eq_of_root_pow_eq p hN hε h4
      rw [h2 δ j hj]
      congr 1
      push_cast at h5
      simp only [reduceCtorEq, if_false, if_true]
      linear_combination h5
    | some c =>
      by_cases hc : c = b
      · subst hc
        have hz : (s / r) ^ N = 1 := by rw [div_pow, hs, hr, div_self (un_ne_zero₂ p _)]
        obtain ⟨ζ, -, h4⟩ := exists_root_of_unity_eq_algebraMap p hN hz
        have h5 : s = cst p ζ * r := by rw [← algebraMap_eq_const, ← h4, div_mul_cancel₀ _ hr0]
        rw [h2 δ m (by rw [h5, map_mul, galois_fixes_const₂, hm]; ring)]
        simp
      · have h3 : δ s = s := by
          refine root_fixed_of_stabilizes_place p hO.1 hδ hN (sub_ne_zero.2 hc) ?_ (hf δ)
          rw [hs, ← algebraMap_eq_const, RingHom.map_sub, algebraMap_eq_const, algebraMap_eq_const]
          have : un p (some b) - (cst p c - cst p b) = un p (some c) := by
            show tt p - cst p b - _ = tt p - cst p c
            ring
          rw [this]
          exact hO.2
        rw [h2 δ 0 (by simpa using h3)]
        simp [hc]

theorem kummer_characters_holds : Kch_Cut p := by
  classical
  intro ε k a hε ha
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  choose κ h1 h2 using exists_kummer_character_inertia_value p hN (hε k).1
  have hev : ∀ γ : RatFuncAbsGaloisGroup p, (∏ b ∈ a.support, κ b ^ a b) γ = ∏ b ∈ a.support, κ b γ ^ a b := fun γ => by
    rw [MonoidHom.finset_prod_apply]; rfl
  refine ⟨∏ b ∈ a.support, κ b ^ a b, ?_, fun d O δ m r hO hδ hr hm => ?_⟩
  · refine isLocallyConstant_of_eq_one_on_open₂ _ (⋂ b ∈ a.support, κ b ⁻¹' {1}) (isOpen_biInter_finset fun b _ => h1 b _) (by simp) fun u hu => ?_
    rw [hev]
    refine Finset.prod_eq_one fun b hb => ?_
    rw [show κ b u = 1 from Set.mem_iInter₂.1 hu b hb, one_zpow]
  · rw [hev]
    simp only [h2 _ d O δ m r hO hδ hr hm, ← ofAdd_zsmul, ← ofAdd_sum]
    congr 1
    have h3 : ∑ b ∈ a.support, (a b : ZMod (p ^ k)) = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ k)) ha
      simpa [Finsupp.sum] using this
    have h4 : ∑ b ∈ a.support, (a b : ZMod (p ^ k)) * (if d = b then 1 else 0) = a d := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · rw [Finsupp.notMem_support_iff.1 h, Int.cast_zero]
    simp only [zsmul_eq_mul, sub_mul, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, h3, h4]
    push_cast
    ring

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters

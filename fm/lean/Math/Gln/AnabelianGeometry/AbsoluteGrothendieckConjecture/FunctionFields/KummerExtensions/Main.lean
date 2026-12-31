import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.UnramifiedOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.LagrangeResolvent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.PowerCriterion

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_isPrimitiveRoot_prime : ∃ ζ : Qb p, IsPrimitiveRoot ζ p := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  haveI : NeZero (p : Qb p) := ⟨Nat.cast_ne_zero.2 hp0⟩
  obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p (Qb p))
    (Polynomial.degree_cyclotomic_pos p _ (Nat.pos_of_ne_zero hp0)).ne'
  exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.1 hz⟩

theorem galois_fixes_const₂ (γ : RatFuncAbsGaloisGroup p) (c : Qb p) : γ (cst p c) = cst p c := γ.commutes _

theorem character_eq_of_eigenvector_ratio_fixed (χ χ' : RatFuncAbsGaloisGroup p →* Multiplicative (ZMod p)) {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p)
    {r r' e : RatFuncAlgClosure p} (hr0 : r ≠ 0) (hr : ∀ γ : RatFuncAbsGaloisGroup p, γ r = cst p ζ ^ (Multiplicative.toAdd (χ γ)).val * r)
    (hr' : ∀ γ : RatFuncAbsGaloisGroup p, γ r' = cst p ζ ^ (Multiplicative.toAdd (χ' γ)).val * r')
    (he : ∀ γ : RatFuncAbsGaloisGroup p, γ e = e) (hre : r = e * r') : χ = χ' := by
  ext γ
  have h1 : γ r = e * γ r' := by rw [hre, map_mul, he]
  rw [hr γ, hr' γ, ← mul_assoc, mul_comm e, mul_assoc, ← hre] at h1
  have h2 := mul_right_cancel₀ hr0 h1
  have h3 := (cst_prim p hζ).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2
  have h4 := ZMod.val_injective _ h3
  exact h4

theorem card_unramified_characters_le_pow₂ (n : ℕ) (d : Fin (n + 1) → Option (Qb p)) (hd : Function.Injective d)
    (S : Finset (RatFuncAbsGaloisGroup p →* Multiplicative (ZMod p)))
    (hS : ∀ χ ∈ S, IsOpen (χ.ker : Set (RatFuncAbsGaloisGroup p)) ∧
      ∀ a ∉ Set.range d, ∀ O : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O a → ∀ δ : RatFuncAbsGaloisGroup p, Ine p O δ → χ δ = 1) :
    S.card ≤ p ^ n := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_prime p
  have hres : ∀ χ ∈ S, ∃ r : RatFuncAlgClosure p, r ≠ 0 ∧
      ∀ γ : RatFuncAbsGaloisGroup p, γ r = cst p ζ ^ (Multiplicative.toAdd (χ γ)).val * r :=
    fun χ hχ => exists_eigenvector_of_character_order_p p χ (hS χ hχ).1 ζ hζ
  choose! rr hrr0 hrr using hres
  have hfix : ∀ χ ∈ S, ∃ F : RatFunc (Qb p), algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) F = rr χ ^ p := by
    intro χ hχ
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun γ => ?_
    rw [map_pow, hrr χ hχ γ, mul_pow, ← pow_mul, mul_comm _ p, pow_mul,
      (cst_prim p hζ).pow_eq_one, one_pow, one_mul]
  choose! FF hFF using hfix
  have hFF0 : ∀ χ ∈ S, FF χ ≠ 0 := by
    intro χ hχ h
    have := hFF χ hχ
    rw [h, map_zero] at this
    exact hrr0 χ hχ (pow_eq_zero_iff hp0 |>.1 this.symm)
  have hram : ∀ χ ∈ S, ∀ a ∉ Set.range d, (p : ℤ) ∣ lineOrd p a (FF χ) := fun χ hχ a ha =>
    dvd_lineOrd_of_unramified p χ a ((hS χ hχ).2 a ha) hζ (hrr0 χ hχ) (hrr χ hχ) (hFF χ hχ)
  set Ψ : (RatFuncAbsGaloisGroup p →* Multiplicative (ZMod p)) → Fin n → ZMod p :=
    fun χ i => ((lineOrd p (d i.castSucc) (FF χ) : ℤ) : ZMod p)
  have hinj : Set.InjOn Ψ S := by
    intro χ hχ χ' hχ' heq
    set h := FF χ / FF χ'
    have hh0 : h ≠ 0 := div_ne_zero (hFF0 χ hχ) (hFF0 χ' hχ')
    have hhF : h * FF χ' = FF χ := div_mul_cancel₀ _ (hFF0 χ' hχ')
    have hord : ∀ a, lineOrd p a h = lineOrd p a (FF χ) - lineOrd p a (FF χ') := by
      intro a
      have := lineOrd_mul_eq_add p a hh0 (hFF0 χ' hχ')
      rw [hhF] at this
      linarith
    have hdiv : ∀ a, a ≠ d (Fin.last n) → (p : ℤ) ∣ lineOrd p a h := by
      intro a ha
      rw [hord]
      by_cases hmem : a ∈ Set.range d
      · obtain ⟨i, rfl⟩ := hmem
        have hi : i ≠ Fin.last n := fun h' => ha (by rw [h'])
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
        have := congrFun heq j
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this.symm
      · exact dvd_sub (hram χ hχ a hmem) (hram χ' hχ' a hmem)
    have hlast : (p : ℤ) ∣ lineOrd p (d (Fin.last n)) h := by
      obtain ⟨hfin, hsum⟩ := finsum_lineOrd_eq_zero p hh0
      set a0 := d (Fin.last n)
      set s := hfin.toFinset ∪ {a0}
      have hsub : (Function.support fun a => lineOrd p a h) ⊆ (s : Set (Option (Qb p))) := by
        intro a ha
        simp only [s, Finset.coe_union, Set.Finite.coe_toFinset]
        exact Or.inl ha
      rw [finsum_eq_sum_of_support_subset _ hsub,
        ← Finset.add_sum_erase s _ (Finset.mem_union_right _ (Finset.mem_singleton_self a0))] at hsum
      have hd2 : (p : ℤ) ∣ ∑ a ∈ s.erase a0, lineOrd p a h :=
        Finset.dvd_sum fun a ha => hdiv a (Finset.ne_of_mem_erase ha)
      have : lineOrd p a0 h = -∑ a ∈ s.erase a0, lineOrd p a h := by linarith
      rw [this]
      exact dvd_neg.2 hd2
    have hall : ∀ a : Qb p, (p : ℤ) ∣ lineOrd p (some a) h := by
      intro a
      by_cases ha : some a = d (Fin.last n)
      · rw [ha]; exact hlast
      · exact hdiv _ ha
    obtain ⟨c, g, hcg⟩ := exists_C_mul_pow_of_dvd_lineOrd p hh0 hall
    obtain ⟨c0, hc0⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hp0)
    have hyp375 : c0 ≠ 0 := by
      rintro rfl
      rw [zero_pow hp0] at hc0
      rw [← hc0, map_zero, zero_mul] at hcg
      exact hh0 hcg
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_pow hp0, mul_zero] at hcg
      exact hh0 hcg
    set Dn := cst p c0 * algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) g * rr χ'
    have hDn : Dn ≠ 0 := mul_ne_zero (mul_ne_zero
      ((_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hyp375)) ((_root_.map_ne_zero _).2 hg0))
      (hrr0 χ' hχ')
    have hpw : rr χ ^ p = Dn ^ p := by
      rw [← hFF χ hχ, ← hhF, hcg, mul_pow, mul_pow, ← hFF χ' hχ', map_mul, map_mul, map_pow, ← hc0]
      simp only [cst, map_pow]
    have hw : (rr χ / Dn) ^ p = 1 := by rw [div_pow, hpw, div_self (pow_ne_zero _ hDn)]
    obtain ⟨i, -, hi⟩ := (cst_prim p hζ).eq_pow_of_pow_eq_one hw
    refine character_eq_of_eigenvector_ratio_fixed p χ χ' hζ (hrr0 χ hχ) (hrr χ hχ) (hrr χ' hχ')
      (e := cst p ζ ^ i * (cst p c0 * algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) g)) (fun γ => ?_) ?_
    · rw [map_mul, map_mul, map_pow, galois_fixes_const₂, galois_fixes_const₂, AlgEquiv.commutes]
    · rw [hi, mul_assoc]
      exact (div_mul_cancel₀ _ hDn).symm
  calc S.card ≤ (Finset.univ : Finset (Fin n → ZMod p)).card :=
        Finset.card_le_card_of_injOn Ψ (by intro _ _; exact Finset.mem_univ _) hinj
    _ = p ^ n := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

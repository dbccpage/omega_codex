import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.FixedFieldValuation.ResidueRootsOfUnity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RootsOfUnityReduction.RootsOfUnityDifferences
import Mathlib.FieldTheory.KummerExtension

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Disc
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem padicAlgebraicClosure_norm_sub_le_max (a b : PadicAlgebraicClosure p) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  simpa using IsUltrametricDist.norm_add_le_max a (-b)

theorem norm_natCast_prime_lt_one₃ : ‖(p : PadicAlgebraicClosure p)‖ < 1 := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h]
  exact Padic.norm_p_lt_one

theorem norm_primitiveRoot_eq_one {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) : ‖ζ‖ = 1 := by
  have h1 : ‖ζ‖ ^ p = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h1

theorem zeta_lt {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) : ‖ζ - 1‖ < 1 :=
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.frobenius_norm_sub_one_lt_one_of_pow_prime hp.out norm_natCast_prime_lt_one₃ (norm_primitiveRoot_eq_one hζ).le
    (by rw [hζ.pow_eq_one, sub_self, norm_zero]; exact one_pos)

theorem norm_primitiveRoot_sub_one_pos {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) : 0 < ‖ζ - 1‖ := by
  rw [norm_pos_iff, sub_ne_zero]
  exact hζ.ne_one hp.out.one_lt

theorem pow_ge {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) {k : ℕ} (hk0 : k ≠ 0) (hkp : k < p) :
    ‖ζ - 1‖ ≤ ‖ζ ^ k - 1‖ := by
  have hcop : Nat.Coprime k p :=
    ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (fun h => hk0 (Nat.eq_zero_of_dvd_of_lt h hkp))).symm
  have hk : IsPrimitiveRoot (ζ ^ k) p := hζ.pow_of_coprime k hcop
  obtain ⟨i, -, hi⟩ := hk.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hn : ‖ζ ^ k‖ = 1 := by rw [norm_pow, norm_primitiveRoot_eq_one hζ, one_pow]
  calc ‖ζ - 1‖ = ‖(ζ ^ k) ^ i - 1‖ := by rw [hi]
    _ ≤ ‖ζ ^ k - 1‖ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Red.padicAlgCl_norm_pow_sub_one_le hn i

theorem exists_pow_prime_eq_one_add_norm_sub_one_le {ζ x : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) (hx : ‖x‖ ≤ ‖ζ - 1‖ ^ p) :
    ∃ β : PadicAlgebraicClosure p, β ^ p = 1 + x ∧ ‖β - 1‖ ≤ ‖ζ - 1‖ := by
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq (1 + x) hp.out.pos
  have hprod := X_pow_sub_C_eq_prod hζ hp.out.pos hβ₀
  have hev : (1 : PadicAlgebraicClosure p) ^ p - (1 + x) = ∏ i ∈ Finset.range p, (1 - ζ ^ i * β₀) := by
    have := congrArg (Polynomial.eval (1 : PadicAlgebraicClosure p)) hprod
    simp only [Polynomial.eval_prod, eval_sub, eval_pow, eval_X, eval_C] at this
    exact this
  have hxn : ‖x‖ = ∏ i ∈ Finset.range p, ‖1 - ζ ^ i * β₀‖ := by
    rw [← norm_prod, ← hev, one_pow, sub_add_cancel_left, norm_neg]
  by_contra hno
  push Not at hno
  have hall : ∀ i ∈ Finset.range p, ‖ζ - 1‖ < ‖1 - ζ ^ i * β₀‖ := by
    intro i _
    have h := hno (ζ ^ i * β₀)
      (by rw [mul_pow, ← pow_mul, mul_comm i p, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hβ₀])
    rwa [norm_sub_rev (ζ ^ i * β₀)] at h
  have hlt : ∏ i ∈ Finset.range p, ‖ζ - 1‖ < ∏ i ∈ Finset.range p, ‖1 - ζ ^ i * β₀‖ :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => norm_primitiveRoot_sub_one_pos hζ) hall
      ⟨0, Finset.mem_range.2 hp.out.pos⟩
  rw [← hxn, Finset.prod_const, Finset.card_range] at hlt
  linarith

variable (p) in
theorem pth_root_near_one : RootStatement₂ p := by
  intro hR H ζ x hζ hζH hxH hx
  obtain ⟨β, hβp, hβ1⟩ := exists_pow_prime_eq_one_add_norm_sub_one_le hζ hx
  have hz1 := zeta_lt hζ
  have hz0 := norm_primitiveRoot_sub_one_pos hζ
  have hβn : ‖β‖ = 1 := by
    have h : ‖β - 1‖ < ‖(1 : PadicAlgebraicClosure p)‖ := by rw [norm_one]; exact hβ1.trans_lt hz1
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
    rw [sub_add_cancel, max_eq_right h.le, norm_one] at this
    exact this
  refine ⟨β, ?_, hβp⟩
  intro σ hσ
  have hgζ : (σ : padicAbsGaloisGroup p) ζ = ζ := hζH σ hσ
  have hgx : (σ : padicAbsGaloisGroup p) x = x := hxH σ hσ
  have hgp : ((σ : padicAbsGaloisGroup p) β) ^ p = β ^ p := by
    rw [← map_pow, hβp, map_add, map_one, hgx]
  have hβ0 : β ≠ 0 := by
    intro h; rw [h, norm_zero] at hβn; exact zero_ne_one hβn
  have hq : ((σ : padicAbsGaloisGroup p) β / β) ^ p = 1 := by
    rw [div_pow, hgp, div_self (pow_ne_zero _ hβ0)]
  obtain ⟨k, hkp, hk⟩ := hζ.eq_pow_of_pow_eq_one hq
  have hgβ : (σ : padicAbsGaloisGroup p) β = ζ ^ k * β := by rw [hk, div_mul_cancel₀ _ hβ0]
  by_contra hne
  have hk0 : k ≠ 0 := by
    rintro rfl; apply hne; rw [hgβ, pow_zero, one_mul]
  have hzne : ζ - 1 ≠ 0 := norm_pos_iff.1 hz0
  have hgt : (σ : padicAbsGaloisGroup p) ((β - 1) / (ζ - 1)) - (β - 1) / (ζ - 1) =
      β * ((ζ ^ k - 1) / (ζ - 1)) := by
    rw [map_div₀, map_sub, map_sub, map_one, hgζ, hgβ, div_sub_div_same, ← mul_div_assoc]
    congr 1
    ring
  have norms_le_uniformBound : 1 ≤ ‖(σ : padicAbsGaloisGroup p) ((β - 1) / (ζ - 1)) - (β - 1) / (ζ - 1)‖ := by
    rw [hgt, norm_mul, hβn, one_mul, norm_div, le_div_iff₀ hz0, one_mul]
    exact pow_ge hζ hk0 hkp
  have htle : ‖(β - 1) / (ζ - 1)‖ ≤ 1 := by
    rw [norm_div, div_le_one hz0]; exact hβ1
  have hsmall : ‖(σ : padicAbsGaloisGroup p) ((β - 1) / (ζ - 1)) - (β - 1) / (ζ - 1)‖ < 1 := by
    generalize (β - 1) / (ζ - 1) = t at htle ⊢
    rcases htle.lt_or_eq with hlt | heq
    · calc ‖(σ : padicAbsGaloisGroup p) t - t‖ ≤ max ‖(σ : padicAbsGaloisGroup p) t‖ ‖t‖ := padicAlgebraicClosure_norm_sub_le_max _ _
        _ < 1 := by rw [isom_bar, max_self]; exact hlt
    · obtain ⟨z, hzU, hzt⟩ := hR.1 t heq
      have hgz : (σ : padicAbsGaloisGroup p) z = z :=
        padicInertiaSubgroup_fix_K0 σ z (IntermediateField.subset_adjoin _ _ hzU)
      have e : (σ : padicAbsGaloisGroup p) t - t = (σ : padicAbsGaloisGroup p) (t - z) - (t - z) := by
        rw [map_sub, hgz]; ring
      rw [e]
      calc ‖(σ : padicAbsGaloisGroup p) (t - z) - (t - z)‖ ≤ max ‖(σ : padicAbsGaloisGroup p) (t - z)‖ ‖t - z‖ :=
            padicAlgebraicClosure_norm_sub_le_max _ _
        _ < 1 := by rw [isom_bar, max_self]; exact hzt
  linarith

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Disc

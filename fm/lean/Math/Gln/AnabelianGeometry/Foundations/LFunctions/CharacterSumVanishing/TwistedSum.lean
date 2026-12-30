import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.DivisorBijection
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Main

noncomputable section

namespace PadicSections
namespace G
namespace TwistedSum

open B V Function FiniteOrbitPeriodicity ResidueTwist TwistRelation TwistBijection

variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] {X : FrobeniusTwistData₂ kb F}
variable {bb : F} {B : HDiv kb F} (hbfix : X.s.σ bb = bb) (hB : IsDivOf kb F bb B)
  (hBT : ∀ V, V ∉ X.T → B V = 0) (hram : ¬ ((X.Q - 1 : ℕ) : ℤ) ∣ B X.W0)

include hbfix hB in
theorem B_iter (i : ℕ) (V : HPlace kb F) : B ((HPlace.push X.s)^[i] V) = B V := by
  have hp := fixed_div_push X hbfix hB
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', ← ih]
    conv_lhs => rw [← hp]
    exact HDiv.push_apply X.s B _

include hbfix hB hBT hram in
theorem PgB {g : F} (hg : X.s.σ g = g) (hg0 : IsValueAtPlace X.W0 g (la X))
    (hgoff : ∀ W ∈ X.T, (¬ ∃ i, (HPlace.push X.s)^[i] X.W0 = W) → IsValueAtPlace W g 1) :
    ValueProdOnDivisor g B = (la X ^ ((X.Q ^ X.d - 1) / (X.Q - 1))) ^ (B X.W0) := by
  classical
  unfold ValueProdOnDivisor Finsupp.prod
  set O := (Finset.range X.d).image (fun i => (HPlace.push X.s)^[i] X.W0) with hO
  have hBW0 : B X.W0 ≠ 0 := fun h => hram (h ▸ dvd_zero _)
  have hOsub : O ⊆ B.support := by
    intro V hV
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hV
    rw [Finsupp.mem_support_iff, B_iter hbfix hB]; exact hBW0
  rw [← Finset.prod_filter_mul_prod_filter_not B.support (· ∈ O)]
  have hf1 : B.support.filter (· ∈ O) = O := by
    ext V; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hOsub h, h⟩⟩
  have hf2 : ∏ V ∈ B.support.filter (· ∉ O), UnitValueAtPlace V g ^ B V = 1 := by
    apply Finset.prod_eq_one
    intro V hV
    rw [Finset.mem_filter] at hV
    have hVT : V ∈ X.T := by
      by_contra h; exact (Finsupp.mem_support_iff.1 hV.1) (hBT V h)
    have hno : ¬ ∃ i, (HPlace.push X.s)^[i] X.W0 = V := by
      rintro ⟨i, rfl⟩
      apply hV.2
      rw [hO, Finset.mem_image]
      exact ⟨i % X.d, Finset.mem_range.2 (Nat.mod_lt _ X.d_pos), iterate_mod_minimalPeriod_eq⟩
    rw [unitValueAtPlace_eq_of_value (hgoff V hVT hno) one_ne_zero, one_zpow]
  rw [hf1, hf2, mul_one, hO, Finset.prod_image (s := Finset.range X.d)
    (g := fun i => (HPlace.push X.s)^[i] X.W0) (fun i hi j hj h =>
    iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 (Finset.mem_range.1 hi))
      (Set.mem_Iio.2 (Finset.mem_range.1 hj)) h)]
  have e : ∀ i ∈ Finset.range X.d, UnitValueAtPlace ((HPlace.push X.s)^[i] X.W0) g ^
      B ((HPlace.push X.s)^[i] X.W0) = (la X ^ (X.Q ^ i)) ^ (B X.W0) := by
    intro i _
    have h1 := ResidueValueDivisor.isVal_push_iterate_pow X.s X.frob i hg0
    rw [iterate_fixed hg] at h1
    rw [unitValueAtPlace_eq_of_value h1 (pow_ne_zero _ (la_ne_zero_fixed_and_norm_order X).1), B_iter hbfix hB]
  rw [Finset.prod_congr rfl e, Finset.prod_zpow, Finset.prod_pow_eq_pow_sum,
    ← Nat.geomSum_eq X.hQ2 X.d]

variable {N : ℤ} (hN : 2 * (X.g : ℤ) - 2 + X.T.card < N)

include hbfix hB hBT hram hN in
theorem tau_val {Δ : HDiv kb F} (hΔ : Δ ∈ InvariantEffectiveDivisors X N) :
    ValueProdOnDivisor bb (tau X N Δ) =
      ValueProdOnDivisor bb Δ * (la X ^ ((X.Q ^ X.d - 1) / (X.Q - 1))) ^ (B X.W0) := by
  obtain ⟨-, hu, -, -, -, hdeg, -⟩ := CBaseT_base kb F X.fin
  have hAf := good_repE_Amap_fE hN hΔ
  have hf := good_repE_fE X hΔ
  have hfD := (fE_ne_zero_fixed_isDivOf X hΔ).2.2
  have hψ := psiOf_spec X hN (invariantDivisorRep_mem X hΔ)
  set D0 := invariantDivisorRep X N Δ with hD0
  set Af := OrbitValueTwist X (psiOf X N D0) (la X) (fE X N Δ) with hAfdef
  have hG1 := divOf_spec X hAf.1
  have hgG := isDivOf_div_sub₄ hG1 hfD
  set G := divOf (kb := kb) Af - (Δ - D0) with hGdef
  have hbb0 : bb ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hu X.W0
    have := hB X.W0 t ht
    rw [map_zero] at this
    exact zpow_ne_zero _ (Voc_unif_ne_zero X.W0 ht) this.symm
  have hg0 : Af / fE X N Δ ≠ 0 := div_ne_zero hAf.1 hf.1
  have hGT : ∀ V ∈ X.T, G V = 0 := by
    intro V hV
    rw [hGdef, Finsupp.sub_apply, Finsupp.sub_apply, div_zero_of_unit X hG1 (hAf.2.2.2 V hV),
      hΔ.2.2.1 V hV, (invariantDivisorRep_mem X hΔ).2.2.1 V hV]
    simp
  have hBsupp : ∀ V ∈ B.support, V ∈ X.T := fun V hV => by
    by_contra h; exact (Finsupp.mem_support_iff.1 hV) (hBT V h)
  have hEa : IsValueOnDivisor bb G (ValueProdOnDivisor bb G) := evalOnDivisor_valueProdOnDivisor hdeg fun V hV => by
    have hVT : V ∉ X.T := fun h => (Finsupp.mem_support_iff.1 hV) (hGT V h)
    exact valuation_eq_one_of_isDivOf_apply_zero hu hB (hBT V hVT)
  have hEb : IsValueOnDivisor (Af / fE X N Δ) B (ValueProdOnDivisor (Af / fE X N Δ) B) := evalOnDivisor_valueProdOnDivisor hdeg fun V hV => by
    have hVT := hBsupp V hV
    rw [map_div₀, hAf.2.2.2 V hVT, hf.2.2.2 V hVT, div_one]
  have hdisj : Disjoint B.support G.support := Finset.disjoint_left.2 fun V hV hV' =>
    (Finsupp.mem_support_iff.1 hV') (hGT V (hBsupp V hV))
  have hWR := K.weil_reciprocity_algClosed kb F X.fin bb (Af / fE X N Δ) B G hbb0 hg0 hB hgG hdisj _ _ hEa hEb
  obtain ⟨hc, hc0⟩ := good_val X hf X.hW0
  have hy : ((la X - 1) * ConstantBaseChange.residueValue X.W0 (fE X N Δ)) ^ (X.Q ^ X.d) =
      (la X - 1) * ConstantBaseChange.residueValue X.W0 (fE X N Δ) := by
    rw [mul_pow, sub_one_pow_Q_pow_d_eq X (la_ne_zero_fixed_and_norm_order X).2.1, val_fix X hf.2.1 hc]
  obtain ⟨-, -, -, hoff⟩ := hψ.2.2 _ hy
  have hPg := PgB hbfix hB hBT hram (g := Af / fE X N Δ)
    (by rw [map_div₀, hAf.2.1, hf.2.1])
    (by
      have h1 := isValue_div (A_val hψ hf (la_ne_zero_fixed_and_norm_order X).2.1) hc hc0
      rwa [mul_div_cancel_right₀ _ hc0] at h1)
    (fun W hW ho => by
      obtain ⟨hcW, hcW0⟩ := good_val X hf hW
      have h1 := ResidueValueDivisor.isValue_add hcW (hoff W hW ho)
      rw [add_zero] at h1
      have h2 := isValue_div h1 hcW hcW0
      rwa [div_self hcW0] at h2)
  have hsplit : tau X N Δ = D0 + (Δ - D0) + G := by
    show D0 + divOf (kb := kb) Af = _
    rw [hGdef]; abel
  rw [hsplit, valueProdOnDivisor_add, hWR, hPg, show D0 + (Δ - D0) = Δ by abel]

include hbfix hB hBT hram hN in
theorem twist_sum {R : Type*} [Field R] (om : kb → R) (hom : ∀ x y, om (x * y) = om x * om y)
    (hom1 : ∀ x, om x = 1 → x = 1) : ∑ᶠ Δ ∈ InvariantEffectiveDivisors X N, om (ValueProdOnDivisor bb Δ) = 0 := by
  set ζ := om ((la X ^ ((X.Q ^ X.d - 1) / (X.Q - 1))) ^ (B X.W0)) with hζdef
  have hζ : ζ ≠ 1 := fun h => hram ((la_ne_zero_fixed_and_norm_order X).2.2 _ (hom1 _ h))
  have himg : tau X N '' InvariantEffectiveDivisors X N = InvariantEffectiveDivisors X N :=
    Set.Subset.antisymm (Set.image_subset_iff.2 fun Δ h => tau_mem hN h) (tau_surj hN)
  have key : ∑ᶠ Δ ∈ InvariantEffectiveDivisors X N, om (ValueProdOnDivisor bb Δ) = ζ * ∑ᶠ Δ ∈ InvariantEffectiveDivisors X N, om (ValueProdOnDivisor bb Δ) := by
    calc ∑ᶠ Δ ∈ InvariantEffectiveDivisors X N, om (ValueProdOnDivisor bb Δ)
        = ∑ᶠ Δ ∈ tau X N '' InvariantEffectiveDivisors X N, om (ValueProdOnDivisor bb Δ) := by rw [himg]
      _ = ∑ᶠ Δ ∈ InvariantEffectiveDivisors X N, om (ValueProdOnDivisor bb (tau X N Δ)) := finsum_mem_image (tau_inj hN)
      _ = ∑ᶠ Δ ∈ InvariantEffectiveDivisors X N, ζ * om (ValueProdOnDivisor bb Δ) := finsum_mem_congr rfl fun Δ h => by
          rw [tau_val hbfix hB hBT hram hN h, hom, mul_comm]
      _ = ζ * ∑ᶠ Δ ∈ InvariantEffectiveDivisors X N, om (ValueProdOnDivisor bb Δ) := (mul_finsum_mem _ _).symm
  have h2 : (1 - ζ) * ∑ᶠ Δ ∈ InvariantEffectiveDivisors X N, om (ValueProdOnDivisor bb Δ) = 0 := by
    rw [sub_mul, one_mul, ← key, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hζ.symm)

end TwistedSum
end G
end PadicSections

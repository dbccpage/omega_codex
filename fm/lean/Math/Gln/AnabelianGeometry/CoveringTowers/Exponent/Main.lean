import Gln.AnabelianGeometry.CoveringTowers.Exponent.Adams
import Gln.AnabelianGeometry.CoveringTowers.Exponent.Congruence
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {V W : Family p X.group}

namespace Exponent

theorem eventually_interpolant_eq (h : Standing ρ X) (hk : 2 ≤ k) (hV : IsIntegralFamily ρ X V)
    (hW : IsIntegralFamily ρ X W) :
    ∀ᶠ n in large p X.group, V.interpolant X.kernel n = W.interpolant X.kernel n := by
  obtain ⟨K, A, -, hA⟩ := exists_action_kernel h hk
  filter_upwards [layerCentralizer_mem_large h (.top X)] with n ⟨_, hn⟩
  obtain ⟨f, hf, ht⟩ := (hA V hV).2 n fun x => DFunLike.congr_fun hn (Layer.mk _ x)
  obtain ⟨f', hf', ht'⟩ := (hA W hW).2 n fun x => DFunLike.congr_fun hn (Layer.mk _ x)
  obtain rfl : f = f' := LinearMap.ext fun v => (hf v).trans (hf' v).symm
  exact IsFractionRing.injective _ (FractionRing _) (ht.symm.trans ht')

theorem eventually_augmentation_eq (h : Standing ρ X) (hV : IsIntegralFamily ρ X V) :
    ∀ᶠ n in large p X.group, Iwasawa.augmentation p _ (V.interpolant X.kernel n) = 2 * g - 2 := by
  filter_upwards [layerCentralizer_mem_large h (.top X), Large.ker_mem (ρ.hom.comp X.proj)] with n hn
    (hρ : ρ.hom (X.proj n) = 1)
  have i : Fin g := ⟨0, two_pos.trans_le h.genus⟩
  have hc : ρ.multiplier (X.proj n) = 1 := by
    simpa [hρ, Matrix.J] using congr($(ρ.similitude (X.proj n)) (.inr i) (.inl i)).symm
  have key : V.member (1 : X.kernel →* PadicAlgCl p) n = algebraMap ℤ_[p] _
      (1 + ρ.multiplier (X.proj n) + Iwasawa.augmentation p _ (V.interpolant X.kernel n)) :=
    hV.member_one_eq_augmentation h (.top X) hn
  rw [hV.member_one (U := X.kernel) (Cover.top X).isOpenIn, hV.base,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]] at key
  have := PadicInt.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective key)
  simp only [hρ, hc, Matrix.trace_one, Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at this
  linear_combination -this

theorem not_eventually_interpolant_eq (h : Standing ρ X) (hk : 2 ≤ k) (hV : IsIntegralFamily ρ X V)
    (U : Cover X) (a : Iwasawa p (Layer U.subgroup)) :
    ¬∀ᶠ n in large p X.group, V.interpolant U.subgroup n = a := fun ha => by
  obtain ⟨C, -, -, hC, hCs⟩ := Large.exists_subgroup ha
  obtain ⟨b, hb⟩ := U.exists_isBasis (one_le_two.trans h.genus) h.depth
  obtain ⟨n, c, hn, -, hc, hD⟩ := exists_discriminant h hk hV (hb.ne_one 0) hC
  have := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin n × Fin n)
  have ha (i j) : V.interpolant U.subgroup (c i * c j) = a := hCs (C.mul_mem (hc i) (hc j))
  exact hD (Matrix.det_zero_of_row_eq hij (funext fun l => by simp only [Matrix.of_apply, ha]))

theorem eq_one_of_isAdamsImage (h : Standing ρ X) (hk : 2 ≤ k) (hV : IsIntegralFamily ρ X V)
    (hW : IsIntegralFamily ρ X W) {m : ℤ_[p]ˣ} (hm : IsAdamsImage X m V.interpolant W.interpolant) :
    m = 1 := by
  by_contra hne
  have hpow (n : ℕ) : m.1 ^ (n + 1) ≠ 1 := fun hn => hne <| Units.ext <|
    eq_one_of_pow_eq_one h.odd (dvd_sub_one h hV hk hW hm) n.succ_ne_zero hn
  obtain ⟨f, hf, hτ⟩ := hm (.top X)
  obtain rfl := hf.eq_powerMap
  refine not_eventually_interpolant_eq h hk hW (.top X) (algebraMap ℤ_[p] _ (2 * g - 2)) ?_
  filter_upwards [hτ, eventually_interpolant_eq h hk hV hW, eventually_augmentation_eq h hW] with n
    h₁ h₂ h₃
  exact (eq_augmentation_of_map_powerMap hpow (h₁.symm.trans h₂)).trans (congrArg _ h₃)

end Exponent

theorem exponentStep (h : Standing ρ X) : ExponentStep ρ X := fun hk _ hV L _ =>
  Exponent.eq_one_of_isAdamsImage h hk hV (lefschetzStep h L)

end MainClauses.AnabelianReciprocity.Tower

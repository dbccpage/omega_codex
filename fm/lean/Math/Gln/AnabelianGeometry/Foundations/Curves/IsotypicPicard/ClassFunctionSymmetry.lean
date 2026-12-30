import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.FixedElementExistence
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.RamanujanSumIdentity

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem card_filter_eq_one_mul_orderOf {Ω G : Type} [Field Ω] [Group G] [Fintype G] (ψ : G →* Ωˣ) :
    (Finset.univ.filter (fun g => ψ g = 1)).card * orderOf ψ = Fintype.card G := by
  have h1 : (Finset.univ.filter (fun g => ψ g = 1)).card = Nat.card ψ.ker := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun g => (MonoidHom.mem_ker).symm)
  have h2 : orderOf ψ = Nat.card ψ.range := by
    rw [← IsCyclic.exponent_eq_card]
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one]
      refine MonoidHom.ext fun g => ?_
      have := Monoid.pow_exponent_eq_one (⟨ψ g, g, rfl⟩ : ψ.range)
      rw [Subtype.ext_iff] at this
      simpa [MonoidHom.pow_apply] using this
    · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      rintro ⟨y, g, rfl⟩
      apply Subtype.ext
      simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
      rw [← MonoidHom.pow_apply, pow_orderOf_eq_one]
      rfl
  rw [h1, h2, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, mul_comm,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup, Nat.card_eq_fintype_card]

theorem sum_ite_char_eq_sum_ite_char_eq_one {Ω G : Type} [Field Ω] [Group G] [Fintype G] (ψ : G →* Ωˣ) (g : G) :
    (∑ g' : G, (if ψ g' = ψ g then (1 : ℤ) else 0)) = ∑ g' : G, (if ψ g' = 1 then (1 : ℤ) else 0) := by
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun g' => ?_)
  by_cases h : ψ g' = ψ g
  · simp [h, map_mul, map_inv]
  · have h' : ¬ (ψ g)⁻¹ * ψ g' = 1 := fun h' => h (inv_mul_eq_one.mp h').symm
    simp [h, h', map_mul, map_inv]

theorem ramanujanSum_conv_self {Ω : Type} [Field Ω] (l : ℕ) [Fact l.Prime] (s : ℕ) {G : Type} [Group G]
    [Fintype G] (χ : G →* Ωˣ) (hs : 1 ≤ s) (ho : orderOf χ = l ^ s) (g : G) :
    ∑ g' : G, rm l s χ g' * rm l s χ (g'⁻¹ * g) = Fintype.card G * rm l s χ g := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have hol : orderOf (χ ^ l) = l ^ t := by
    rw [orderOf_pow_of_dvd (by omega) (by rw [ho]; exact dvd_pow_self l (by omega)), ho, pow_succ,
      Nat.mul_div_cancel _ hl]
  have c0 := card_filter_eq_one_mul_orderOf χ
  have c1 := card_filter_eq_one_mul_orderOf (χ ^ l)
  rw [ho] at c0
  rw [hol] at c1
  have e1 : (Finset.univ.filter (fun g => (χ ^ l) g = 1)).card
      = (Finset.univ.filter (fun g => χ g ^ l = 1)).card := by
    simp [MonoidHom.pow_apply]
  rw [e1] at c1
  have s0 : (∑ g' : G, (if χ g' = 1 then (1 : ℤ) else 0)) =
      ((Finset.univ.filter (fun g => χ g = 1)).card : ℤ) := by
    rw [Finset.sum_boole]
  have s1 : (∑ g' : G, (if χ g' ^ l = 1 then (1 : ℤ) else 0)) =
      ((Finset.univ.filter (fun g => χ g ^ l = 1)).card : ℤ) := by
    rw [Finset.sum_boole]
  have s2 := sum_ite_char_eq_sum_ite_char_eq_one χ g
  rw [s0] at s2
  have key : ∀ g' : G, rm l (t + 1) χ g' * rm l (t + 1) χ (g'⁻¹ * g) =
      ((l : ℤ) ^ (t + 1) * (l : ℤ) ^ (t + 1) * (if χ g = 1 then 1 else 0)) * (if χ g' = 1 then 1 else 0)
      - ((l : ℤ) ^ (t + 1) * (l : ℤ) ^ t * (if χ g ^ l = 1 then 1 else 0)) * (if χ g' = 1 then 1 else 0)
      - ((l : ℤ) ^ t * (l : ℤ) ^ (t + 1) * (if χ g ^ l = 1 then 1 else 0)) * (if χ g' = χ g then 1 else 0)
      + ((l : ℤ) ^ t * (l : ℤ) ^ t * (if χ g ^ l = 1 then 1 else 0)) * (if χ g' ^ l = 1 then 1 else 0) := by
    intro g'
    have := key_root_of_unity_indicator_identity l t (χ g') (χ g)
    simp only [rm, map_mul, map_inv, Nat.add_sub_cancel]
    exact this
  rw [Finset.sum_congr rfl (fun g' _ => key g')]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s0, s1, s2]
  generalize (Finset.univ.filter (fun g => χ g = 1)).card = h0 at c0 ⊢
  generalize (Finset.univ.filter (fun g => χ g ^ l = 1)).card = h1 at c1 ⊢
  have hN : (Fintype.card G : ℤ) = h0 * (l : ℤ) ^ (t + 1) := by exact_mod_cast c0.symm
  have h1e : (h1 : ℤ) = h0 * l := by
    have h1' : (h1 : ℤ) * (l : ℤ) ^ t = (h0 : ℤ) * (l : ℤ) ^ (t + 1) := by exact_mod_cast c1.trans c0.symm
    have : (h1 : ℤ) * (l : ℤ) ^ t = h0 * l * (l : ℤ) ^ t := by rw [h1', pow_succ]; ring
    exact mul_right_cancel₀ (pow_ne_zero _ (by exact_mod_cast hl.ne')) this
  rw [hN, h1e]
  simp only [rm, Nat.add_sub_cancel]
  by_cases hw : χ g = 1
  · simp [hw]; ring
  · by_cases hw' : χ g ^ l = 1
    · simp [hw, hw']; ring
    · simp [hw, hw']

theorem ramanujanSum_mul_comm {Ω : Type} [Field Ω] (l s : ℕ) {G : Type} [Group G] (χ : G →* Ωˣ) (g g' : G) :
    rm l s χ (g * g') = rm l s χ (g' * g) := by
  simp only [rm, map_mul, mul_comm (χ g)]

theorem ramanujanSum_inv {Ω : Type} [Field Ω] (l s : ℕ) {G : Type} [Group G] (χ : G →* Ωˣ) (g : G) :
    rm l s χ g⁻¹ = rm l s χ g := by
  unfold rm
  simp [map_inv, inv_pow]

end PadicSections.G.Mv

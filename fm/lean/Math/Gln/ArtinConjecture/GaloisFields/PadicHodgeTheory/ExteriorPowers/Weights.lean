import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.HodgeTateTwist
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.LargestWeights
set_option autoImplicit false
open Matrix PadicHodge PadicHodge.G Finset

noncomputable section
namespace ArtinGaloisProofs.ExteriorTwistWeilDeligneProof
variable {p : ℕ} [Fact p.Prime]

theorem two_c (b κ i : ℕ) (hi : i ≤ 2 * b + 1) :
    (((κ * i * (2 * b + 1 - i) / 2 : ℕ) : ℤ)) * 2 = (κ : ℤ) * i * (2 * b + 1 - i) := by
  have hd : 2 ∣ κ * i * (2 * b + 1 - i) := by
    rcases Nat.even_or_odd' i with ⟨t, ht | ht⟩
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left ⟨t, ht⟩ κ) _
    · exact Dvd.dvd.mul_left ⟨b - t, by omega⟩ _
  obtain ⟨q, hq⟩ : ∃ q, q = κ * i * (2 * b + 1 - i) / 2 := ⟨_, rfl⟩
  rw [← hq]
  have h2 : q * 2 = κ * i * (2 * b + 1 - i) := hq ▸ Nat.div_mul_cancel hd
  have h3 := congrArg (Nat.cast : ℕ → ℤ) h2
  push_cast [Nat.cast_sub hi] at h3
  linarith

theorem hodgeTate_weights_twistedExteriorPower {H : Subgroup (Γ p)} (b κ i : ℕ) (U : LRep p (2 * b + 1)) (hκ : 0 < κ) (hi : i < 2 * b + 1)
    (hU : Crys H U) (hht : ∀ γ, HasHT H U γ (ArtinGalois.Data.stepWeights b κ)) (γ : Γ p) :
    ∃ M, HasHT H (ArtinGalois.Data.TwistedExteriorPower κ i U) γ M ∧ (∀ m ∈ M, m ≤ 0) ∧ M.count 0 = 1 := by
  have hL : IsHodgeTateLocal H U := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ hU)
  obtain ⟨a, ha, hb⟩ := W.exists_hodgeTateBasis_of_isHodgeTateLocal hL (hht γ)
  have h0 := (hb_LU_sum_weights i hb).has (isRepL_exteriorPowerRep i hU.1)
  refine ⟨_, hasHodgeTate_twistedExteriorPower κ i U γ _ h0, ?_, ?_⟩
  · obtain ⟨-, hT, hmax⟩ := top_sum a b κ i hκ hi.le ha
    have hc := two_c b κ i hi.le
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hm
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hx
    have := (hmax (eF _ i k).1 (eF _ i k).2).1
    linarith
  · obtain ⟨hTc, hT, hmax⟩ := top_sum a b κ i hκ hi.le ha
    have hc := two_c b κ i hi.le
    set T := univ.filter fun l => (κ : ℤ) * ((b : ℤ) - i) < a l with hTdef
    set c : ℤ := ((κ * i * (2 * b + 1 - i) / 2 : ℕ) : ℤ) with hcdef
    have hTs : ∑ l ∈ T, a l = c := by linarith
    have e1 := Multiset.count_map_eq_count' (fun x => x - c) (univ.val.map fun k => ∑ l ∈ (eF _ i k).1, a l)
      (fun x y e => by simpa using e) c
    simp only [sub_self] at e1
    rw [e1, Multiset.count_map]
    rw [show Multiset.filter (fun k => c = ∑ l ∈ (eF _ i k).1, a l) univ.val =
      (univ.filter fun k => c = ∑ l ∈ (eF _ i k).1, a l).val from rfl, Finset.card_val]
    refine Finset.card_eq_one.2 ⟨(eF _ i).symm ⟨T, hTc⟩, Finset.ext fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro e
      have := (hmax (eF _ i k).1 (eF _ i k).2).2 (by rw [hTs]; exact e.symm)
      rw [Equiv.eq_symm_apply]
      exact Subtype.ext this
    · rintro rfl
      rw [Equiv.apply_symm_apply, hTs]

end ArtinGaloisProofs.ExteriorTwistWeilDeligneProof

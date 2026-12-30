import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.KrullTopology

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem mem_Gal_adjoin {S : Set Qb} {k : AbsGaloisRat} (h : ∀ s ∈ S, k s = s) : k ∈ Gal (IntermediateField.adjoin ℚ S) := by
  have : IntermediateField.adjoin ℚ S ≤ IntermediateField.fixedField (Subgroup.zpowers k) := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    have hk : k ∈ MulAction.stabilizer AbsGaloisRat s := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h s hs
    have := zpow_mem hk z
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    exact this
  rw [fix_iff] at this
  exact mem_Gal.mpr this

theorem Stab_adjoin {F : Fld} {S : Set Qb} (h : ∀ g ∈ Gal F, ∀ s ∈ S, g s ∈ IntermediateField.adjoin ℚ S) :
    Stab F (IntermediateField.adjoin ℚ S) := by
  rw [Stab_iff]
  intro g hg
  rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
  rintro _ ⟨s, hs, rfl⟩
  exact h g hg s hs

theorem sq_sq (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem g_sq (a : ℚ) (g : AbsGaloisRat) : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ g (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  have : g (ArtinGalois.Data.sq a) ^ 2 = ArtinGalois.Data.sq a ^ 2 := by
    rw [← map_pow, sq_sq, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp this

theorem pow_two_mem_gal_sqrtField (a : ℚ) (g : AbsGaloisRat) : g ^ 2 ∈ Gal (sqrtF a) := by
  apply mem_Gal_adjoin
  intro s hs
  rw [Set.mem_singleton_iff] at hs
  subst hs
  rw [pow_two, AlgEquiv.mul_apply]
  rcases g_sq a g with h | h
  · rw [h, h]
  · rw [h, map_neg, h, neg_neg]

theorem stable_sqrtField₂ (F : Fld) (a : ℚ) : Stab F (sqrtF a) := by
  apply Stab_adjoin
  intro g _ s hs
  rw [Set.mem_singleton_iff] at hs
  subst hs
  rcases g_sq a g with h | h
  · rw [h]; exact IntermediateField.subset_adjoin ℚ _ rfl
  · rw [h]; exact neg_mem (IntermediateField.subset_adjoin ℚ _ rfl)

theorem Stab_cyc (F : Fld) (e : ℕ) : Stab F (cyc e) := by
  apply Stab_adjoin
  intro g _ s hs
  apply IntermediateField.subset_adjoin
  show g s ^ e = 1
  rw [← map_pow, show s ^ e = 1 from hs, map_one]

theorem pow_cyc (p : ℕ) [hp : Fact p.Prime] (g : AbsGaloisRat) : g ^ (p - 1) ∈ Gal (cyc p) := by
  apply mem_Gal_adjoin
  intro ζ hζ
  have hζ' : ζ ^ p = 1 := hζ
  have h0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.out.ne_zero] at hζ'
    exact zero_ne_one hζ'
  let u : rootsOfUnity p Qb := ⟨Units.mk0 ζ h0, by
    rw [mem_rootsOfUnity]; ext; simp [hζ']⟩
  obtain ⟨m, hm⟩ := map_rootsOfUnity_eq_pow_self g u
  have hm' : g ζ = ζ ^ m := hm
  have hpow : ∀ j : ℕ, (g ^ j) ζ = ζ ^ (m ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hm', ← pow_mul, ← pow_succ']
  rw [hpow]
  by_cases hpm : (p : ℕ) ∣ m
  · obtain ⟨r, rfl⟩ := hpm
    have : g ζ = 1 := by rw [hm', pow_mul, hζ', one_pow]
    have hz : ζ = 1 := by
      have := congrArg g.symm this
      simpa using this
    rw [hz, one_pow]
  · have hcop : Nat.Coprime m p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpm))
    have hmod : m ^ (p - 1) % p = 1 := by
      have := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp.out] at this
      rw [this]
      exact Nat.mod_eq_of_lt hp.out.one_lt
    rw [← Nat.div_add_mod (m ^ (p - 1)) p, hmod, pow_add, pow_mul, hζ', one_pow, one_mul, pow_one]

end ArtinGaloisProofs.b1_omega

import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.TameInertia.CompatibleGenerator
set_option autoImplicit false
open scoped NumberField
noncomputable section
namespace ArtinGaloisProofs.TameCharacterExistence₂
open ArtinSoluble ArtinSoluble.FrobeniusInertiaGalois₂

theorem tame_main (p : ℕ) (hp : p.Prime) (F : Fld) [FiniteDimensional ℚ F] (P : Ideal AlgebraicIntegers₃) (hP : P.IsMaximal)
    (hpP : (p : AlgebraicIntegers₃) ∉ P) : ∃ τ, τ ∈ Ine P ⊓ Gal F ∧
      ∀ (Δ : Type) [Group Δ] (f : G → Δ),
        (∀ a ∈ Ine P ⊓ Gal F, ∀ b ∈ Ine P ⊓ Gal F, f (a * b) = f a * f b) →
        (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F, ∀ u ∈ Ine P ⊓ Gal F ⊓ Gal N, f (g * u) = f g) →
        (∀ g ∈ Ine P ⊓ Gal F, ∃ a : ℕ, f g ^ p ^ a = 1) →
        ∀ g ∈ Ine P ⊓ Gal F, f g ∈ Subgroup.zpowers (f τ) := by
  have := hP
  obtain ⟨l, hl, hlP⟩ := exists_prime_under P
  have hpl : p ≠ l := fun e => hpP (e ▸ hlP)
  set H := Ine P ⊓ Gal F with hHdef
  have hHle : H ≤ Ine P := inf_le_left
  have hcl : IsClosed (H : Set G) := by
    rw [hHdef, Subgroup.coe_inf]
    exact (closed_Ine P).inter (IntermediateField.fixingSubgroup_isClosed F)
  obtain ⟨τ, hτH, hτ⟩ := exists_tau hP hl hlP hp hpl H hHle hcl
  refine ⟨τ, hτH, fun Δ _ f hf hfac htor g hg => ?_⟩
  obtain ⟨N, hN, hfacN⟩ := hfac
  have f1 : f 1 = 1 := by
    have e := hf 1 H.one_mem 1 H.one_mem
    rw [mul_one] at e
    exact mul_left_cancel (a := f 1) (by rw [mul_one]; exact e.symm)
  let Φ : H →* Δ := { toFun := fun x => f x, map_one' := f1, map_mul' := fun x y => hf x x.2 y y.2 }
  have : FiniteDimensional ℚ ((N ⊔ F : Fld)) := inferInstance
  obtain ⟨e, he, hw⟩ := wild hP hl hlP (N ⊔ F : Fld)
  have e0 := cop_pos hl he
  obtain ⟨a, e', he', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd e0.ne' p hp.ne_one
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (l : Qb) e0
  have hu : (z ^ e') ^ p ^ a = l := by rw [← pow_mul, mul_comm, hz]
  have cop : (p ^ a).Coprime l := ((Nat.coprime_primes hp hl).2 hpl).pow_left a
  obtain ⟨j, hj⟩ := hτ a (z ^ e') hu g hg
  set w := (τ ^ j)⁻¹ * g with hwdef
  have hwH : w ∈ H := mul_mem (inv_mem (zpow_mem hτH j)) hg
  set χ := chi hP hl hlP cop hu H hHle
  have hχ : χ ⟨w, hwH⟩ = 1 := by
    have e1 : (⟨w, hwH⟩ : H) = (⟨τ, hτH⟩ ^ j)⁻¹ * ⟨g, hg⟩ := Subtype.ext (by simp [hwdef])
    have e2 : χ ⟨g, hg⟩ = χ ⟨τ, hτH⟩ ^ j :=
      Units.ext (by rw [Units.val_zpow_eq_zpow_val, chi_val, chi_val]; exact hj)
    rw [e1, map_mul, map_inv, map_zpow, e2, inv_mul_cancel]
  have hwu : w (z ^ e') = z ^ e' := by
    have e3 := congrArg (fun x : Qbˣ => (x : Qb)) hχ
    simp only [Units.val_one] at e3
    have u0 : z ^ e' ≠ 0 := root_ne hl (cop_pos hl cop) hu
    exact (div_eq_one_iff_eq u0).1 e3
  have hwI : w ∈ Ine P := hHle hwH
  have hvz : (w ^ e') z = z := by
    rw [pow_root hP hl hlP he hz hwI e', div_pow, ← map_pow, hwu,
      div_self (pow_ne_zero _ (root_ne hl e0 hz)), one_mul]
  obtain ⟨b, hb⟩ := hw z hz (w ^ e') (pow_mem hwI e') hvz
  have hbN : (w ^ e') ^ l ^ b ∈ Gal N := IntermediateField.fixingSubgroup_antitone le_sup_left hb
  have hxH : (w ^ e') ^ l ^ b ∈ H := pow_mem (pow_mem hwH _) _
  have hfx : f ((w ^ e') ^ l ^ b) = 1 := by
    have := hfacN 1 H.one_mem _ ⟨hxH, hbN⟩
    rwa [one_mul, f1] at this
  have hpow : Φ ⟨w, hwH⟩ ^ (e' * l ^ b) = 1 := by
    rw [← map_pow]
    have : (⟨w, hwH⟩ : H) ^ (e' * l ^ b) = ⟨(w ^ e') ^ l ^ b, hxH⟩ := Subtype.ext (by simp [pow_mul])
    rw [this]; exact hfx
  obtain ⟨c, hc⟩ := htor w hwH
  have hco : (e' * l ^ b).Coprime (p ^ c) := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (Nat.Coprime.pow_right c ((Nat.Prime.coprime_iff_not_dvd hp).2 he').symm)
    · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hl hp).2 (Ne.symm hpl))
  have hΦw : Φ ⟨w, hwH⟩ = 1 := by
    have d1 := orderOf_dvd_of_pow_eq_one hpow
    have d2 := orderOf_dvd_of_pow_eq_one (x := Φ ⟨w, hwH⟩) hc
    have := Nat.dvd_gcd d1 d2
    rw [hco.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at this
    exact this
  refine Subgroup.mem_zpowers_iff.2 ⟨j, ?_⟩
  have e4 : (⟨g, hg⟩ : H) = ⟨τ, hτH⟩ ^ j * ⟨w, hwH⟩ := Subtype.ext (by simp [hwdef])
  have e5 : Φ ⟨g, hg⟩ = Φ ⟨τ, hτH⟩ ^ j := by rw [e4, map_mul, map_zpow, hΦw, mul_one]
  exact e5.symm

end ArtinGaloisProofs.TameCharacterExistence₂

import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.ImaginaryQuadratic
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPrimesFrobenius

variable {p : ℕ} [Fact p.Prime]

def toPadicInt₄ (x : ℚ_[p]) : ℤ_[p] := Classical.epsilon fun z : ℤ_[p] => (z : ℚ_[p]) = x

theorem coe_toPadicInt_of_norm_le_one₂ {x : ℚ_[p]} (h : ‖x‖ ≤ 1) : ((toPadicInt₄ x : ℤ_[p]) : ℚ_[p]) = x := by
  have hex : ∃ z : ℤ_[p], (z : ℚ_[p]) = x := ⟨⟨x, h⟩, rfl⟩
  exact Classical.epsilon_spec hex

theorem exists_anticyclotomic_padicInt_hom {a : ℚ} (ha : a < 0) (hns : ¬ ∃ b : ℚ, b ^ 2 = a) :
    ∃ lam : AbsGaloisRat → ℤ_[p], (∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), lam (x * y) = lam x + lam y) ∧
      ContinuousOn lam (Gal (sqrtF a) : Set AbsGaloisRat) ∧ (∃ h ∈ Gal (sqrtF a), lam h ≠ 0) ∧
      ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ h ∈ Gal (sqrtF a), lam (c * h * c⁻¹) = -lam h := by
  obtain ⟨L, hadd, hcont, ⟨h0, hh0, hne⟩, hinv⟩ := ArtinGalois.BNodes21.anticyclotomicOfNonInvariant_holds
    (ArtinGalois.BNodes21.nonInvariantOfIndependent_holds ArtinGalois.BNodes21.cycOne_holds ArtinGalois.BNodes21.indep2_holds) p a ha hns
  have hK : IsCompact (Gal (sqrtF a) : Set AbsGaloisRat) := (ArtinSoluble.FrobeniusInertiaGalois₂.isClosed_Gal _).isCompact
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hK.image_of_continuousOn hcont).isBounded
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hp1
  set s : ℚ_[p] := (p : ℚ_[p]) ^ k with hsdef
  have hs : ‖s‖ = (p : ℝ) ^ (-(k : ℤ)) := Padic.norm_p_pow k
  have hs0 : s ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by linarith) k
  have bound : ∀ h ∈ Gal (sqrtF a), ‖s * L h‖ ≤ 1 := by
    intro h hh
    rw [norm_mul, hs, zpow_neg, zpow_natCast]
    have h1 : ‖L h‖ ≤ C := hC _ ⟨h, hh, rfl⟩
    rw [inv_mul_le_iff₀ hpk, mul_one]
    linarith
  let lam : AbsGaloisRat → ℤ_[p] := fun h => toPadicInt₄ (s * L h)
  have hcoe : ∀ h ∈ Gal (sqrtF a), (lam h : ℚ_[p]) = s * L h := fun h hh => coe_toPadicInt_of_norm_le_one₂ (bound h hh)
  have hstab : ∀ c : AbsGaloisRat, ∀ h ∈ Gal (sqrtF a), c * h * c⁻¹ ∈ Gal (sqrtF a) := by
    intro c h hh
    refine ArtinSoluble.FrobeniusInertiaGalois₂.mem_Gal.2 fun x hx => ?_
    have hx' : c⁻¹ x ∈ sqrtF a := E_stab a c⁻¹ hx
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ArtinSoluble.FrobeniusInertiaGalois₂.mem_Gal.1 hh _ hx', app_inv]
  refine ⟨lam, fun x hx y hy => ?_, ?_, ⟨h0, hh0, ?_⟩, fun c hc h hh => ?_⟩
  · apply PadicInt.ext
    rw [PadicInt.coe_add, hcoe _ (mul_mem hx hy), hcoe x hx, hcoe y hy, hadd x hx y hy, mul_add]
  · have hind : Topology.IsInducing (fun x : ℤ_[p] => (x : ℚ_[p])) := Topology.IsInducing.subtypeVal
    rw [hind.continuousOn_iff]
    exact (continuousOn_const.mul hcont).congr fun h hh => hcoe h hh
  · intro h
    have := hcoe h0 hh0
    rw [h] at this
    exact hne ((mul_eq_zero.1 (by simpa using this.symm)).resolve_left hs0)
  · apply PadicInt.ext
    rw [PadicInt.coe_neg, hcoe _ (hstab c h hh), hcoe h hh, hinv c hc h hh, mul_neg]

end ArtinGaloisProofs.AuxiliaryPrimesFrobenius

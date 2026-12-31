import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DiscriminantExponent.LastLayer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DiscriminantExponent.DeterminantBoundNoetherian

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem discriminantExponent_holds : Exp_Cut p := by
  intro G _ S _ _ _ W θ κ ι J _ _ _ τ b n y v c u hπ hC hW hD hS _ hθι hικ hb1 hb2 hbτ hy hdet hu hv l hl
  classical
  haveI hP : (Ideal.span {(p : S)}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  have hb2' : ∀ z : J, b z ∈ semilinearFormsSubmodule ι := fun z a w w' => hb2 a z w w'
  haveI : Module.Finite S (semilinearFormsSubmodule (J := J) ι) :=
    Module.Finite.of_injective (evalAtFamily y ∘ₗ (semilinearFormsSubmodule ι).subtype) fun l l' h =>
      Subtype.ext (evalAtFamily_inj y hy l.2 l'.2 h)
  let B : Submodule S (J → S) := LinearMap.range (pairingToForms b hb1)
  have hB : ∀ g : G, ∀ l ∈ B, semilinearFormAction θ τ g l ∈ B := by
    rintro g _ ⟨z, rfl⟩
    exact ⟨τ g z, (formAction_equivariant_form θ τ b hbτ g z).symm⟩
  have hex : ∃ m : ℕ, semilinearFormsSubmodule ι ≤ saturationAwayFromPrime hπ B m := by
    refine ⟨v, fun l hl => ?_⟩
    obtain ⟨z, hz⟩ := exists_gramDet_mul_semilinearForm_eq b hb1 hb2' y hy hl
    refine ⟨u, hu, z, funext fun w => ?_⟩
    rw [bL_apply_eq, ← hz, hdet]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hc : semilinearFormsSubmodule ι ≤ saturationAwayFromPrime hπ B c := by
    by_contra hn
    have hlt : c < Nat.find hex := by
      by_contra h
      exact hn ((Nat.find_spec hex).trans (saturation_mono hπ B (not_lt.mp h)))
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    have h1 : semilinearFormsSubmodule ι ≤ saturationAwayFromPrime hπ B (k + 1) := hk ▸ Nat.find_spec hex
    obtain ⟨m, hm, hind⟩ := exists_independent_of_lastLayer p hπ hC hD hS hθι hικ B hB k h1 (Nat.find_min hex (by omega))
    have h2 := pow_dvd_algebraMap_gramDet (p : S) hπ b hb1 hb2' y hy W.index k m hm (fun i => h1 (hm i)) hind
    rw [hdet] at h2
    have h3 := (le_of_pow_dvd_algebraMap_pow_mul (p : S) hπ _ v u hu h2).trans hv
    have h4 := Nat.le_of_mul_le_mul_right h3 (Nat.pos_of_ne_zero hW)
    omega
  obtain ⟨a, ha, z, hz⟩ := hc (show l ∈ semilinearFormsSubmodule ι from hl)
  refine ⟨a, z, ha, fun w => ?_⟩
  have := congrFun hz w
  rw [bL_apply_eq] at this
  rw [this]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

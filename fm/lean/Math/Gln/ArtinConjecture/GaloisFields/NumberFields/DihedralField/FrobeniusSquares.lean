import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.CyclicExtension
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.ResidueLift
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
set_option autoImplicit false
set_option maxHeartbeats 800000
open DworkFamily.St ArtinGalois.Data
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff mem_gal_sqrtField_iff₃ gal_sup apply_sqrt_eq_or_eq_neg₂)
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.DihedralCocycleKernel
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem exists_frobenius_mem_decomposition₂ {P : Ideal Zb} (hP : P.IsMaximal) (hpP : (p : Zb) ∈ P) :
    ∃ φ ∈ DecompositionGroupAt P, ∀ x : Zb, φ • x - x ^ p ∈ P := by
  have hne : P.under (NumberField.RingOfIntegers (⊥ : Fld)) ≠ ⊥ := by
    intro h0
    have hm : ((p : ℕ) : NumberField.RingOfIntegers (⊥ : Fld)) ∈ P.under (NumberField.RingOfIntegers (⊥ : Fld)) := by
      rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hpP
    rw [h0, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hm
  obtain ⟨σ, hσP, hσx⟩ := ArtinGaloisProofs.NebentypusDeterminant.frob_exists (⊥ : Fld) P hne
  rw [AutomorphyLiftingStatement.card_bot (Fact.out : p.Prime) hP hpP] at hσx
  let τ : AbsGaloisRat := σ.restrictScalars ℚ
  have hτD : τ ∈ DecompositionGroupAt P := by
    show τ • P = P
    rw [Ideal.pointwise_smul_def] at hσP ⊢
    convert hσP using 2
    exact RingHom.ext fun x => NumberField.RingOfIntegers.ext rfl
  refine ⟨τ, hτD, fun x => ?_⟩
  have e : (τ • x : Zb) = σ • x := NumberField.RingOfIntegers.ext rfl
  rw [e]; exact hσx x

theorem sq_fix {g : AbsGaloisRat} {x : Qb} (hx : g x = x ∨ g x = -x) : (g * g) x = x := by
  rw [AlgEquiv.mul_apply]
  rcases hx with h | h <;> rw [h]
  · exact h
  · rw [map_neg, h, neg_neg]

theorem sq_mem_gal (d3 : I3 p d1 d2) {c : AbsGaloisRat → ZMod p} (h : Coc d2 c)
    (hcont : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal d2.kp, ∀ g ∈ Gal d2.kp ⊓ Gal F1, c (a * g) = c a)
    (hatp : ∀ P, ArtinGalois.Data.Over p P → ∃ m : ZMod p, ∀ g ∈ DecompositionGroupAt P ⊓ Gal d2.kp, c g = (d2.ω g : ZMod p) * m - m)
    {P : Ideal Zb} (hO : ArtinGalois.Data.Over p P) {g : AbsGaloisRat} (hg : g ∈ DecompositionGroupAt P) : g * g ∈ Gal (d2.k ⊔ M0 d2 c h) := by
  have hsp : g ∈ Gal (d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) := gal_iff.2 fun x hx => by
    have := d3.split P hO.1 hO.2 g hg 1 x hx
    simpa using this
  have hk : g * g ∈ Gal d2.k := by
    unfold I2.k
    rw [gal_sup]
    exact ⟨(Gal _).mul_mem hsp hsp, mem_gal_sqrtField_iff₃.2 (sq_fix (apply_sqrt_eq_or_eq_neg₂ _ g))⟩
  rw [mem_sup_M0 h hcont]
  have hkp : g * g ∈ Gal d2.kp := gal_mono kPlus_le_k hk
  refine ⟨hk, hkp, ?_⟩
  obtain ⟨m, hm⟩ := hatp P hO
  rw [hm _ ⟨(DecompositionGroupAt P).mul_mem hg hg, hkp⟩, omega_fix (mem_gal_sqrtField_iff₃.2 (sq_fix (apply_sqrt_eq_or_eq_neg₂ _ g)))]
  simp

end ArtinGaloisProofs.DihedralCocycleKernel

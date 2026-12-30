import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part04

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open Cardinal MvPolynomial ProPGrothendieck.MarkedExtensions₂.M
theorem exists_valuationSubring_prime_residue_field (Ω : Type) [Field Ω] [CharZero Ω] (hc : #Ω ≤ 𝔠) (c : Finset Ω) {ι : Type} (u : ι → Ω) (hu : IsTranscendenceBasis ℤ u) : ∃ (l : ℕ) (k : Subfield Ω) (O : ValuationSubring Ω), l.Prime ∧ (∀ i, u i ∈ k) ∧ (c : Set Ω) ⊆ O ∧
    O.valuation l < 1 ∧ ∀ a ∈ k, a ∈ O → ∃ m : ℕ, O.valuation (a - m) < 1 := by
  let _ : Algebra (MvPolynomial ι ℤ) Ω := (aeval u).toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial ι ℤ) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hu.1
  have al : Algebra.IsAlgebraic (MvPolynomial ι ℤ) Ω := ⟨fun x => (hu.isAlgebraic.1 x).of_ringHom_of_comp_eq hu.1.aevalEquiv (RingHom.id Ω) hu.1.aevalEquiv.surjective Function.injective_id (by ext <;> simp [RingHom.algebraMap_toAlgebra])⟩
  obtain ⟨h, h0, hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples (MvPolynomial ι ℤ) c
  obtain ⟨a, ha⟩ : ∃ a, eval a h ≠ 0 := by_contra fun n => h0 (MvPolynomial.funext fun a => by simpa using not_not.1 (not_exists.1 n a))
  obtain ⟨l, l1, l2⟩ := Nat.exists_infinite_primes ((eval a h).natAbs + 1)
  have := Fact.mk l2
  obtain ⟨ψ, p1, p2⟩ := exists_injective_ringHom_padicInt_toZMod_eq_eval l ((mk_le_of_injective hu.1.injective).trans hc) a
  let j : ℤ_[l] →+* PadicAlgCl l := (algebraMap ℚ_[l] _).comp PadicInt.Coe.ringHom
  have nj : ∀ x, ‖j x‖ = ‖x‖ := fun x => PadicAlgCl.norm_extends l x.1
  let _ : Algebra (MvPolynomial ι ℤ) (PadicAlgCl l) := (j.comp ψ).toAlgebra
  have : FaithfulSMul (MvPolynomial ι ℤ) (PadicAlgCl l) := (faithfulSMul_iff_algebraMap_injective _ _).2 (((algebraMap ℚ_[l] _).injective.comp Subtype.val_injective).comp p1)
  let θ : Ω →ₐ[MvPolynomial ι ℤ] PadicAlgCl l := IsAlgClosed.lift
  have tc : ∀ f, θ (algebraMap _ _ f) = j (ψ f) := θ.commutes
  obtain ⟨O, o1, o2⟩ : ∃ O : ValuationSubring Ω, (∀ x, x ∈ O ↔ ‖θ x‖ ≤ 1) ∧ ∀ x, O.valuation x < 1 ↔ ‖θ x‖ < 1 :=
    ⟨((Valued.v : Valuation _ NNReal).comap θ.toRingHom).valuationSubring, fun _ => .rfl, fun _ => (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one.symm⟩
  let k := (algebraMap ℚ_[l] (PadicAlgCl l)).fieldRange.comap θ.toRingHom
  refine ⟨l, k, O, l2, fun i => ⟨_, (tc (X i)).symm.trans (congrArg θ (aeval_X u i))⟩, fun x m => ?_, ?_, fun x ⟨b, e⟩ m => ?_⟩
  · obtain ⟨y, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := Ω)).1 (IsIntegral.map_of_comp_eq ((algebraMap (MvPolynomial ι ℤ) Ω).codRestrict O fun f => by rw [o1, tc, nj]; exact PadicInt.norm_le_one _) (RingHom.id Ω) rfl (hi x m))
    have n : ‖ψ h‖ = 1 := PadicInt.isUnit_iff.1 (by_contra fun n => by
      have := (p2 h).symm.trans (PadicInt.ker_toZMod.ge n)
      exact (Nat.le_of_dvd (Int.natAbs_pos.2 ha) (Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this))).not_gt l1)
    have := (o1 _).1 y.2
    rwa [show y.1 = _ from e, RingHom.id_apply, Algebra.smul_def, map_mul, tc, norm_mul, nj, n, one_mul, ← o1] at this
  · rw [o2, map_natCast, ← map_natCast j, nj]
    exact PadicInt.mem_nonunits.1 PadicInt.p_nonunit
  · replace e : algebraMap _ _ b = θ x := e
    rw [o1, ← e] at m
    let y : ℤ_[l] := ⟨b, (PadicAlgCl.norm_extends l b).ge.trans m⟩
    refine ⟨y.zmodRepr, ?_⟩
    rw [o2, map_sub, map_natCast, ← e, ← map_natCast j, show algebraMap _ _ b = j y from rfl, ← map_sub, nj]
    exact PadicInt.mem_nonunits.1 y.sub_zmodRepr_mem
theorem specializationOfConstantField_holds : SpecializationOfConstantField := by
  intro k _ _ T c hc hT
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨l, E, O, a, b, d, e, f⟩ := exists_valuationSubring_prime_residue_field k hc c _ ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ ℚ).2 hT)
  refine ⟨l, O, a, d, e, fun x m => f x (IntermediateField.adjoin_le_subfield ℚ T ?_ (fun t h => b ⟨t, h⟩) m)⟩
  rintro _ ⟨q, rfl⟩
  exact SubfieldClass.ratCast_mem E q
end ProPGrothendieck.IR.SingleIrreducibleLayer

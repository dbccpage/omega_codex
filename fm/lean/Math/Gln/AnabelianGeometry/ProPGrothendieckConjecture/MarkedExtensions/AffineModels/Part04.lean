import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open Cardinal MvPolynomial
theorem exists_injective_ringHom_padicInt_toZMod_eq_eval (l : ℕ) [Fact l.Prime] {ι : Type} (h : #ι ≤ 𝔠) (a : ι → ℤ) : ∃ ψ : MvPolynomial ι ℤ →+* ℤ_[l], Function.Injective ψ ∧ ∀ f, PadicInt.toZMod (ψ f) = eval a f := by
  obtain ⟨κ, w, hw⟩ := exists_isTranscendenceBasis' ℤ ℤ_[l]
  have c1 : 𝔠 ≤ #ℤ_[l] := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[l]).trans (IsLocalization.cardinalMk_le (nonZeroDivisors ℤ_[l]))
  have c2 : #ℤ_[l] ≤ max #κ ℵ₀ := by
    have := hw.isAlgebraic
    refine (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℤ (Set.range w)) _).trans (max_le ?_ le_sup_right)
    rw [← mk_congr hw.1.aevalEquiv.toEquiv]
    simpa [or_comm] using cardinalMk_le_max (σ := κ) (R := ℤ)
  obtain ⟨e⟩ := (le_def _ _).1 (h.trans ((le_max_iff.1 (c1.trans c2)).resolve_right aleph0_lt_continuum.not_ge))
  have l0 : (l : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have i := (hw.1.comp e e.2).polynomial_aeval_of_transcendental (f := fun i => Polynomial.C (l : ℤ) * Polynomial.X + Polynomial.C (a i)) fun i =>
    Polynomial.transcendental _ (by rw [Polynomial.natDegree_linear l0]; simp) (by rw [Polynomial.leadingCoeff_linear l0]; exact mem_nonZeroDivisors_of_ne_zero l0)
  refine ⟨_, i, fun f => DFunLike.congr_fun (ringHom_ext (f := PadicInt.toZMod.comp _) (g := (Int.castRingHom _).comp (eval a)) (fun r => by simp) fun i => by simp) f⟩
theorem exists_valuationSubring_residue_prime_field (Ω : Type) [Field Ω] [CharZero Ω] (hc : #Ω ≤ 𝔠) (c : Finset Ω) : ∃ (l : ℕ) (k : Subfield Ω) (O : ValuationSubring Ω), l.Prime ∧ Algebra.IsAlgebraic k Ω ∧ (c : Set Ω) ⊆ O ∧
    O.valuation l < 1 ∧ ∀ a ∈ k, a ∈ O → ∃ m : ℕ, O.valuation (a - m) < 1 := by
  obtain ⟨ι, u, hu⟩ := exists_isTranscendenceBasis' ℤ Ω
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
  refine ⟨l, k, O, l2, ⟨fun x => (al.1 x).ringHom_of_comp_eq ((algebraMap _ Ω).codRestrict k fun f => ⟨_, (tc f).symm⟩) (RingHom.id Ω)
    (fun _ _ e => hu.1 (congrArg Subtype.val e)) rfl⟩, fun x m => ?_, ?_, fun x ⟨b, e⟩ m => ?_⟩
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
theorem placeWithPrimeResidueField_holds : ProPGrothendieck.MarkedExtensions₂.M.PlaceWithPrimeResidueField := fun p _ => exists_valuationSubring_residue_prime_field _ ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le (mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))) aleph0_le_continuum))
end ProPGrothendieck.MarkedExtensions₂.M

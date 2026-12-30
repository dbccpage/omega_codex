import Gln.GaussianModel.ArthurParameters.Trace.Limit.MultiplicityValuations

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Limit
open Module Function IsLocalRing Polynomial Algebra RamanujanBound
variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem exists_prufer (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [FaithfulSMul A K] [Algebra.IsAlgebraic A K] [EssFiniteType A K]
    (p : ℕ) [Fact p.Prime] [CharP A p] [FFinite A p] (R : Subring K) [Algebra A R] [IsScalarTower A R K] :
    ∃ N : Subalgebra R K, Module.Finite R N ∧ ∀ (m : Ideal N) [m.IsPrime] (x : K), ∃ a b : N, x * b = a ∧ (a ∉ m ∨ b ∉ m) := by
  let := FractionRing.liftAlgebra A K
  have := EssFiniteType.of_comp A (FractionRing A) K
  have : Algebra.IsAlgebraic (FractionRing A) K := .extendScalars (IsFractionRing.injective A _)
  have : Module.Finite (FractionRing A) K := finite_of_essFiniteType_of_isAlgebraic
  have fin := finite_closure (K := K) A (FractionRing A) p fun n => by convert FFinite.finite A p n; ext; rfl
  set B := integralClosure A K
  have : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension (FractionRing A) K
  have : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing A)
  have : IsNoetherianRing B := .of_finite A B
  have : Ring.DimensionLEOne B := .of_isIntegral A B
  have : IsDedekindDomain B := {}
  obtain ⟨s, e⟩ := (Module.Finite.iff_fg (N := B.toSubmodule)).1 fin
  refine ⟨adjoin R s, finite_adjoin_of_finite_of_isIntegral s.finite_toSet fun x m => IsIntegral.tower_top (R := A) (e.le (Submodule.subset_span m)), fun m _ x => ?_⟩
  let i : B →+* adjoin R (s : Set K) := (algebraMap B K).codRestrict _ fun x =>
    (Submodule.span_le (p := (adjoin R (s : Set K)).toSubmodule.restrictScalars A)).2 subset_adjoin (e.ge x.2)
  let V := Localization.subalgebra.ofField K _ (m.comap i).primeCompl_le_nonZeroDivisors
  have := IsLocalization.AtPrime.isDedekindDomain B (m.comap i) V
  have := IsLocalization.AtPrime.isLocalRing V (m.comap i)
  obtain rfl | ne := eq_or_ne x 0
  · exact ⟨0, 1, by simp, .inr m.one_notMem⟩
  have nz {b : B} (h : b ∉ m.comap i) : algebraMap B K b ≠ 0 := fun z => h (by simp [show b = 0 from Subtype.ext z])
  obtain ⟨⟨_, a, b, h, rfl⟩, f⟩ | ⟨⟨_, a, b, h, rfl⟩, f⟩ := ValuationRing.isInteger_or_isInteger V x
  · exact ⟨i a, i b, (eq_mul_inv_iff_mul_eq₀ (nz h)).1 f.symm, .inr h⟩
  · exact ⟨i b, i a, (eq_inv_mul_iff_mul_eq₀ ne).1 ((mul_inv_eq_iff_eq_mul₀ (nz h)).1 f), .inl h⟩

structure IsCentre (R : Subalgebra k K) (ψ : R →ₐ[k] L) (τ : R) : Prop where
  onto : Surjective ψ
  unit {r} : ψ r ≠ 0 → IsUnit r
  ne : τ ≠ 0
  zero : ψ τ = 0

namespace IsCentre
variable {R : Subalgebra k K} {ψ : R →ₐ[k] L} {τ : R} (h : IsCentre R ψ τ) {d : ℕ}
include h

theorem isLocalRing : IsLocalRing R := have : IsLocalHom ψ.toRingHom := ⟨fun _ u => h.unit u.ne_zero⟩; ψ.toRingHom.domain_isLocalRing

theorem dvd_pow {F : Type} [Field F] (i : F →+* R) {P : F[X]} (ne : P ≠ 0) : ∃ n, P.eval₂ i τ ∣ τ ^ n := by
  obtain ⟨Q, e, no⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ne 0
  generalize P.rootMultiplicity 0 = n at e
  have : ψ.toRingHom (Q.eval₂ i τ) ≠ 0 := by
    rw [hom_eval₂, show ψ.toRingHom τ = 0 from h.zero, eval₂_at_zero, _root_.map_ne_zero]; simpa [X_dvd_iff] using no
  exact ⟨n, by simpa [e] using (h.unit this).mul_right_dvd.2 dvd_rfl⟩

theorem exists_base (le : d ≤ trdeg k L) : ∃ F : IntermediateField k K, F.FG ∧ F.toSubalgebra ≤ R ∧ d ≤ trdeg k F ∧ Transcendental F τ.1 := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis k L
  obtain ⟨e⟩ := (Cardinal.le_def (Fin d) s).1 (by simpa [b.cardinalMk_eq_trdeg])
  obtain ⟨t, ht⟩ := h.onto.comp_left (Subtype.val ∘ e)
  have ind : AlgebraicIndependent k (ψ ∘ t) := by convert b.1.comp _ e.injective
  let F := IntermediateField.adjoin k (.range (R.val ∘ t))
  have l : F.toSubalgebra ≤ R := fun x m => by
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ..).1 m
    obtain rfl | ne := eq_or_ne Q 0
    · simp
    obtain ⟨u, f⟩ := h.unit (r := Q.aeval t) fun z => ne (ind.eq_zero_of_aeval_eq_zero _ ((MvPolynomial.comp_aeval_apply ..).symm.trans z))
    refine Set.mem_of_eq_of_mem (y := R.val (P.aeval t * u⁻¹.1)) ?_ (P.aeval t * u⁻¹.1).2
    rw [map_mul, map_units_inv, f, MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply, div_eq_mul_inv]; rfl
  refine ⟨F, IntermediateField.fg_adjoin_of_finite (Set.finite_range _), l, ?_, fun ⟨P, ne, z⟩ => ?_⟩
  · let x (i) : F := ⟨(t i).1, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
    have a : AlgebraicIndependent k (R.val ∘ t) := (AlgebraicIndependent.of_comp ψ ind).map' Subtype.val_injective
    have b : AlgebraicIndependent k x := .of_comp F.val a
    exact (Cardinal.mk_fin d).ge.trans b.cardinalMk_le_trdeg
  · let i : F →+* R := (Subalgebra.inclusion l).toRingHom
    obtain ⟨n, e⟩ := h.dvd_pow i ne
    rw [show P.eval₂ i τ = 0 from Subtype.ext ((hom_eval₂ P i R.val.toRingHom τ).trans z)] at e
    exact pow_ne_zero n h.ne (zero_dvd_iff.1 e)

theorem trdeg_le (le : d ≤ trdeg k L) : d + 1 ≤ trdeg k K := by
  obtain ⟨F, -, -, l, t⟩ := h.exists_base le
  have : Algebra.Transcendental F K := ⟨_, t⟩
  exact (add_le_add l (Cardinal.one_le_iff_pos.2 (trdeg_pos F K))).trans trdeg_add_le

theorem sum_places (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [EssFiniteType k K] (le : d ≤ trdeg k L) (ge : trdeg k K ≤ d + 1)
    [art : IsArtinianRing (R ⧸ Ideal.span {τ})] : (places R τ.1).Finite ∧ finrank (IntermediateField.adjoin k (R : Set K)) K * (Ring.ord R τ).toNat =
      ∑ᶠ V ∈ places R τ.1, order V τ * finrank (residues V R) (ResidueField V) := by
  obtain ⟨F, fg, sub, l, t⟩ := h.exists_base le
  have := IntermediateField.essFiniteType_iff.2 fg
  have : CharP F p := charP_of_injective_algebraMap' k p
  have : FFinite F p := .of_essFiniteType k F p
  have : FFinite F[X] p := .of_finiteType F _ p
  let i : F →+* R := (Subalgebra.inclusion sub).toRingHom
  let : Algebra F[X] R.toSubring := (eval₂RingHom i τ).toAlgebra
  let : Algebra F[X] K := (aeval τ.1).toAlgebra
  have : IsScalarTower F[X] R.toSubring K := .of_algebraMap_eq fun P => (hom_eval₂ P i R.val.toRingHom τ).symm
  have : IsScalarTower k F[X] K := .of_algHom ((aeval (R := F) τ.1).restrictScalars k)
  have : FaithfulSMul F[X] K := (faithfulSMul_iff_algebraMap_injective ..).2 (transcendental_iff_injective.1 t)
  have := EssFiniteType.of_comp k F[X] K
  have alg : Algebra.IsAlgebraic F[X] K := by
    have b := (algebraicIndependent_unique_type_iff (x := fun _ : Unit => τ.1)).2 t |>.isTranscendenceBasis_of_trdeg_le_of_finite <| by
      have := ((add_le_add l le_rfl).trans (trdeg_add_le (A := K))).trans ge
      simpa [add_comm (d : Cardinal)] using this
    have := b.isAlgebraic
    rw [Set.range_const] at this
    exact .of_ringHom_of_comp_eq (algEquivOfTranscendental F _ t).toRingHom (RingHom.id K) (AlgEquiv.surjective _) injective_id
      (RingHom.ext fun P => (aeval_algHom_apply (adjoin F {τ.1}).val _ P).symm)
  obtain ⟨N, _, pr⟩ := exists_prufer F[X] p R.toSubring
  have fin (c : R) (ne : c ≠ 0) : Ring.ord R c ≠ ⊤ := by
    obtain ⟨P, nz, d⟩ := ((isAlgebraic_algebraMap_iff (S := R.toSubring) (A := K) (a := c) Subtype.val_injective).1 (alg.1 _)).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero ne)
    obtain ⟨n, e⟩ := h.dvd_pow i nz
    refine ne_top_of_le_ne_top ?_ (Ring.ord_le_ord_of_dvd (dvd_trans (α := R) d e))
    rw [Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero h.ne), nsmul_eq_mul, Ring.ord, length_eq_of_surjective (R := R ⧸ Ideal.span {τ}) Ideal.Quotient.mk_surjective]
    exact WithTop.mul_ne_top (ENat.natCast_ne_top _) length_ne_top
  obtain ⟨f, e⟩ := @Limit.sum_places K _ R.toSubring h.isLocalRing τ h.ne art fin N _ pr
  refine ⟨f, .trans (congrArg (· * _) ?_) e⟩
  have : IsFractionRing N K := .of_field N K fun x => by
    obtain ⟨a, b, e, n⟩ := pr ⊥ x
    exact ⟨a, b, eq_div_of_mul_eq (fun z : b.1 = 0 => n.elim (· (Subtype.ext (by simp [← e, z]))) (· (Subtype.ext z))) e⟩
  set E := IntermediateField.adjoin k (R : Set K)
  let : Algebra R.toSubring E := (R.toSubring.subtype.codRestrict E fun x => IntermediateField.subset_adjoin _ _ x.2).toAlgebra
  have : IsScalarTower R.toSubring E K := .of_algebraMap_eq fun _ => rfl
  have := FaithfulSMul.tower_bot R.toSubring E K
  have : IsFractionRing R.toSubring E := .of_field _ _ fun x => by
    obtain ⟨a, m, b, n, e⟩ := IntermediateField.mem_adjoin_iff_div.1 x.2
    rw [adjoin_eq] at m n
    exact ⟨⟨a, m⟩, ⟨b, n⟩, Subtype.ext e⟩
  exact IsFractionRing.finrank_eq R.toSubring E N K

end IsCentre
end ArthurParameters.Limit

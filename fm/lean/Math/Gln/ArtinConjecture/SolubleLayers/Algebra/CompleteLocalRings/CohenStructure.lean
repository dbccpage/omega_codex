import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
namespace ArtinSoluble.CA
open IsLocalRing
variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]

theorem exists_perfection_lift {k : Type} [CommRing k] [CharP k p] [PerfectRing k p] [CharP R p] (π : R →+* k)
    (hπ : Function.Surjective π) [IsAdicComplete (RingHom.ker π) R] :
    ∃ s : k →+* Perfection R p, ∀ a, π (Perfection.coeff R p 0 (s a)) = a := by
  let e := RingHom.quotientKerEquivOfSurjective hπ
  have : CharP (R ⧸ RingHom.ker π) p := e.toRingHom.charP e.injective p
  let E := RingEquiv.ofBijective (Perfection.map p (Ideal.Quotient.mk (RingHom.ker π)))
    (Perfection.quotientMulEquiv p (RingHom.ker π)).bijective
  let l := Perfection.lift p k _ e.symm.toRingHom
  refine ⟨E.symm.toRingHom.comp l, fun a => ?_⟩
  exact (congrArg (fun z => e (Perfection.coeff _ p 0 z)) (E.apply_symm_apply (l a))).trans (e.apply_symm_apply a)

theorem finite_of_comp_injective {A S T : Type} [CommRing A] [IsNoetherianRing A] [CommRing S] [CommRing T]
    (f : A →+* S) (g : S →+* T) (hg : Function.Injective g) (h : (g.comp f).Finite) : f.Finite := by
  algebraize [f, g, g.comp f]
  exact Module.Finite.of_injective (IsScalarTower.toAlgHom A S T).toLinearMap hg

variable [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [PerfectField (ResidueField R)]

theorem finite_iterateFrobenius [CharP R p] (n : ℕ) : (iterateFrobenius R p n).Finite := by
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (residue R), CharP.cast_eq_zero, map_zero])
  refine finite_of_radical (maximalIdeal R) _ (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2
    (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)) fun x hx => ⟨p ^ n, Ideal.mem_map_of_mem (iterateFrobenius R p n) hx⟩) ?_
  · exact Ideal.pow_mem_of_mem _ hx _ (expChar_pow_pos R p n)
  · rw [RingHom.iterateFrobenius_comm]
    exact (bijective_iterateFrobenius (ResidueField R) p n).2.comp residue_surjective

theorem finite_integralClosure_of_normal [IsDomain R] [IsIntegrallyClosed R] (K L : Type) [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] :
    Module.Finite R (integralClosure R L) := by
  obtain h | ⟨p, _, _⟩ := CharP.exists' K
  · exact IsIntegralClosure.finite R K L _
  have : CharP R p := (algebraMap R K).charP (IsFractionRing.injective R K) p
  obtain ⟨E, _, _, hE, n, ψ, hψ⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra R E), Module.Finite R (integralClosure R E) ∧
      ∃ (n : ℕ) (ψ : L →+* E), (algebraMap R E).comp (iterateFrobenius R p n) = ψ.comp (algebraMap R L) := by
    refine ⟨separableClosure K L, inferInstance, inferInstance, IsIntegralClosure.finite R K (separableClosure K L) _,
      IsPurelyInseparable.exponent (separableClosure K L) L,
      IsPurelyInseparable.iterateFrobenius (separableClosure K L) L p le_rfl, RingHom.ext fun r => ?_⟩
    apply (algebraMap (separableClosure K L) L).injective
    rw [RingHom.comp_apply, RingHom.comp_apply, IsPurelyInseparable.algebraMap_iterateFrobenius, ← map_pow]; rfl
  rw [← RingHom.finite_algebraMap] at hE ⊢
  refine finite_of_comp_injective _ ((ψ.comp (algebraMap (integralClosure R L) L)).codRestrict (integralClosure R E)
    fun x => IsIntegral.map_of_comp_eq _ _ hψ x.2) (fun a b h => Subtype.ext (ψ.injective (congrArg Subtype.val h))) ?_
  convert hE.comp (finite_iterateFrobenius p R n) using 1
  exact RingHom.ext fun r => Subtype.ext (RingHom.congr_fun hψ r).symm

variable [CharP (ResidueField R) p]

theorem exists_coeffRing : ∃ (V : Type) (_ : CommRing V) (_ : IsNormalCompleteNoetherianLocal V) (g : V →+* R),
    maximalIdeal V = Ideal.span {(p : V)} ∧ Function.Surjective ((residue R).comp g) ∧ ((p : R) = 0 → (p : V) = 0) := by
  have hp : (p : R) ∈ maximalIdeal R := (residue_eq_zero_iff _).1 (by rw [map_natCast, CharP.cast_eq_zero])
  have hle := (Ideal.span_singleton_le_iff_mem _).2 hp
  have : Fact (¬ IsUnit (p : R)) := ⟨hp⟩
  have := isAdicComplete_of_le (M := R) hle (IsNoetherian.noetherian _)
  have : IsCNL (ModP R p) := isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective
  let π : ModP R p →+* ResidueField R := Ideal.Quotient.factor hle
  have := isAdicComplete_of_le (M := ModP R p) (le_maximalIdeal (RingHom.ker_ne_top π)) (IsNoetherian.noetherian _)
  obtain ⟨s, hs⟩ : ∃ s : ResidueField R →+* PreTilt R p, ∀ a, π (PreTilt.coeff 0 (s a)) = a :=
    exists_perfection_lift p _ π (Ideal.Quotient.factor_surjective hle)
  by_cases h0 : (p : R) = 0
  · have : IsCNL (ResidueField R) := {}
    refine ⟨ResidueField R, inferInstance, {}, (Ideal.Quotient.lift _ (.id R) (by simp [h0])).comp ((PreTilt.coeff 0).comp s),
      by simp [maximalIdeal_eq_bot], fun a => ⟨a, .trans ?_ (hs a)⟩, by simp⟩
    simp only [RingHom.comp_apply]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 (s a))
    rw [← hr]; rfl
  · have hm := (WittVector.irreducible (k := ResidueField R) p).maximalIdeal_eq
    have : IsCNL (WittVector p (ResidueField R)) := { isAdicComplete := by rw [hm]; infer_instance }
    refine ⟨WittVector p (ResidueField R), inferInstance, {}, (WittVector.fontaineTheta R p).comp (WittVector.map s), hm,
      fun a => ⟨WittVector.teichmuller p a, .trans ?_ (hs a)⟩, fun h => absurd h h0⟩
    exact congrArg π (WittVector.mk_fontaineTheta (WittVector.map s (WittVector.teichmuller p a)))

theorem cohen [IsDomain R] : ∃ (V : Type) (_ : CommRing V) (_ : IsNormalCompleteNoetherianLocal V) (n : ℕ) (f : MvPowerSeries (Fin n) V →+* R),
    f.Finite ∧ Function.Injective f ∧ maximalIdeal V = Ideal.span {(p : V)} ∧ Function.Surjective ((residue R).comp f) ∧
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → MvPowerSeries (Fin n) V), maximalIdeal _ = Ideal.span (Set.range y) ∧ IsParam y := by
  obtain ⟨V, _, _, g, hV, hg, h0⟩ := exists_coeffRing p R
  have hp : (p : R) ∈ maximalIdeal R := (residue_eq_zero_iff _).1 (by rw [map_natCast, CharP.cast_eq_zero])
  have hle := (Ideal.span_singleton_le_iff_mem _).2 hp
  obtain ⟨n, x, hd, hx, hr⟩ := exists_system_of_parameters hle
  obtain ⟨f, hX, hC⟩ : ∃ f : MvPowerSeries (Fin n) V →+* R, (∀ i, f (.X i) = x i) ∧ ∀ v, f (.C v) = g v := by
    let _ := g.toAlgebra
    obtain ⟨f, hf⟩ := exists_eval (R := V) _ x hx
    exact ⟨f, hf, f.commutes⟩
  have hm := (maximalIdeal_mvPowerSeries (σ := Fin n) (R := V)).trans (comap_constantCoeff _)
  have hs : Function.Surjective ((residue R).comp f) := hg.forall.2 fun v => ⟨.C v, by simp [hC]⟩
  have hf : f.Finite := by
    refine finite_of_radical (maximalIdeal _) f ?_ hs
    rw [hm, hV, Ideal.map_sup, map_span_range]
    simp only [Ideal.map_span, Set.image_singleton, map_natCast, hX]
    exact le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (sup_le hle (span_range_le.2 hx))) hr
  obtain ⟨m, v, hv, hdim⟩ : ∃ (m : ℕ) (v : Fin m → V), maximalIdeal V = Ideal.span (Set.range v) ∧ (n + m : ℕ) ≤ ringKrullDim R := by
    by_cases h : (p : R) = 0
    · exact ⟨0, ![], by simp [hV, h0 h], hd.ge.trans (ringKrullDim_quotient_le _)⟩
    · exact ⟨1, fun _ => p, by simp [hV], by
        rw [Nat.cast_succ, ← hd]; exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero h)⟩
  rw [hv, map_span_range, ← Ideal.span_union, ← Set.Sum.elim_range] at hm
  have hc : Fintype.card (Fin m ⊕ Fin n) = n + m := by simp [add_comm]
  have hy := span_range_le.1 hm.ge
  refine ⟨V, _, ‹_›, n, f, hf, (injective_iff_map_eq_zero f).2 fun a ha => by_contra fun h => ?_, hV, hs, _, inferInstance, _, hm, hy, ?_⟩
  · have h1 := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (RingHom.ker f)) Ideal.Quotient.mk_surjective
      (mem_nonZeroDivisors_of_ne_zero h) (Ideal.Quotient.eq_zero_iff_mem.2 ha)
    have h2 := ringKrullDim_le_of_isIntegral f.kerLift (.tower_top (Ideal.Quotient.mk _) _ hf.to_isIntegral)
    have := ((add_le_add (hdim.trans h2) le_rfl).trans h1).trans (dim_le_card hy (hm.le.trans Ideal.le_radical))
    rw [hc] at this; norm_cast at this; omega
  · have h : ringKrullDim (_ ⧸ maximalIdeal (MvPowerSeries (Fin n) V)) = 0 :=
      ringKrullDim_eq_zero_of_field (ResidueField (MvPowerSeries (Fin n) V))
    rw [← hm, h, zero_add, hc]
    exact hdim.trans (ringKrullDim_le_of_isIntegral f hf.to_isIntegral)

theorem perfectField_of_equiv {k k' : Type} [Field k] [Field k'] [PerfectField k] (e : k ≃+* k') : PerfectField k' := by
  let _ := e.toRingHom.toAlgebra
  have : Module.Finite k k' := RingHom.Finite.of_surjective e.toRingHom e.surjective
  exact Algebra.IsAlgebraic.perfectField (K := k)

theorem cohen' [IsDomain R] : ∃ (A : Type) (_ : CommRing A) (_ : IsNormalCompleteNoetherianLocal A) (_ : Algebra A R),
    Module.Finite A R ∧ FaithfulSMul A R ∧ PerfectField (ResidueField A) ∧ (p : A) ∈ maximalIdeal A ∧
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → A), maximalIdeal A = Ideal.span (Set.range y) ∧ IsParam y := by
  obtain ⟨V, _, _, n, f, hf, hi, hV, hs, h⟩ := cohen p R
  have : IsCNL (MvPowerSeries (Fin n) V) := {}
  let _ := f.toAlgebra
  have := hf.to_isIntegral.isLocalHom hi
  exact ⟨_, inferInstance, {}, f.toAlgebra, hf, (faithfulSMul_iff_algebraMap_injective _ _).2 hi,
    perfectField_of_equiv (RingEquiv.ofBijective (ResidueField.map f)
      ⟨RingHom.injective _, hs.forall.2 fun a => ⟨residue _ a, rfl⟩⟩).symm,
    fun h => (h.map ((residue R).comp f)).ne_zero (by rw [map_natCast, CharP.cast_eq_zero]), h⟩

end ArtinSoluble.CA

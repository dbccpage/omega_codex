import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusPoints.ConjugatePoints
import Gln.AnabelianGeometry.Foundations.FieldTheory.Fibration.Main
import Gln.AnabelianGeometry.Foundations.Algebra.FiniteNormalization.Main
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.PtsB
open SpecializationOpenStabilizer FibrationGenerators PtsA
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
theorem nice [PerfectField ka] [hf : Algebra.FiniteType ka A] : ∃ a, Nice ka A a := by
  have : Module.Finite A (integralClosure A (FractionRing A)) := Mv.fN_of ka A _
  obtain ⟨s, hs⟩ := this.1
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples (S := FractionRing A) (nonZeroDivisors A) s (fun x => x.1)
  have a0 := nonZeroDivisors.ne_zero a.2
  have h1 : ∀ x : integralClosure A (FractionRing A), x ∈ Submodule.span A (SetLike.coe s) → IsLocalization.IsInteger A (a.1 • x.1) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact ha x hx
    | zero => simpa using IsLocalization.isInteger_zero
    | add x y _ _ a b => simpa using IsLocalization.isInteger_add a b
    | smul c x _ h => rw [Subalgebra.coe_smul, smul_comm]; exact IsLocalization.isInteger_smul h
  refine ⟨a, a0, hf, ?_⟩
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors a0
  have := dom a0
  let := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away a.1) (FractionRing A) _ _ hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away a.1) (FractionRing A) _ _ hle
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers a.1) (Localization.Away a.1) (FractionRing A)
  refine (isIntegrallyClosed_iff (FractionRing A)).2 fun {x} hx => ?_
  obtain ⟨m, hm⟩ := hx.exists_multiple_integral_of_isLocalization (Submonoid.powers a.1)
  obtain ⟨r, hr⟩ := h1 ⟨_, hm⟩ (hs ▸ trivial)
  obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.Away a.1) (⟨a.1, Submonoid.mem_powers _⟩ * m)
  refine ⟨↑u⁻¹ * algebraMap A _ r, ?_⟩
  rw [map_mul, ← IsScalarTower.algebraMap_apply, hr, map_units_inv, hu, ← IsScalarTower.algebraMap_apply, inv_mul_eq_iff_eq_mul₀]
  · simp [Algebra.smul_def, Submonoid.smul_def, mul_assoc]
  · exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hle (Subtype.prop _))
theorem smooth [PerfectField ka] [Algebra.FiniteType ka A] : ∃ a : A, a ≠ 0 ∧ ∀ b, Algebra.Smooth ka (Localization.Away (a * b)) := by
  have : Algebra.FinitePresentation ka A := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := FibrationArgument.ess (ka := ka) (B := A)
  have : IsLocalization.AtPrime (FractionRing A) (⊥ : Ideal A) := by
    rw [IsLocalization.AtPrime, Ideal.primeCompl_bot]; infer_instance
  have : Algebra.IsSmoothAt ka (⊥ : Ideal A) := .of_equiv ((IsLocalization.algEquiv (⊥ : Ideal A).primeCompl (FractionRing A) _).restrictScalars ka)
  obtain ⟨a, h1, h2⟩ := Algebra.IsSmoothAt.exists_notMem_smooth ka (⊥ : Ideal A)
  refine ⟨a, h1, fun b => ?_⟩
  rw [← Algebra.basicOpen_subset_smoothLocus_iff_smooth] at h2 ⊢
  exact Set.Subset.trans (PrimeSpectrum.basicOpen_mul_le_left a b) h2
omit [IsDomain A] in
theorem fib {P : Type} [CommRing P] [Algebra P A] [h : Module.Finite P A] : ∃ C : ℕ, ∀ (u : P → kb) (T : Finset (A →ₐ[ka] kb)), (∀ z ∈ T, ∀ x, z (algebraMap P A x) = u x) → T.card ≤ C := by
  obtain ⟨s, hs⟩ := h.1
  refine ⟨s.card, fun u T hT => ?_⟩
  have h1 := (linearIndependent_monoidHom A kb).comp (fun z : T => (z.1 : A →* kb)) fun z w e => Subtype.ext (AlgHom.ext (DFunLike.congr_fun e :))
  have : LinearIndependent kb fun (z : T) (x : s) => z.1 x := by
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    refine fun c hc => h1 c (funext fun x => ?_)
    have hx : x ∈ Submodule.span P (s : Set A) := hs ▸ trivial
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp, MonoidHom.coe_coe, Pi.zero_apply, smul_eq_mul]
    induction hx using Submodule.span_induction with
    | mem x hx => simpa using congrFun hc ⟨x, hx⟩
    | zero => simp
    | add x y _ _ a b => simp only [map_add, mul_add, Finset.sum_add_distrib, a, b, add_zero]
    | smul r x _ h => simp only [Algebra.smul_def, map_mul, fun z : T => hT z z.2, mul_left_comm _ (u r), ← Finset.mul_sum, h, mul_zero]
  simpa using this.fintype_card_le_finrank
theorem cnt [Finite ka] [Algebra.FiniteType ka A] (d : ℕ) (hd : Algebra.trdeg ka A = d) : ∃ C : ℕ, ∀ n, 1 ≤ n →
    (RationalPointsOfBasicOpen ka kb (1 : A) n).Finite ∧ (RationalPointsOfBasicOpen ka kb (1 : A) n).ncard ≤ C * (Nat.card ka ^ n) ^ d := by
  obtain ⟨s, g, g1, g2⟩ := exists_finite_inj_algHom_of_fg ka A
  algebraize [g.toRingHom]
  have : IsScalarTower ka (MvPolynomial (Fin s) ka) A := .of_algebraMap_eq fun x => (g.commutes x).symm
  have : Module.Finite (MvPolynomial (Fin s) ka) A := g2
  have : FaithfulSMul (MvPolynomial (Fin s) ka) A := (faithfulSMul_iff_algebraMap_injective _ _).2 g1
  obtain rfl : s = d := by simpa [hd] using td ka (MvPolynomial (Fin s) ka) A
  obtain ⟨C, hC⟩ := fib (ka := ka) (kb := kb) (A := A) (P := MvPolynomial (Fin s) ka)
  refine ⟨C, fun n hn => ?_⟩
  have hq : 1 < Nat.card ka ^ n := Nat.one_lt_pow (by omega) Finite.one_lt_card
  have : ∀ T : Finset (A →ₐ[ka] kb), ↑T ⊆ RationalPointsOfBasicOpen ka kb (1 : A) n → T.card ≤ C * (Nat.card ka ^ n) ^ s := fun T hT => by
    refine (Finset.card_le_mul_card_image_of_maps_to (f := fun z i => z (g (MvPolynomial.X i)))
      (t := Fintype.piFinset fun _ => (X ^ Nat.card ka ^ n - X : kb[X]).roots.toFinset) (fun z hz => ?_) C fun v _ => hC (MvPolynomial.aeval v) _ fun z hz => ?_).trans ?_
    · simp [FiniteField.X_pow_card_sub_X_ne_zero kb hq, (hT hz).2 _]
    · exact AlgHom.congr_fun (φ₁ := z.comp g) (MvPolynomial.algHom_ext fun i => by simpa using congrFun (Finset.mem_filter.1 hz).2 i)
    · rw [Fintype.card_piFinset_const]
      gcongr
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (FiniteField.X_pow_card_sub_X_natDegree_eq kb hq).le)
  have hf : (RationalPointsOfBasicOpen ka kb (1 : A) n).Finite := by
    by_contra h
    obtain ⟨T, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (C * (Nat.card ka ^ n) ^ s + 1)
    have := this T h1; omega
  exact ⟨hf, by rw [Set.ncard_eq_toFinset_card _ hf]; exact this _ (by simp)⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.PtsB
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open PtsA PtsB
theorem pts_holds : Pts := by
  intro ka kb _ _ _ l _ A _ _ _ hb hf
  have := hb.1
  refine ⟨fun a ha => ?_, cnt, fun a n hN z hz => ⟨?_, fun g R hg hR => ⟨PtsA.deg hg, PtsA.ev hN hz.1 hg hR⟩⟩⟩
  · obtain ⟨b, h⟩ := nice (ka := ka) (A := A)
    obtain ⟨c, h1, h2⟩ := smooth (ka := ka) (A := A)
    exact ⟨c * (a * b), ⟨c * b, by ring⟩, FibrationGenerators.nice_dvd h ⟨c * a, by ring⟩ (by simp [h1, ha, h.1]), h2 _⟩
  · obtain ⟨ph, h⟩ := RigE.exists_absoluteIntegralClosure_extension hb z
    exact (exF hN hz ph h).imp fun g e => Frb_iff_exists_ringHom.2 ⟨ph, h, e⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution

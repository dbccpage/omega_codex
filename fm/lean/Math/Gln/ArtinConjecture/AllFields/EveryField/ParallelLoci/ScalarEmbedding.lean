import Gln.ArtinConjecture.AllFields.EveryField.RamifiedScalars
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Coefficients
import Gln.ArtinConjecture.AllFields.EveryField.OrdinaryHypotheses
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
namespace ArtinAllFields.EF.ParallelLoci
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] (E : PField p) [FiniteDimensional ℚ_[p] E]
attribute [local instance] Zeta.ZetaKatzMeasure.wittAlg Zeta.ZetaKatzMeasure.witt_coef

theorem scalars_in (W₀ : Type) [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] (K M : Type) [Field K] [Algebra W₀ K] [IsFractionRing W₀ K] [CharZero K] [Field M] [Algebra K M] [Module.Finite K M]
    (f : IntermediateField.normalClosure ℚ_[p] E (PadicAlgCl p) →+* M) (h : ∀ a : ℤ_[p], f (algebraMap _ _ a) = algebraMap K M (algebraMap W₀ K (algebraMap _ _ a))) :
    ∃ (X : Scalars W₀ E) (e : X.W →+* M), Function.Injective e ∧ (∀ w : W₀, e (algebraMap _ _ w) = algebraMap K M (algebraMap _ _ w)) ∧ ∀ a, e (X.j a) = f ⟨a.1, a.2.1⟩ := by
  let : Algebra W₀ M := ((algebraMap K M).comp (algebraMap W₀ K)).toAlgebra
  let : Algebra ℤ_[p] M := ((algebraMap W₀ M).comp (algebraMap _ W₀)).toAlgebra
  have : IsScalarTower W₀ K M := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[p] W₀ M := .of_algebraMap_eq' rfl
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have pr : (IsLocalRing.maximalIdeal W₀).IsPrincipal := ⟨_, IsCoef.maximalIdeal_eq⟩
  have : IsPrincipalIdealRing W₀ := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain W₀).out 1 5).2 pr
  have : FaithfulSMul W₀ M := .trans W₀ K M
  have : FaithfulSMul W₀ (integralClosure W₀ M) := .tower_bot _ _ M
  have := IsIntegralClosure.finite W₀ K M (integralClosure W₀ M)
  have := integralClosure.isDedekindDomain W₀ K M
  let L := IntermediateField.normalClosure ℚ_[p] E (PadicAlgCl p)
  let i : An.NormalClosureIntegers E →+* L := (An.NormalClosureIntegers E).subtype.codRestrict L fun a => a.2.1
  have int (a : An.NormalClosureIntegers E) : IsIntegral W₀ (f (i a)) := (((isIntegral_algHom_iff (x := i a) (L.val.restrictScalars ℤ_[p]) Subtype.val_injective).1
    (Scalars.isIntegral (An.WeightCharacter.mem_OK_iff.1 a.2).2)).map (⟨f, h⟩ : L →ₐ[ℤ_[p]] M)).tower_top
  exact ⟨{ W := integralClosure W₀ M, scal := .of_finite W₀ _, free := IsIntegralClosure.module_free W₀ K M _, j := (f.comp i).codRestrict (integralClosure W₀ M) int },
    (integralClosure W₀ M).val.toRingHom, Subtype.val_injective, fun _ => rfl, fun _ => rfl⟩

theorem exists_compositum {Q K L Ω : Type} [Field Q] [Field K] [Field L] [Field Ω] [Algebra Q L] [Module.Finite Q L] (g : Q →+* K) (k : K →+* Ω) (l : L →+* Ω)
    (h : l.comp (algebraMap Q L) = k.comp g) : ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (_ : Module.Finite K M) (f : L →+* M) (ι : M →+* Ω),
      (∀ a, ι (algebraMap K M a) = k a) ∧ ∀ a, ι (f a) = l a := by
  algebraize [g, k, k.comp g]
  let m := Algebra.TensorProduct.lift (Algebra.ofId K Ω) (⟨l, RingHom.congr_fun h⟩ : L →ₐ[Q] Ω) fun _ _ => .all ..
  have := IsArtinianRing.of_finite K (TensorProduct Q K L)
  have := RingHom.ker_isPrime m
  exact ⟨_ ⧸ RingHom.ker m, Ideal.Quotient.field _, Ideal.Quotient.algebra K, Module.Finite.quotient K (RingHom.ker m),
    (Ideal.Quotient.mk (RingHom.ker m)).comp Algebra.TensorProduct.includeRight.toRingHom, m.toRingHom.kerLift, m.commutes, fun a => show m (1 ⊗ₜ a) = _ by simp [m]⟩

theorem scalars_over (W₀ : Type) [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] (i : W₀ →+* ℂ_[p]) (inj : Function.Injective i) (le : ∀ w, ‖i w‖ ≤ 1)
    (h : ∀ a : ℤ_[p], i (algebraMap _ _ a) = algebraMap ℚ_[p] _ a) : ∃ (X : Scalars W₀ E) (e : X.W →+* ℂ_[p]), Function.Injective e ∧
      (∀ w, e (algebraMap _ _ w) = i w) ∧ (∀ a, e (X.j a) = (a.1 : ℂ_[p])) ∧ ∃ M ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k, ∀ a ∈ IsLocalRing.maximalIdeal X.W ^ k, ‖e a‖ ≤ M * ρ ^ k := by
  have z : Function.Injective ((algebraMap W₀ (FractionRing W₀)).comp (algebraMap ℤ_[p] W₀)) := (IsFractionRing.injective W₀ (FractionRing W₀)).comp
    fun a b (e : algebraMap ℤ_[p] W₀ a = algebraMap _ _ b) => Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (by rw [← h, e, h]))
  obtain ⟨l, hl, lq⟩ : ∃ l : IntermediateField.normalClosure ℚ_[p] E (PadicAlgCl p) →+* ℂ_[p], (∀ a, l a = (a.1 : ℂ_[p])) ∧ ∀ a : ℚ_[p], l (algebraMap _ _ a) = algebraMap _ _ a :=
    ⟨((IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp (IntermediateField.val _)).toRingHom, fun _ => rfl, AlgHom.commutes _⟩
  obtain ⟨M, _, _, _, f, ι, a, b⟩ := exists_compositum (Q := ℚ_[p]) (IsFractionRing.lift z) (IsFractionRing.lift inj) l
    (IsFractionRing.ringHom_ext (A := ℤ_[p]) fun a => by simp only [RingHom.comp_apply, IsFractionRing.lift_algebraMap, h, lq]; rfl)
  obtain ⟨X, e, ei, ew, ej⟩ := scalars_in E W₀ (FractionRing W₀) M f fun x => ι.injective (by rw [a, b, IsFractionRing.lift_algebraMap, h]; exact lq x)
  replace ew (w) : ι.comp e (algebraMap _ _ w) = i w := by rw [RingHom.comp_apply, ew, a, IsFractionRing.lift_algebraMap]
  refine ⟨X, ι.comp e, ι.injective.comp ei, ew, fun x => by rw [RingHom.comp_apply, ej, b, hl], ?_⟩
  generalize ι.comp e = j at ew
  have bd (x) : ‖j x‖ ≤ 1 := (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).mem_of_integral
    (IsIntegral.map_of_comp_eq (i.codRestrict (NormedField.valuation (K := ℂ_[p])).integer le) j (RingHom.ext fun w => (ew w).symm) (Algebra.IsIntegral.isIntegral x))
  obtain ⟨ϖ, irr⟩ := IsDiscreteValuationRing.exists_irreducible X.W
  obtain ⟨n, d⟩ := IsDiscreteValuationRing.associated_pow_irreducible (NeZero.ne (p : X.W)) irr
  have dv {x y} : x ∣ y → ‖j y‖ ≤ ‖j x‖ := by rintro ⟨c, rfl⟩; simpa using mul_le_of_le_one_right (norm_nonneg (j x)) (bd c)
  refine ⟨1, ‖j ϖ‖, norm_nonneg _, lt_of_pow_lt_pow_left₀ n zero_le_one ?_, fun k x m => ?_⟩
  · rw [one_pow, ← norm_pow, ← map_pow]; exact (dv d.dvd).trans_lt (by rw [map_natCast]; exact ArtinSoluble.C.Crit.norm_p)
  · rw [irr.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at m; simpa using dv m

theorem exists_scalars : ∃ (X : Scalars (Z.K.Witt p) E) (I : MC.Ints p X.W),
    (∀ w : Z.K.Witt p, I.e (algebraMap _ _ w) = (w : ℂ_[p])) ∧ ∀ a, I.e (X.j a) = ((a : PadicAlgCl p) : ℂ_[p]) := by
  obtain ⟨X, e, inj, ew, ej, pt⟩ := scalars_over E (Z.K.Witt p) (Z.K.Witt p).subtype Subtype.val_injective (fun w => ArtinSoluble.C.Crit.wr_le_integers w.2) fun _ => rfl
  refine ⟨X, ⟨e, (algebraMap (Z.K.Witt p) X.W).comp ((algebraMap (PadicAlgCl p) ℂ_[p]).restrict _ (Z.K.Witt p) fun x m => ?_), pt, inj, inferInstance, fun _ => ew _⟩, ew, ej⟩
  refine (Subring.closure_le (t := (Z.K.Witt p).comap (algebraMap (PadicAlgCl p) ℂ_[p]))).2 ?_ (Algebra.mem_adjoin_iff.1 m)
  rintro y (⟨a, rfl⟩ | ⟨n, pos, k⟩)
  · exact ArtinSoluble.Z.algebraMap_mem_wittSubring a
  obtain rfl | ne := eq_or_ne y 0; · exact zero_mem _
  obtain ⟨m, s⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne (p ^ n))
  rw [s, pow_succ, mul_eq_right₀ ne] at k
  exact Subring.mem_comap.2 (Subring.le_topologicalClosure _ (Subring.subset_closure ⟨m, fun d => (Fact.out : p.Prime).not_dvd_one
    ((Nat.dvd_add_right d).1 (s ▸ dvd_pow_self p pos.ne')), by rw [← map_pow, k, map_one]⟩))

end ArtinAllFields.EF.ParallelLoci

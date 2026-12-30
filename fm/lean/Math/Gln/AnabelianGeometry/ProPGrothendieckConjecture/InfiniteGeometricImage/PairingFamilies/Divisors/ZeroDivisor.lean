import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.DivisorInvariance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Multiplicative MvPowerSeries TensorProduct
open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Fintype I] {x : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis x χ)
  {e : MvPowerSeries I ℤ_[p] →+* Br p V} (c : Continuous e) (he : e.toMonoidHom.comp χ = uc p V)
include u c he
omit [IsTopologicalGroup V] [Fintype I] in
theorem g2_pt {ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (k : Continuous ev) (Ψ : ContinuousCharacterPoint p V) (h : ∀ i, ev (1 + X i) = Ψ.1 (x i)) : (vl Ψ).comp e = ev :=
  continuous_eval_mvPowerSeries_ext ((continuous_boundedFunctionRing_value Ψ).comp c) k fun i => add_left_cancel (a := 1) (by simpa [u.2.2.2.2.1] using (congrArg (vl Ψ) (DFunLike.congr_fun he (x i))).trans (h i).symm)
theorem mem_span_range_padicAlgCl (f : Br p V) : f ∈ Submodule.span (PadicAlgCl p) (Set.range e) := by
  obtain ⟨φ, a, b⟩ := exists_boundedFunction_eq_value f
  obtain ⟨g, w⟩ := (mem_bf_iff_exists_finsupp u φ).1 a
  refine Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨g, VirtuallySolubleAction.boundedFunctionRing_ext fun Ψ => .trans ?_ ((w ((vl Ψ).comp e) ((continuous_boundedFunctionRing_value Ψ).comp c)).symm.trans ((congrArg φ (congrArg ((vl Ψ).toMonoidHom.comp ·) he)).trans (b Ψ)))⟩
  rw [Finsupp.sum, map_sum]; rfl
theorem g2_ext {R : Type} [CommRing R] [Algebra (PadicAlgCl p) R] (φ : MvPowerSeries I ℤ_[p] →+* R) (h : ∀ a, φ (C a) = algebraMap (PadicAlgCl p) R (algebraMap _ _ a)) : ∃ T : Br p V →ₐ[PadicAlgCl p] R, ∀ g, T (e g) = φ g := by
  classical
  have lf : ∀ {R : Type} [CommRing R] [Algebra (PadicAlgCl p) R] (φ : MvPowerSeries I ℤ_[p] →+* R), (∀ a, φ (C a) = algebraMap (PadicAlgCl p) R (algebraMap _ _ a)) →
      ∃ T : PadicAlgCl p ⊗[ℤ_[p]] MvPowerSeries I ℤ_[p] →ₐ[PadicAlgCl p] R, ∀ a g, T (a ⊗ₜ g) = a • φ g := fun {R} _ _ φ h => by
    let _ := ((algebraMap (PadicAlgCl p) R).comp (algebraMap ℤ_[p] _)).toAlgebra
    have : IsScalarTower ℤ_[p] (PadicAlgCl p) R := .of_algebraMap_eq fun _ => rfl
    exact ⟨Algebra.TensorProduct.lift (Algebra.ofId _ _) ⟨φ, h⟩ fun _ _ => .all _ _, fun a g => (Algebra.smul_def _ _).symm⟩
  have z : ∀ a, algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap _ _ a) = zC p a := fun a => (IsScalarTower.algebraMap_apply ℚ_[p] _ _ a.1).symm
  obtain ⟨Θ, t⟩ := lf e fun a => VirtuallySolubleAction.boundedFunctionRing_ext fun Ψ => (continuous_ringHom_apply_C (e := (vl Ψ).comp e) ((continuous_boundedFunctionRing_value Ψ).comp c) a).trans (z a).symm
  obtain ⟨T, t'⟩ := lf φ h
  let E := AlgEquiv.ofBijective Θ ⟨(injective_iff_map_eq_zero _).2 fun s o => by
    obtain ⟨S, rfl⟩ := TensorProduct.exists_finset s
    let M := Submodule.span ℤ_[p] (Prod.fst '' (S : Set (PadicAlgCl p × MvPowerSeries I ℤ_[p])))
    have : Module.Finite ℤ_[p] M := .span_of_finite _ (S.finite_toSet.image _)
    let b := Module.Free.chooseBasis ℤ_[p] M
    choose! d hd using fun i (m : i ∈ S) => show ∃ d : _ → ℤ_[p], ∑ k, d k • (b k).1 = i.1 from ⟨_, by simpa only [map_sum, map_smul, Submodule.subtype_apply] using congrArg M.subtype (b.sum_repr ⟨i.1, Submodule.subset_span ⟨_, m, rfl⟩⟩)⟩
    obtain ⟨g, w⟩ : ∃ g : _ → MvPowerSeries I ℤ_[p], ∑ i ∈ S, i.1 ⊗ₜ[ℤ_[p]] i.2 = ∑ k, (b k).1 ⊗ₜ g k := ⟨fun k => ∑ i ∈ S, d i k • i.2, by
      simp only [tmul_sum, ← smul_tmul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i m => by rw [← sum_tmul, hd i m]⟩
    rw [w] at o ⊢
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show g k = 0 from MvPowerSeries.ext fun n => Fintype.linearIndependent_iff.1 (b.linearIndependent.map' M.subtype (Submodule.ker_subtype _)) (fun k => coeff n (g k)) ((algebraMap _ ℂ_[p]).injective (by
      simpa [Algebra.smul_def, z, mul_comm] using seriesVanishingAtTorsionPoints_holds p I _ g (fun k => algebraMap _ _ (b k).1) (fun ev k _ => by
        let Ψ : ContinuousCharacterPoint p V := ⟨ev.toMonoidHom.comp χ, k.comp u.2.2.2.1⟩
        rw [← g2_pt u c he k Ψ fun i => congrArg ev (u.2.2.2.2.1 i).symm]
        replace o := congrArg (vl Ψ) o
        simp only [map_sum, t, Algebra.smul_def, map_mul, map_zero] at o
        exact o) n)) k, tmul_zero],
    fun f => (Submodule.span_le (p := LinearMap.range Θ.toLinearMap)).2 (Set.range_subset_iff.2 fun g => ⟨1 ⊗ₜ g, (t 1 g).trans (one_smul _ _)⟩) (mem_span_range_padicAlgCl u c he f)⟩
  exact ⟨T.comp E.symm, fun g => (congrArg T (E.symm_apply_eq.2 ((t 1 g).trans (one_smul _ _)).symm)).trans ((t' 1 g).trans (one_smul _ _))⟩
set_option maxHeartbeats 400000 in
theorem divisor_mul_comp_mem_of_subset_zeros {l : V →* Multiplicative ℤ_[p]} (cl : Continuous l) {η} {A : Set (MvPowerSeries I ℤ_[p])} (st : ∀ g ∈ A, η * dvD g (fun i => (l (x i)).toAdd) ∈ A) (n : ∃ g ∈ A, e g ≠ 0) {S} (pd : IsPrimeDivisorOfDisc S)
    (z : ∀ g ∈ A, ∀ Ψ : ContinuousCharacterPoint p V, Ψ.1 ∈ S → vl Ψ (e g) = 0) : (∀ Ψ : ContinuousCharacterPoint p V, Ψ.1 ∈ S → vl Ψ (e η) = 0) ∨ ∀ κ : Multiplicative ℤ_[p] →* ℂ_[p], Continuous κ → ∀ ψ ∈ S, ψ * κ.comp l ∈ S := by
  classical
  obtain ⟨_, ⟨_, _⟩, gp, -, q, -⟩ := boundedRingNoetherianFactorial_holds p V (fv_holds₂ u)
  obtain ⟨f, pf, rfl⟩ := (q S).1 pd
  obtain ⟨Φ, k⟩ := gp _ ((Ideal.span_singleton_prime pf.ne_zero).2 pf)
  have dv : ∀ g, f ∣ g ↔ vl Φ g = 0 := fun g => Ideal.mem_span_singleton.symm.trans (SetLike.ext_iff.1 k g).symm
  obtain ⟨τ, t⟩ := exists_isTranslationAlong fun i => (l (x i)).toAdd
  obtain ⟨T, hT⟩ := g2_ext u c he ((PowerSeries.map e).comp τ) fun a => by
    rw [RingHom.comp_apply, t.2.1, PowerSeries.map_C, PowerSeries.algebraMap_apply]
    exact congrArg PowerSeries.C (VirtuallySolubleAction.boundedFunctionRing_ext (b := algebraMap (PadicAlgCl p) _ (algebraMap _ _ a)) fun Ψ => (continuous_ringHom_apply_C (e := (vl Ψ).comp e) ((continuous_boundedFunctionRing_value Ψ).comp c) a).trans (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] a.1))
  have d1 : ∀ g, PowerSeries.coeff 1 (τ g) = dvD g fun i => (l (x i)).toAdd := fun g => by simpa [constantCoeff_translation t, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.derivative (R := _) _), PowerSeries.coeff_derivative] using congrArg PowerSeries.constantCoeff (one_add_X_mul_derivative_translation t g)
  have t0 : ∀ g, PowerSeries.constantCoeff (T g) = g ∧ ∀ n : ℕ, PowerSeries.coeff (n + 1) (T g) * (n + 1) + n * PowerSeries.coeff n (T g) = PowerSeries.coeff n (T (PowerSeries.coeff 1 (T g))) := fun g => by
    induction mem_span_range_padicAlgCl u c he g using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨g, rfl⟩ := m
      refine ⟨by rw [hT]; exact congrArg e (constantCoeff_translation t g), fun n => ?_⟩
      simp only [hT, RingHom.comp_apply, PowerSeries.coeff_map, d1, ← one_add_X_mul_derivative_translation t g]
      cases n <;> simp [add_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, d1, mul_comm, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.derivative (R := _) _)]
    | zero => simp
    | add _ _ _ _ a b => exact ⟨by simp only [map_add, a.1, b.1], fun n => by simp only [map_add, ← a.2, ← b.2]; ring⟩
    | smul r _ _ a => exact ⟨by simp only [map_smul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, LinearMap.map_smul_of_tower] at a ⊢; rw [a.1], fun n => by
        simp only [map_smul, LinearMap.map_smul_of_tower, ← a.2, smul_add, smul_mul_assoc, mul_smul_comm]⟩
  have ex : ∃ m, ∃ g ∈ A, ¬ f ^ (m + 1) ∣ e g := let ⟨g, a, b⟩ := n; (FiniteMultiplicity.of_prime_left pf b).imp fun _ o => ⟨g, a, o⟩
  obtain ⟨g, a, b⟩ := Nat.find_spec ex
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero fun o : Nat.find ex = 0 => b (by simpa [o, dv] using z g a Φ ⟨Φ, (dv f).1 dvd_rfl, rfl⟩)
  have mn : ∀ g ∈ A, f ^ (m + 1) ∣ e g := fun g a => by_contra fun o => Nat.find_min ex (hm ▸ m.lt_succ_self) ⟨g, a, o⟩
  obtain ⟨w, hw⟩ := mn g a
  have := mn _ (st g a)
  rw [map_mul, ← d1, ← PowerSeries.coeff_map, ← RingHom.comp_apply, ← hT, hw, map_mul, map_pow, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow, (t0 _).1, (t0 _).1, mul_add,
    dvd_add_left ((dvd_mul_left _ _).mul_left _), pow_succ, show ∀ a b, e η * (a * f ^ (m + 1 - 1) * b) = f ^ m * (e η * a * b) from fun _ _ => by simp only [add_tsub_cancel_right]; ring,
    mul_dvd_mul_iff_left (pow_ne_zero _ pf.ne_zero)] at this
  have nn : ∀ (n : ℕ) s, f ∣ s * (n + 1) → f ∣ s := fun n s o => (dv _).2 (by simpa [Nat.cast_add_one_ne_zero] using (dv _).1 o)
  refine (pf.dvd_or_dvd ((pf.dvd_or_dvd this).resolve_right fun o => b (by rw [hm, hw, pow_succ]; exact mul_dvd_mul_left _ o))).imp (fun o Ψ ⟨_, w, e⟩ => Ideal.mem_of_dvd (RingHom.ker (vl Ψ)) o (Subtype.ext e ▸ w)) fun o κ cκ => ?_
  rintro _ ⟨Ψ, v, rfl⟩
  obtain ⟨s, hs⟩ := nn m _ (by rwa [Nat.cast_add_one, mul_comm] at o)
  have al : ∀ n, f ∣ PowerSeries.coeff n (T f) := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · simp [(t0 f).1]
      refine nn n _ ((dvd_add_left ((ih n n.lt_succ_self).mul_left n)).1 ?_)
      rw [(t0 f).2, hs, map_mul, PowerSeries.coeff_mul]
      exact Finset.dvd_sum fun j w => (ih _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 w; omega)).mul_right _
  have h (n : ℕ) : κ (ofAdd (n : ℤ_[p])) = κ (ofAdd 1) ^ n := by rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
  obtain ⟨j, lt⟩ := ((tendsto_norm_pow_prime_pow_sub_one₂ (cκ.comp continuous_ofAdd) h).eventually_lt_const one_pos).exists
  obtain ⟨E, cE, e1, e2⟩ := exists_continuous_powerSeries_ringHom_X_eq (e := (vl Ψ).comp e) ((continuous_boundedFunctionRing_value Ψ).comp c) (HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ lt)
  have wb : E ∘ dvB I = κ ∘ ofAdd := PadicInt.denseRange_natCast.equalizer (cE.comp continuous_binomialSeries₂) (cκ.comp continuous_ofAdd) (funext fun n => by simp [binomialSeries_natCast, h, e2])
  let Ψ' : ContinuousCharacterPoint p V := ⟨Ψ.1 * κ.comp l, Ψ.2.mul (cκ.comp cl)⟩
  have e3 := g2_pt u c he (ev := E.comp τ) (cE.comp t.1) Ψ' fun i => by
    rw [RingHom.comp_apply, t.2.2, map_mul, e1, ← u.2.2.2.2.1, RingHom.comp_apply, show e (χ (x i)) = _ from DFunLike.congr_fun he (x i), show E (dvB I _) = _ from congrFun wb _]
    rfl
  have hs : ∀ g, HasSum (fun n => vl Ψ (PowerSeries.coeff n (T g)) * (κ (ofAdd 1) - 1) ^ n) (vl Ψ' g) := fun g => by
    induction mem_span_range_padicAlgCl u c he g using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨g, rfl⟩ := m
      rw [show vl Ψ' (e g) = E (τ g) from DFunLike.congr_fun e3 g]
      simpa [hT, Function.comp_def, PowerSeries.monomial_eq_C_mul_X_pow, e1, e2] using (τ g).hasSum_of_monomials_self.map E cE
    | zero => simp
    | add _ _ _ _ a b => simpa [add_mul] using a.add b
    | smul r _ _ a => simpa only [map_smul, LinearMap.map_smul_of_tower, ← smul_mul_assoc, show ∀ Ψ (g : Br p V), vl Ψ (r • g) = r • vl Ψ g from fun _ _ => rfl] using a.const_smul r
  exact ⟨Ψ', (hs f).unique (by simp [fun n => show vl Ψ _ = 0 from Ideal.mem_of_dvd (RingHom.ker (vl Ψ)) (al n) v]), rfl⟩
end ProPGrothendieck.SO.U

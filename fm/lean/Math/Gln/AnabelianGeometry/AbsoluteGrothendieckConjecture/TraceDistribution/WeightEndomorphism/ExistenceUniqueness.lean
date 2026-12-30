import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LargerPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.RationalHomomorphisms

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
open scoped Classical
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem aeval_apply_of_eigenvector {K M : Type} [Field K] [AddCommGroup M] [Module K M] (A : Module.End K M)
    (c : K) (v : M) (h : A v = c • v) (R : K[X]) : aeval A R v = R.eval c • v := by
  refine Polynomial.induction_on R ?_ ?_ ?_
  · intro a
    rw [aeval_C, Module.algebraMap_end_apply, eval_C]
  · intro f g hf hg
    rw [map_add, LinearMap.add_apply, hf, hg, eval_add, add_smul]
  · intro n a ih
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply, h, map_smul, ih, smul_smul]
    congr 1
    simp only [eval_mul, eval_X, eval_C, eval_pow]
    ring

theorem pow_apply_of_eigenvector₂ {K M : Type} [Field K] [AddCommGroup M] [Module K M] (A : Module.End K M)
    (c : K) (v : M) (h : A v = c • v) (n : ℕ) : (A ^ n) v = c ^ n • v := by
  have := aeval_apply_of_eigenvector A c v h (X ^ n)
  rwa [aeval_X_pow, eval_pow, eval_X] at this

theorem aeval_mulX {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A] (x : A)
    (q : R[X]) : aeval x (q * X) = aeval x q * x := by
  rw [map_mul, aeval_X]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def autRestrictSubgroup (N : Subgroup F) (T : MulAut F) (hK : Keeps T N) : N → N :=
  fun x => ⟨T x, (hK x).2 x.2⟩

theorem continuous_autRestrictSubgroup (N : Subgroup F) (T : MulAut F) (hT : Continuous T) (hK : Keeps T N) :
    Continuous (autRestrictSubgroup N T hK) :=
  (hT.comp continuous_subtype_val).subtype_mk _

theorem autRestrictSubgroup_mul (N : Subgroup F) (T : MulAut F) (hK : Keeps T N) (x y : N) :
    autRestrictSubgroup N T hK (x * y) = autRestrictSubgroup N T hK x * autRestrictSubgroup N T hK y :=
  Subtype.ext (map_mul T (x : F) y)

def padicHomsPullbackEnd (N : Subgroup F) (T : MulAut F) (hT : Continuous T) (hK : Keeps T N) :
    Module.End ℚ_[p] (ContinuousPadicHoms p N) where
  toFun lam := ⟨fun x => (lam : N → ℚ_[p]) (autRestrictSubgroup N T hK x),
    (mem_HQ_iff p N _).2 ⟨((mem_HQ_iff p N _).1 lam.2).1.comp (continuous_autRestrictSubgroup N T hT hK), fun x y => by
      simp only [autRestrictSubgroup_mul]; exact ((mem_HQ_iff p N _).1 lam.2).2 _ _⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullbackHQ_apply (N : Subgroup F) (T : MulAut F) (hT : Continuous T) (hK : Keeps T N)
    (lam : ContinuousPadicHoms p N) (x : N) :
    ((padicHomsPullbackEnd p N T hT hK lam : ContinuousPadicHoms p N) : N → ℚ_[p]) x = (lam : N → ℚ_[p]) (autRestrictSubgroup N T hK x) :=
  rfl

theorem pullbackHQ_congr (N : Subgroup F) (T S : MulAut F) (h : T = S) (hT : Continuous T)
    (hK : Keeps T N) (hS : Continuous S) (hK' : Keeps S N) :
    padicHomsPullbackEnd p N T hT hK = padicHomsPullbackEnd p N S hS hK' := by
  subst h; rfl

theorem pullbackHQ_pow (N : Subgroup F) (T : MulAut F) (hT : Continuous T) (hK : Keeps T N) (m : ℕ)
    (hTm : Continuous (T ^ m : MulAut F)) (hKm : Keeps (T ^ m : MulAut F) N) :
    padicHomsPullbackEnd p N (T ^ m) hTm hKm = (padicHomsPullbackEnd p N T hT hK) ^ m := by
  induction m with
  | zero =>
    refine LinearMap.ext fun lam => Subtype.ext (funext fun x => ?_)
    rw [pow_zero (padicHomsPullbackEnd p N T hT hK), Module.End.one_apply]
    show (lam : N → ℚ_[p]) (autRestrictSubgroup N (T ^ 0) hKm x) = (lam : N → ℚ_[p]) x
    have e : autRestrictSubgroup N (T ^ 0) hKm x = x :=
      Subtype.ext (show (T ^ 0 : MulAut F) x = x by simp)
    rw [e]
  | succ m ih =>
    refine LinearMap.ext fun lam => Subtype.ext (funext fun x => ?_)
    rw [pow_succ (padicHomsPullbackEnd p N T hT hK) m, Module.End.mul_apply,
      ← ih (continuous_mulAut_pow₄ T hT m) (keeps_mulAut_pow₂ T N hK m)]
    show (lam : N → ℚ_[p]) (autRestrictSubgroup N (T ^ (m + 1)) hKm x) =
      (lam : N → ℚ_[p]) (autRestrictSubgroup N T hK (autRestrictSubgroup N (T ^ m) (keeps_mulAut_pow₂ T N hK m) x))
    have e : autRestrictSubgroup N (T ^ (m + 1)) hKm x =
        autRestrictSubgroup N T hK (autRestrictSubgroup N (T ^ m) (keeps_mulAut_pow₂ T N hK m) x) :=
      Subtype.ext (show (T ^ (m + 1) : MulAut F) x = T ((T ^ m : MulAut F) x) by
        rw [pow_succ', MulAut.mul_apply])
    rw [e]

theorem comp_eq_mul_iff_padicHomsPullbackEnd_eq_smul (N : Subgroup F) (T : MulAut F) (hT : Continuous T) (hK : Keeps T N)
    (c : ℚ_[p]) (lam : ContinuousPadicHoms p N) :
    (∀ x y : N, (y : F) = T x → (lam : N → ℚ_[p]) y = c * (lam : N → ℚ_[p]) x) ↔
      padicHomsPullbackEnd p N T hT hK lam = c • lam := by
  constructor
  · intro h
    refine Subtype.ext (funext fun x => ?_)
    rw [pullbackHQ_apply]
    exact h x _ rfl
  · intro h x y hy
    have e : y = autRestrictSubgroup N T hK x := Subtype.ext hy
    have := congrFun (congrArg Subtype.val h) x
    rw [e]
    exact this

theorem coe_aeval_eq_aeval_padicHomsPullbackEnd (N : Subgroup F) (T : MulAut F) (hT : Continuous T) (hK : Keeps T N)
    (R : ℤ_[p][X]) :
    ∀ (f : F → ℤ_[p]) (lam : ContinuousPadicHoms p N), (∀ x : N, ((f x : ℤ_[p]) : ℚ_[p]) = (lam : N → ℚ_[p]) x) →
      ∀ x : N, (((aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] T : Module.End ℤ_[p] (F → ℤ_[p])) R f) x :
        ℤ_[p]) : ℚ_[p]) =
        ((aeval (padicHomsPullbackEnd p N T hT hK) (R.map (algebraMap ℤ_[p] ℚ_[p])) lam : ContinuousPadicHoms p N) :
          N → ℚ_[p]) x := by
  refine Polynomial.induction_on R ?_ ?_ ?_
  · intro a f lam h x
    rw [aeval_C, Module.algebraMap_end_apply, Polynomial.map_C, aeval_C,
      Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, h x,
      PadicInt.algebraMap_apply]
    rfl
  · intro f g hf hg f' lam h x
    rw [Polynomial.map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Pi.add_apply, PadicInt.coe_add, hf f' lam h x, hg f' lam h x]
    rfl
  · intro n a ih f lam h x
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X, aeval_mulX, aeval_mulX,
      Module.End.mul_apply, Module.End.mul_apply]
    exact ih _ _ (fun y => h (autRestrictSubgroup N T hK y)) x

end Group

section Main
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

def weightEigenvalue (E : ℤ_[p] → ℤ_[p]) (j : ℕ) (w : ℤ_[p]) : ℚ_[p] :=
  ((E ((p : ℤ_[p]) ^ j * w) : ℤ_[p]) : ℚ_[p])

def primePowPullback (N : Subgroup F) (φ : MulAut F) (hφ : Continuous φ) (j : ℕ)
    (hK : Keeps (φ ^ p ^ j : MulAut F) N) : Module.End ℚ_[p] (ContinuousPadicHoms p N) :=
  padicHomsPullbackEnd p N (φ ^ p ^ j) (continuous_mulAut_pow₄ φ hφ _) hK

theorem aeval_primePowPullback_prod_eq_zero (N : Subgroup F) (hN : IsOpen (N : Set F)) (φ : MulAut F) (hφ : Continuous φ)
    (E : ℤ_[p] → ℤ_[p]) (j : ℕ) (W : Finset ℤ_[p]) (hK : Kills p φ E N j W) (lam : ContinuousPadicHoms p N) :
    aeval (primePowPullback p N φ hφ j hK.1) (∏ w ∈ W, (X - C (weightEigenvalue p E j w))) lam = 0 := by
  obtain ⟨k, mu, hmu, hmuk⟩ := exists_integral_pow_mul_padicHom p N hN lam
  have hmap : (∏ w ∈ W, (X - C (E ((p : ℤ_[p]) ^ j * w)))).map (algebraMap ℤ_[p] ℚ_[p]) =
      ∏ w ∈ W, (X - C (weightEigenvalue p E j w)) := by
    simp [Polynomial.map_prod, PadicInt.algebraMap_apply, weightEigenvalue]
  have h0 : aeval (primePowPullback p N φ hφ j hK.1) (∏ w ∈ W, (X - C (weightEigenvalue p E j w)))
      ((p : ℚ_[p]) ^ k • lam) = 0 := by
    apply Subtype.ext
    funext x
    rw [← hmap]
    unfold primePowPullback
    rw [← coe_aeval_eq_aeval_padicHomsPullbackEnd p N _ _ hK.1 _ mu ((p : ℚ_[p]) ^ k • lam) (fun y => by rw [hmuk y]; rfl) x,
      hK.2 mu hmu x x.2, PadicInt.coe_zero]
    rfl
  rw [map_smul] at h0
  exact (smul_eq_zero.1 h0).resolve_left
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))

theorem weightEigenvalue_injective (E : ℤ_[p] → ℤ_[p]) (hEi : Function.Injective E) (j : ℕ) :
    Function.Injective (weightEigenvalue p E j) := by
  intro w w' h
  have h1 := hEi (PadicInt.ext h)
  have hp : ((p : ℤ_[p]) ^ j) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  exact mul_left_cancel₀ hp h1

theorem piece_eig (N : Subgroup F) (hN : IsOpen (N : Set F)) (φ : MulAut F)
    (hφ : Continuous φ) (E : ℤ_[p] → ℤ_[p]) (j : ℕ) (W : Finset ℤ_[p]) (hK : Kills p φ E N j W)
    (lam : ContinuousPadicHoms p N) (w : ℤ_[p]) (hw : w ∈ W) :
    primePowPullback p N φ hφ j hK.1 (aeval (primePowPullback p N φ hφ j hK.1) (Lagrange.basis W (weightEigenvalue p E j) w) lam) =
      weightEigenvalue p E j w • aeval (primePowPullback p N φ hφ j hK.1) (Lagrange.basis W (weightEigenvalue p E j) w) lam := by
  have hd : (∏ v ∈ W, (X - C (weightEigenvalue p E j v))) ∣
      (X - C (weightEigenvalue p E j w)) * Lagrange.basis W (weightEigenvalue p E j) w := by
    rw [← Finset.mul_prod_erase W (fun v => X - C (weightEigenvalue p E j v)) hw]
    refine mul_dvd_mul_left _ ?_
    show _ ∣ ∏ v ∈ W.erase w, Lagrange.basisDivisor (weightEigenvalue p E j w) (weightEigenvalue p E j v)
    exact Finset.prod_dvd_prod_of_dvd _ _ fun v _ => by
      rw [Lagrange.basisDivisor]; exact dvd_mul_left _ _
  obtain ⟨R, hR⟩ := hd
  have h1 : aeval (primePowPullback p N φ hφ j hK.1) ((X - C (weightEigenvalue p E j w)) *
      Lagrange.basis W (weightEigenvalue p E j) w) lam = 0 := by
    rw [hR, map_mul, Module.End.mul_apply]
    exact aeval_primePowPullback_prod_eq_zero p N hN φ hφ E j W hK _
  rw [map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
    Module.algebraMap_end_apply] at h1
  exact sub_eq_zero.1 h1

theorem eq_sum_aeval_primePowPullback_lagrange_basis (N : Subgroup F) (hN : IsOpen (N : Set F)) (φ : MulAut F)
    (hφ : Continuous φ) (E : ℤ_[p] → ℤ_[p]) (hEi : Function.Injective E) (j : ℕ)
    (W : Finset ℤ_[p]) (hK : Kills p φ E N j W) (lam : ContinuousPadicHoms p N) :
    lam = ∑ w ∈ W, aeval (primePowPullback p N φ hφ j hK.1) (Lagrange.basis W (weightEigenvalue p E j) w) lam := by
  by_cases hne : W.Nonempty
  · rw [← LinearMap.sum_apply, ← map_sum,
      Lagrange.sum_basis ((weightEigenvalue_injective p E hEi j).injOn) hne, map_one, Module.End.one_apply]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h := aeval_primePowPullback_prod_eq_zero p N hN φ hφ E j W hK lam
    have hP : (∏ w ∈ W, (X - C (weightEigenvalue p E j w))) = 1 := by rw [hne, Finset.prod_empty]
    rw [hP, map_one, Module.End.one_apply] at h
    rw [h]
    simp

theorem weightEndomorphism_eq_sum_lagrange_basis (N : Subgroup F) (hN : IsOpen (N : Set F)) (φ : MulAut F)
    (hφ : Continuous φ) (E : ℤ_[p] → ℤ_[p]) (hEi : Function.Injective E) (j : ℕ)
    (W : Finset ℤ_[p]) (hK : Kills p φ E N j W) (D : Module.End ℚ_[p] (ContinuousPadicHoms p N))
    (hD : IsWeightEndomorphism p φ E N j D) (lam : ContinuousPadicHoms p N) :
    D lam = ∑ w ∈ W, (w : ℚ_[p]) •
      aeval (primePowPullback p N φ hφ j hK.1) (Lagrange.basis W (weightEigenvalue p E j) w) lam := by
  calc D lam = D (∑ w ∈ W, aeval (primePowPullback p N φ hφ j hK.1) (Lagrange.basis W (weightEigenvalue p E j) w) lam) :=
        congrArg D (eq_sum_aeval_primePowPullback_lagrange_basis p N hN φ hφ E hEi j W hK lam)
    _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun w hw => hD w _ ?_
        exact (comp_eq_mul_iff_padicHomsPullbackEnd_eq_smul p N _ _ hK.1 _ _).2 (piece_eig p N hN φ hφ E j W hK lam w hw)

theorem existsUnique_isWeightEndomorphism_of_injective (N : Subgroup F) (hN : IsOpen (N : Set F)) (φ : MulAut F)
    (hφ : Continuous φ) (E : ℤ_[p] → ℤ_[p]) (hEi : Function.Injective E) (j : ℕ)
    (W : Finset ℤ_[p]) (hK : Kills p φ E N j W) :
    ∃ D : Module.End ℚ_[p] (ContinuousPadicHoms p N), IsWeightEndomorphism p φ E N j D ∧ ∀ D', IsWeightEndomorphism p φ E N j D' → D' = D := by
  set A := primePowPullback p N φ hφ j hK.1 with hA
  let D0 : Module.End ℚ_[p] (ContinuousPadicHoms p N) :=
    aeval A (Lagrange.interpolate W (weightEigenvalue p E j) fun w => (w : ℚ_[p]))
  have hD0 : IsWeightEndomorphism p φ E N j D0 := by
    intro w lam hlam
    have he : A lam = weightEigenvalue p E j w • lam := (comp_eq_mul_iff_padicHomsPullbackEnd_eq_smul p N _ _ hK.1 _ _).1 hlam
    by_cases hl : lam = 0
    · rw [hl, map_zero, smul_zero]
    have h1 := aeval_primePowPullback_prod_eq_zero p N hN φ hφ E j W hK lam
    rw [← hA, aeval_apply_of_eigenvector A _ lam he, eval_prod] at h1
    have h2 := (smul_eq_zero.1 h1).resolve_right hl
    obtain ⟨v, hv, hv0⟩ := Finset.prod_eq_zero_iff.1 h2
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hv0
    have hwv : w = v := weightEigenvalue_injective p E hEi j hv0
    subst hwv
    show aeval A _ lam = _
    rw [aeval_apply_of_eigenvector A _ lam he, Lagrange.eval_interpolate_at_node _ ((weightEigenvalue_injective p E hEi j).injOn) hv]
  refine ⟨D0, hD0, fun D' hD' => LinearMap.ext fun lam => ?_⟩
  rw [weightEndomorphism_eq_sum_lagrange_basis p N hN φ hφ E hEi j W hK D' hD' lam, weightEndomorphism_eq_sum_lagrange_basis p N hN φ hφ E hEi j W hK D0 hD0 lam]

end Main

theorem D1_thm (hE1 : E1_Cut p) : D1_Cut p := by
  intro F _ _ _ _ _ _ φ E hCA N hN j W hK
  exact existsUnique_isWeightEndomorphism_of_injective p N hN φ hCA.1.1 E (hE1 E hCA.1.2.2.1).1 j W hK

end
end AbsoluteGrothendieck.SecondMomentModules

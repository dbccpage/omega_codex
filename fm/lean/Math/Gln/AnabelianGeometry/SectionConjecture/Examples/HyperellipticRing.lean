import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace SectionsAndComplements.HyperellipticExample
open Polynomial
open scoped TensorProduct

variable (K : Type) [Field K]

def A : Type := AdjoinRoot (X ^ 2 - C (X ^ 5 + X) : K[X][X])
instance instCommRingA : CommRing (A K) := inferInstanceAs (CommRing (AdjoinRoot _))
instance instAlgebraA : Algebra K (A K) := inferInstanceAs (Algebra K (AdjoinRoot _))

def x : A K := AdjoinRoot.of _ X
def y : A K := AdjoinRoot.root _

theorem rel : y K ^ 2 = x K ^ 5 + x K := by
  have := AdjoinRoot.eval₂_root (X ^ 2 - C (X ^ 5 + X) : K[X][X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
  exact this.trans ((map_add _ _ _).trans (congrArg (· + x K) (map_pow _ _ _)))

instance instIsDomainA : IsDomain (A K) := by
  refine AdjoinRoot.isDomain_of_prime (Irreducible.prime ?_)
  have hm : (X ^ 2 - C (X ^ 5 + X) : K[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [natDegree_X_pow_sub_C]) (by rw [natDegree_X_pow_sub_C]; norm_num),
    Multiset.eq_zero_iff_forall_notMem]
  intro p hp
  rw [mem_roots hm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hp
  have h5 : (X ^ 5 + X : K[X]).natDegree = 5 := by compute_degree!
  rw [← hp, natDegree_pow] at h5
  omega

instance instFinitePresentationA : Algebra.FinitePresentation K (A K) :=
  show Algebra.FinitePresentation K (AdjoinRoot (X ^ 2 - C (X ^ 5 + X) : K[X][X])) from
    Algebra.FinitePresentation.trans K K[X] _

theorem linear_eq_zero {a b : K} (h : algebraMap K (A K) a + algebraMap K (A K) b * x K = 0) : a = 0 ∧ b = 0 := by
  have hi := AdjoinRoot.of.injective_of_degree_ne_zero (f := (X ^ 2 - C (X ^ 5 + X) : K[X][X]))
    (by rw [degree_X_pow_sub_C two_pos]; norm_num)
  have : (C a + C b * X : K[X]) = 0 := hi (by rw [map_add _ (C a), map_mul, map_zero]; exact h)
  exact ⟨by simpa using congr(coeff $this 0), by simpa using congr(coeff $this 1)⟩

theorem x_ne : x K ≠ 0 := fun h => by simpa using linear_eq_zero K (a := 0) (b := 1) (by simp [h])

variable {K}
variable {B : Type} [CommRing B] [Algebra K B]

variable (K) in
def lift (a b : B) (h : b ^ 2 = a ^ 5 + a) : A K →ₐ[K] B :=
  AdjoinRoot.liftAlgHom _ (aeval a) b (by rw [eval₂_sub, eval₂_X_pow, eval₂_C]; simp [h])

@[simp] theorem lift_x (a b : B) (h : b ^ 2 = a ^ 5 + a) : lift K a b h (x K) = a :=
  (AdjoinRoot.liftAlgHom_of _ _ _ _ _).trans (aeval_X a)

@[simp] theorem lift_y (a b : B) (h : b ^ 2 = a ^ 5 + a) : lift K a b h (y K) = b :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem hom_ext {f g : A K →ₐ[K] B} (hx : f (x K) = g (x K)) (hy : f (y K) = g (y K)) : f = g :=
  AdjoinRoot.algHom_ext' (Polynomial.algHom_ext hx) hy

theorem map_rel (f : A K →ₐ[K] B) : f (y K) ^ 2 = f (x K) ^ 5 + f (x K) := by simpa using congrArg f (rel K)

theorem induction (S : Subalgebra K (A K)) (hx : x K ∈ S) (hy : y K ∈ S) (a : A K) : a ∈ S := by
  have : S.val.comp (lift K (⟨x K, hx⟩ : S) ⟨y K, hy⟩ (Subtype.ext (rel K))) = AlgHom.id K _ := hom_ext (by simp) (by simp)
  have e : (lift K (⟨x K, hx⟩ : S) ⟨y K, hy⟩ (Subtype.ext (rel K)) a : A K) = a := congr($this a)
  exact e ▸ Subtype.property _

variable (K) in
theorem isDomain_tensor (L : Type) [Field L] [Algebra K L] : IsDomain (A K ⊗[K] L) := by
  letI : Algebra K (A L) := ((algebraMap L (A L)).comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L (A L) := .of_algebraMap_eq fun _ => rfl
  let φ : L ⊗[K] A K →ₐ[L] A L := Algebra.TensorProduct.lift (Algebra.ofId _ _) (lift K _ _ (rel L)) fun _ _ => .all _ _
  let ψ : A L →ₐ[L] L ⊗[K] A K := lift L (1 ⊗ₜ x K) (1 ⊗ₜ y K) (by
    simp only [Algebra.TensorProduct.tmul_pow, one_pow, rel, TensorProduct.tmul_add])
  have h : ψ.comp φ = AlgHom.id _ _ :=
    Algebra.TensorProduct.ext (Subsingleton.elim _ _) (hom_ext (by simp [φ, ψ]) (by simp [φ, ψ]))
  have hi : Function.Injective φ := Function.LeftInverse.injective (g := ψ) fun a => congr($h a)
  haveI := hi.isDomain φ
  exact (Algebra.TensorProduct.comm K (A K) L).injective.isDomain _

local notation "d" => KaehlerDifferential.D K B

variable (K) in
def om (a b : B) : Ω[B⁄K] := (-25 * a ^ 3 * b) • d a + (2 * (4 + 5 * a ^ 4)) • d b

theorem d_rel {a b : B} (h : b ^ 2 = a ^ 5 + a) : (2 * b) • d b = (5 * a ^ 4 + 1) • d a := by
  have := congrArg d h
  rw [map_add, Derivation.leibniz_pow, Derivation.leibniz_pow] at this
  simpa [add_smul, mul_smul, ofNat_smul_eq_nsmul] using this

theorem smul_hyperellipticForm {a b : B} (h : b ^ 2 = a ^ 5 + a) : b • om K a b = (4 : B) • d a := by
  have e := d_rel (K := K) h
  unfold om
  linear_combination (norm := skip) (4 + 5 * a ^ 4) • e
  match_scalars
  · linear_combination (-25 * a ^ 3) * h
  · ring

theorem smul_om' {a b : B} (h : b ^ 2 = a ^ 5 + a) : (5 * a ^ 4 + 1) • om K a b = (8 : B) • d b := by
  have e := d_rel (K := K) h
  unfold om
  linear_combination (norm := skip) (25 * a ^ 3 * b) • e
  match_scalars
  · ring
  · linear_combination (-50 * a ^ 3) * h

theorem hyperellipticForm_at_infinity {F : Type} [Field F] [Algebra K F] {a b u v : F} (h : b ^ 2 = a ^ 5 + a) (h' : v ^ 2 = u ^ 5 + u) (hb : b ≠ 0)
    (hu : a * u = 1) (hv : v = b * u ^ 3) : om K u v = -a • om K a b := by
  have hu0 : u ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hv0 : v ≠ 0 := hv ▸ mul_ne_zero hb (pow_ne_zero _ hu0)
  have e := congrArg (KaehlerDifferential.D K F) hu
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at e
  apply smul_right_injective _ hv0
  have e1 := smul_hyperellipticForm (K := K) h
  have e2 := smul_hyperellipticForm (K := K) h'
  dsimp only
  rw [e2, hv]
  linear_combination (norm := skip) (a * u ^ 3) • e1 + (4 * u) • e
  match_scalars
  · linear_combination (-4) * hu
  · linear_combination (4 * u ^ 2) * hu
  · ring

variable (K) in
def flow : A K →ₐ[K] DualNumber (A K) :=
  lift K (TrivSqZeroExt.inl (x K) + TrivSqZeroExt.inr (2 * y K))
    (TrivSqZeroExt.inl (y K) + TrivSqZeroExt.inr (5 * x K ^ 4 + 1)) (by
      ext
      · simpa using rel K
      · simp [TrivSqZeroExt.snd_pow]
        ring)

theorem fst_flow (a : A K) : (flow K a).fst = a :=
  congr($(hom_ext (f := (TrivSqZeroExt.fstHom K (A K) (A K)).comp (flow K)) (g := AlgHom.id K _) (by simp [flow])
    (by simp [flow])) a)

variable (K) in
def vec : Derivation K (A K) (A K) :=
  .mk' (((TrivSqZeroExt.sndHom (A K) (A K)).restrictScalars K).comp (flow K).toLinearMap) fun a b => by
    simp [fst_flow, mul_comm]

theorem liftKaehlerDifferential_hyperellipticForm : (vec K).liftKaehlerDifferential (om K (x K) (y K)) = 8 := by
  simp [om, vec, flow]
  linear_combination (-50 * x K ^ 3) * rel K

variable [CharZero K]

theorem eq_zero_of_smul_hyperellipticForm_eq_zero {a : A K} (h : a • om K (x K) (y K) = 0) : a = 0 := by
  haveI : CharZero (A K) := charZero_of_injective_algebraMap (algebraMap K (A K)).injective
  simpa [liftKaehlerDifferential_hyperellipticForm] using congrArg (vec K).liftKaehlerDifferential h

theorem y_ne : y K ≠ 0 := fun h => by
  have : 5 * x K ^ 4 + 1 = 0 := by simpa [vec, flow] using congrArg (vec K) h
  simpa using congrArg (lift K (0 : K) 0 (by simp)) this

theorem span_hyperellipticForm_eq_top : Submodule.span (A K) {om K (x K) (y K)} = ⊤ := by
  rw [← top_le_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  let M := Submodule.span (A K) {om K (x K) (y K)}
  let S : Subalgebra K (A K) :=
    { carrier := {a | KaehlerDifferential.D K (A K) a ∈ M}
      mul_mem' := fun ha hb => by
        rw [Set.mem_ofPred, Derivation.leibniz]
        exact add_mem (M.smul_mem _ hb) (M.smul_mem _ ha)
      add_mem' := fun ha hb => by
        rw [Set.mem_ofPred, map_add]
        exact add_mem ha hb
      algebraMap_mem' := fun c => by simp }
  have hu (n : ℕ) [n.AtLeastTwo] : IsUnit (OfNat.ofNat n : A K) := by
    simpa only [map_ofNat] using (IsUnit.mk0 (OfNat.ofNat n : K) (OfNat.ofNat_ne_zero n)).map (algebraMap K (A K))
  refine induction S ?_ ?_ a
  · exact (M.smul_mem_iff_of_isUnit (hu 4)).1 (smul_hyperellipticForm (K := K) (rel K) ▸ M.smul_mem _ (Submodule.mem_span_singleton_self _))
  · exact (M.smul_mem_iff_of_isUnit (hu 8)).1 (smul_om' (K := K) (rel K) ▸ M.smul_mem _ (Submodule.mem_span_singleton_self _))

variable (K) in
def kaehlerEquivDxDivY : A K ≃ₗ[A K] Ω[A K⁄K] :=
  .ofBijective (LinearMap.toSpanSingleton _ _ (om K (x K) (y K)))
    ⟨(injective_iff_map_eq_zero _).2 fun _ => eq_zero_of_smul_hyperellipticForm_eq_zero, by
      rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton, span_hyperellipticForm_eq_top]⟩

instance instFormallySmoothA : Algebra.FormallySmooth K (A K) := by
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f (x K))
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f (y K))
  obtain ⟨e, he⟩ : ∃ e : B, 8 * e = b ^ 2 - (a ^ 5 + a) := ⟨(8⁻¹ : K) • (b ^ 2 - (a ^ 5 + a)), by
    rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap K B), ← map_mul]; simp⟩
  have h8 : IsUnit (8 : B) := by simpa only [map_ofNat] using (IsUnit.mk0 (8 : K) (by norm_num)).map (algebraMap K B)
  have heI : e ∈ I := by
    rw [← I.unit_mul_mem_iff_mem h8, he, ← Ideal.Quotient.eq_zero_iff_mem]
    simp [ha, hb, map_rel]
  have h2 : e ^ 2 = 0 := by simpa [hI] using Ideal.pow_mem_pow heI 2
  have h0 : Ideal.Quotient.mk I e = 0 := Ideal.Quotient.eq_zero_iff_mem.2 heI
  refine ⟨lift K (a + 2 * (4 + 5 * a ^ 4) * e) (b + 25 * a ^ 3 * b * e) (by grind), hom_ext ?_ ?_⟩
  · simp [h0, ha]
  · simp [h0, hb]

instance instSmoothA : Algebra.Smooth K (A K) where

variable (K) in
theorem locally_smooth : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap K (A K)) := by
  obtain ⟨s, hs, h⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth K (A K)
  refine ⟨s \ {0}, by rwa [Ideal.span_sdiff_singleton_zero], fun t ht => ?_⟩
  dsimp only
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  haveI := h t ht.1
  haveI : IsDomain (Localization.Away t) := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht.2)
  haveI : Algebra.FormallyEtale (A K) (Localization.Away t) := .of_isLocalization (.powers t)
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth,
    ← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (A K) (Localization.Away t)).rank_eq,
    ← ((kaehlerEquivDxDivY K).baseChange (A K) (Localization.Away t) _ _).rank_eq,
    (TensorProduct.AlgebraTensorModule.rid (A K) (Localization.Away t) (Localization.Away t)).rank_eq, Module.rank_self,
    Nat.cast_one]

end SectionsAndComplements.HyperellipticExample

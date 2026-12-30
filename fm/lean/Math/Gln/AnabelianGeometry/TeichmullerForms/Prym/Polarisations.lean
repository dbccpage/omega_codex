import Gln.AnabelianGeometry.TeichmullerForms.Prym.Periods
import Gln.AnabelianGeometry.TeichmullerForms.Prym.AlternatingForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Siegel Matrix Module Complex ComplexConjugate
open AbcNumberFields.Torelli (Principal sy)
open scoped InnerProductSpace

variable {ι : Type} {τ : Matrix ι ι ℂ}

def imPart (τ : Matrix ι ι ℂ) : Matrix ι ι ℂ := τ.map fun t => (t.im : ℂ)

variable [Fintype ι]

namespace Polarisations

theorem map_ofReal_mul (A B : Matrix ι ι ℝ) : A.map ofReal * B.map ofReal = (A * B).map ofReal :=
  (Matrix.map_mul (f := ofRealHom)).symm

theorem im_star_dotProduct (A : Matrix ι ι ℝ) (z w : ι → ℂ) :
    (star z ⬝ᵥ A.map ofReal *ᵥ w).im = re ∘ z ⬝ᵥ A *ᵥ im ∘ w - im ∘ z ⬝ᵥ A *ᵥ re ∘ w := by
  simp [dotProduct, mulVec, ← sub_eq_add_neg]

theorem mulVec_dotProduct_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (y z : ι → ℝ) :
    A *ᵥ y ⬝ᵥ z = y ⬝ᵥ A *ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]

def realPeriod (τ : Matrix ι ι ℂ) : (ι ⊕ ι → ℝ) →ₗ[ℝ] ι → ℂ :=
  .pi (fun i => ofRealAm.toLinearMap ∘ₗ .proj (.inl i)) -
    τ.mulVecLin.restrictScalars ℝ ∘ₗ .pi fun i => ofRealAm.toLinearMap ∘ₗ .proj (.inr i)

theorem realPeriod_intCast (y : ι ⊕ ι → ℤ) : realPeriod τ (fun i => y i) = periodVector τ y := rfl

theorem re_realPeriod (y : ι ⊕ ι → ℝ) : re ∘ realPeriod τ y = y ∘ .inl - τ.map re *ᵥ y ∘ .inr := by
  ext
  simp [realPeriod, mulVec, dotProduct]

theorem im_realPeriod (y : ι ⊕ ι → ℝ) : im ∘ realPeriod τ y = -(τ.map im *ᵥ y ∘ .inr) := by
  ext
  simp [realPeriod, mulVec, dotProduct]

theorem realPeriod_bijective (hτ : τ ∈ upperHalfSpace ι) : Function.Bijective (realPeriod τ) := by
  classical
  have inj : Function.Injective (realPeriod τ) := fun y z h => by
    have h₂ : y ∘ .inr = z ∘ .inr :=
      mulVec_injective_of_isUnit hτ.2.isUnit (by simpa [im_realPeriod] using congrArg (im ∘ ·) h)
    have h₁ : y ∘ .inl = z ∘ .inl := by simpa [re_realPeriod, h₂] using congrArg (re ∘ ·) h
    exact funext (Sum.forall.2 ⟨congrFun h₁, congrFun h₂⟩)
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_pi_fintype, mul_two])).1 inj⟩

end Polarisations
open Polarisations

theorem periodVector_injective (hτ : τ ∈ upperHalfSpace ι) : Function.Injective (periodVector τ) :=
  (realPeriod_bijective hτ).1.comp (Int.cast_injective (α := ℝ)).comp_left

theorem discreteTopology_range_periodVector (hτ : τ ∈ upperHalfSpace ι) :
    DiscreteTopology (periodVector τ).range :=
  (((realPeriod τ).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 (realPeriod_bijective hτ).1)).isEmbedding.comp
      (.piMap fun _ => Int.isClosedEmbedding_coe_real.isEmbedding)).toHomeomorph.discreteTopology

variable [DecidableEq ι]

def riemannForm (τ : Matrix ι ι ℂ) (z w : ι → ℂ) : ℂ := star z ⬝ᵥ (imPart τ)⁻¹ *ᵥ w

namespace Polarisations

theorem imPart_mul_map_inv (hτ : τ ∈ upperHalfSpace ι) : imPart τ * (τ.map im)⁻¹.map ofReal = 1 :=
  (map_ofReal_mul (τ.map im) _).trans (by simp [mul_nonsing_inv _ hτ.2.det_pos.ne'.isUnit])

theorem inv_imPart (hτ : τ ∈ upperHalfSpace ι) : (imPart τ)⁻¹ = (τ.map im)⁻¹.map ofReal :=
  inv_eq_right_inv (imPart_mul_map_inv hτ)

theorem isUnit_det_imPart (hτ : τ ∈ upperHalfSpace ι) : IsUnit (imPart τ).det :=
  isUnit_det_of_right_inverse (imPart_mul_map_inv hτ)

theorem riemannForm_imPart (hτ : τ ∈ upperHalfSpace ι) (i : ι) (w : ι → ℂ) :
    riemannForm τ (imPart τ i) w = w i := by
  rw [riemannForm, show star (imPart τ i) = imPart τ i by ext; simp [imPart]]
  change (imPart τ *ᵥ _) i = _
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_imPart hτ), one_mulVec]

theorem riemannForm_sum_imPart (hτ : τ ∈ upperHalfSpace ι) (a w : ι → ℂ) :
    riemannForm τ (∑ i, a i • imPart τ i) w = ∑ i, conj (a i) * w i := by
  simp only [← riemannForm_imPart hτ _ w]
  simp [riemannForm, sum_dotProduct]

theorem exists_sum_imPart (hτ : τ ∈ upperHalfSpace ι) (z : ι → ℂ) :
    ∃ a : ι → ℂ, ∑ i, a i • imPart τ i = z :=
  ⟨z ᵥ* (imPart τ)⁻¹, by
    rw [← vecMul_eq_sum, vecMul_vecMul, nonsing_inv_mul _ (isUnit_det_imPart hτ), vecMul_one]⟩

theorem im_riemannForm_realPeriod (hτ : τ ∈ upperHalfSpace ι) (y z : ι ⊕ ι → ℝ) :
    (riemannForm τ (realPeriod τ y) (realPeriod τ z)).im = pairing z y := by
  have unit := hτ.2.det_pos.ne'.isUnit
  simp only [riemannForm, inv_imPart hτ, im_star_dotProduct, im_realPeriod, mulVec_neg, neg_dotProduct,
    mulVec_dotProduct_of_isSymm (hτ.1.map _), mulVec_mulVec, nonsing_inv_mul _ unit, mul_nonsing_inv _ unit,
    one_mulVec, re_realPeriod, dotProduct_neg, sub_dotProduct, dotProduct_sub]
  simp [pairing, dotProduct, mul_comm]

end Polarisations

theorem im_riemannForm_periodVector (hτ : τ ∈ upperHalfSpace ι) (y z : ι ⊕ ι → ℤ) :
    (riemannForm τ (periodVector τ y) (periodVector τ z)).im = (pairing z y : ℤ) := by
  simp [← realPeriod_intCast, im_riemannForm_realPeriod hτ, pairing]

theorem mem_range_periodVector_iff (hτ : τ ∈ upperHalfSpace ι) {z : ι → ℂ} :
    z ∈ (periodVector τ).range ↔ ∀ y, ∃ n : ℤ, (riemannForm τ (periodVector τ y) z).im = n := by
  refine ⟨by rintro ⟨z, rfl⟩ y; exact ⟨_, im_riemannForm_periodVector hτ y z⟩, fun h => ?_⟩
  obtain ⟨z, rfl⟩ := (realPeriod_bijective hτ).2 z
  simp only [← realPeriod_intCast, im_riemannForm_realPeriod hτ] at h
  have int : ∀ i, ∃ n : ℤ, z i = n
    | .inl i => by simpa [pairing, Pi.single_apply] using h (Pi.single (.inr i) 1)
    | .inr i => by simpa [pairing, Pi.single_apply] using h (Pi.single (.inl i) (-1))
  choose n hn using int
  exact ⟨n, by rw [← realPeriod_intCast, ← funext hn]⟩

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem Polarisations.exists_int_symplecticForm_comm {y z : W} : (∃ n : ℤ, sy y z = n) ↔ ∃ n : ℤ, sy z y = n :=
  (Equiv.neg ℤ).exists_congr fun n => by
    rw [sy, ← inner_conj_symm, conj_im, neg_eq_iff_eq_neg]
    simp [sy]

structure IsPolarised (c : ℕ) (τ : Matrix ι ι ℂ) (e : (ι → ℂ) →ₗ[ℂ] W) : Prop where
  mem : τ ∈ upperHalfSpace ι
  inner_eq : ∀ z w, ⟪e z, e w⟫_ℂ = c * riemannForm τ z w

def polarAdjoint (τ : Matrix ι ι ℂ) (e : (ι → ℂ) →ₗ[ℂ] W) : W →ₗ[ℂ] ι → ℂ :=
  .pi fun i => innerₛₗ ℂ (e (imPart τ i))

variable {c : ℕ} {e : (ι → ℂ) →ₗ[ℂ] W} {L : AddSubgroup W}

theorem riemannForm_polarAdjoint (hτ : τ ∈ upperHalfSpace ι) (e : (ι → ℂ) →ₗ[ℂ] W) (z : ι → ℂ) (w : W) :
    riemannForm τ z (polarAdjoint τ e w) = ⟪e z, w⟫_ℂ := by
  obtain ⟨a, rfl⟩ := exists_sum_imPart hτ z
  simp [riemannForm_sum_imPart hτ, polarAdjoint, mul_comm]

theorem IsPolarised.polarAdjoint_apply (h : IsPolarised c τ e) (z : ι → ℂ) :
    polarAdjoint τ e (e z) = (c : ℂ) • z := by
  ext
  simp [polarAdjoint, h.inner_eq, riemannForm_imPart h.mem]

theorem IsPolarised.injective (h : IsPolarised c τ e) (hc : 0 < c) : Function.Injective e := fun z w hz =>
  (smul_right_inj (Nat.cast_ne_zero (R := ℂ).2 hc.ne')).1 (by simp only [← h.polarAdjoint_apply, hz])

theorem isPolarised_iff_gram (hτ : τ ∈ upperHalfSpace ι) :
    IsPolarised c τ e ↔ ∀ i j, ⟪e (imPart τ i), e (imPart τ j)⟫_ℂ = c * ((τ i j).im : ℂ) := by
  have symm (i j) : imPart τ j i = (τ i j).im := by simp [imPart, hτ.1.apply i j]
  refine ⟨fun h i j => by rw [h.inner_eq, riemannForm_imPart hτ, symm], fun h => ⟨hτ, fun z w => ?_⟩⟩
  have : polarAdjoint τ e (e w) = (c : ℂ) • w := by
    obtain ⟨a, rfl⟩ := exists_sum_imPart hτ w
    ext
    simp [polarAdjoint, h, symm, Finset.mul_sum, mul_left_comm]
  rw [← riemannForm_polarAdjoint hτ, this]
  simp [riemannForm, mulVec_smul]

theorem forall_polarAdjoint_mem_iff (hτ : τ ∈ upperHalfSpace ι) (hL : Principal L) :
    (∀ l ∈ L, polarAdjoint τ e l ∈ (periodVector τ).range) ↔ ∀ y, e (periodVector τ y) ∈ L := by
  simp only [mem_range_periodVector_iff hτ, riemannForm_polarAdjoint hτ]
  exact ⟨fun h y => (hL.2 _).2 fun l hl => h l hl y, fun h l hl y => (hL.2 _).1 (h y) l hl⟩

open MatrixOrder in
theorem exists_principal (hτ : τ ∈ upperHalfSpace ι) :
    ∃ (e : (ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι) (L : AddSubgroup (EuclideanSpace ℂ ι)), Principal L ∧
      (∀ z w, ⟪e z, e w⟫_ℂ = riemannForm τ z w) ∧ ∀ z, e z ∈ L ↔ z ∈ (periodVector τ).range := by
  obtain ⟨e, he⟩ : ∃ e : (ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι, ∀ z w, ⟪e z, e w⟫_ℂ = riemannForm τ z w := by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hτ.2.inv.posSemidef.nonneg
    let e := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap ∘ₗ (B.map ofReal).mulVecLin
    have he (z w) : ⟪e z, e w⟫_ℂ = riemannForm τ z w := by
      rw [riemannForm, inv_imPart hτ, hB, ← map_ofReal_mul, ← mulVec_mulVec, dotProduct_mulVec,
        show (star B).map ofReal = (B.map ofReal)ᴴ by ext; simp, ← star_mulVec, dotProduct_comm]
      rfl
    exact ⟨e.linearEquivOfInjective (IsPolarised.injective ⟨hτ, by simpa using he⟩ one_pos) (by simp), he⟩
  refine ⟨e, (periodVector τ).range.comap e.symm.toAddMonoidHom, ⟨?_, ?_⟩, he, by simp⟩
  · have : DiscreteTopology ((periodVector τ).range : Set (ι → ℂ)) := discreteTopology_range_periodVector hτ
    exact DiscreteTopology.preimage_of_continuous_injective ((periodVector τ).range : Set (ι → ℂ))
      e.symm.toLinearMap.continuous_of_finiteDimensional e.symm.injective
  · refine e.surjective.forall.2 fun z => ?_
    simp only [exists_int_symplecticForm_comm (y := e z)]
    simpa [e.surjective.forall, sy, he] using mem_range_periodVector_iff hτ (z := z)

variable [FiniteDimensional ℂ W]

theorem exists_isPolarised (hc : 0 < c) (b : (ι ⊕ ι → ℤ) →+ W)
    (hb : ∀ y z, sy (b y) (b z) = c * (pairing z y : ℤ)) {K : Submodule ℂ W} (hK : ∀ y, b y ∈ K)
    (hd : finrank ℂ K ≤ Fintype.card ι) :
    ∃ (τ : Matrix ι ι ℂ) (e : (ι → ℂ) →ₗ[ℂ] W), IsPolarised c τ e ∧ LinearMap.range e = K ∧
      ∀ y, e (periodVector τ y) = b y := by
  let u (i : ι) := b (Pi.single (.inl i) 1)
  let v (i : ι) := b (-Pi.single (.inr i) 1)
  have uu (i j) : (⟪u i, u j⟫_ℂ).im = 0 := (hb _ _).trans (by simp [pairing])
  have vv (i j) : (⟪v i, v j⟫_ℂ).im = 0 := (hb _ _).trans (by simp [pairing])
  have uv (i j) : (⟪u i, v j⟫_ℂ).im = if i = j then (c : ℝ) else 0 :=
    (hb _ _).trans (by simp [pairing, Pi.single_apply])
  obtain ⟨A, pos, hA⟩ : ∃ A : Matrix ι ι ℝ, A.PosDef ∧ gram ℂ u = A.map ofReal := by
    have free : LinearIndependent ℝ u := Fintype.linearIndependent_iff.2 fun r hr j => by
      simp only [← coe_smul] at hr
      have := congr((⟪$hr, v j⟫_ℂ).im)
      simp only [sum_inner, inner_smul_left] at this
      simpa [uv, hc.ne'] using this
    let := InnerProductSpace.complexToReal (G := W)
    exact ⟨gram ℝ u, posDef_gram_of_linearIndependent free, Matrix.ext fun i j => Complex.ext rfl (uu i j)⟩
  have unit := pos.det_pos.ne'.isUnit
  let e := Fintype.linearCombination ℂ u
  have he (z w) : ⟪e z, e w⟫_ℂ = star z ⬝ᵥ A.map ofReal *ᵥ w := hA ▸ (star_dotProduct_gram_mulVec u z w).symm
  have hu (i w) : ⟪u i, e w⟫_ℂ = (A.map ofReal *ᵥ w) i := by simpa [e] using he (Pi.single i 1) w
  have inj : Function.Injective e := fun z w h =>
    mulVec_injective_of_isUnit (A := A.map ofReal) (pos.isUnit.map ofRealHom.mapMatrix)
      (funext fun i => by rw [← hu, h, hu])
  have range : LinearMap.range e = K := Submodule.eq_of_le_of_finrank_le
    (by rintro _ ⟨z, rfl⟩; exact K.sum_mem fun i _ => K.smul_mem _ (hK _))
    (by simpa [LinearMap.finrank_range_of_inj inj] using hd)
  obtain ⟨τ, hτ⟩ : ∃ τ : Matrix ι ι ℂ, ∀ j, e (τ · j) = v j := by
    choose t ht using fun j => range.ge (show v j ∈ K from hK _)
    exact ⟨(of t)ᵀ, ht⟩
  have column (j) : A *ᵥ im ∘ (τ · j) = Pi.single j (c : ℝ) := by
    ext i
    rw [Pi.single_apply, ← uv, ← hτ, hu]
    simp [mulVec, dotProduct]
  have mul : A * τ.map im = (c : ℝ) • 1 :=
    Matrix.ext fun i j => (congrFun (column j) i).trans (by simp [Pi.single_apply, one_apply])
  have posY : (τ.map im).PosDef := by
    rw [← nonsing_inv_mul_cancel_left A (τ.map im) unit, mul, Matrix.mul_smul, mul_one]
    exact pos.inv.smul (Nat.cast_pos.2 hc)
  have mem : τ ∈ upperHalfSpace ι := by
    refine ⟨.ext fun i j => Complex.ext ?_ (posY.1.apply i j), posY⟩
    have := vv i j
    rw [← hτ, ← hτ, he, im_star_dotProduct, column, ← mulVec_dotProduct_of_isSymm (A := A) pos.1, column] at this
    simpa [sub_eq_zero, mul_comm, hc.ne'] using this
  refine ⟨τ, e, ⟨mem, fun z w => ?_⟩, range,
    DFunLike.congr_fun (?_ : e.toAddMonoidHom.comp (periodVector τ) = b)⟩
  · have : A.map ofReal = (c : ℂ) • (imPart τ)⁻¹ := by
      rw [← mul_nonsing_inv_cancel_right (τ.map im) A posY.det_pos.ne'.isUnit, mul, inv_imPart mem]
      ext
      simp
    simp [he, this, riemannForm, smul_mulVec]
  · ext (i | i)
    · simp [periodVector, e, Fintype.linearCombination_apply, mulVec, Pi.single_apply, u]
    · have : periodVector τ (Pi.single (.inr i) 1) = -(τ · i) := by
        ext
        simp [periodVector, mulVec, dotProduct, Pi.single_apply]
      simp [this, hτ, v]

theorem exists_isPolarised_of_starProjection (hL : Principal L) (hc : 0 < c) {K : Submodule ℂ W}
    (hK : ∀ l ∈ L, c • K.starProjection l ∈ L) :
    ∃ (h : ℕ) (τ : Matrix (Fin h) (Fin h) ℂ) (e : (Fin h → ℂ) →ₗ[ℂ] W), IsPolarised c τ e ∧
      LinearMap.range e = K ∧ ∀ y, e (periodVector τ y) ∈ L := by
  have := hL.1
  let M := (L.comap K.subtype.toAddMonoidHom).toIntSubmodule
  have : DiscreteTopology M := inferInstanceAs (DiscreteTopology (L.comap K.subtype.toAddMonoidHom))
  let T (l) (hl : l ∈ L) : M := ⟨c • K.orthogonalProjectionOnto l, hK l hl⟩
  have span : Submodule.span ℝ (M : Set K) = ⊤ := by
    have : Submodule.span ℝ (L : Set W) ≤
        (Submodule.span ℝ (M : Set K)).comap (K.orthogonalProjectionOnto.toLinearMap.restrictScalars ℝ) :=
      Submodule.span_le.2 fun l hl => (Submodule.span ℝ (M : Set K)).smul_mem_iff (Nat.cast_ne_zero (R := ℝ).2 hc.ne')
        |>.1 (by rw [Nat.cast_smul_eq_nsmul]; exact Submodule.subset_span (T l hl).2)
    exact eq_top_iff.2 fun y _ => by simpa using this (hL.span.ge (x := y.1) trivial)
  have : IsZLattice ℝ M := ⟨span⟩
  obtain ⟨E, hE⟩ : ∃ E : LinearMap.BilinForm ℤ M, ∀ y z, (E y z : ℝ) = sy z.1.1 y.1.1 := by
    choose n hn using fun y z : M => (hL.2 z.1.1).1 z.2 y.1.1 y.2
    refine ⟨.mk₂ ℤ n ?_ ?_ ?_ ?_, fun y z => (hn y z).symm⟩ <;> intros <;> rw [← Int.cast_inj (α := ℝ)] <;>
      simp [← hn, sy, inner_smul_left_eq_smul, inner_smul_right_eq_smul]
  have smul (r : ℝ) (y z : W) : sy y (r • z) = r * sy y z := by simp [sy]
  have nondegenerate (y : M) (hy : E y = 0) : y = 0 := by
    have zero (z : K) : sy z.1 y.1.1 = 0 := by
      induction span.ge (x := z) trivial using Submodule.span_induction with
      | mem z hz => simpa [hy] using (hE y ⟨z, hz⟩).symm
      | zero => simp [sy]
      | add _ _ _ _ h h' => simpa [sy] using congr($h + $h')
      | smul r _ _ h => simpa [sy] using congr(r * $h)
    simpa [sy, ← ofReal_pow] using zero (I • y.1)
  have exponent (f : Dual ℤ M) (d : ℤ) (y : M) (hd : d ≠ 0) (hy : E y = d • f) : ∃ l, E l = (c : ℤ) • f := by
    have value (z : M) : sy z.1.1 y.1.1 = d * f z := by simp [← hE, hy]
    have mem : (c / d : ℝ) • y.1.1 ∈ L := (hL.2 _).2 fun l hl => exists_int_symplecticForm_comm.1 ⟨f (T l hl), by
      have : c * sy l y.1.1 = d * f (T l hl) := by
        rw [← value]
        simp [sy, T, inner_smul_left_eq_smul, K.inner_starProjection_left_eq_right]
      rw [smul, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hd)]⟩
    refine ⟨⟨(c / d : ℝ) • y.1, mem⟩, LinearMap.ext fun z => Int.cast_injective (α := ℝ) ?_⟩
    simp [hE, smul, value, ← mul_assoc, hd]
  obtain ⟨h, b, rank, hb, -⟩ := AlternatingForms.exists_sublattice
    (fun y => Int.cast_eq_zero.1 ((hE y y).trans (inner_self_im (𝕜 := ℂ) _))) nondegenerate exponent
  rw [ZLattice.rank ℝ M, finrank_real_of_complex] at rank
  obtain ⟨τ, e, he, range, hy⟩ := exists_isPolarised hc
    (K.subtype.toAddMonoidHom.comp (M.subtype ∘ₗ b).toAddMonoidHom)
    (fun y z => (hE (b z) (b y)).symm.trans (by simp [hb])) (K := K) (fun y => (b y).1.2)
    (by rw [Fintype.card_fin]; omega)
  exact ⟨h, τ, e, he, range, fun y => hy y ▸ (b y).2⟩

end MainClauses.AnabelianReciprocity.Forms.Prym

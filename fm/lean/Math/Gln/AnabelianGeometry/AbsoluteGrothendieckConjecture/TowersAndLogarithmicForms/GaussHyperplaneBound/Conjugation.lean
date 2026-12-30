import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.GeneralHyperplanePoint
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {n : ℕ}

theorem pl_conj {F K : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K] (z : Fin n → K) :
    ∃ (δ : ℕ) (Y : Fin δ → Fin n → K), Function.Injective Y ∧ (∀ i, ∃ σ : K ≃ₐ[F] K, Y i = fun j => σ (z j)) ∧
      (∃ i, Y i = z) ∧ ∀ m, (linProd 1 Y).coeff m ∈ Set.range (algebraMap F K) := by
  classical
  set O : Set (Fin n → K) := {v | ∃ σ : K ≃ₐ[F] K, v = fun j => σ (z j)} with hO
  have hfin : O.Finite := by
    refine (Set.Finite.pi' fun j => (minpoly F (z j)).rootSet_finite K).subset ?_
    rintro _ ⟨σ, rfl⟩ j
    refine Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have := hfin.to_subtype
  set e := (Finite.equivFin O).symm
  have hinj : Function.Injective fun i => (e i : Fin n → K) := Subtype.val_injective.comp e.injective
  refine ⟨_, fun i => e i, hinj, fun i => (e i).2, ⟨e.symm ⟨z, 1, rfl⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩, fun m => ?_⟩
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro σ
  have hm : ∀ i, (fun j => σ ((e i : Fin n → K) j)) ∈ O := fun i => by
    obtain ⟨τ, hτ⟩ := (e i).2
    exact ⟨σ * τ, by rw [hτ]; rfl⟩
  set f := fun i => e.symm ⟨_, hm i⟩ with hf
  have hfe : ∀ i, (e (f i) : Fin n → K) = fun j => σ ((e i : Fin n → K) j) := fun i =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hfi : Function.Injective f := fun a b h => hinj (funext fun j => σ.injective (by
    have h1 := hfe a
    rw [h, hfe b] at h1
    exact (congrFun h1 j).symm))
  have key : MvPolynomial.map (σ : K →+* K) (linProd 1 fun i => (e i : Fin n → K)) =
      linProd 1 fun i => (e i : Fin n → K) := by
    simp only [linProd, map_one, one_mul, map_prod, map_sum, map_mul, map_C, map_X]
    refine Fintype.prod_bijective f (Finite.injective_iff_bijective.mp hfi) _ _ fun i => ?_
    rw [hfe]; rfl
  have h2 := congrArg (coeff m) key
  rw [CompatibilityTheory.MvPolynomial.coeff_map] at h2
  exact h2

variable {p : ℕ} [Fact p.Prime]

theorem gaussHyperplaneBound_lemma1 (a : MvPolynomial (Fin n) ℂ_[p]) :
    aeval (generalHyperplaneVariable p n) a = algebraMap (plF p n) (plC p n) (algebraMap _ (plF p n) a) := by
  have : (aeval (generalHyperplaneVariable p n) : MvPolynomial (Fin n) ℂ_[p] →ₐ[ℂ_[p]] plC p n) =
      (IsScalarTower.toAlgHom ℂ_[p] (plF p n) (plC p n)).comp
        (IsScalarTower.toAlgHom ℂ_[p] (MvPolynomial (Fin n) ℂ_[p]) (plF p n)) :=
    algHom_ext fun j => by simp [generalHyperplaneVariable]
  rw [this]; rfl

theorem gaussHyperplaneBound_lemma2 : AlgebraicIndependent ℂ_[p] (generalHyperplaneVariable p n) := fun a b h => by
  rw [gaussHyperplaneBound_lemma1, gaussHyperplaneBound_lemma1] at h
  exact IsFractionRing.injective _ _ ((algebraMap (plF p n) (plC p n)).injective h)

theorem gaussHyperplaneBound_lemma3 (Q : MvPolynomial (Fin n) (plC p n))
    (hQ : ∀ m, Q.coeff m ∈ Set.range (algebraMap (plF p n) (plC p n))) :
    ∃ (Ch : BigradedPolynomial p n) (c : plC p n), c ≠ 0 ∧ polynomialInSecondVariables p Ch (generalHyperplaneVariable p n) = C c * Q := by
  choose f hf using hQ
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (MvPolynomial (Fin n) ℂ_[p])) Q.support f
  choose! a ha using hb
  refine ⟨∑ m ∈ Q.support, rename Sum.inl (a m) * rename Sum.inr (monomial m (1 : ℂ_[p])),
    aeval (generalHyperplaneVariable p n) (b : MvPolynomial (Fin n) ℂ_[p]), fun h => nonZeroDivisors.ne_zero b.2
      (gaussHyperplaneBound_lemma2 (h.trans (map_zero _).symm)), ?_⟩
  conv_rhs => rw [Q.as_sum, Finset.mul_sum]
  unfold polynomialInSecondVariables
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have h1 : aeval (fun j => (C (generalHyperplaneVariable p n j) : MvPolynomial (Fin n) (plC p n))) (a m) = C (aeval (generalHyperplaneVariable p n) (a m)) := by
    have := comp_aeval (R := ℂ_[p]) (generalHyperplaneVariable p n)
      (IsScalarTower.toAlgHom ℂ_[p] (plC p n) (MvPolynomial (Fin n) (plC p n)))
    exact (DFunLike.congr_fun this (a m)).symm
  have h2 : aeval (X : Fin n → MvPolynomial (Fin n) (plC p n)) (monomial m (1 : ℂ_[p])) = monomial m 1 := by
    rw [aeval_monomial, monomial_eq, map_one, map_one]
  rw [h1, h2, C_mul_monomial, C_mul_monomial, mul_one, gaussHyperplaneBound_lemma1, ha m hm, Algebra.smul_def, map_mul, hf,
    gaussHyperplaneBound_lemma1]

theorem gaussHyperplaneBound_lemma4 {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (y : Fin n → Ω)
    (hy : Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1) :
    ∃ (δ : ℕ) (Y : Fin δ → Fin n → plC p n), IsGeneralHyperplaneSection p (generalHyperplaneVariable p n) Y ∧ Nonempty (Fin δ) ∧ ∀ i, sameClosureAndDimension p y (Y i) := by
  obtain ⟨k, z, hz, hk, h0⟩ := exists_general_hyperplane_point_of_trdeg_eq_one y hy
  have : CharZero (plF p n) := algebraRat.charZero _
  have : IsGalois (plF p n) (plC p n) := inferInstance
  obtain ⟨δ, Y, hinj, hσ, ⟨i0, -⟩, hco⟩ := pl_conj (F := plF p n) z
  have hYk : ∀ i, Y i k = 1 := fun i => by
    obtain ⟨σ, h⟩ := hσ i
    rw [h]; simp [hk]
  have hE : ∀ i, sameClosureAndDimension p y (Y i) := fun i => by
    obtain ⟨σ, h⟩ := hσ i
    rw [h]
    exact sameClosureAndDimension_trans hz (sameClosureAndDimension_algHom (σ.toAlgHom.restrictScalars ℂ_[p]) z)
  obtain ⟨Ch, c, hc, hCh⟩ := gaussHyperplaneBound_lemma3 _ hco
  refine ⟨δ, Y, ⟨gaussHyperplaneBound_lemma2, fun i => ⟨fun h => ?_, ?_, (hE i).2.2 ▸ hy⟩, fun i i' la h => hinj ?_,
    Ch, c, hc, ?_⟩, ⟨i0⟩, hE⟩
  · have := hYk i
    rw [h] at this
    exact zero_ne_one this
  · obtain ⟨σ, h⟩ := hσ i
    have h1 := congrArg σ h0
    rw [map_zero, map_sum] at h1
    rw [h, ← h1]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, generalHyperplaneVariable, AlgEquiv.commutes]
  · have h1 := congrFun h k
    rw [Pi.smul_apply, hYk, hYk, smul_eq_mul, mul_one] at h1
    rw [h, ← h1, one_smul]
  · rw [hCh]; simp [linProd]

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound

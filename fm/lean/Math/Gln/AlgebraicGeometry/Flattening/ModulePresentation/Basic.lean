import Gln.AlgebraicGeometry.Flattening.Saturation

open scoped nonZeroDivisors TensorProduct
open MvPolynomial Function

universe u

namespace FlatteningTheory

namespace Module

section
variable {n r : ℕ} {E D Y : Type u} [CommRing E] [CommRing D] [Algebra E D] [AddCommGroup Y]
  [Module D Y] [Module E Y] [IsScalarTower E D Y] (π : MvPolynomial (Fin n) E →ₐ[E] D)
  (x : Fin r → Y)

noncomputable def pm : Fr n r E →ₗ[E] Y where
  toFun w := ∑ i, π (w i) • x i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum]

lemma presentationMap_smul (p : MvPolynomial (Fin n) E) (w : Fr n r E) : pm π x (p • w) = π p • pm π x w := by
  simp [pm, Finset.smul_sum, mul_smul]

noncomputable def rel : Sub n r E where
  carrier := {w | pm π x w = 0}
  add_mem' ha hb := by simp_all
  zero_mem' := map_zero _
  smul_mem' p w hw := by simp_all [presentationMap_smul]

noncomputable def eqv (h : Surjective (pm π x)) : (Fr n r E ⧸ rel π x) ≃ₗ[E] Y :=
  (Submodule.Quotient.restrictScalarsEquiv E (rel π x)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by ext; rfl) ≪≫ₗ (pm π x).quotKerEquivOfSurjective h

lemma eqv_mk (h : Surjective (pm π x)) (w : Fr n r E) :
    eqv π x h (Submodule.Quotient.mk w) = pm π x w := rfl

lemma fp_of_fg (hπ : Surjective π) (h : Surjective (pm π x)) (hK : (rel π x).FG) :
    Module.FinitePresentation D Y := by
  let _ := π.toRingHom.toAlgebra
  refine Module.finitePresentation_of_surjective (Fintype.linearCombination D x) (fun y => ?_) ?_
  · obtain ⟨w, rfl⟩ := h y
    exact ⟨fun i => π (w i), Fintype.linearCombination_apply D x _⟩
  · apply Submodule.FG.of_restrictScalars (MvPolynomial (Fin n) E)
    refine (congrArg Submodule.FG (Submodule.ext fun v => ⟨fun hv => ?_, ?_⟩)).mpr
      (hK.map ((Algebra.linearMap (MvPolynomial (Fin n) E) D).compLeft (Fin r)))
    · choose w hw using fun i => hπ (v i)
      refine ⟨w, ?_, funext hw⟩
      change ∑ i, π (w i) • x i = 0
      simp only [hw]
      exact (Fintype.linearCombination_apply D x v).symm.trans hv
    · rintro ⟨w, hw, rfl⟩
      exact (Fintype.linearCombination_apply D x _).trans hw

lemma fg_of_fp (hπ : Surjective π) (h : Surjective (pm π x)) [Algebra.FinitePresentation E D]
    [Module.FinitePresentation D Y] : (rel π x).FG := by
  let _ := π.toRingHom.toAlgebra
  let _ : Module (MvPolynomial (Fin n) E) Y := Module.compHom Y π.toRingHom
  have : IsScalarTower (MvPolynomial (Fin n) E) D Y :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.FinitePresentation (MvPolynomial (Fin n) E) D :=
    Module.finitePresentation_of_surjective (Algebra.linearMap _ D) hπ
      (Algebra.FinitePresentation.ker_fg_of_mvPolynomial π hπ)
  have : Module.FinitePresentation (MvPolynomial (Fin n) E) Y := .trans _ _ D
  have e : ∀ w, Fintype.linearCombination (MvPolynomial (Fin n) E) x w = pm π x w :=
    fun w => Fintype.linearCombination_apply _ x w
  refine (congrArg Submodule.FG (Submodule.ext fun w => ?_)).mpr
    (Module.FinitePresentation.fg_ker (Fintype.linearCombination (MvPolynomial (Fin n) E) x)
      (fun y => (h y).imp fun w hw => (e w).trans hw))
  rw [LinearMap.mem_ker, e]; rfl

lemma presentationMap_mkQ (N : Submodule D Y) (w : Fr n r E) :
    pm π (fun i => N.mkQ (x i)) w = N.mkQ (pm π x w) := by
  simp only [pm, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]

omit [Module D Y] [IsScalarTower E D Y] in
lemma ext_fmap {A : Type u} [CommRing A] (φ : A →+* E) {f g : Fr n r E →ₗ[E] Y}
    (h : ∀ w, f (fmap φ w) = g (fmap φ w)) : f = g := by
  refine LinearMap.pi_ext' fun i => (basisMonomials (Fin n) E).ext fun α => ?_
  have e : fmap φ (Pi.single i (monomial α 1) : Fr n r A) = Pi.single i (monomial α 1) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simpa [e] using h (Pi.single i (monomial α 1))

lemma mem_powTors (T : Set D) (y : Y) : y ∈ powTors T Y ↔ ∀ f ∈ T, ∃ k : ℕ, f ^ k • y = 0 := by
  simp only [powTors, Submodule.mem_iInf]
  refine forall₂_congr fun f _ => Submodule.mem_iSup_of_directed _ (Monotone.directed_le ?_)
  exact fun a b h => Submodule.torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow f h)

end

end Module

end FlatteningTheory

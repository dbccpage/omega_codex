import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Hilbert
open Polynomial

def HilbertIrreducibility : Prop :=
  ∀ (n : ℕ) (I : Type) [Finite I] (P : I → (MvPolynomial (Fin n) ℚ)[X]) (g : MvPolynomial (Fin n) ℚ), g ≠ 0 →
    (∀ i, Irreducible ((P i).map (algebraMap _ (FractionRing (MvPolynomial (Fin n) ℚ))))) →
    ∃ a, g.eval a ≠ 0 ∧ ∀ i, Irreducible ((P i).map (MvPolynomial.eval a))

variable {n : ℕ}

theorem irreducible_map_iff_of_eq_smul {R A K : Type} [CommRing R] [CommRing A] [Field K] [Algebra R A]
    {P : A[X]} {Q : R[X]} {b : R} (h : Q.map (algebraMap R A) = b • P) (hb : IsUnit (algebraMap R A b))
    (e : A →+* K) : Irreducible (Q.map (e.comp (algebraMap R A))) ↔ Irreducible (P.map e) := by
  rw [← map_map, h, ← algebraMap_smul A, smul_eq_C_mul, Polynomial.map_mul, map_C]
  exact irreducible_isUnit_mul ((hb.map e).map C)

theorem HilbertIrreducibility.away (H : HilbertIrreducibility) {d g : MvPolynomial (Fin n) ℚ} (hd : d ≠ 0)
    (hg : g ≠ 0) {A I : Type} [CommRing A] [Algebra (MvPolynomial (Fin n) ℚ) A] [IsLocalization.Away d A]
    [Fintype I] (γ : I → A ≃+* A) {P : (MvPolynomial (Fin n) ℚ)[X]} (monic : P.Monic) (hP : Irreducible P) :
    ∃ e : A →+* ℚ, ∀ i, e (γ i (algebraMap _ A g)) ≠ 0 ∧
      Irreducible (P.map (e.comp ((γ i : A →+* A).comp (algebraMap _ A)))) := by
  let R := MvPolynomial (Fin n) ℚ
  let K := FractionRing R
  have le := powers_le_nonZeroDivisors_of_noZeroDivisors hd
  have := IsLocalization.isDomain_of_le_nonZeroDivisors A le
  have := isIntegrallyClosed_of_isLocalization A _ le
  let _ := IsLocalization.localizationAlgebraOfSubmonoidLe A K _ _ le
  have := IsLocalization.localization_isScalarTower_of_submonoid_le A K _ _ le
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers d) A K
  have hA : Irreducible (P.map (algebraMap R A)) := by
    rwa [(monic.map _).irreducible_iff_irreducible_map_fraction_map (K := K), map_map,
      ← IsScalarTower.algebraMap_eq, ← monic.irreducible_iff_irreducible_map_fraction_map]
  choose b hb hQ using fun i =>
    IsLocalization.integerNormalization_spec (.powers d) ((P.map (algebraMap R A)).map (γ i : A →+* A))
  have unit (i) : IsUnit (algebraMap R A (b i)) := IsLocalization.map_units A ⟨_, hb i⟩
  obtain ⟨⟨c, m⟩, hc⟩ := IsLocalization.surj (.powers d) (∏ i, γ i (algebraMap R A g))
  have c0 : c ≠ 0 := ne_zero_of_map (f := algebraMap R A) <| hc ▸ mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun i _ => (γ i).map_ne_zero_iff.2 <|
      (map_ne_zero_iff _ (IsLocalization.injective A le)).2 hg) (IsLocalization.map_units A m).ne_zero
  obtain ⟨a, ha, irr⟩ := H n I _ (d * c) (mul_ne_zero hd c0) fun i => IsScalarTower.algebraMap_eq R A K ▸
    (irreducible_map_iff_of_eq_smul (hQ i) (unit i) (algebraMap A K)).2
      (((monic.map _).map _).irreducible_iff_irreducible_map_fraction_map.1 (hA.map (mapEquiv (γ i))))
  rw [map_mul, mul_ne_zero_iff] at ha
  obtain ⟨e, he⟩ : ∃ e : A →+* ℚ, e.comp (algebraMap R A) = MvPolynomial.eval a :=
    ⟨_, IsLocalization.Away.lift_comp d ha.1.isUnit⟩
  rw [← he] at ha irr
  refine ⟨e, fun i => ⟨ne_zero_of_dvd_ne_zero ha.2 (map_dvd e ?_), ?_⟩⟩
  · exact (Finset.dvd_prod_of_mem (γ · (algebraMap R A g)) (Finset.mem_univ i)).trans ⟨_, hc.symm⟩
  · rw [← map_map, ← map_map]
    exact (irreducible_map_iff_of_eq_smul (hQ i) (unit i) e).1 (irr i)

theorem exists_inversion (A : Type) [CommRing A] [Algebra (MvPolynomial (Fin n) ℚ) A]
    [IsLocalization.Away (∏ i, .X i : MvPolynomial (Fin n) ℚ) A] (s : Fin n → ℤˣ) :
    ∃ γ : A ≃+* A, ∀ (e : A →+* ℚ) i, e (γ (algebraMap (MvPolynomial (Fin n) ℚ) A (.X i))) =
      e (algebraMap (MvPolynomial (Fin n) ℚ) A (.X i)) ^ (s i : ℤ) := by
  let R := MvPolynomial (Fin n) ℚ
  choose u hu using fun i => IsLocalization.Away.isUnit_of_dvd (S := A) (∏ i, .X i : R)
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  let f : R →+* A := MvPolynomial.eval₂Hom ((algebraMap R A).comp MvPolynomial.C) fun i => ↑(u i ^ (s i : ℤ))
  have hf (i) : f (.X i) = ↑(u i ^ (s i : ℤ)) := MvPolynomial.eval₂Hom_X' ..
  obtain ⟨γ, hγ⟩ : ∃ γ : A →+* A, ∀ r, γ (algebraMap R A r) = f r :=
    ⟨_, IsLocalization.Away.lift_eq (∏ i, .X i : R) (g := f) (by
      rw [map_prod]
      exact IsUnit.prod_univ_iff.2 fun i => hf i ▸ Units.isUnit _)⟩
  have h (i) : Units.map γ.toMonoidHom (u i) = u i ^ (s i : ℤ) :=
    Units.ext ((congrArg γ (hu i)).trans ((hγ _).trans (hf i)))
  have inv : γ.comp γ = .id A := IsLocalization.ringHom_ext (.powers (∏ i, .X i : R)) <|
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
      have : Units.map γ.toMonoidHom (Units.map γ.toMonoidHom (u i)) = u i := by
        rw [h, map_zpow, h, ← zpow_mul, Int.units_coe_mul_self, zpow_one]
      simpa [hu] using congrArg Units.val this
  refine ⟨.ofRingHom γ γ inv inv, fun e i => (congrArg e ((hγ _).trans (hf i))).trans ?_⟩
  rw [← hu]
  exact map_zpow (e.toMonoidHom.comp (Units.coeHom A)) (u i) (s i)

theorem HilbertIrreducibility.integral (H : HilbertIrreducibility) (K : Type) [NormedField K] [CharZero K]
    {g : MvPolynomial (Fin n) ℚ} (hg : g ≠ 0) {P : (MvPolynomial (Fin n) ℚ)[X]} (monic : P.Monic)
    (hP : Irreducible P) :
    ∃ e : MvPolynomial (Fin n) ℚ →+* ℚ, (∀ i, ‖(e (.X i) : K)‖ ≤ 1) ∧ e g ≠ 0 ∧ Irreducible (P.map e) := by
  choose γ hγ using exists_inversion (n := n) (Localization.Away (∏ i, .X i : MvPolynomial (Fin n) ℚ))
  obtain ⟨e, he⟩ := H.away (d := ∏ i, .X i)
    (Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i) hg γ monic hP
  have (q : ℚ) : ∃ s : ℤˣ, ‖((q ^ (s : ℤ) : ℚ) : K)‖ ≤ 1 := (le_total ‖(q : K)‖ 1).elim
    (fun h => ⟨1, by simpa⟩) fun h => ⟨-1, by simpa using inv_le_one_of_one_le₀ h⟩
  choose s hs using fun i => this (e (algebraMap (MvPolynomial (Fin n) ℚ) _ (.X i)))
  simp only [← hγ] at hs
  exact ⟨e.comp ((γ s).toRingHom.comp (algebraMap _ _)), hs, he s⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Hilbert

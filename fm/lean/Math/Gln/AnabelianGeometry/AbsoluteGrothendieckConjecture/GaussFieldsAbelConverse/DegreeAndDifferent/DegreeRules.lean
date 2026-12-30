import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.MonicProductsKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.ReesIntegrality

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFieldAbelConverse Polynomial

variable {k : Type} [Field k] {g : ℕ} {L : Type} [Field L]

theorem hasDegreeAtMost_mono (φ : MvPolynomial (Fin g) k →+* L) (d e : ℕ) (z : L) (hde : d ≤ e)
    (h : HasDegreeAtMost φ d z) : HasDegreeAtMost φ e z := by
  obtain ⟨χ, ⟨hmo, hdeg⟩, hev⟩ := h
  exact ⟨χ, ⟨hmo, fun j i => (hdeg j i).trans (Nat.mul_le_mul_left _ hde)⟩, hev⟩

theorem hasDegreeAtMost_map_of_degLe (φ : MvPolynomial (Fin g) k →+* L) (d : ℕ) (P : MvPolynomial (Fin g) k)
    (hP : DegLe d P) : HasDegreeAtMost φ d (φ P) := by
  refine ⟨X - C P, ⟨monic_X_sub_C P, fun j i => ?_⟩, ?_⟩
  · rw [natDegree_X_sub_C]
    rcases j with _ | _ | j
    · simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, MvPolynomial.degreeOf_neg,
        Nat.sub_zero, one_mul]
      exact hP i
    · simp
    · simp [coeff_X]
  · simp

theorem degLe_of_hasDegreeAtMost_map (φ : MvPolynomial (Fin g) k →+* L) (hφ : Function.Injective φ) (d : ℕ)
    (P : MvPolynomial (Fin g) k) (h : HasDegreeAtMost φ d (φ P)) : DegLe d P := by
  obtain ⟨χ', hW, hev⟩ := h
  have hroot : χ'.IsRoot P := by
    rw [eval₂_at_apply] at hev
    exact hφ (by rw [hev, map_zero])
  have hfac := mul_divByMonic_eq_iff_isRoot.2 hroot
  rw [← hfac] at hW
  have hq : (χ' /ₘ (X - C P)).Monic := (monic_X_sub_C P).of_mul_monic_left hW.1
  have hk := degreeRule_key (monic_X_sub_C P) hq hW
  intro i
  have h0 := hk.2 0 i
  simpa [natDegree_X_sub_C] using h0

theorem exists_hasDegreeAtMost_of_monic (φ : MvPolynomial (Fin g) k →+* L) (z : L)
    (χ : Polynomial (MvPolynomial (Fin g) k)) (hχ : χ.Monic) (hev : χ.eval₂ φ z = 0) :
    ∃ c : ℕ, HasDegreeAtMost φ c z := by
  refine ⟨∑ j ∈ Finset.range χ.natDegree, ∑ i, (χ.coeff j).degreeOf i, χ,
    ⟨hχ, fun j i => ?_⟩, hev⟩
  rcases lt_trichotomy j χ.natDegree with hj | hj | hj
  · calc (χ.coeff j).degreeOf i ≤ ∑ i, (χ.coeff j).degreeOf i :=
          Finset.single_le_sum (f := fun i => (χ.coeff j).degreeOf i)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ ∑ j ∈ Finset.range χ.natDegree, ∑ i, (χ.coeff j).degreeOf i :=
          Finset.single_le_sum (f := fun j => ∑ i, (χ.coeff j).degreeOf i)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  · rw [hj, hχ.coeff_natDegree, MvPolynomial.degreeOf_one]; exact Nat.zero_le _
  · rw [coeff_eq_zero_of_natDegree_lt hj, MvPolynomial.degreeOf_zero]; exact Nat.zero_le _

theorem isMonicWeightedDegreeLe_of_minimal (φ : MvPolynomial (Fin g) k →+* L) (d : ℕ) (z : L)
    (χ : Polynomial (MvPolynomial (Fin g) k)) (h : HasDegreeAtMost φ d z) (hχ : χ.Monic)
    (hev : χ.eval₂ φ z = 0)
    (hmin : ∀ q : Polynomial (MvPolynomial (Fin g) k), q ≠ 0 → q.eval₂ φ z = 0 →
      χ.natDegree ≤ q.natDegree) : IsMonicWeightedDegreeLe d χ := by
  obtain ⟨χ', hW, hev'⟩ := h
  have hdiv := modByMonic_add_div χ' χ
  have hr : χ' %ₘ χ = 0 := by
    by_contra hne
    have h1 : (χ' %ₘ χ).eval₂ φ z = 0 := by
      have := congrArg (eval₂ φ z) hdiv
      rw [eval₂_add, eval₂_mul, hev, zero_mul, add_zero, hev'] at this
      exact this
    have h2 := hmin _ hne h1
    have h3 := natDegree_lt_natDegree hne (degree_modByMonic_lt χ' hχ)
    omega
  rw [hr, zero_add] at hdiv
  rw [← hdiv] at hW
  exact degreeRule_key hχ (hχ.of_mul_monic_left hW.1) hW

theorem weightedDegreeRules_holds : WeightedDegreeRules := by
  intro k L _ _ g φ hφ
  exact ⟨fun d z z' => hasDegreeAtMost_add φ d z z', fun d e z z' => hasDegreeAtMost_mul φ d e z z',
    fun d P => ⟨degLe_of_hasDegreeAtMost_map φ hφ d P, hasDegreeAtMost_map_of_degLe φ d P⟩, fun d e z => hasDegreeAtMost_mono φ d e z,
    fun z χ => exists_hasDegreeAtMost_of_monic φ z χ, fun d z χ => isMonicWeightedDegreeLe_of_minimal φ d z χ⟩

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end

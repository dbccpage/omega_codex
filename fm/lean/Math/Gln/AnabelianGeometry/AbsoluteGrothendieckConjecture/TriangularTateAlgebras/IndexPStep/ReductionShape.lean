import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.PrincipalUnitNorms
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {g : ℕ}

theorem st_normυ [CharZero K] {p : ℕ} [Fact p.Prime] {β : K} (hβp : ‖(p : K)‖ ≤ ‖β‖ ^ (p - 1)) :
    ‖(p : K) / β ^ (p - 1)‖ ≤ 1 := by
  have pp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h1 : 0 < ‖(p : K)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 pp)
  rw [norm_div, norm_pow]
  exact div_le_one_of_le₀ hβp (by positivity)

theorem exists_isRed_triangular_shape [CharZero K] {p : ℕ} [Fact p.Prime] (r : Red p K) (hC : CharPPolynomialMapStep p)
    {Z : Fin g → MvPowerSeries (Fin g) K} {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K}
    (hZ : Coord Z) (hL : Law Z F) (hT : Tri F) {f : MvPowerSeries (Fin g) K} (hf : IsInUnitTateAlgebra f)
    (hf1 : gn f = 1) (hbad : ∀ I : Fin g →₀ ℕ, (∀ i : Fin g, p ∣ I i) → ‖coeff I f‖ < 1)
    {η : MvPowerSeries (Fin g ⊕ Fin g) K} (hη : IsInUnitTateAlgebra η) (hη1 : gn η ≤ 1) {β : K}
    (hβp : ‖(p : K)‖ ≤ ‖β‖ ^ (p - 1))
    (hgn : gn (subst F f - inL f - inR f - (η ^ p + C ((p : K) / β ^ (p - 1)) * η)) < 1) :
    ∃ (fb : MvPolynomial (Fin g) r.k) (Fb : Fin g → MvPolynomial (Fin g ⊕ Fin g) r.k)
      (ηb : MvPolynomial (Fin g ⊕ Fin g) r.k) (j : Fin g) (κ : r.k) (φ : MvPolynomial (Fin g) r.k),
      IsRed r f fb ∧ (∀ i, IsRed r (F i) (Fb i)) ∧ IsRed r η ηb ∧ IsTriangularPolyLaw Fb ∧ κ ≠ 0 ∧
      fb = MvPolynomial.C κ * MvPolynomial.X j + φ ∧
      φ ∈ MvPolynomial.supported r.k {l : Fin g | l < j} ∧
      ηb ∈ MvPolynomial.supported r.k (lowerDoubledVariables j) := by
  have h0 : ∀ i, constantCoeff (F i) = 0 := fun i => (hT i).2.2.1
  obtain ⟨fb, hfb⟩ := exists_isRed r hf ((hasIntegralCoeffs_iff_gaussNorm_le_one hf).2 hf1.le)
  choose Fb hFb using fun i => exists_isRed r (hT i).1 (hT i).2.1
  obtain ⟨ηb, hηb⟩ := exists_isRed r hη ((hasIntegralCoeffs_iff_gaussNorm_le_one hη).2 hη1)
  have hR : IsRed r (η ^ p + C ((p : K) / β ^ (p - 1)) * η)
      (ηb ^ p + MvPolynomial.C (r.res ((p : K) / β ^ (p - 1))) * ηb) :=
    (hηb.pow p).add ((isRed_C (st_normυ hβp)).mul hηb)
  have hL3 : IsRed r (subst F f - inL f - inR f) (MvPolynomial.bind₁ Fb fb -
      MvPolynomial.rename Sum.inl fb - MvPolynomial.rename Sum.inr fb) :=
    ((IsRed.subst h0 hFb hfb).sub (isRed_inL_rename hfb)).sub (st_inR_red hfb)
  have heq := hL3.unique (hR.of_gaussNorm_sub_lt_one hL3.1 hgn)
  have hTP : IsTriangularPolyLaw Fb := (tri_iff hFb h0).1 hT
  have hunit : ∀ i : Fin g, MvPolynomial.bind₁
      (Sum.elim (fun l : Fin g => (MvPolynomial.X l : MvPolynomial (Fin g) r.k))
        (fun _ : Fin g => 0)) (Fb i) = MvPolynomial.X i := by
    intro i
    have h := IsRed.subst (a := Sum.elim (fun l : Fin g => (X l : MvPowerSeries (Fin g) K))
      (fun _ : Fin g => 0)) (A := Sum.elim (fun l : Fin g => (MvPolynomial.X l :
        MvPolynomial (Fin g) r.k)) (fun _ : Fin g => 0))
      (by rintro (l | l) <;> simp) (by rintro (l | l); exact isRed_X l; exact isRed_zero) (hFb i)
    rw [law_unit hZ h0 hL i] at h
    exact h.unique (isRed_X i)
  have hne : fb ≠ 0 := by
    obtain ⟨I, hI⟩ := gaussNorm_attained hf
    intro h
    have h2 := hfb.2.2 I
    rw [h, CompatibilityTheory.MvPolynomial.coeff_zero] at h2
    have h3 := (r.res_eq_zero _ (hfb.2.1 I)).1 h2
    rw [hI, hf1] at h3
    exact lt_irrefl _ h3
  have hbad' : ∀ I : Fin g →₀ ℕ, (∀ i : Fin g, p ∣ I i) → MvPolynomial.coeff I fb = 0 := by
    intro I hI
    rw [← hfb.2.2 I]
    exact (r.res_eq_zero _ (hfb.2.1 I)).2 (hbad I hI)
  obtain ⟨j, κ, φ, h1, h2, h3, h4⟩ := hC r.k g Fb fb ηb _ hTP hunit hne hbad' heq
  exact ⟨fb, Fb, ηb, j, κ, φ, hfb, hFb, hηb, hTP, h1, h2, h3, h4⟩

end

end AbsoluteGrothendieck.UltrametricPolydiscs

import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Main
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RiemannRochBoundFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

theorem deg_poleDivisor_ne_one_of_genus_pos {k F : Type} [Field k] [Field F] [Algebra k F] (hR : RiemannRochLargeDegreeFbar)
    [IsAlgClosed k] (hk : IsAlgebraicOverFiniteField k) (hF : IsFunField k F) {g : ℤ}
    (hg : IsGenus k F g) (hg1 : 1 ≤ g) {f : F} (hft : Transcendental k f) {D : HDiv k F}
    (hD : IsDivOf k F f D) (h1 : (DivisorPolePart₂ D).deg = 1) : False := by
  set r : ℕ := (2 * g).toNat with hr
  have hfd : FiniteDimensional k (LSp (r • DivisorPolePart₂ D)) := (hg.1 _).1
  have hcard := card_le_finrank_of_linearIndependent_mem ((linearIndependent_pow_of_transcendental₅ hft).comp (fun i : Fin (r + 1) => (i : ℕ))
    Fin.val_injective) (S := LSp (r • DivisorPolePart₂ D))
    (fun i => mem_lSp_of_inL (inL_nsmul_poleDivisor_pow hD (Nat.lt_succ_iff.1 i.2)))
  have hRR := hR k F hk hF g hg (r • DivisorPolePart₂ D) (by rw [hDiv_deg_nsmul₂, h1]; omega)
  rw [hDiv_deg_nsmul₂, h1] at hRR
  simp only [Fintype.card_fin] at hcard
  omega

theorem degreeTwoFunctionOfPencil_fbar (q : ℕ) (hU : UniformizersExist.{0}) (hP : PoleDegreeEqFieldDegree.{0}) (hR : RiemannRochLargeDegreeFbar) :
    DegreeTwoFunctionOfPencil.{0} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 D hD0 hDd hl
  have hkb : IsAlgebraicOverFiniteField k := isAlgebraicOverFiniteField_of_pow_eq_self q hq hk
  obtain ⟨f, hfL, hfc⟩ := exists_inL_not_mem_range_of_two_le_finrank hl
  have hft : Transcendental k f := fun ha => hfc (hF.2.2 f ha)
  obtain ⟨⟨Df, hDf⟩, hf2⟩ := hP k F hF f hft
  obtain ⟨hfin, hdeg⟩ := hf2 Df hDf
  refine ⟨f, ?_⟩
  have hPD : ∀ V, DivisorPolePart₂ Df V ≤ D V := fun V => by
    obtain ⟨t, ht⟩ := hU k F hF V
    have h1 := le_of_inL hDf hfL V t ht
    rw [poleDivisor_apply₃]
    exact max_le (by linarith) (hD0 V)
  have hle := hDiv_deg_mono hPD
  have hpos : 0 < Module.finrank (IntermediateField.adjoin k {f}) F := Module.finrank_pos
  have hne1 : Module.finrank (IntermediateField.adjoin k {f}) F ≠ 1 := fun h1 =>
    deg_poleDivisor_ne_one_of_genus_pos hR hkb hF hg (by omega) hft hDf (by rw [← hdeg, h1]; rfl)
  omega

theorem hyperellipticSubfieldStable_fbar (q : ℕ) (hP : PoleDegreeEqFieldDegree.{0}) (hR : RiemannRochLargeDegreeFbar) :
    HyperellipticSubfieldStable.{0} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 x hx τ hτk
  have hkb : IsAlgebraicOverFiniteField k := isAlgebraicOverFiniteField_of_pow_eq_self q hq hk
  let e : F ≃ₐ[k] F := AlgEquiv.ofRingEquiv (f := τ.σ) hτk
  have hex : e x = τ.σ x := rfl
  have hmap : (IntermediateField.adjoin k {x}).map e.toAlgHom =
      IntermediateField.adjoin k {τ.σ x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  suffices hK : τ.σ x ∈ IntermediateField.adjoin k {x} by
    intro y hy
    have hle : IntermediateField.adjoin k {τ.σ x} ≤ IntermediateField.adjoin k {x} :=
      IntermediateField.adjoin_simple_le_iff.2 hK
    apply hle
    rw [← hmap]
    exact (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  by_contra hnot
  have hx' : Module.finrank (IntermediateField.adjoin k {τ.σ x}) F = 2 := by
    rw [← hex, ← finrank_adjoin_eq_finrank_adjoin_map e x]; exact hx
  have htx := transcendental_of_finrank_adjoin_ne_zero hF (x := x) (by omega)
  have hty := transcendental_of_finrank_adjoin_ne_zero hF (x := τ.σ x) (by omega)
  obtain ⟨⟨Dx, hDx⟩, hx2⟩ := hP k F hF x htx
  obtain ⟨⟨Dy, hDy⟩, hy2⟩ := hP k F hF (τ.σ x) hty
  have hPx : (DivisorPolePart₂ Dx).deg = 2 := by have := (hx2 Dx hDx).2; omega
  have hPy : (DivisorPolePart₂ Dy).deg = 2 := by have := (hy2 Dy hDy).2; omega
  set r : ℕ := g.toNat with hr
  set E : HDiv k F := r • DivisorPolePart₂ Dx + DivisorPolePart₂ Dy with hE
  have hEdeg : E.deg = 2 * r + 2 := by
    rw [hE, deg_add_hDiv, hDiv_deg_nsmul₂, hPx, hPy]; ring
  have hfd : FiniteDimensional k (LSp E) := (hg.1 E).1
  have hcard := card_le_finrank_of_linearIndependent_mem (linearIndependent_pow_sum_elim_pow_mul htx hnot (r + 1)) (S := LSp E) (by
    rintro (i | i)
    · refine mem_lSp_of_inL (inL_of_isDivOf_of_neg_le₃ (isDivOf_pow_nsmul₁₁ hDx i) fun V => ?_)
      simp only [hE, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
      have h1 := pole_ge Dx V
      have h2 := poleDivisor_nonneg₂ Dx V
      have h4 := poleDivisor_nonneg₂ Dy V
      have h3 : ((i : ℕ) : ℤ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) (i : ℕ)) (by linarith : 0 ≤ Dx V + DivisorPolePart₂ Dx V),
        mul_nonneg (by linarith : (0 : ℤ) ≤ r - (i : ℕ)) h2]
    · exact mem_lSp_of_inL (inL_pow_mul hDx hDy (Nat.lt_succ_iff.1 i.2)))
  have hRR := hR k F hkb hF g hg E (by rw [hEdeg]; omega)
  rw [hEdeg] at hRR
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega


theorem not_hyperelliptic_of_free_aut_fbar (q : ℕ) (hU : UniformizersExist.{0}) (hP : PoleDegreeEqFieldDegree.{0}) (hR : RiemannRochLargeDegreeFbar)
    (hM : MobiusFixesPlace.{0}) (hB : QuadraticPlaceFibreLeTwo.{0}) : NonhyperellipticOfFreeAut.{0} q :=
  not_hyperelliptic_of_stable_of_fixesPlace q (degreeTwoFunctionOfPencil_fbar q hU hP hR) (hyperellipticSubfieldStable_fbar q hP hR) (hyperellipticOddPrimeAutFixesPlace_of_mobius q hM hB)

end O
end PadicSections

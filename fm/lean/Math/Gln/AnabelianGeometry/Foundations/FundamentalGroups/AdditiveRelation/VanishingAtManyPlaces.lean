import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Constants
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.FiniteNonunitPlaces

noncomputable section

namespace PadicSections
namespace G

open B

namespace GeometricFixedMaximalIdeal

theorem vlt {L : Type} [Field L] (A : ValuationSubring L) {x : L} (hx : x ≠ 0) :
    A.valuation x < 1 ↔ x ∈ A ∧ x⁻¹ ∉ A := by
  constructor
  · intro h
    refine ⟨(A.valuation_le_one_iff x).1 h.le, fun h' => ?_⟩
    have h2 := (A.valuation_le_one_iff _).2 h'
    have h3 : A.valuation (x * x⁻¹) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_lt_of_le h h2
    rw [mul_inv_cancel₀ hx, map_one] at h3
    exact lt_irrefl _ h3
  · rintro ⟨h1, h2⟩
    refine lt_of_le_of_ne ((A.valuation_le_one_iff x).2 h1) fun h => h2 ((A.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀, h, inv_one]

end GeometricFixedMaximalIdeal

end G
end PadicSections

namespace PadicSections
namespace G
namespace GeometricFixedMaximalIdeal

theorem kMem {F K' : Type} [Field F] [Finite F] [Field K'] [Algebra F K'] {p : ℕ} (hp : p.Prime)
    {x : HE.Cl K'} (hx : x ∈ HE.kSet (K := K') p) : x ∈ ConstantFieldCompositum₃ F K' := by
  obtain ⟨n, hn, hxn⟩ := hx
  have hint : IsIntegral F x := by
    refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X, Polynomial.monic_X_pow_sub ?_, ?_⟩
    · rw [Polynomial.degree_X]
      exact_mod_cast Nat.one_lt_pow (by omega) hp.one_lt
    · simp [Polynomial.eval₂_sub, hxn]
  exact glCst_le F K' (mem_closureConstantSubfield_of_isIntegral hint)

theorem powMem {F K' : Type} [Field F] [Finite F] [Field K'] [Algebra F K'] {p : ℕ} (hp : p.Prime)
    {d : HE.Cl K'} (hd : d ≠ 0) (hfix : ∀ g ∈ HE.barPart (K := K') p ⊤, g d = d) :
    ∃ (e : ConstantFieldCompositum₃ F K') (n : ℕ), 0 < n ∧ e ≠ 0 ∧ (e : HE.Cl K') = (-d) ^ n := by
  set E := ConstantFieldCompositum₃ F K'
  have hint : IsIntegral E d :=
    (Algebra.IsIntegral.isIntegral (R := K') d).tower_top
  set q := minpoly E d
  have hroots : ∀ r ∈ (q.map (algebraMap E (HE.Cl K'))).roots, r = d := by
    intro r hr
    rw [Polynomial.mem_roots (Polynomial.map_monic_ne_zero (minpoly.monic hint)),
      Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hr
    have hq : q = minpoly E r :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr (minpoly.monic hint)
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := E) (E := HE.Cl K')).1 hq.symm
    have hg : σ.restrictScalars K' ∈ HE.barPart (K := K') p ⊤ := by
      refine ⟨Subgroup.mem_top _, fun x hx => ?_⟩
      have := σ.commutes (⟨x, kMem hp hx⟩ : E)
      exact this
    have := hfix _ hg
    rw [← hσ]
    show σ d = d
    exact this
  set P := q.map (algebraMap E (HE.Cl K'))
  have hPm : P.Monic := (minpoly.monic hint).map _
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hrep : P.roots = Multiset.replicate (Multiset.card P.roots) d :=
    Multiset.eq_replicate_of_mem hroots
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm hcard
  rw [hrep, Multiset.map_replicate, Multiset.prod_replicate] at hprod
  have hdeg : 0 < P.natDegree := by
    rw [Polynomial.natDegree_map]; exact minpoly.natDegree_pos hint
  have h2 : ((Polynomial.X - Polynomial.C d) ^ Multiset.card P.roots).coeff 0 =
      (-d) ^ Multiset.card P.roots := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp
  have h1 : (algebraMap E (HE.Cl K')) (q.coeff 0) = (-d) ^ Multiset.card P.roots := by
    rw [← h2, hprod]; exact (Polynomial.coeff_map _ _).symm
  refine ⟨q.coeff 0, Multiset.card P.roots, hcard ▸ hdeg, ?_, h1⟩
  intro h0
  rw [h0, map_zero] at h1
  exact hd (neg_eq_zero.1 ((pow_eq_zero_iff (hcard ▸ hdeg).ne').1 h1.symm))

end GeometricFixedMaximalIdeal
end G
end PadicSections

namespace PadicSections
namespace G

theorem zeroOfInfinitelyManyZeros_holds : ZeroOfInfinitelyManyZeros := by
  intro p _ F K' _ _ _ _ _ hK d hfix hinf
  by_contra hd
  have hp : p.Prime := Fact.out
  obtain ⟨e, n, hn, he0, he⟩ := GeometricFixedMaximalIdeal.powMem (F := F) hp hd hfix
  letI := constantExtensionAlgebra F K'
  haveI : IsAlgClosed (closureConstantSubfield F K') := isAlgClosed_closureConstantSubfield F K'
  have hE := constantExtension_isFunField F K' hK
  have hfin := finite_places_valuation_lt_one hE he0
  apply hinf
  refine (hfin.image (fun P => P.1.comap (algebraMap K' (ConstantFieldCompositum₃ F K')))).subset ?_
  rintro v ⟨s, hs, hsv, hsd⟩
  have hd0 : (e : HE.Cl K') ≠ 0 := fun h => he0 (Subtype.ext h)
  have hse : s.valuation (e : HE.Cl K') < 1 := by
    rw [he, map_pow, Valuation.map_neg]; exact pow_lt_one₀ zero_le' hsd hn.ne'
  obtain ⟨hm1, hm2⟩ := (GeometricFixedMaximalIdeal.vlt s hd0).1 hse
  set W := s.comap (algebraMap (ConstantFieldCompositum₃ F K') (HE.Cl K')) with hW
  have hWe : W.valuation e < 1 :=
    (GeometricFixedMaximalIdeal.vlt W he0).2 ⟨hm1, by rw [ValuationSubring.mem_comap, map_inv₀]; exact hm2⟩
  have hWtop : W ≠ ⊤ := by
    intro h
    exact ((GeometricFixedMaximalIdeal.vlt W he0).1 hWe).2 (by rw [h]; exact ValuationSubring.mem_top _)
  refine ⟨⟨W, fun c => constantInConstExt_mem_valuationSubring W c, hWtop⟩, hWe, ?_⟩
  rw [← hsv]
  ext x
  rfl

end G
end PadicSections

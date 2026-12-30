import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.Eigenvector
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.ConstantValue
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.RootOfUnity
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Lemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial GrdNineDGlue

namespace LayerReductionTrivialInertia

theorem lt_comap {F T : Type} [Field F] [Field T] (f : F →+* T) (W : ValuationSubring T) (x : F)
    (h : W.valuation (f x) < 1) : (W.comap f).valuation x < 1 := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_lt_one
  refine lt_of_inv_not_mem ?_
  intro hi
  have hi' : f x⁻¹ ∈ W := hi
  rw [map_inv₀] at hi'
  exact inv_not_mem_of_lt ((_root_.map_ne_zero f).2 hx) h hi'

theorem not_alg {k₁ T : Type} [Field k₁] [Field T] [Algebra k₁ T] [IsAlgClosed k₁]
    (O : ValuationSubring k₁) (W : ValuationSubring T) (hWc : W.comap (algebraMap k₁ T) = O)
    {z : T} (hzW : z ∈ W) (hzc : ∀ c ∈ O, W.valuation (z - algebraMap k₁ T c) = 1) :
    Transcendental k₁ z := by
  intro ha
  have hi : IsIntegral k₁ z := ha.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k₁ (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k₁ z hd
  have hcO : c ∈ O := by
    rw [← hWc]; show algebraMap k₁ T c ∈ W; rw [hc]; exact hzW
  have := hzc c hcO
  rw [hc, sub_self, map_zero] at this
  exact zero_ne_one this

end LayerReductionTrivialInertia

open LayerReductionTrivialInertia in
theorem grdOne2K1_of (hDep : FunctionFieldTwoElementsDependent) : InertiaTrivialOverReduction := by
  intro _ p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ _ S hC _ O _ _ W hWO N _ hred σ _ hσI
  classical
  obtain ⟨hff, -, -, -, -, hAalg⟩ := hC
  by_contra hσ1
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra h
    push Not at h
    exact hσ1 (AlgEquiv.ext h)
  obtain ⟨b, hb⟩ := exists_l_pow_fixes_finset_tower k₁ L A l (Set.range S) {x}
  have hσm : (σ ^ (l ^ b)) x = x := hb σ x (Finset.mem_singleton_self x)
  have hpl' : ¬ p ∣ l ^ b := fun h =>
    hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h))
  have hl0 : ((l ^ b : ℕ) : k₁) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k₁ p]; exact hpl'
  have : NeZero ((l ^ b : ℕ) : k₁) := ⟨hl0⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k₁ (l ^ b)
  have hζL : IsPrimitiveRoot (algebraMap k₁ L ζ₀) (l ^ b) :=
    hζ₀.map_of_injective (algebraMap k₁ L).injective
  have hmL : ((l ^ b : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap k₁ L)]; exact (_root_.map_ne_zero _).2 hl0
  obtain ⟨ζ, y, hy0, hζ1, hζm, hσy⟩ :=
    grdOneK1Eig_holds L (twT k₁ L A l (Set.range S)) (l ^ b) _ hζL hmL σ x hσm hx
  have hζa : IsAlgebraic k₁ ζ :=
    ⟨X ^ (l ^ b) - C 1, X_pow_sub_C_ne_zero (pow_pos hl.pos b) 1, by simp [hζm]⟩
  obtain ⟨c, hc⟩ := hff.2.2 ζ hζa
  have hcm : c ^ (l ^ b) = 1 := (algebraMap k₁ L).injective (by rw [map_pow, hc, hζm, map_one])
  have hc1 : c ≠ 1 := fun h => hζ1 (by rw [← hc, h, map_one])
  have hroot := grdOneK1Root_holds k₁ p hp inferInstance O (l ^ b) c hcm hc1 hpl'
  letI : Algebra k₁ (twT k₁ L A l (Set.range S)) := ((algebraMap L (twT k₁ L A l (Set.range S))).comp (algebraMap k₁ L)).toAlgebra
  have : IsScalarTower k₁ L (twT k₁ L A l (Set.range S)) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hWc : W.comap (algebraMap k₁ (twT k₁ L A l (Set.range S))) = O := by
    ext c
    exact hWO c
  have hmemW : ∀ c ∈ O, algebraMap k₁ (twT k₁ L A l (Set.range S)) c ∈ W := fun c hc => (hWO c).2 hc
  obtain ⟨h, hns⟩ := hred
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨r, hr⟩ := hns
  obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective r
  set z : (twT k₁ L A l (Set.range S)) := N.val (w : N) with hzdef
  have hzW : z ∈ W := w.2
  have hzc : ∀ c ∈ O, W.valuation (z - algebraMap k₁ (twT k₁ L A l (Set.range S)) c) = 1 := by
    intro c hcO
    have hle := (W.valuation_le_one_iff _).2 (sub_mem hzW (hmemW c hcO))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      apply hr (IsLocalRing.residue O ⟨c, hcO⟩)
      haveI := grdOneLoc_isLocalHom (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) h
      show IsLocalRing.ResidueField.map (grdOneLoc _ O _ h) (IsLocalRing.residue O ⟨c, hcO⟩) = _
      rw [IsLocalRing.ResidueField.map_residue, ← sub_eq_zero, ← map_sub,
        IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      apply lt_comap
      show W.valuation (algebraMap k₁ (twT k₁ L A l (Set.range S)) c - z) < 1
      rw [Valuation.map_sub_swap]
      exact hlt
    · exact heq
  have hztr := not_alg O W hWc hzW hzc
  have halgT : Algebra.IsAlgebraic L (twT k₁ L A l (Set.range S)) :=
    ⟨fun t => IntermediateField.isAlgebraic_iff.2 (hAalg.isAlgebraic _)⟩
  obtain ⟨Q, hQ, hQy⟩ := hDep k₁ L (twT k₁ L A l (Set.range S)) hff halgT z y hztr
  obtain ⟨a, hav⟩ := grdOneK1Val_holds k₁ (twT k₁ L A l (Set.range S)) inferInstance O W z y hWc hzW hzc hy0 Q hQ hQy
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hav
    exact hy0 ((Valuation.zero_iff _).1 hav)
  set u := y * algebraMap k₁ (twT k₁ L A l (Set.range S)) a⁻¹ with hu
  have hu1 : W.valuation u = 1 := by
    rw [hu, map_mul, hav, ← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  have huW : u ∈ W := (W.valuation_le_one_iff u).1 hu1.le
  have hσu : σ u - u = algebraMap k₁ (twT k₁ L A l (Set.range S)) (c - 1) * u := by
    have h1 : σ (algebraMap k₁ (twT k₁ L A l (Set.range S)) a⁻¹) = algebraMap k₁ (twT k₁ L A l (Set.range S)) a⁻¹ := σ.commutes (algebraMap k₁ L a⁻¹)
    have h2 : algebraMap L (twT k₁ L A l (Set.range S)) ζ = algebraMap k₁ (twT k₁ L A l (Set.range S)) c := by rw [← hc]; rfl
    rw [hu, map_mul, h1, hσy, h2, map_sub, map_one]
    ring
  have hlt := hσI.2 u huW
  rw [hσu, map_mul, hu1, mul_one] at hlt
  have hcO : c - 1 ∈ O := (O.valuation_le_one_iff _).1 hroot.le
  have hc0 : c - 1 ≠ 0 := sub_ne_zero.2 hc1
  have hciO : (c - 1)⁻¹ ∈ O :=
    (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hroot, inv_one])
  have hv1 := val_one (hmemW _ hcO) (by rw [← map_inv₀]; exact hmemW _ hciO)
    ((_root_.map_ne_zero _).2 hc0)
  rw [hv1] at hlt
  exact lt_irrefl _ hlt

end G
end PadicSections

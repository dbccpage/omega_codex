import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.OverReduction
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.AlgebraicDependence

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial GrdNineDGlue LayerReductionTrivialInertia

theorem grdOne2GenResIn_holds : TrivialInertiaOverReduction := by
  intro k₁ E E' _ _ _ _ _ _ _ _ p l hp hl hpl hch hfd hgal hpg hff O hO W hW hred σ hσD hσI
  classical
  by_contra hσ1
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra h
    push Not at h
    exact hσ1 (AlgEquiv.ext h)
  obtain ⟨b, hb⟩ := hpg σ
  have hσm : (σ ^ (l ^ b)) x = x := by rw [hb]; rfl
  have hpl' : ¬ p ∣ l ^ b := fun h =>
    hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h))
  have hl0 : ((l ^ b : ℕ) : k₁) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k₁ p]; exact hpl'
  have : NeZero ((l ^ b : ℕ) : k₁) := ⟨hl0⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k₁ (l ^ b)
  have hζE : IsPrimitiveRoot (algebraMap k₁ E ζ₀) (l ^ b) :=
    hζ₀.map_of_injective (algebraMap k₁ E).injective
  have hmE : ((l ^ b : ℕ) : E) ≠ 0 := by
    rw [← map_natCast (algebraMap k₁ E)]; exact (_root_.map_ne_zero _).2 hl0
  obtain ⟨ζ, y, hy0, hζ1, hζm, hσy⟩ := grdOneK1Eig_holds E E' (l ^ b) _ hζE hmE σ x hσm hx
  have hζa : IsAlgebraic k₁ (algebraMap E E' ζ) :=
    ⟨X ^ (l ^ b) - C 1, X_pow_sub_C_ne_zero (pow_pos hl.pos b) 1, by
      rw [map_sub, map_pow, aeval_X, aeval_C, map_one, ← map_pow, hζm, map_one, sub_self]⟩
  obtain ⟨c, hc⟩ := hff.2.2 _ hζa
  have hcm : c ^ (l ^ b) = 1 := (algebraMap k₁ E').injective (by
    rw [map_pow, hc, ← map_pow, hζm, map_one, map_one])
  have hc1 : c ≠ 1 := fun h => hζ1 ((algebraMap E E').injective (by rw [← hc, h, map_one, map_one]))
  have hroot := grdOneK1Root_holds k₁ p hp inferInstance O (l ^ b) c hcm hc1 hpl'
  have hWc : W.comap (algebraMap k₁ E') = O := by
    ext c
    exact hW c
  have hmemW : ∀ c ∈ O, algebraMap k₁ E' c ∈ W := fun c hc => (hW c).2 hc
  simp only [Function.Surjective, not_forall, not_exists] at hred
  obtain ⟨r, hr⟩ := hred
  obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective r
  have hzW : (w : E') ∈ W := w.2
  have hzc : ∀ c ∈ O, W.valuation ((w : E') - algebraMap k₁ E' c) = 1 := by
    intro c hcO
    have hle := (W.valuation_le_one_iff _).2 (sub_mem hzW (hmemW c hcO))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      apply hr (IsLocalRing.residue O ⟨c, hcO⟩)
      haveI := grdOneLoc_isLocalHom (algebraMap k₁ E') O W hW
      show IsLocalRing.ResidueField.map (grdOneLoc _ O _ hW) (IsLocalRing.residue O ⟨c, hcO⟩) = _
      rw [IsLocalRing.ResidueField.map_residue, ← sub_eq_zero, ← map_sub,
        IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      show W.valuation (algebraMap k₁ E' c - (w : E')) < 1
      rw [Valuation.map_sub_swap]
      exact hlt
    · exact heq
  have hztr := not_alg O W hWc hzW hzc
  have halgT : Algebra.IsAlgebraic E' E' := Algebra.IsAlgebraic.of_finite E' E'
  obtain ⟨Q, hQ, hQy⟩ := grdOneK1Dep_holds k₁ E' E' hff halgT (w : E') y hztr
  obtain ⟨a, hav⟩ := grdOneK1Val_holds k₁ E' inferInstance O W (w : E') y hWc hzW hzc hy0 Q hQ hQy
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hav
    exact hy0 ((Valuation.zero_iff _).1 hav)
  set u := y * algebraMap k₁ E' a⁻¹ with hu
  have hu1 : W.valuation u = 1 := by
    rw [hu, map_mul, hav, ← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  have huW : u ∈ W := (W.valuation_le_one_iff u).1 hu1.le
  have hσu : σ u - u = algebraMap k₁ E' (c - 1) * u := by
    have h1 : σ (algebraMap k₁ E' a⁻¹) = algebraMap k₁ E' a⁻¹ := by
      rw [IsScalarTower.algebraMap_apply k₁ E E']; exact σ.commutes _
    rw [hu, map_mul, h1, hσy, ← hc, map_sub, map_one]
    ring
  have hlt := hσI u huW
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

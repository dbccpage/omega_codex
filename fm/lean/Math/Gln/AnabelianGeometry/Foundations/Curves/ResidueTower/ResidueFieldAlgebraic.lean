import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerDefs

noncomputable section

namespace PadicSections
namespace G

open B

theorem residueField_isAlgebraic_of_isAlgebraic {K M : Type} [Field K] [Field M] [Algebra K M]
    [Algebra.IsAlgebraic K M] (W : ValuationSubring M) :
    letI := (grdOneResHom (algebraMap K M) (W.comap (algebraMap K M)) W (fun _ => Iff.rfl)).toAlgebra
    Algebra.IsAlgebraic (IsLocalRing.ResidueField (W.comap (algebraMap K M)))
      (IsLocalRing.ResidueField W) := by
  classical
  set f := algebraMap K M
  letI := (grdOneResHom f (W.comap f) W (fun _ => Iff.rfl)).toAlgebra
  refine ⟨fun z => ?_⟩
  obtain ⟨⟨y, hy⟩, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨q, hq0, hqy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) y
  rw [Polynomial.aeval_def] at hqy
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image q.support
    (fun i => W.valuation (f (q.coeff i))) (Polynomial.support_nonempty.2 hq0)
  have hb : q.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
  have hvb : W.valuation (f (q.coeff j)) ≠ 0 := by simp [hb]
  have hrc : ∀ i, (q * Polynomial.C (q.coeff j)⁻¹).coeff i = q.coeff i * (q.coeff j)⁻¹ :=
    fun i => Polynomial.coeff_mul_C _ _ _
  have hrW : ∀ i, f ((q * Polynomial.C (q.coeff j)⁻¹).coeff i) ∈ W := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff, hrc, map_mul, map_mul, map_inv₀, map_inv₀,
      ← div_eq_mul_inv]
    by_cases hi : i ∈ q.support
    · rw [div_le_one₀ (zero_lt_iff.2 hvb)]; exact hjmax i hi
    · rw [Polynomial.notMem_support_iff.1 hi]; simp
  have hrj : (q * Polynomial.C (q.coeff j)⁻¹).coeff j = 1 := by rw [hrc, mul_inv_cancel₀ hb]
  have hry : (q * Polynomial.C (q.coeff j)⁻¹).eval₂ f y = 0 := by
    rw [Polynomial.eval₂_mul, hqy, zero_mul]
  obtain ⟨R', hR'⟩ : (q * Polynomial.C (q.coeff j)⁻¹) ∈ Polynomial.lifts (W.comap f).subtype :=
    (Polynomial.lifts_iff_coeff_lifts _).2 (fun n => ⟨⟨_, hrW n⟩, rfl⟩)
  have hR'j : R'.coeff j = 1 := Subtype.ext (by
    have := congrArg (fun p => p.coeff j) hR'
    simpa [Polynomial.coeff_map, hrj] using this)
  have hrb0 : R'.map (IsLocalRing.residue (W.comap f)) ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff j) h
    simp [Polynomial.coeff_map, hR'j] at this
  let g : W.comap f →+* W := grdOneLoc f (W.comap f) W (fun _ => Iff.rfl)
  haveI : IsLocalHom g := grdOneLoc_isLocalHom f (W.comap f) W (fun _ => Iff.rfl)
  have hφ : (algebraMap (IsLocalRing.ResidueField (W.comap f)) (IsLocalRing.ResidueField W)).comp
      (IsLocalRing.residue (W.comap f)) = (IsLocalRing.residue W).comp g := by
    ext a; exact IsLocalRing.ResidueField.map_residue _ _
  have hev : R'.eval₂ g ⟨y, hy⟩ = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.hom_eval₂ R' g W.subtype ⟨y, hy⟩
    have h2 : W.subtype.comp g = f.comp (W.comap f).subtype := by ext; rfl
    rw [h2] at h1
    change W.subtype (R'.eval₂ g ⟨y, hy⟩) = 0
    rw [h1, ← Polynomial.eval₂_map]
    rw [show Polynomial.map (W.comap f).subtype R' = q * Polynomial.C (q.coeff j)⁻¹ from hR']
    exact hry
  refine ⟨_, hrb0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂, hev, map_zero]

end G
end PadicSections

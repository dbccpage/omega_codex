import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.HorizontalHomomorphisms
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.Statements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.GoodReductionProperties
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Conjugates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke
open Filter Topology Matrix ProP.Family ProP.Family.Varieties Homomorphisms
open ProP.Count (Mat)
open Motives.Subvarieties (intCast_mul intCast_smul)

variable {g : ℕ} {R : Type} [CommRing R] {ι : ℂ ≃+* ℂ_[2]} {X Ω Ω' : Mat g ℂ}

namespace NearbyHeckeTranslate

theorem mul_eq_smul_comm {P Q : Mat g ℤ} {n : ℤ} (hn : n ≠ 0) (h : P * Q = n • 1) : Q * P = n • 1 := by
  have hn : (n : ℚ) ≠ 0 := by simpa
  rw [← (Matrix.map_injective (Int.cast_injective (α := ℚ))).eq_iff, intCast_mul, intCast_smul,
    Matrix.map_one _ Int.cast_zero Int.cast_one, ← inv_smul_eq_iff₀ hn] at h ⊢
  rwa [← Matrix.smul_mul, mul_eq_one_comm, Matrix.mul_smul]

theorem eventually_commute (regular : TransportsAreRegular ι) (homs : HomsAreHorizontal ι) (hg : 0 < g)
    (hX : IsPeriodMatrix X) {u} (hu : IsHom X X u) : ∀ᶠ ε in 𝓝[>] 0, ∀ {Y ψ} {n : ℤ} (y : Transport ι ε X Y),
      IsHom X Y ψ → Odd n → rosati ψ * ψ = n • 1 →
      (∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → Commute ((y.tate l)⁻¹ * ψ.map Int.cast) (u.map Int.cast)) →
      Commute (y.deRham⁻¹ * ψ.map Int.cast) (u.map Int.cast) := by
  obtain ⟨δ, hδ, H⟩ := homs g g X X u hg hg hX hX hu
  filter_upwards [eventually_le hδ, eventually_isRegular regular hg hX] with ε hε reg Y ψ n y hψ odd hn h
  have n0 : n ≠ 0 := by rintro rfl; simp at odd
  have unit (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) := isUnit_det_of_left_inverse (weilPairing_rosati_mul_tate (reg y) hl)
  have key (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) :
      (ψ * u * rosati ψ).map Int.cast = (n : ℤ_[l]) • (y.tate l * u.map Int.cast * (y.tate l)⁻¹) := by
    have := congrArg (y.tate l * · * (rosati ψ).map Int.cast) (h l hl).eq
    simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ (unit l hl), ← intCast_mul,
      mul_eq_smul_comm n0 hn, intCast_smul] at this
    rw [mul_assoc, this]
    simp [mul_assoc]
  obtain ⟨v, hv⟩ : ∃ v, ψ * u * rosati ψ = n • v := exists_eq_smul odd fun l _ hl a ha => by
    rw [← Homomorphisms.map_intCast (PadicInt.toZModPow a), key l hl]
    ext
    simp [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd.2 ha)]
  have e : ψ * u = v * ψ := smul_right_injective _ n0 <| by
    beta_reduce
    rw [← Matrix.smul_mul n v, ← hv, mul_assoc _ _ ψ, hn, Matrix.mul_smul, mul_one]
  have T : y.deRham * u.map Int.cast = v.map Int.cast * y.deRham := by
    refine H Y Y (y.mono hε) (y.mono hε) v
      (isHom_of_smul n0 (hv ▸ isHom_mul (isHom_mul hψ hu) (isHom_rosati hX y.isPeriodMatrix hψ))) fun l _ hl => ?_
    have := key l hl
    rw [hv, intCast_smul, smul_right_inj (by simpa)] at this
    rw [this]
    exact (nonsing_inv_mul_cancel_right _ _ (unit l hl)).symm
  have hT := isUnit_det_of_left_inverse (rosati_mul_eq_one y.symplectic)
  refine ((isUnit_iff_isUnit_det _).2 hT).mul_left_cancel ?_
  rw [← mul_assoc _ (u.map _), T]
  simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ hT, ← intCast_mul, e]

theorem exists_finset_commute (S : Set (Mat g ℤ)) : ∃ F : Finset (Mat g ℤ), ↑F ⊆ S ∧ ∀ ρ : Mat g ℂ,
    (∀ u ∈ F, Commute ρ (u.map Int.cast)) → ∀ u ∈ S, Commute ρ (u.map Int.cast) := by
  obtain ⟨F, hF, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ) S).1 (IsNoetherian.noetherian _)
  refine ⟨F, hF, fun ρ h u hu => ?_⟩
  replace hu := e.le (Submodule.subset_span hu)
  induction hu using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => simp
  | add _ _ _ _ h k => rw [Matrix.map_add _ Int.cast_add]; exact h.add_right k
  | smul _ _ _ h => rw [intCast_smul]; exact h.smul_right _

theorem intertwines_tate {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime] {τ t t' φ φ'} (hl : l ≠ 2) (hl' : l' ≠ 2)
    (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (k : IsConjugate τ Ω Ω')
    (ht : IsTateMatrix (l := l) τ Ω Ω' t) (ht' : IsTateMatrix (l := l') τ Ω Ω' t') (hφ : IsHom Ω Ω φ)
    (e : Intertwines t t φ φ') : Intertwines t' t' φ φ' := by
  obtain ⟨χ, hχ⟩ := exists_isConjugateHom h h' h h' k k hφ
  obtain rfl : φ' = χ := Matrix.map_injective (Int.cast_injective (α := ℤ_[l])) <|
    (isUnit_of_isTateMatrix hl h h' ht).mul_right_cancel (e.symm.trans (hχ.tate hl h h' ht ht))
  exact hχ.tate hl' h h' ht' ht'

theorem intCast_prodMatrix (φ φ' : Mat (g + g) ℤ) :
    (prodMatrix φ φ').map (Int.cast : ℤ → R) = prodMatrix (φ.map Int.cast) (φ'.map Int.cast) :=
  prodMatrix_map _ _ (Int.castRingHom R)

theorem isHom_prodMatrix {φ φ'} (h : IsHom Ω Ω φ) (h' : IsHom Ω' Ω' φ') :
    IsHom (prod Ω Ω') (prod Ω Ω') (prodMatrix φ φ') := by
  let P := product Ω Ω'
  have e : prodMatrix φ φ' * P.inl = P.inl * φ := prodMatrix_mul_inl Ω Ω' φ φ'
  have e' : prodMatrix φ φ' * P.inr = P.inr * φ' := prodMatrix_mul_inr Ω Ω' φ φ'
  rw [← mul_one (prodMatrix φ φ'), ← P.total, mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, e']
  exact isHom_add (isHom_mul (isHom_mul P.isHom_inl h) P.isHom_fst)
    (isHom_mul (isHom_mul P.isHom_inr h') P.isHom_snd)

theorem rotation_mul_inl (Ω Ω' : Mat g ℂ) (c s : ℤ) :
    rotation g c s * (product Ω Ω').inl = c • (product Ω Ω').inl + s • (product Ω Ω').inr := by
  ext i j
  obtain ⟨i | i, rfl⟩ := (prodIndex g g).surjective i <;>
    simp [rotation, product, mul_apply, one_apply, ← diagonal_intCast, diagonal_apply]

theorem commute_rotation {t : Mat (g + g) R} {ρ c s φ φ'} (ht : IsUnit t) (e : Intertwines t t φ φ')
    (h : ρ * prodMatrix 1 t = prodMatrix 1 t * (rotation g c s).map (Int.cast : ℤ → R)) :
    Commute ρ ((prodMatrix φ φ').map (Int.cast : ℤ → R)) := by
  obtain ⟨t', ht'⟩ := ht.exists_right_inv
  have G : IsUnit (prodMatrix (1 : Mat (g + g) R) t) :=
    .of_mul_eq_one (prodMatrix 1 t') (by rw [prodMatrix_mul, ht', mul_one, prodMatrix_one])
  have k : SemiconjBy (prodMatrix 1 t) ((prodMatrix φ φ).map Int.cast) ((prodMatrix φ φ').map Int.cast) := by
    rw [SemiconjBy, intCast_prodMatrix, intCast_prodMatrix, prodMatrix_mul, prodMatrix_mul, e, mul_one, one_mul]
  have r : rotation g c s * prodMatrix φ φ = prodMatrix φ φ * rotation g c s := by
    simp [rotation, prodMatrix, fromBlocks_multiply, Int.cast_comm]
  refine G.mul_right_cancel ?_
  rw [← (SemiconjBy.mul_right h.symm k).eq, ← (k.mul_right h.symm).eq, ← intCast_mul, r, intCast_mul]

end NearbyHeckeTranslate

open NearbyHeckeTranslate in
theorem heckeTranslatesByRotationsExist_of_translates (regular : TransportsAreRegular ι) (products : ProductFacts ι)
    (conjugate : GoodReductionOfConjugate (ι : ℂ →+* ℂ_[2]))
    (composites : Two.Comparison.CompositesAreCrystalline ι) (translates : TranslatesReturn ι)
    (homs : HomsAreHorizontal ι) {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) : HeckeTranslatesByRotationsExist ι l (IsCrystalline ι) := by
  intro g Ω Ω' τ t hg ⟨h, _, good⟩ h' hτ k ht ε hε
  have hX := isPeriodMatrix_prod h h'
  have hgg : 0 < g + g := by omega
  obtain ⟨F, hF, span⟩ := exists_finset_commute
    {u | ∃ φ φ', IsHom Ω Ω φ ∧ IsHom Ω' Ω' φ' ∧ Intertwines t t φ φ' ∧ prodMatrix φ φ' = u}
  obtain ⟨ε₀, hε₀, crystalline⟩ := composites _ _ hgg hX
    (products.good h h' good ((conjugate g Ω Ω' τ h h' hτ.1 k).1 good))
  have E := (eventually_all_finset F).2 fun u hu => eventually_commute regular homs hgg hX (u := u) <| by
    obtain ⟨φ, φ', hφ, hφ', -, rfl⟩ := hF hu
    exact isHom_prodMatrix hφ hφ'
  obtain ⟨δ, hδ, le, le₀, reg, H⟩ := (eventually_mem_nhdsWithin.and <| (eventually_le hε).and <|
    (eventually_le hε₀).and <| (eventually_isRegular regular hgg hX).and E).exists
  obtain ⟨Y, y, ψ, c, s, hψ, hc, hs, odd, degree, tate⟩ := translates g Ω Ω' τ hg h good h' hτ k δ hδ
  have unit (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) := isUnit_det_of_left_inverse (weilPairing_rosati_mul_tate (reg y) hl)
  have commute := span _ fun u hu => H u hu y hψ odd (rosati_mul_eq_smul.2 degree) fun l' _ hl' => by
    obtain ⟨φ, φ', hφ, -, e, rfl⟩ := hF hu
    obtain ⟨t', ht'⟩ := exists_isTateMatrix l' h h' k
    refine commute_rotation (c := c) (s := s) (isUnit_of_isTateMatrix hl' h h' ht')
      (intertwines_tate hl hl' h h' k ht ht' hφ e) ?_
    rw [mul_assoc, tate l' t' hl' ht', mul_assoc, nonsing_inv_mul_cancel_left _ _ (unit l' hl')]
  have column := congrArg (· * (product Ω Ω').inl.map (Int.cast : ℤ → ℤ_[l])) (tate l t hl ht)
  simp only [Matrix.mul_assoc, prodMatrix_mul_inl, Matrix.mul_one, ← intCast_mul, rotation_mul_inl] at column
  simp only [Matrix.map_add _ (Int.cast_add (R := ℤ_[l])), intCast_smul, Matrix.mul_add (prodMatrix _ _),
    Matrix.mul_smul, prodMatrix_mul_inl, prodMatrix_mul_inr, Matrix.mul_one, Int.cast_smul_eq_zsmul] at column
  have hs' : (s : ℂ) ≠ 0 := by simpa
  obtain ⟨C, hC⟩ : ∃ C, y.deRham⁻¹ * (ψ * (product Ω Ω').inl).map (Int.cast : ℤ → ℂ) = s • C :=
    ⟨_, ((Int.cast_smul_eq_zsmul ℂ _ _).symm.trans (smul_inv_smul₀ hs' _)).symm⟩
  have hom := isHom_mul hψ (product Ω Ω').isHom_inl
  refine ⟨Y, y.mono le, _, c, s, (product Ω Ω').fst.map (Int.cast : ℤ → ℂ) * C,
    (product Ω Ω').snd.map (Int.cast : ℤ → ℂ) * C, hom, hc, hs, column, ?_, ?_, fun φ φ' hφ hφ' e => ?_⟩
  · simp only [← Matrix.mul_assoc, ← intCast_mul]
    rw [← Matrix.add_mul, ← Matrix.map_add _ Int.cast_add, (product Ω Ω').total,
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul, ← hC]
    exact (mul_nonsing_inv_cancel_left _ _ (isUnit_det_of_left_inverse (rosati_mul_eq_one y.symplectic))).symm
  · refine crystalline δ le₀ Y y g l Ω Ω' τ t _ s _ _ hl hs h h' hτ k ht hom (product Ω Ω').isHom_snd ?_
      (by rw [Matrix.mul_assoc, hC, Matrix.mul_smul])
    rw [column, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (unit l hl)]
    simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, ← intCast_mul, snd_mul_inl,
      (product Ω Ω').snd_mul_inr]
    simp
  · have key := congrArg (· * (product Ω Ω').inl.map (Int.cast : ℤ → ℂ)) (commute _ ⟨φ, φ', hφ, hφ', e, rfl⟩).eq
    rw [intCast_mul, ← Matrix.mul_assoc, ← Int.cast_smul_eq_zsmul ℂ] at hC
    generalize y.deRham⁻¹ * ψ.map (Int.cast : ℤ → ℂ) = ρ at key hC
    simp only [intCast_prodMatrix, Matrix.mul_assoc, prodMatrix_mul_inl] at key
    rw [← Matrix.mul_assoc ρ, hC, Matrix.mul_smul, Matrix.smul_mul, smul_right_inj hs'] at key
    simp only [commute_iff_eq, Matrix.mul_assoc, key]
    simp only [← Matrix.mul_assoc, fst_mul_prodMatrix, snd_mul_prodMatrix, and_self]

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke

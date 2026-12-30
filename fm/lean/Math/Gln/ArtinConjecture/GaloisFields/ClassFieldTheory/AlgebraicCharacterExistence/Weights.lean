import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicCharacterExistence.Defs

set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.AlgebraicCharacterExistence₂

theorem ext_emb_l {p : ℕ} [Fact p.Prime] (K : Fld) (φ : K →+* Ql p) :
    ∃ σ : Qb →+* Ql p, ∀ x : K, σ x = φ x := by
  let _ := φ.toAlgebra
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let g : Qb →ₐ[K] Ql p := IsAlgClosed.lift
  exact ⟨g.toRingHom, fun x => g.commutes x⟩

theorem eqOn_sqrtField_of_map_sqrt_eq {L : Type} [Field L] [CharZero L] (a : ℚ) (σ τ : Qb →+* L) (h : σ (ArtinGalois.Data.sq a) = τ (ArtinGalois.Data.sq a)) :
    ∀ x ∈ sqrtF a, σ x = τ x := by
  let T : IntermediateField ℚ Qb := (σ.eqLocusField τ).toIntermediateField fun r =>
    congrArg (fun f : ℚ →+* L => f r) (RingHom.ext_rat (σ.comp (algebraMap ℚ Qb)) (τ.comp (algebraMap ℚ Qb)))
  have : sqrtF a ≤ T := IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 h)
  exact fun x hx => this hx

theorem imag {a : ℚ} (ha : a < 0) (z : ℂ) (hz : z ^ 2 = algebraMap ℚ ℂ a) : starRingEnd ℂ z = -z := by
  have h1 : z.re * z.re - z.im * z.im = a := by
    have := congrArg Complex.re hz
    simpa [pow_two] using this
  have h2 : z.re * z.im + z.im * z.re = 0 := by
    have := congrArg Complex.im hz
    simpa [pow_two] using this
  have ha' : (a : ℝ) < 0 := by exact_mod_cast ha
  have hre : z.re = 0 := by
    have h3 : z.re * z.im = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · rw [h] at h1
      nlinarith [mul_self_nonneg z.re]
  exact Complex.ext (by simp [hre]) (by simp)

theorem sq_spec (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem wtM : WtM := by
  intro p _ E Mf j ι hE hEM _ _ w hw
  obtain ⟨a, ha, rfl, -⟩ := hE
  classical
  have sE : ArtinGalois.Data.sq a ∈ sqrtF a := IntermediateField.mem_adjoin_simple_self ℚ (ArtinGalois.Data.sq a)
  have sM : ArtinGalois.Data.sq a ∈ Mf := hEM sE
  let S : (Mf →+* ℂ) → (Qb →+* Ql p) → Prop := fun φ σ =>
    (∀ x : Mf, ι (σ x) = φ x) ∧ ∀ x ∈ sqrtF a, σ x = j x
  have hw' : ∀ φ σ σ', S φ σ → S φ σ' → w σ = w σ' := fun φ σ σ' h h' =>
    hw σ σ' fun x hx => ι.injective ((h.1 ⟨x, hx⟩).trans (h'.1 ⟨x, hx⟩).symm)
  have rat : ∀ (L : Type) [Field L] [CharZero L] (f : Qb →+* L), f (algebraMap ℚ Qb a) = algebraMap ℚ L a :=
    fun L _ _ f => congrArg (fun g : ℚ →+* L => g a) (RingHom.ext_rat (f.comp (algebraMap ℚ Qb)) (algebraMap ℚ L))
  have z2 : ∀ φ : Mf →+* ℂ, (φ ⟨ArtinGalois.Data.sq a, sM⟩) ^ 2 = algebraMap ℚ ℂ a := fun φ => by
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    rw [← hΦ, ← map_pow]
    change Φ (ArtinGalois.Data.sq a ^ 2) = _
    rw [sq_spec, rat]
  have a0 : algebraMap ℚ ℂ a ≠ 0 := by simpa using ha.ne
  have excl : ∀ φ σ σ', S φ σ → S (ComplexEmbedding.conjugate φ) σ' → False := by
    intro φ σ σ' h h'
    have e1 := h.1 ⟨ArtinGalois.Data.sq a, sM⟩
    have e2 := h'.1 ⟨ArtinGalois.Data.sq a, sM⟩
    rw [h.2 _ sE] at e1
    rw [h'.2 _ sE, e1] at e2
    change φ _ = starRingEnd ℂ (φ _) at e2
    rw [imag ha _ (z2 φ)] at e2
    have z0 : φ ⟨ArtinGalois.Data.sq a, sM⟩ = 0 := by linear_combination (1 / 2 : ℂ) * e2
    have := z2 φ
    rw [z0] at this
    exact a0 (by simpa using this.symm)
  have sgn : ∀ σ : Qb →+* Ql p, σ (ArtinGalois.Data.sq a) = j (ArtinGalois.Data.sq a) ∨ σ (ArtinGalois.Data.sq a) = -j (ArtinGalois.Data.sq a) := fun σ => by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [← map_pow, ← map_pow, sq_spec, rat, rat]
  have exist : ∀ φ : Mf →+* ℂ, (∃ σ, S φ σ) ∨ ∃ σ, S (ComplexEmbedding.conjugate φ) σ := by
    intro φ
    obtain ⟨σ, hσ⟩ := ext_emb_l Mf (ι.symm.toRingHom.comp φ)
    obtain ⟨τ, hτ⟩ := ext_emb_l Mf (ι.symm.toRingHom.comp (ComplexEmbedding.conjugate φ))
    rcases sgn σ with h | h
    · exact .inl ⟨σ, fun x => by rw [hσ]; simp, eqOn_sqrtField_of_map_sqrt_eq a σ j h⟩
    · refine .inr ⟨τ, fun x => by rw [hτ]; simp, eqOn_sqrtField_of_map_sqrt_eq a τ j ?_⟩
      have t1 : τ (ArtinGalois.Data.sq a) = ι.symm (starRingEnd ℂ (φ ⟨ArtinGalois.Data.sq a, sM⟩)) := hτ ⟨ArtinGalois.Data.sq a, sM⟩
      have s1 : σ (ArtinGalois.Data.sq a) = ι.symm (φ ⟨ArtinGalois.Data.sq a, sM⟩) := hσ ⟨ArtinGalois.Data.sq a, sM⟩
      rw [t1, imag ha _ (z2 φ), map_neg, ← s1, h, neg_neg]
  let m : (Mf →+* ℂ) → ℤ := fun φ => if h : ∃ σ, S φ σ then w h.choose else
    if h' : ∃ σ, S (ComplexEmbedding.conjugate φ) σ then -w h'.choose else 0
  have mS : ∀ φ σ, S φ σ → m φ = w σ := fun φ σ h => by
    simp only [m]
    rw [dif_pos ⟨σ, h⟩]
    exact hw' _ _ _ (Exists.choose_spec ⟨σ, h⟩) h
  have mS' : ∀ φ σ, S (ComplexEmbedding.conjugate φ) σ → m φ = -w σ := fun φ σ h => by
    have hn : ¬ ∃ σ, S φ σ := fun ⟨σ', h'⟩ => excl _ _ _ h' h
    simp only [m]
    rw [dif_neg hn, dif_pos ⟨σ, h⟩, hw' _ _ _ (Exists.choose_spec ⟨σ, h⟩) h]
  refine ⟨m, fun φ => ?_, fun σ hσ => mS _ σ ⟨fun x => rfl, hσ⟩⟩
  rcases exist φ with ⟨σ, h⟩ | ⟨σ, h⟩
  · rw [mS φ σ h, mS' (ComplexEmbedding.conjugate φ) σ (by
      have e : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ := star_star φ
      rwa [e])]
  · rw [mS (ComplexEmbedding.conjugate φ) σ h, mS' φ σ h, neg_neg]

end ArtinGaloisProofs.AlgebraicCharacterExistence₂

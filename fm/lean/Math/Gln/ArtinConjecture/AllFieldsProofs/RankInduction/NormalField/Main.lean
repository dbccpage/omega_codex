import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalField.GenericPoint
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalField.Gauge
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalField.Descent
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ArtinAllFieldsProofs.DualNumberNormalField
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {𝔜 : Chain O A}
  {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} {V : ℕ → Ideal (𝔹 O D)} {𝔩 : Ideal (𝔹 O D)} {m : ℕ}

theorem field_gauge (H : LadderSegmentFamilies 𝔜 I) (U : Uniserial 𝔩) (hV : IsLocal V 𝔩) (m0 : 0 < m)
    (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m)
    {α β : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → 𝔹 O D} (hβ : ∀ v g, β v g ∉ ordinaryBlockComponent O D)
    (hE : Always A fun a n b S => ∀ v g, ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g
      (blockMap O D n b (α v g)) (blockMap O D n b (β v g)))
    (reg : ∀ v g, DefAt (fun x y => y * α v g - x * β v g ∈ ordinaryBlockComponent O D) 𝔩)
    (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1) (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) :
    ∃ (ν : ordinaryBlockComponent O D →ₗ[𝔹 O D] 𝔹 O D ⧸ ordinaryBlockComponent O D) (c : 𝔹 O D), c ∉ 𝔩 ∧
      (∀ x : ordinaryBlockComponent O D, x.1 ∈ blks O D ∨ x.1 = (uB O D).w → ν x = 0) ∧
      (∀ (x : ordinaryBlockComponent O D) (v : DistinguishedWildPrimes D) i k, Out (up v.1.1) i k → x.1 = (uB O D).c v (γ v) i k → ν x = 0) ∧
      ∀ v g (x : ordinaryBlockComponent O D), x.1 = (uB O D).f v g → ∀ a, ν x = Ideal.Quotient.mk _ a → a * β v g + c * α v g ∈ ordinaryBlockComponent O D := by
  obtain ⟨R, _, _, _, _, _, j, _, φ, K, hj, hφ, hb, hw, hK, hp, hf⟩ := exists_point H U hV m0 hm hE γ hγ
  obtain ⟨s, hs, φ', hφ', hb', hw', hf', hg'⟩ := exists_gauge j hj φ hφ hb γ hγ hp
  have inj := IsFractionRing.injective R (FractionRing R)
  refine descent (j := j.toRingHom) (dd := fun x => algebraMap R (FractionRing R) (φ' x).snd)
    (κ := algebraMap R (FractionRing R) (s * K)) hj ?_ ?_ U γ hγ hβ reg ?_ ?_ ?_ ?_ ?_
  · intro x y; simp [map_add]
  · intro x y
    rw [map_mul, TrivSqZeroExt.snd_mul, hφ', hφ', smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_add,
      map_mul, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; ring
  · rw [Ne, map_eq_zero_iff _ inj]; exact mul_ne_zero hs hK
  · intro x hx
    have : φ' x = 0 := hb' hx
    simp [this]
  · rw [hw', hw, mul_zero, map_zero]
  · intro v i k o; rw [hg' v i k o, map_zero]
  · intro v g
    rw [← map_mul, ← map_mul, hf']
    congr 1
    show s * (φ ((uB O D).f v g)).snd * j (β v g) = s * K * j (α v g)
    rw [mul_assoc, hf v g, mul_assoc]

theorem field_of_gamma (H : LadderSegmentFamilies 𝔜 I) (U : Uniserial 𝔩) (hV : IsLocal V 𝔩) (m0 : 0 < m)
    (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m)
    {α β : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → 𝔹 O D} (hβ : ∀ v g, β v g ∉ ordinaryBlockComponent O D)
    (hE : Always A fun a n b S => ∀ v g, ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g
      (blockMap O D n b (α v g)) (blockMap O D n b (β v g)))
    (reg : ∀ v g, DefAt (fun x y => y * α v g - x * β v g ∈ ordinaryBlockComponent O D) 𝔩)
    (hγ : ∃ γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1, ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) :
    ∃ (ν : ordinaryBlockComponent O D →ₗ[𝔹 O D] 𝔹 O D ⧸ ordinaryBlockComponent O D) (c : 𝔹 O D), c ∉ 𝔩 ∧
      (∀ x : ordinaryBlockComponent O D, x.1 ∈ blks O D ∨ x.1 = (uB O D).w → ν x = 0) ∧
      ∀ v g (x : ordinaryBlockComponent O D), x.1 = (uB O D).f v g → ∀ a, ν x = Ideal.Quotient.mk _ a → a * β v g + c * α v g ∈ ordinaryBlockComponent O D := by
  obtain ⟨γ, hγ⟩ := hγ
  obtain ⟨ν, c, hc, h1, -, h3⟩ := field_gauge H U hV m0 hm hβ hE reg γ hγ
  exact ⟨ν, c, hc, h1, h3⟩

end ArtinAllFieldsProofs.DualNumberNormalField

import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.PadicIntegerValues
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data NumberField Polynomial
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPrimesFrobenius

def img (k : Fld) (P : Ideal Zb) : Set (Zb ⧸ P) :=
  Set.range fun y : 𝓞 k => Ideal.Quotient.mk P (algebraMap (𝓞 k) Zb y)

theorem card_img (k : Fld) (P : Ideal Zb) : Nat.card (img k P) = qN k P := by
  have e : img k P = Set.range (Ideal.quotientMap P (algebraMap (𝓞 k) Zb) le_rfl) := by
    ext q; constructor
    · rintro ⟨y, rfl⟩; exact ⟨Ideal.Quotient.mk _ y, Ideal.quotientMap_mk⟩
    · rintro ⟨q', rfl⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q'
      exact ⟨y, Ideal.quotientMap_mk.symm⟩
  rw [e, Nat.card_range_of_injective Ideal.quotientMap_injective]
  rfl

theorem img_mono {k k' : Fld} (h : k ≤ k') (P : Ideal Zb) : img k P ⊆ img k' P := by
  rintro _ ⟨y, rfl⟩
  exact ⟨⟨IntermediateField.inclusion h (y : k),
    (y.2).map ((IntermediateField.inclusion h : k →ₐ[ℚ] k').toRingHom.toIntAlgHom)⟩, rfl⟩

theorem smul_max {P : Ideal Zb} [P.IsMaximal] (σ : AbsGaloisRat) : (σ • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

theorem residueCard_smul₃ {F : Fld} {σ : AbsGaloisRat} (hσ : σ ∈ Gal F) (P : Ideal Zb) : qN F (σ • P) = qN F P := by
  have e : (σ • P).under (𝓞 F) = P.under (𝓞 F) := by
    ext a
    simp only [Ideal.under, Ideal.mem_comap]
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ArtinSoluble.FrobeniusInertiaGalois₂.smul_alg (inv_mem hσ) a]
  unfold qN; rw [e]

attribute [local instance] Ideal.Quotient.field

theorem absNorm_eq_of_frobenius_fixes {F K : Fld} (hFK : F ≤ K) (hKs : ∀ τ ∈ Gal F, ∀ x ∈ K, τ x ∈ K) {P : Ideal Zb} [hPm : P.IsMaximal]
    {φ : AbsGaloisRat} (hφ : IsFrob F P φ) (hφK : φ ∈ Gal K) {σ : AbsGaloisRat} (hσ : σ ∈ Gal F) (hN : 0 < qN F P) :
    qN K (σ • P) = qN F P := by
  classical
  have hmax : (σ • P).IsMaximal := smul_max σ
  set N := qN F P with hNdef
  have hroot : ∀ z ∈ img K (σ • P), z ^ N = z := by
    rintro _ ⟨a, rfl⟩
    set x : Zb := algebraMap (𝓞 K) Zb a
    set y : Zb := σ⁻¹ • x
    have hyK : ((y : Zb) : Qb) ∈ K := hKs σ⁻¹ (inv_mem hσ) _ (a : K).2
    have hφy : φ • y = y := Subtype.ext (ArtinSoluble.FrobeniusInertiaGalois₂.mem_Gal.1 hφK _ hyK)
    have h1 : y - y ^ N ∈ P := by simpa [hφy] using hφ.2 y
    have h2 : σ • (y - y ^ N) ∈ σ • P := Ideal.smul_mem_pointwise_smul σ _ P h1
    have hσy : σ • y = x := smul_inv_smul σ x
    rw [smul_sub, smul_pow', hσy] at h2
    rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact h2
  have hF2 : 2 ≤ N := by
    have h01 : ({0, 1} : Set (Zb ⧸ σ • P)) ⊆ img F (σ • P) := by
      rintro z (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    have hfin : (img F (σ • P)).Finite := by
      have : Finite (img F (σ • P)) := Nat.finite_of_card_ne_zero (by rw [card_img, residueCard_smul₃ hσ]; omega)
      exact Set.toFinite _
    have := Set.ncard_le_ncard h01 hfin
    rw [Set.ncard_pair zero_ne_one, ← Nat.card_coe_set_eq, card_img, residueCard_smul₃ hσ] at this
    exact this
  have hdeg : (X ^ N - X : (Zb ⧸ σ • P)[X]).natDegree = N := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp <;> omega
  have hne : (X ^ N - X : (Zb ⧸ σ • P)[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; omega
  have hsub : img K (σ • P) ⊆ ((X ^ N - X : (Zb ⧸ σ • P)[X]).roots.toFinset : Set (Zb ⧸ σ • P)) := by
    intro z hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_X]
    rw [hroot z hz, sub_self]
  have hKle : Nat.card (img K (σ • P)) ≤ N := by
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg.le)
  have hKfin : (img K (σ • P)).Finite := (Finset.finite_toSet _).subset hsub
  have hFle : N ≤ Nat.card (img K (σ • P)) := by
    rw [Nat.card_coe_set_eq]
    have := Set.ncard_le_ncard (img_mono hFK (σ • P)) hKfin
    rwa [← Nat.card_coe_set_eq, card_img, residueCard_smul₃ hσ] at this
  rw [← card_img]; omega

end ArtinGaloisProofs.AuxiliaryPrimesFrobenius

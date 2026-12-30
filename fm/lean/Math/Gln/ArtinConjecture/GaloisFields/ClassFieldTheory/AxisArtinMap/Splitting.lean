import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.EmbeddingChange
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalArtinImage
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld DecompositionGroupAt Ind Ql)
open ArtinGalois.Fam
open ArtinGalois.Fam.LocalArtinImage (GalTrans SplitE)

theorem bot_int (z : 𝓞 (⊥ : Fld)) : ∃ m : ℤ, algebraMap (𝓞 (⊥ : Fld)) Zb z = (m : Zb) := by
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 (z : (⊥ : Fld)).2
  have hint : IsIntegral ℤ (algebraMap ℚ Qb q) := by
    rw [hq]; exact (NumberField.RingOfIntegers.isIntegral_coe z).map (IntermediateField.val _).toRingHom.toIntAlgHom
  have hq' : IsIntegral ℤ q := (isIntegral_algHom_iff (Algebra.ofId ℚ Qb).toRingHom.toIntAlgHom
    (algebraMap ℚ Qb).injective).1 hint
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq'
  refine ⟨m, RingOfIntegers.ext ?_⟩
  show ((z : (⊥ : Fld)) : Qb) = ((m : Zb) : Qb)
  rw [← hq, ← hm]
  simp

theorem intCast_mem_iff {R : Ideal Zb} [R.IsPrime] {p : ℕ} (hp : p.Prime) (hpR : (p : Zb) ∈ R) (m : ℤ) :
    (m : Zb) ∈ R ↔ (p : ℤ) ∣ m := by
  constructor
  · intro hm
    by_contra hd
    have hc : IsCoprime (p : ℤ) m := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 hd
    obtain ⟨a, b, hab⟩ := hc
    have h1 : ((a * p + b * m : ℤ) : Zb) ∈ R := by
      push_cast
      exact R.add_mem (R.mul_mem_left _ (by exact_mod_cast hpR)) (R.mul_mem_left _ hm)
    rw [hab, Int.cast_one] at h1
    exact Ideal.IsPrime.ne_top' (R.eq_top_of_isUnit_mem h1 isUnit_one)
  · rintro ⟨k, rfl⟩
    push_cast
    exact R.mul_mem_right _ (by exact_mod_cast hpR)

theorem under_bot {P Q : Ideal Zb} [P.IsPrime] [Q.IsPrime] {p : ℕ} (hp : p.Prime) (hP : (p : Zb) ∈ P)
    (hQ : (p : Zb) ∈ Q) : P.under (𝓞 (⊥ : Fld)) = Q.under (𝓞 (⊥ : Fld)) := by
  ext z
  obtain ⟨m, hm⟩ := bot_int z
  show algebraMap _ Zb z ∈ P ↔ algebraMap _ Zb z ∈ Q
  rw [hm, intCast_mem_iff hp hP, intCast_mem_iff hp hQ]


theorem under_smul_congr {k : Fld} (hk : ∀ g : AbsGaloisRat, ∀ x ∈ k, g x ∈ k) (g : AbsGaloisRat) {Q Q' : Ideal Zb}
    (h : Q.under (𝓞 k) = Q'.under (𝓞 k)) : (g • Q).under (𝓞 k) = (g • Q').under (𝓞 k) := by
  ext z
  show algebraMap _ Zb z ∈ g • Q ↔ algebraMap _ Zb z ∈ g • Q'
  rw [mem_smul_iff, mem_smul_iff]
  have hint : IsIntegral ℤ (⟨g⁻¹ ((z : k) : Qb), hk _ _ (z : k).2⟩ : k) := by
    refine (isIntegral_algHom_iff (IntermediateField.val k).toRingHom.toIntAlgHom
      (IntermediateField.val k).injective).1 ?_
    exact (NumberField.RingOfIntegers.isIntegral_coe z).map
      ((IntermediateField.val k).toRingHom.toIntAlgHom) |>.map (g⁻¹ : AbsGaloisRat).toRingHom.toIntAlgHom
  let z' : 𝓞 k := ⟨⟨g⁻¹ ((z : k) : Qb), hk _ _ (z : k).2⟩, hint⟩
  have e : g⁻¹ • algebraMap (𝓞 k) Zb z = algebraMap (𝓞 k) Zb z' := RingOfIntegers.ext rfl
  rw [e]
  exact Ideal.ext_iff.1 h z'

section E
variable (B : Base)

theorem E_quad : Algebra.IsQuadraticExtension ℚ B.E := ⟨B.dE⟩

instance E_normal : Normal ℚ B.E := @Algebra.IsQuadraticExtension.normal ℚ B.E _ _ _ (E_quad B)

instance E_galois : IsGalois ℚ B.E := @Algebra.IsQuadraticExtension.isGalois ℚ B.E _ _ _ (E_quad B) _

abbrev rho : AbsGaloisRat →* (B.E ≃ₐ[ℚ] B.E) := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Qb) B.E

theorem E_stable (g : AbsGaloisRat) (x : Qb) (hx : x ∈ B.E) : g x ∈ B.E := by
  have e : ((rho B g ⟨x, hx⟩ : B.E) : Qb) = g x := AlgEquiv.restrictNormal_commutes g B.E ⟨x, hx⟩
  have : g x = ((rho B g ⟨x, hx⟩ : B.E) : Qb) := e.symm
  rw [this]; exact SetLike.coe_mem _

theorem gal_E_iff (g : AbsGaloisRat) : g ∈ Gal B.E ↔ rho B g = 1 := by
  rw [gal_iff]
  constructor
  · intro h
    apply AlgEquiv.ext
    intro y
    apply Subtype.ext
    have e : ((rho B g y : B.E) : Qb) = g y := AlgEquiv.restrictNormal_commutes g B.E y
    exact e.trans (h _ y.2)
  · intro h x hx
    have e : ((rho B g ⟨x, hx⟩ : B.E) : Qb) = g x := AlgEquiv.restrictNormal_commutes g B.E ⟨x, hx⟩
    rw [h] at e
    exact e.symm

theorem index_two {g τ : AbsGaloisRat} (hg : g ∉ Gal B.E) (hτ : τ ∉ Gal B.E) : τ⁻¹ * g ∈ Gal B.E := by
  rw [gal_E_iff] at hg hτ ⊢
  rw [map_mul, map_inv]
  by_contra hne
  have hne' : rho B τ ≠ rho B g := by
    intro e; apply hne; rw [e, inv_mul_cancel]
  classical
  have hcard : Nat.card (B.E ≃ₐ[ℚ] B.E) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, B.dE]
  have := Fintype.ofFinite (B.E ≃ₐ[ℚ] B.E)
  rw [Nat.card_eq_fintype_card] at hcard
  have h3 : (({1, rho B τ, rho B g} : Finset (B.E ≃ₐ[ℚ] B.E))).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, Ne.symm hτ, Ne.symm hg, hne', rfl⟩
  have := Finset.card_le_univ ({1, rho B τ, rho B g} : Finset (B.E ≃ₐ[ℚ] B.E))
  omega

end E

theorem splitE (hGT : GalTrans) : SplitE := by
  intro B P hP hp τ hτ
  by_contra hτE
  have claim : ∀ g : AbsGaloisRat, (g • P).under (𝓞 B.E) = P.under (𝓞 B.E) := by
    intro g
    by_cases hg : g ∈ Gal B.E
    · exact under_smul hg P
    · have h1 : τ⁻¹ * g ∈ Gal B.E := index_two B hg hτE
      have e : g • P = τ • ((τ⁻¹ * g) • P) := by rw [smul_smul, mul_inv_cancel_left]
      rw [e, under_smul_congr (E_stable B) τ (under_smul h1 P), hτ]
  obtain ⟨w1, w2, hne, h1, h2⟩ := B.spl
  have hinj : Function.Injective (algebraMap (𝓞 B.E) Zb) := fun x y h =>
    RingOfIntegers.ext (Subtype.ext (congrArg (fun z : Zb => (z : Qb)) h))
  have key : ∀ w : RamanujanSelberg.Pl B.E, (B.p : 𝓞 B.E) ∈ w.asIdeal → w.asIdeal = P.under (𝓞 B.E) := by
    intro w hw
    have := w.isMaximal
    obtain ⟨Q, hQ, hQw⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w.asIdeal
      (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
    have hpQ : (B.p : Zb) ∈ Q := by
      rw [← natCast_mem_under B.E]
      show (B.p : 𝓞 B.E) ∈ Q.comap (algebraMap (𝓞 B.E) Zb)
      rw [hQw]; exact hw
    have := hP.isPrime
    have := hQ.isPrime
    obtain ⟨g, -, hg⟩ := hGT ⊥ inferInstance P Q hP hQ (under_bot B.fp.out hp hpQ)
    have e : w.asIdeal = Q.under (𝓞 B.E) := hQw.symm
    rw [e, ← hg]
    exact claim g
  exact hne (HeightOneSpectrum.ext ((key w1 h1).trans (key w2 h2).symm))

end ArtinGaloisProofs.LocalArtinImage

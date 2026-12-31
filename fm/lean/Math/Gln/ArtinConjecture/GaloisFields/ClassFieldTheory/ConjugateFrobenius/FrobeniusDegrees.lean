import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.HeckeCharacterProduct
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.SelfConjugatePrimes
set_option autoImplicit false
open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.RamifiedPrimeReciprocity
open DworkFamily.St (Fld Zb AbsGaloisRat Gal)

lemma fd_map (K : Fld) [FiniteDimensional ℚ K] (s : AbsGaloisRat) : FiniteDimensional ℚ (K.map s.toAlgHom) :=
  (IntermediateField.equivMap K s.toAlgHom).toLinearEquiv.finiteDimensional

lemma mem_Gal_map' {K : Fld} {s g : AbsGaloisRat} : g ∈ Gal (K.map s.toAlgHom) ↔ s⁻¹ * g * s ∈ Gal K := by
  have := WeilDeligneTheory.F.mem_Gal_map (L := K) (s := s⁻¹) (g := g)
  rw [inv_inv] at this
  exact this

lemma map_map_inv (K : Fld) (s : AbsGaloisRat) : (K.map s.toAlgHom).map (s⁻¹ : AbsGaloisRat).toAlgHom = K := by
  rw [IntermediateField.map_map]
  ext x
  simp only [IntermediateField.mem_map, AlgHom.comp_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (s⁻¹ : AbsGaloisRat) (s y) ∈ K
    rwa [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · intro hx
    refine ⟨x, hx, ?_⟩
    change (s⁻¹ : AbsGaloisRat) (s x) = x
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

lemma qq_map_smul_eq (K : Fld) (P : Ideal Zb) (s : AbsGaloisRat) : GaloisComparison.qq (K.map s.toAlgHom) (s • P) = GaloisComparison.qq K P := by
  let e0 : K ≃ₐ[ℚ] K.map s.toAlgHom := IntermediateField.equivMap K s.toAlgHom
  let e : 𝓞 K ≃+* 𝓞 (K.map s.toAlgHom) := NumberField.RingOfIntegers.mapRingEquiv e0.toRingEquiv
  have he : ∀ b : 𝓞 K, algebraMap (𝓞 (K.map s.toAlgHom)) Zb (e b) = s • algebraMap (𝓞 K) Zb b := fun b => rfl
  have key : (s • P).under (𝓞 (K.map s.toAlgHom)) = Ideal.map e (P.under (𝓞 K)) := by
    ext a
    rw [Ideal.mem_map_of_equiv]
    constructor
    · intro ha
      refine ⟨e.symm a, ?_, e.apply_symm_apply a⟩
      rw [Ideal.mem_comap]
      have h1 : algebraMap (𝓞 (K.map s.toAlgHom)) Zb a ∈ s • P := ha
      rw [← e.apply_symm_apply a, he, Ideal.smul_mem_pointwise_smul_iff] at h1
      exact h1
    · rintro ⟨b, hb, rfl⟩
      show algebraMap (𝓞 (K.map s.toAlgHom)) Zb (e b) ∈ s • P
      rw [he]
      exact Ideal.smul_mem_pointwise_smul _ _ _ hb
  unfold GaloisComparison.qq
  exact (Nat.card_congr (Ideal.quotientEquiv _ _ e key).toEquiv).symm

lemma isDeg_map {K : Fld} {P : Ideal Zb} {g : AbsGaloisRat} {n : ℤ} (h : WeilDeligneTheory.IsDeg K P g n) (s : AbsGaloisRat) :
    WeilDeligneTheory.IsDeg (K.map s.toAlgHom) (s • P) (s * g * s⁻¹) n := by
  obtain ⟨h0, a, b, rfl, e⟩ := h
  have h1 : g ∈ Gal K := h0
  refine ⟨mem_Gal_map'.2 (by simpa [mul_assoc] using h1), a, b, rfl, fun x => ?_⟩
  rw [qq_map_smul_eq, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have := e (s⁻¹ • x)
  simpa [smul_sub, smul_pow', mul_smul] using this

theorem deg_conj {k L : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ L] {P : Ideal Zb} [hP : P.IsMaximal]
    {f t : AbsGaloisRat} (hf : DworkFamily.St.IsFrob L P f) (hk : k.map t.toAlgHom ≤ L) :
    ∃ n : ℕ, 0 < n ∧ WeilDeligneTheory.IsDeg k (t⁻¹ • P) (t⁻¹ * f * t) n := by
  have := fd_map k t
  obtain ⟨m, hm, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hk P
  have h1 : WeilDeligneTheory.IsDeg L P f 1 := WeilDeligneTheory.frob_iff.1 hf
  have h2 := WeilDeligneTheory.isDeg_sub hk hq h1
  have h3 := isDeg_map h2 t⁻¹
  rw [map_map_inv, inv_inv] at h3
  exact ⟨m, hm, by simpa using h3⟩

end ArtinGaloisProofs.RamifiedPrimeReciprocity

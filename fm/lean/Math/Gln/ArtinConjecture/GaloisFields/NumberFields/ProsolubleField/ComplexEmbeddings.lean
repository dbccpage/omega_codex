import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.KrullTopology

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data Polynomial

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem alg_mem_range (φ : Qb →+* ℂ) {α : ℂ} (hα : IsAlgebraic ℚ α) : ∃ r : Qb, φ r = α := by
  have hint : IsIntegral ℚ α := hα.isIntegral
  set f := (minpoly ℚ α).map (algebraMap ℚ Qb) with hf
  have hf0 : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hroot : (f.map φ).IsRoot α := by
    rw [hf, Polynomial.map_map]
    have : φ.comp (algebraMap ℚ Qb) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
    rw [this, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ α
  obtain ⟨r, hr⟩ := (IsAlgClosed.splits f).mem_range_of_isRoot hf0 hroot
  exact ⟨r, hr⟩

theorem alg_of_emb (φ : Qb →+* ℂ) (z : Qb) : IsAlgebraic ℚ (φ z) :=
  (Algebra.IsAlgebraic.isAlgebraic z).algHom φ.toRatAlgHom

theorem exists_tau (φ φ' : Qb →+* ℂ) : ∃ τ : AbsGaloisRat, ∀ z, φ' z = φ (τ z) := by
  choose f hf using fun z => alg_mem_range φ (alg_of_emb φ' z)
  have hinj := φ.injective
  let fr : Qb →+* Qb :=
    { toFun := f
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_mul' := fun x y => hinj (by rw [hf, map_mul, map_mul, hf, hf])
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_add' := fun x y => hinj (by rw [hf, map_add, map_add, hf, hf]) }
  have hbij : Function.Bijective fr := by
    refine ⟨fun x y h => φ'.injective ?_, fun y => ?_⟩
    · have : φ (f x) = φ (f y) := congrArg φ h
      rwa [hf, hf] at this
    · obtain ⟨z, hz⟩ := alg_mem_range φ' (alg_of_emb φ y)
      exact ⟨z, hinj (by show φ (f z) = φ y; rw [hf, hz])⟩
  exact ⟨(RingEquiv.ofBijective fr hbij).toRatAlgEquiv, fun z => (hf z).symm⟩

theorem exists_cc (φ : Qb →+* ℂ) : ∃ c : AbsGaloisRat, ∀ z, φ (c z) = star (φ z) := by
  obtain ⟨τ, hτ⟩ := exists_tau φ ((starRingEnd ℂ).comp φ)
  exact ⟨τ, fun z => (hτ z).symm⟩

theorem ccOf_eq {φ : Qb →+* ℂ} {c : AbsGaloisRat} (hc : ∀ z, φ (c z) = star (φ z)) : ccOf φ = c := by
  have hs : ∀ z, φ (ccOf φ z) = star (φ z) := Classical.epsilon_spec (p := fun c : AbsGaloisRat => ∀ z, φ (c z) = star (φ z)) ⟨c, hc⟩
  ext z
  apply φ.injective
  rw [hs, hc]

theorem real_on {F' : Fld} (hT : TotReal F') (φ : Qb →+* ℂ) : ∀ x ∈ F', star (φ x) = φ x := by
  obtain ⟨c, hc⟩ := exists_cc φ
  intro x hx
  rw [← hc, hT c ⟨φ, hc⟩ x hx]

theorem cc_conj {F' : Fld} {c : AbsGaloisRat} {φc φ : Qb →+* ℂ} (hc : ∀ z, φc (c z) = star (φc z))
    (hagree : ∀ x ∈ F', φc x = φ x) : ∃ τ ∈ Gal F', τ * c * τ⁻¹ = ccOf φ := by
  obtain ⟨τ, hτ⟩ := exists_tau φ φc
  have hτF : τ ∈ Gal F' := mem_Gal.mpr fun x hx => φ.injective (by rw [← hτ, hagree x hx])
  refine ⟨τ, hτF, (ccOf_eq fun z => ?_).symm⟩
  have h1 : τ⁻¹ z = τ.symm z := rfl
  simp only [AlgEquiv.mul_apply]
  rw [← hτ, hc, hτ, h1, AlgEquiv.apply_symm_apply]

end ArtinGaloisProofs.b1_omega

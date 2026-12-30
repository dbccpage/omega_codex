import Gln.ArtinConjecture.GaloisFields.NumberFields.GaloisTowers.TowerOfChain
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.fields
open DworkFamily.St
open ArtinGalois.GaloisTowerLayers (IsPrimeDegreeGaloisStep NormalQ)

theorem cc_of_emb (Φ : Qb →+* ℂ) : ∃ c : AbsGaloisRat, ∀ z, Φ (c z) = star (Φ z) := by
  let Φ' : Qb →ₐ[ℚ] ℂ := Φ.toRatAlgHom
  let R : IntermediateField ℚ ℂ := Φ'.fieldRange
  let e : Qb ≃ₐ[ℚ] R := AlgEquiv.ofInjectiveField Φ'
  haveI : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  have hNR : Normal ℚ R := Normal.of_algEquiv e
  let cj : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.toAlgHom).restrictScalars ℚ
  let f : R →ₐ[ℚ] ℂ := cj.comp R.val
  have hf : f.fieldRange = R := @AlgHom.fieldRange_of_normal ℚ ℂ _ _ _ R hNR f
  let e2 : R ≃ₐ[ℚ] R := (AlgEquiv.ofInjectiveField f).trans (IntermediateField.equivOfEq hf)
  refine ⟨(e.trans e2).trans e.symm, fun z => ?_⟩
  have h1 : ∀ r : R, Φ (e.symm r) = r := fun r => congrArg Subtype.val (e.apply_symm_apply r)
  simp only [AlgEquiv.trans_apply]
  rw [h1]
  rfl

theorem totReal_real {E : Fld} [NumberField E] (h : ArtinGalois.Data.TotReal E) : IsTotallyReal E := by
  refine ⟨fun w => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  let ψ : E →+* ℂ := w.embedding
  letI : Algebra E ℂ := ψ.toAlgebra
  haveI : Algebra.IsAlgebraic E Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let Φ : Qb →ₐ[E] ℂ := IsAlgClosed.lift
  obtain ⟨c, hc⟩ := cc_of_emb Φ.toRingHom
  have hfix := h c ⟨Φ.toRingHom, hc⟩
  refine RingHom.ext fun x => ?_
  have hx : Φ (algebraMap E Qb x) = ψ x := Φ.commutes x
  have hcx : c (x : Qb) = x := hfix x.1 x.2
  have h2 : Φ (c (x : Qb)) = star (Φ (x : Qb)) := hc _
  rw [hcx] at h2
  rw [ComplexEmbedding.conjugate_coe_eq]
  change star (ψ x) = ψ x
  rw [← hx]
  exact h2.symm

section cm
variable (k : Fld) [NumberField k] [IsCMField k]

def maximalRealSubfieldInClosure : Fld := by
  letI : Algebra ℚ k := IntermediateField.algebra' k
  exact IntermediateField.map k.val ((maximalRealSubfield k).toIntermediateField (K := ℚ) (fun x => by
    rw [eq_ratCast (algebraMap ℚ k) x]; exact SubfieldClass.ratCast_mem _ x))

theorem mem_kP_iff_maximalRealSubfield {x : Qb} : x ∈ maximalRealSubfieldInClosure k ↔ ∃ y : k, y ∈ maximalRealSubfield k ∧ (y : Qb) = x := by
  unfold maximalRealSubfieldInClosure
  rw [IntermediateField.mem_map]
  rfl

theorem kP_le_self : maximalRealSubfieldInClosure k ≤ k := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := (mem_kP_iff_maximalRealSubfield k).1 hx
  exact y.2

theorem totallyReal_kP : ArtinGalois.Data.TotReal (maximalRealSubfieldInClosure k) := by
  rintro c ⟨Φ, hΦ⟩ x hx
  obtain ⟨y, hy, rfl⟩ := (mem_kP_iff_maximalRealSubfield k).1 hx
  have hr := (mem_maximalRealSubfield_iff y).1 hy (Φ.comp k.val.toRingHom)
  apply Φ.injective
  rw [hΦ]
  exact hr

theorem kP_galois : (letI := ArtinGalois.alg (kP_le_self k); IsGalois (maximalRealSubfieldInClosure k) k) ∧
    (letI := ArtinGalois.alg (kP_le_self k); Module.finrank (maximalRealSubfieldInClosure k) k = 2) := by
  letI := ArtinGalois.alg (kP_le_self k)
  let i : ↥(maximalRealSubfield k) ≃+* ↥(maximalRealSubfieldInClosure k) :=
    { toFun := fun y => ⟨((y : k) : Qb), (mem_kP_iff_maximalRealSubfield k).2 ⟨y, y.2, rfl⟩⟩
      invFun := fun x => ⟨⟨x, kP_le_self k x.2⟩, by
        obtain ⟨y, hy, hyx⟩ := (mem_kP_iff_maximalRealSubfield k).1 x.2
        have : (⟨x, kP_le_self k x.2⟩ : k) = y := Subtype.ext hyx.symm
        rw [this]; exact hy⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hc : (algebraMap ↥(maximalRealSubfieldInClosure k) ↥k).comp i.toRingHom = (RingEquiv.refl ↥k).toRingHom.comp
      (algebraMap ↥(maximalRealSubfield k) ↥k) := RingHom.ext fun _ => rfl
  refine ⟨IsGalois.of_equiv_equiv (F := ↥(maximalRealSubfield k)) (E := ↥k) (f := i) (g := RingEquiv.refl _) hc, ?_⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl _) hc]
  exact Algebra.IsQuadraticExtension.finrank_eq_two _ _

theorem cm_sup' (F : Fld) (hF : FiniteDimensional ℚ F) (hT : ArtinGalois.Data.TotReal F) [NumberField ↥(k ⊔ F)] :
    IsCMField ↥(k ⊔ F) := by
  haveI := hF
  have hle := kP_le_self k
  haveI : FiniteDimensional ℚ (maximalRealSubfieldInClosure k) := fd_le' hle
  haveI : NumberField ↥(maximalRealSubfieldInClosure k ⊔ F) := ⟨⟩
  have hsub : maximalRealSubfieldInClosure k ⊔ F ≤ k ⊔ F := sup_le_sup_right hle F
  have hD : k ⊔ (maximalRealSubfieldInClosure k ⊔ F) = k ⊔ F := by rw [← sup_assoc, sup_of_le_left hle]
  obtain ⟨hG, h2⟩ := kP_galois k
  obtain ⟨_, hd⟩ := gal_lift hle le_sup_left hD hG hsub
  have hTR : ArtinGalois.Data.TotReal (maximalRealSubfieldInClosure k ⊔ F) := fun c hc x hx => by
    have h1 := totallyReal_kP k c hc
    have h2 := hT c hc
    have hmem : c ∈ Gal (maximalRealSubfieldInClosure k ⊔ F) := by
      rw [show Gal (maximalRealSubfieldInClosure k ⊔ F) = Gal (maximalRealSubfieldInClosure k) ⊓ Gal F from IntermediateField.fixingSubgroup_sup]
      exact ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 h1,
        (IntermediateField.mem_fixingSubgroup_iff _ _).2 h2⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem x hx
  haveI : IsTotallyReal ↥(maximalRealSubfieldInClosure k ⊔ F) := totReal_real hTR
  haveI : IsTotallyComplex ↥(k ⊔ F) := by
    letI := ArtinGalois.alg (le_sup_left : k ≤ k ⊔ F)
    exact isTotallyComplex_of_algebra k _
  letI := ArtinGalois.alg hsub
  have hne : Module.finrank ↥(maximalRealSubfieldInClosure k ⊔ F) ↥(k ⊔ F) ≠ 1 := by
    intro h1
    have he := eq_of_finrank_one hsub h1
    have hTR' : ArtinGalois.Data.TotReal (k ⊔ F) := he ▸ hTR
    haveI : IsTotallyReal ↥(k ⊔ F) := totReal_real hTR'
    obtain w : InfinitePlace ↥(k ⊔ F) := Classical.choice inferInstance
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w)) (IsTotallyReal.isReal w)
  rw [h2] at hd
  have h2' : Module.finrank ↥(maximalRealSubfieldInClosure k ⊔ F) ↥(k ⊔ F) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
    · exact absurd h hne
    · exact h
  haveI : Algebra.IsQuadraticExtension ↥(maximalRealSubfieldInClosure k ⊔ F) ↥(k ⊔ F) := ⟨h2'⟩
  exact IsCMField.ofCMExtension ↥(maximalRealSubfieldInClosure k ⊔ F) ↥(k ⊔ F)

end cm
end ArtinGaloisProofs.fields

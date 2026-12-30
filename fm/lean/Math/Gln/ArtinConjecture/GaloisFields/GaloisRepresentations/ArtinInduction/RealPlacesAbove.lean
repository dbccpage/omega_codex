import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.FinitePlaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.RealParameterSigns
set_option autoImplicit false
open DworkFamily.St NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinInductionFamilies
theorem weilInductionComplexReal_rep (m : ℕ) : AutomorphicRepresentationsGL.weilInductionComplexReal (Multiset.replicate m ((0 : ℤ), (0 : ℂ))) =
    Multiset.replicate m ap + Multiset.replicate m am := by
  induction m with
  | zero => simp [AutomorphicRepresentationsGL.weilInductionComplexReal]
  | succ m ih =>
    simp only [AutomorphicRepresentationsGL.weilInductionComplexReal] at ih ⊢
    rw [Multiset.replicate_succ, Multiset.cons_bind, ih]
    simp [SymmetricPowerDeduction.RI.D, ap, am, Multiset.replicate_succ]
    exact Multiset.cons_swap _ _ _
theorem rho_one {n : ℕ} {K : Fld} {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinGalois.Aut.ArtinRep K ρ) : ρ 1 = 1 := by
  have := hρ.1 1 (Gal K).one_mem 1 (Gal K).one_mem
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)
theorem c_sq {c : AbsGaloisRat} {j : Qb →+* ℂ} (hj : ∀ z, j (c z) = star (j z)) : c * c = 1 := by
  ext z; apply j.injective
  simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply, hj, star_star]
section
variable (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) {n : ℕ} (ρ : AbsGaloisRat → GL (Fin n) ℂ) (A' : ArtinGalois.Par.Fam K) (θ : ArtinGalois.Par.Fam F)
variable {F K}
theorem sig_real {c : AbsGaloisRat} {j : Qb →+* ℂ} (hj : ∀ z, j (c z) = star (j z)) {t : AbsGaloisRat} (htc : t⁻¹ * c * t ∈ Gal K) :
    ComplexEmbedding.IsReal (sig (K := K) j t) := by
  rw [ComplexEmbedding.isReal_iff]
  ext y
  rw [ComplexEmbedding.conjugate_coe_eq, sig_apply]
  change star (j (t y)) = j (t y)
  rw [← hj]
  congr 1
  have := mem_gal.1 htc y
  calc c (t y) = t ((t⁻¹ * c * t) y) := by simp [AlgEquiv.mul_apply]
    _ = t y := by rw [this]
theorem mk_comap {j : Qb →+* ℂ} {t : AbsGaloisRat} (ht : t ∈ Gal F) :
    (letI := ArtinGalois.Top.alg h; (InfinitePlace.mk (sig (K := K) j t)).comap (algebraMap F K)) =
      InfinitePlace.mk (j.comp (algebraMap F Qb)) := by
  letI := ArtinGalois.Top.alg h
  rw [InfinitePlace.comap_mk]
  congr 1
  ext a
  show j (t (a : Qb)) = j a
  rw [mem_gal.1 ht a]
theorem real_above {T : Finset AbsGaloisRat} (hT : Tr (Gal K) (Gal F) T) {c : AbsGaloisRat} {j : Qb →+* ℂ} (hj : ∀ z, j (c z) = star (j z))
    (w' : InfinitePlace K) (hr : w'.IsReal)
    (hw' : (letI := ArtinGalois.Top.alg h; w'.comap (algebraMap F K)) = InfinitePlace.mk (j.comp (algebraMap F Qb))) :
    ∃ t ∈ T, t⁻¹ * c * t ∈ Gal K ∧ w' = InfinitePlace.mk (sig (K := K) j t) := by
  letI := ArtinGalois.Top.alg h
  set φ := w'.embedding
  have hφ : ComplexEmbedding.IsReal φ := InfinitePlace.isReal_iff.1 hr
  have hφ' : ∀ y, star (φ y) = φ y := fun y => by
    have := congrArg (fun ψ : K →+* ℂ => ψ y) ((ComplexEmbedding.isReal_iff).1 hφ)
    simpa [ComplexEmbedding.conjugate_coe_eq] using this
  rw [← InfinitePlace.mk_embedding w', InfinitePlace.comap_mk, InfinitePlace.mk_eq_iff] at hw'
  have hF : ∀ a : F, φ (algebraMap F K a) = j a := by
    intro a
    rcases hw' with e | e
    · exact congrArg (fun ψ : F →+* ℂ => ψ a) e
    · have := congrArg (fun ψ : F →+* ℂ => ψ a) e
      simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply] at this
      exact (hφ' _).symm.trans this
  obtain ⟨t', ht'⟩ := exists_lift K j φ
  have ht'F : t' ∈ Gal F := mem_gal.2 fun a => j.injective (by
    have := ht' (algebraMap F K a); rw [hF a] at this; exact this)
  obtain ⟨r0, r1⟩ := rep_spec hT ht'F
  set t₀ := rep T (Gal K) t'
  have hs : ∀ y : K, t₀ y = t' y := by
    intro y
    have := mem_gal.1 r1 y
    calc t₀ y = t₀ ((t₀⁻¹ * t') y) := by rw [this]
      _ = t' y := by simp [AlgEquiv.mul_apply]
  refine ⟨t₀, r0, mem_gal.2 fun y => ?_, ?_⟩
  · apply (t₀ : Qb ≃ₐ[ℚ] Qb).injective
    apply j.injective
    rw [show t₀ ((t₀⁻¹ * c * t₀) y) = c (t₀ y) by simp [AlgEquiv.mul_apply], hj, hs, ht', hφ']
  · rw [← InfinitePlace.mk_embedding w']
    congr 1
    ext y; rw [sig_apply, hs, ht']
end
end ArtinGaloisProofs.ArtinInductionFamilies

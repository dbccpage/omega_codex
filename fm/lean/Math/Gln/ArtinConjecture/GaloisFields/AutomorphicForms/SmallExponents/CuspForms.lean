import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.FinitePlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.ComplexPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.ComplexEmbeddings
set_option autoImplicit false
open NumberField ArtinGalois.Par
open scoped Classical

namespace ArtinGaloisProofs.e_small
variable {x : LocalCorrespondence.LF}

theorem smallF_of_iso {n : ℕ} {U U' : LocalCorrespondence.WD x n} (hI : U.Iso U') (h : SmallF U') : SmallF U := by
  obtain ⟨Y, hN, hρ⟩ := iso_symm hI
  have tr : ∀ {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, LocalCorrespondence.WD x (d i)} {s : ι → ℂ},
      LocalCorrespondence.WD.IsSum V s U' → LocalCorrespondence.WD.IsSum V s U := by
    intro ι _ d V s hs
    obtain ⟨hn, j, hsp, hj⟩ := hs
    refine ⟨hn, fun i => Y.val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
    · have e : ∀ i, LinearMap.range (Y.val * j i).mulVecLin = (LinearMap.range (j i).mulVecLin).map Y.val.mulVecLin := by
        intro i; rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
      simp_rw [e]
      rw [← Submodule.map_iSup, hsp, Submodule.map_top, LinearMap.range_eq_top]
      intro y
      refine ⟨(Y⁻¹ : GL (Fin n) ℂ).val.mulVec y, ?_⟩
      simp [Matrix.mulVec_mulVec]
    · rw [← Matrix.mul_assoc, hN, Matrix.mul_assoc, (hj i).1, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, hρ w, Matrix.mul_assoc, (hj i).2 w, Matrix.mul_smul, Matrix.mul_assoc]
  obtain ⟨k, d, V, t, h1, h2, h3⟩ := h
  exact ⟨k, d, V, t, h1, tr h2, tr h3⟩

theorem formSmall (hL2 : ArtinGalois.LocalGlobalInputs.Lent2) (hS : ComplexExponentSymmetry) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] {n : ℕ} (π : AutomorphicRepresentation.Rep F n) (ψ : AutomorphicRepresentation.Fam F n) (hc : π.Cuspidal)
    (hu : π.Unitary) (hr : π.Rec r ψ) :
    (∀ v, SmallF (ψ.fin v)) ∧ (∀ (τ : F →+* ℂ) (P : RealParameter₄), ArchimedeanWeilGroup.IsRealEmbedding τ → HasRealParameter₂ (ψ.inf τ) P → SmallR P) ∧
      ∀ (τ : F →+* ℂ) (P : ComplexParameter₅), ¬ ArchimedeanWeilGroup.IsRealEmbedding τ → HasComplexParameter₂ (ψ.inf τ) P → SmallC P := by
  obtain ⟨k, hk, ⟨σ⟩⟩ := hL2.models.1 F
  obtain ⟨π', hl⟩ := (hL2.liftC a ε r hL k F σ n).1 π hc
  have hn : 0 < n := hc.1
  have u' : π'.Unitary := hl.uni.1 hu
  have hfp : AutomorphicRepComparison.FamPar σ ψ (AutomorphicRepComparison.famC π') := (hl.rc ψ).1 hr
  refine ⟨fun v => ?_, fun τ P hτ hP => ?_, fun τ P hτ hP => ?_⟩
  · obtain ⟨h1, h2⟩ := unitary_exponents_small_finite hL2.inn hL2.auxiliaryHypotheses₃.sch π' hn u' (AutomorphicRepresentationsGL.plE σ v)
    exact finSmall hL2.auxiliaryHypotheses₃.df σ v (ψ.fin v) _ (hfp.1 v) h1 h2
  · have ht : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal :=
      InfinitePlace.isReal_mk_iff.2 ((isReal_comp σ τ).2 hτ)
    rw [reEq hτ _ ht (hfp.2 τ) hP]
    exact unitary_exponents_small_real hL2.auxiliaryHypotheses₃.sch π' hn u' _
  · have ht : ¬ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal :=
      fun h => hτ ((isReal_comp σ τ).1 (InfinitePlace.isReal_mk_iff.1 h))
    rw [coEq hτ _ ht (hfp.2 τ) hP]
    exact smallC_atEm _ _ ht (fun w => ⟨unitary_exponents_small_complex π' hn u' w, hS k n π' hn u' w⟩)

theorem smallForm (hL2 : ArtinGalois.LocalGlobalInputs.Lent2) (hS : ComplexExponentSymmetry) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (θ : Fam F) (h : OfForm r f θ) : Small θ := by
  obtain ⟨h, π, ψ, ⟨hc, hu, -⟩, hr, hX⟩ := h
  have key : ∀ (m : ℕ) (e : f.n = m), (∀ v, SmallF ((e ▸ ψ : AutomorphicRepresentation.Fam F m).fin v)) ∧
      (∀ (τ : F →+* ℂ) (P : RealParameter₄), ArchimedeanWeilGroup.IsRealEmbedding τ → HasRealParameter₂ ((e ▸ ψ : AutomorphicRepresentation.Fam F m).inf τ) P → SmallR P) ∧
      ∀ (τ : F →+* ℂ) (P : ComplexParameter₅), ¬ ArchimedeanWeilGroup.IsRealEmbedding τ → HasComplexParameter₂ ((e ▸ ψ : AutomorphicRepresentation.Fam F m).inf τ) P → SmallC P := by
    intro m e; subst e; exact formSmall hL2 hS hL π ψ hc hu hr
  obtain ⟨kf, kr, kc⟩ := key θ.n h
  obtain ⟨hX1, hX2, hX3⟩ := hX
  refine ⟨fun v => smallF_of_iso (hX1 v) (kf v), fun w hw => ?_, fun w hw => ?_⟩
  · have hw' : (InfinitePlace.mk w.embedding).IsReal := by rwa [InfinitePlace.mk_embedding]
    have hτ : ArchimedeanWeilGroup.IsRealEmbedding w.embedding := InfinitePlace.isReal_iff.1 hw
    rw [← ArtinGaloisProofs.LEpsilonFactorComparison₂.re_congr θ (InfinitePlace.mk_embedding w) hw hw']
    exact kr _ _ hτ (hX2 _ hw')
  · have hw' : (InfinitePlace.mk w.embedding).IsComplex := by rwa [InfinitePlace.mk_embedding]
    have hτ : ¬ ArchimedeanWeilGroup.IsRealEmbedding w.embedding := fun h => InfinitePlace.not_isReal_iff_isComplex.2 hw (InfinitePlace.isReal_iff.2 h)
    have := hX3 _ hw'
    rw [if_pos (by rw [InfinitePlace.mk_embedding])] at this
    rw [← ArtinGaloisProofs.LEpsilonFactorComparison₂.co_congr θ (InfinitePlace.mk_embedding w) hw hw']
    exact kc _ _ hτ this

theorem nSmall_of (hS : ComplexExponentSymmetry) : ArtinGalois.ComparisonReductions.NSmall := by
  unfold ArtinGalois.ComparisonReductions.NSmall ArtinGalois.LocalConstantInductionReductions.NSmall
  intro hL2 _ _ _
  unfold ArtinGalois.LocalGlobalCompatibilityInputs.SmallSum
  intro a ε r hL F _ _ S φ hS' hφ
  exact small_ofSum r S φ hS'.1 hφ (fun i θ hθ => smallForm hL2 hS hL (S.f i) θ hθ)
end ArtinGaloisProofs.e_small

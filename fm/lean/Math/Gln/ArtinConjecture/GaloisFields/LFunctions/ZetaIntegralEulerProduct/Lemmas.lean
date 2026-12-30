import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.LocalSeries
set_option autoImplicit false
open NumberField Matrix Filter MeasureTheory ArtinSoluble ArtinSoluble.Z Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EulerProductReduction
open ArtinGalois.Z ArtinGalois.HeckeEigenStandardLevel

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem component_localInclusion_val (w w' : RamanujanSelberg.Pl K) (h : GL (Fin N) (w.adicCompletion K)) (i j : Fin N) :
    (cpt w' (finitePlaceInclusion₂ w h)).val i j = (1 : Matrix (Fin N) (Fin N) (w'.adicCompletion K)) i j +
      (RestrictedProduct.single (fun u => HeightOneSpectrum.adicCompletionIntegers K u) w ((h.val - 1) i j)) w' := by
  show (RestrictedProduct.evalRingHom _ w') (((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad K)) i j).2 + _) = _
  change ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad K)) i j).2 w' +
    (RestrictedProduct.single (fun u => HeightOneSpectrum.adicCompletionIntegers K u) w ((h.val - 1) i j)) w' = _
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    rfl
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]
    rfl

theorem component_localInclusion_same (w : RamanujanSelberg.Pl K) (h : GL (Fin N) (w.adicCompletion K)) : cpt w (finitePlaceInclusion₂ w h) = h := by
  ext i j
  rw [component_localInclusion_val]
  simp [RestrictedProduct.single, Matrix.sub_apply]

theorem component_localInclusion_ne {w w' : RamanujanSelberg.Pl K} (hw : w' ≠ w) (h : GL (Fin N) (w.adicCompletion K)) : cpt w' (finitePlaceInclusion₂ w h) = 1 := by
  ext i j
  rw [component_localInclusion_val]
  simp [RestrictedProduct.single, hw]

theorem localInclusion_mul (w : RamanujanSelberg.Pl K) (h h' : GL (Fin N) (w.adicCompletion K)) : finitePlaceInclusion₂ w (h * h') = finitePlaceInclusion₂ w h * finitePlaceInclusion₂ w h' := by
  unfold finitePlaceInclusion₂; rw [map_mul]; exact map_mul (GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₈ K))) _ _

theorem norm_int_le {w : RamanujanSelberg.Pl K} (x : HeightOneSpectrum.adicCompletionIntegers K w) : ‖(x : w.adicCompletion K)‖ ≤ 1 :=
  (Valued.toNormedField.norm_le_one_iff).2 ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 x.2)

theorem norm_det_of_mem_integralGL₃ {w : RamanujanSelberg.Pl K} {k : GL (Fin N) (w.adicCompletion K)} (hk : k ∈ RamanujanSelberg.KO w N) : ‖k.val.det‖ = 1 := by
  obtain ⟨k', rfl⟩ := hk
  have hu : IsUnit k'.val.det := (Matrix.isUnit_iff_isUnit_det _).mp k'.isUnit
  obtain ⟨u, hu⟩ := hu
  have hd : (GeneralLinearGroup.map (HeightOneSpectrum.adicCompletionIntegers K w).subtype k').val.det =
      ((u : HeightOneSpectrum.adicCompletionIntegers K w) : w.adicCompletion K) := by
    rw [hu]; exact (RingHom.map_det (HeightOneSpectrum.adicCompletionIntegers K w).subtype k'.val).symm
  rw [hd]
  have h1 := norm_int_le (w := w) (u : HeightOneSpectrum.adicCompletionIntegers K w)
  have h2 := norm_int_le (w := w) (↑u⁻¹ : HeightOneSpectrum.adicCompletionIntegers K w)
  have h3 : ‖((u : HeightOneSpectrum.adicCompletionIntegers K w) : w.adicCompletion K)‖ *
      ‖((↑u⁻¹ : HeightOneSpectrum.adicCompletionIntegers K w) : w.adicCompletion K)‖ = 1 := by
    rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv]; simp
  nlinarith [norm_nonneg ((u : HeightOneSpectrum.adicCompletionIntegers K w) : w.adicCompletion K),
    norm_nonneg ((↑u⁻¹ : HeightOneSpectrum.adicCompletionIntegers K w) : w.adicCompletion K)]

theorem of_setup (π' : Form) (X : Setup π'.K π'.f.n) : ArtinGalois.ZZ.IsOverTotallyComplexField π' := by
  intro g hg
  have hfix : ∀ x ∈ π'.K, (g * Qb.conj * g⁻¹) x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg
  let τ : π'.K →+* ℂ := (Qb.toC.comp (g⁻¹ : GQ).toRingEquiv.toRingHom).comp (algebraMap π'.K Qb)
  have hτ : (starRingEnd ℂ).comp τ = τ := by
    ext k
    have h1 := hfix (k : Qb) k.2
    simp only [AlgEquiv.mul_apply] at h1
    have h2 : Qb.conj ((g⁻¹ : GQ) (k : Qb)) = (g⁻¹ : GQ) (k : Qb) := by
      have := congrArg (g⁻¹ : GQ) h1
      simpa using this
    show starRingEnd ℂ (Qb.toC ((g⁻¹ : GQ) (k : Qb))) = Qb.toC ((g⁻¹ : GQ) (k : Qb))
    rw [← Qb.toComplex_conj, h2]
  have := X.typ τ
  rw [hτ] at this
  tauto

end ArtinGaloisProofs.EulerProductReduction

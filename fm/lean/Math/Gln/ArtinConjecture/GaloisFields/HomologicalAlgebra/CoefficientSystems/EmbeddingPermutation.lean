import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.HeckeStabilityRestriction
import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypes.PositiveRootCount
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.resgam
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem perm_append {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {b k : ℕ} (ω : M [⋀^Fin (b + k)]→ₗ[ℂ] W) (π : Equiv.Perm (Fin b)) (u : Fin b → M) (T : Fin k → M) :
    ω (Fin.append (fun m => u (π m)) T) = Equiv.Perm.sign π • ω (Fin.append u T) := by
  have h := ω.map_perm (Fin.append u T)
    (finSumFinEquiv.permCongr (Equiv.sumCongr π (Equiv.refl (Fin k))))
  have h1 : Fin.append (fun m => u (π m)) T
      = Fin.append u T ∘ (finSumFinEquiv.permCongr (Equiv.sumCongr π (Equiv.refl (Fin k)))) := by
    funext i
    induction i using Fin.addCases <;> simp [Equiv.permCongr_apply]
  rw [h1, h]
  simp [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

theorem smul_append {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {b k : ℕ} (ω : M [⋀^Fin (b + k)]→ₗ[ℂ] W) (c : Fin b → ℂ) (u : Fin b → M) (T : Fin k → M) :
    ω (Fin.append (fun m => c m • u m) T) = (∏ m, c m) • ω (Fin.append u T) := by
  have h := ω.toMultilinearMap.map_smul_univ (Fin.append c (fun _ => 1)) (Fin.append u T)
  have h1 : Fin.append (fun m => c m • u m) T
      = fun i => Fin.append c (fun _ => (1 : ℂ)) i • Fin.append u T i := by
    funext i
    induction i using Fin.addCases <;> simp
  rw [h1]
  refine h.trans ?_
  rw [Fin.prod_univ_add]
  simp

variable {B : Base} (D : Datum B)

theorem conjEmbedding_conjEmbedding₆ (ι : D.K →+* ℂ) : cj D (cj D ι) = ι := by
  ext x
  simp [cj]

theorem comp_bij (gK : D.K →+* D.K) :
    Function.Bijective (fun ι : D.K →+* ℂ => ι.comp gK) := by
  have hb : Function.Bijective gK.toRatAlgHom := Algebra.IsAlgebraic.algHom_bijective _
  refine (Finite.injective_iff_bijective).1 fun a b h => ?_
  ext x
  obtain ⟨y, rfl⟩ := hb.2 x
  exact RingHom.congr_fun h y

variable (j : DworkFamily.St.Qb →+* ℂ) (gK : D.K →+* D.K)

def bk : (D.K →+* ℂ) ≃ (D.K →+* ℂ) := (Equiv.ofBijective _ (comp_bij D gK)).symm

theorem pullbackEmbedding_comp (ι : D.K →+* ℂ) : (bk D gK ι).comp gK = ι :=
  (Equiv.ofBijective _ (comp_bij D gK)).apply_symm_apply ι

theorem comp_eq_iff (ι κ : D.K →+* ℂ) : ι.comp gK = κ ↔ ι = bk D gK κ :=
  ⟨fun h => (comp_bij D gK).1 (h.trans (pullbackEmbedding_comp D gK κ).symm), fun h => h ▸ pullbackEmbedding_comp D gK κ⟩

theorem pullbackEmbedding_conjEmbedding (ι : D.K →+* ℂ) : bk D gK (cj D ι) = cj D (bk D gK ι) := by
  symm
  rw [← comp_eq_iff]
  show ((starRingEnd ℂ).comp (bk D gK ι)).comp gK = _
  rw [RingHom.comp_assoc, pullbackEmbedding_comp]
  rfl

def qq (p : PositiveRootIndex₂ D j) : PositiveRootIndex₂ D j :=
  if h : Phi D j (bk D gK p.1.1) then ⟨(bk D gK p.1.1, p.1.2), h, p.2.2⟩
  else ⟨(cj D (bk D gK p.1.1), p.1.2), (ArtinGaloisProofs.PositiveRootIndex.phi_or D j _).resolve_left h, p.2.2⟩

def dd (p : PositiveRootIndex₂ D j) : ℂ := if Phi D j (bk D gK p.1.1) then 1 else -1

theorem rootIndexMap_fst_of_mem_type (p : PositiveRootIndex₂ D j) (h : Phi D j (bk D gK p.1.1)) :
    (qq D j gK p).1 = (bk D gK p.1.1, p.1.2) :=
  congrArg Subtype.val (dif_pos h)

theorem qq_fst_of_not_phi (p : PositiveRootIndex₂ D j) (h : ¬ Phi D j (bk D gK p.1.1)) :
    (qq D j gK p).1 = (cj D (bk D gK p.1.1), p.1.2) :=
  congrArg Subtype.val (dif_neg h)

theorem funLeft_rootVector_eq_smul (p : PositiveRootIndex₂ D j) :
    LinearMap.funLeft ℂ (Matrix (Fin D.N) (Fin D.N) ℂ) (fun ι : D.K →+* ℂ => ι.comp gK) (rv D j p)
      = dd D j gK p • rv D j (qq D j gK p) := by
  funext ι
  simp only [LinearMap.funLeft_apply, Pi.smul_apply, rv, comp_eq_iff, pullbackEmbedding_conjEmbedding]
  by_cases h : Phi D j (bk D gK p.1.1)
  · simp [dd, rootIndexMap_fst_of_mem_type D j gK p h, h]
  · have h' := (ArtinGaloisProofs.PositiveRootIndex.phi_or D j (bk D gK p.1.1)).resolve_left h
    have hne : bk D gK p.1.1 ≠ cj D (bk D gK p.1.1) := fun e => h (e ▸ h')
    simp only [dd, qq_fst_of_not_phi D j gK p h, h, if_false, conjEmbedding_conjEmbedding₆]
    by_cases h1 : ι = bk D gK p.1.1
    · subst h1
      simp [hne]
    · by_cases h2 : ι = cj D (bk D gK p.1.1)
      · subst h2
        simp [h1]
      · simp [h1, h2]

theorem rootIndexMap_injective : Function.Injective (qq D j gK) := by
  intro p r h
  have hq : (qq D j gK p).1 = (qq D j gK r).1 := congrArg Subtype.val h
  suffices p.1.1 = r.1.1 ∧ p.1.2 = r.1.2 from Subtype.ext (Prod.ext this.1 this.2)
  by_cases hp : Phi D j (bk D gK p.1.1) <;> by_cases hr : Phi D j (bk D gK r.1.1)
  all_goals
    first | rw [rootIndexMap_fst_of_mem_type D j gK p hp] at hq | rw [qq_fst_of_not_phi D j gK p hp] at hq
    first | rw [rootIndexMap_fst_of_mem_type D j gK r hr] at hq | rw [qq_fst_of_not_phi D j gK r hr] at hq
    obtain ⟨this, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ hq
    refine ⟨?_, h2⟩
  · exact (bk D gK).injective this
  · rw [← pullbackEmbedding_conjEmbedding] at this
    exact absurd ((bk D gK).injective this ▸ p.2.1) (ArtinGaloisProofs.PositiveRootIndex.not_phi_conjEmbedding_of_phi D j r.2.1)
  · rw [← pullbackEmbedding_conjEmbedding] at this
    exact absurd ((bk D gK).injective this ▸ r.2.1) (ArtinGaloisProofs.PositiveRootIndex.not_phi_conjEmbedding_of_phi D j p.2.1)
  · rw [← pullbackEmbedding_conjEmbedding, ← pullbackEmbedding_conjEmbedding] at this
    have h3 := congrArg (cj D) ((bk D gK).injective this)
    rwa [conjEmbedding_conjEmbedding₆, conjEmbedding_conjEmbedding₆] at h3

theorem exists_funLeft_nvec_eq_smul : ∃ (π : Equiv.Perm (Fin D.β)) (c : Fin D.β → ℂ), ∀ m,
    LinearMap.funLeft ℂ (Matrix (Fin D.N) (Fin D.N) ℂ) (fun ι : D.K →+* ℂ => ι.comp gK) (positiveRootVector D j m)
      = c m • positiveRootVector D j (π m) := by
  have hn : Nonempty (Fin D.β ≃ PositiveRootIndex₂ D j) := ArtinGaloisProofs.PositiveRootIndex.nonempty_equiv_positiveRootIndex D j
  let e : Fin D.β ≃ PositiveRootIndex₂ D j := hn.some
  have hv : ∀ m, positiveRootVector D j m = rv D j (e m) := fun m => by simp [positiveRootVector, hn, e]
  refine ⟨(e.trans (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (rootIndexMap_injective D j gK)))).trans e.symm,
    fun m => dd D j gK (e m), fun m => ?_⟩
  rw [hv, hv, funLeft_rootVector_eq_smul]
  simp

theorem funLeft_diagonal_eq (t : T0 D) :
    LinearMap.funLeft ℂ (Matrix (Fin D.N) (Fin D.N) ℂ) (fun ι : D.K →+* ℂ => ι.comp gK) (dg D t)
      = dg D (GaloisActionOnTorusAlgebra D gK t) := rfl

end ArtinGaloisProofs.resgam

open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.resgam in
theorem ArtinGalois.HarmonicFormComparison.resGam_holds : ArtinGalois.HarmonicFormComparison.ResGam := by
  unfold ArtinGalois.HarmonicFormComparison.ResGam
  intro B D _ j U V _ _ σ g α Ah J ψ _ gK a _
  obtain ⟨π, c, hc⟩ := exists_funLeft_nvec_eq_smul D j gK
  refine ⟨(∏ m, c m) * ((Equiv.Perm.sign π : ℤ) : ℂ), fun k ω t => ?_⟩
  funext x
  show J (ω (fun i => LinearMap.funLeft ℂ (Matrix (Fin D.N) (Fin D.N) ℂ) (fun ι : D.K →+* ℂ => ι.comp gK)
      (Fin.append (positiveRootVector D j) (fun m => dg D (t m)) i)) (AhA D g a x)) = _
  have h : (fun i => LinearMap.funLeft ℂ (Matrix (Fin D.N) (Fin D.N) ℂ) (fun ι : D.K →+* ℂ => ι.comp gK)
      (Fin.append (positiveRootVector D j) (fun m => dg D (t m)) i))
      = Fin.append (fun m => c m • positiveRootVector D j (π m)) (fun m => dg D (GaloisActionOnTorusAlgebra D gK (t m))) := by
    funext i
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right, hc, funLeft_diagonal_eq]
  rw [h, smul_append, perm_append]
  simp only [res, Pi.smul_apply, map_smul, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]

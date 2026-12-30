import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SliceLocalFactor
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.Integrability
import Gln.ArtinConjecture.GaloisFields.Adeles.Characters.PlacesAbove
set_option autoImplicit false
open NumberField MeasureTheory Topology
noncomputable section
namespace ArtinGaloisProofs.SplitLocalGlobalComparison
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound

section gen
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem ev_mul (c : ℂ) (f : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun a => c * f a) M = c * LocalCorrespondence.ev f M := by
  unfold LocalCorrespondence.ev
  split_ifs <;> simp

theorem unipotentQuotientIntegral_const_mul₃ (D : LocalCorrespondence.Ms x) (c : ℂ) (f : x.G n → ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun a => c * f a) = c * LocalCorrespondence.iwasawaIntegral₂ D f := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  rw [← tsum_mul_left]
  congr 1
  funext a
  simp only [ev_mul, integral_const_mul]
  ring

def KeyP (D : LocalCorrespondence.Ms x) (μ : Measure (x.G n)) (κ : ℂ) : Prop :=
  ∀ f : x.G n → ℂ, Integrable f μ → ∫ g, f g ∂μ = κ * LocalCorrespondence.iwasawaIntegral₂ D fun a : x.G n =>
    ∫ b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K, LocalCorrespondence.ev f (ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.unitriangularOfEntries b * a.val) ∂Measure.pi fun _ => D.dx

theorem kappa_ne (D : LocalCorrespondence.Ms x) (μ : Measure (x.G n)) [μ.IsHaarMeasure] (κ : ℂ) (hκ : KeyP D μ κ) : κ ≠ 0 := by
  intro h0
  have hint := ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.lc_int μ inferInstance _ (ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.ind_lc (x := x) (n := n))
    (ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.ind_cs (x := x) (n := n))
  have e := hκ _ hint
  rw [h0, zero_mul] at e
  have ho : IsOpen (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) := SymplecticTransfer.integralGLSubgroup_open
  have hK : MeasurableSet (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) := ho.measurableSet
  rw [integral_indicator hK, setIntegral_const] at e
  have hpos : 0 < μ (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) := ho.measure_pos μ ⟨1, (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)).one_mem⟩
  have hfin : μ (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) < ⊤ := (SymplecticTransfer.integralGLSubgroup_compact (F := x.F) (v := x.v)).measure_lt_top
  have e2 : μ.real (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) = 0 := by simpa using e
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at e2
  rcases e2 with e2 | e2
  · exact hpos.ne' e2
  · exact hfin.ne e2

theorem sec_lc {G Y : Type} [TopologicalSpace G] [TopologicalSpace Y] {F : G × Y → ℂ} (hF : IsLocallyConstant F)
    (a : G) : IsLocallyConstant fun c => F (a, c) :=
  hF.comp_continuous (continuous_const.prodMk continuous_id)

theorem sec_cs {G Y : Type} [TopologicalSpace G] [TopologicalSpace Y] [T2Space Y] {F : G × Y → ℂ}
    (hF : HasCompactSupport F) (a : G) : HasCompactSupport fun c => F (a, c) := by
  refine HasCompactSupport.intro (hF.isCompact.image continuous_snd) fun c hc => ?_
  by_contra hne
  exact hc ⟨(a, c), subset_tsupport _ hne, rfl⟩

theorem double (D : LocalCorrespondence.Ms x) (μ : Measure (x.G n)) [μ.IsHaarMeasure] (κ : ℂ) (hκ : KeyP D μ κ)
    (F : x.G n × x.G n → ℂ) (hl : IsLocallyConstant F) (hc : HasCompactSupport F) :
    ∫ p, F p ∂(μ.prod μ) = κ * κ * LocalCorrespondence.iwasawaIntegral₂ D (fun a₁ : x.G n => ∫ b₁ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K,
      LocalCorrespondence.iwasawaIntegral₂ D (fun a₂ : x.G n => ∫ b₂ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K,
        F (ArtinGalois.LocalZetaUnfolding.unipotentGL₂ (n := n) b₁ * a₁, ArtinGalois.LocalZetaUnfolding.unipotentGL₂ (n := n) b₂ * a₂) ∂Measure.pi fun _ => D.dx)
        ∂Measure.pi fun _ => D.dx) := by
  have hI : Integrable F (μ.prod μ) := hl.continuous.integrable_of_hasCompactSupport hc
  rw [integral_prod F hI, hκ _ hI.integral_prod_left]
  simp only [ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.ev_eq]
  have hin : ∀ a, ∫ c, F (a, c) ∂μ = κ * LocalCorrespondence.iwasawaIntegral₂ D (fun a₂ : x.G n => ∫ b₂ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K,
      F (a, ArtinGalois.LocalZetaUnfolding.unipotentGL₂ (n := n) b₂ * a₂) ∂Measure.pi fun _ => D.dx) := fun a => by
    rw [hκ _ (ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.lc_int μ inferInstance _ (sec_lc hl a) (sec_cs hc a))]
    simp only [ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.ev_eq]
  simp only [hin, integral_const_mul, unipotentQuotientIntegral_const_mul₃]
  ring
end gen
end ArtinGaloisProofs.SplitLocalGlobalComparison

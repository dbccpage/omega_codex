import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.UniformSupport
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.Level
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.ColumnSmoothingIdentity
open LocalHarmonicAnalysis.MirabolicRankinSelberg SymplecticTransfer

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem continuous_invTranspose₄ : Continuous (fun g : x.G n => (iT n x.v) g) :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩

def subIso {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (x.G n) V) :
    Subrepresentation ρ ≃o Subrepresentation (ρ.comp (iT n x.v).toMonoidHom) where
  toFun S := ⟨S.toSubmodule, fun g _ hv => S.apply_mem_toSubmodule ((iT n x.v) g) hv⟩
  invFun S := ⟨S.toSubmodule, fun g v hv => by
    exact S.apply_mem_toSubmodule ((iT n x.v) g) hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def tIrr (σ : LocalCorrespondence.Irr x n) : LocalCorrespondence.Irr x n where
  V := σ.V
  π := tρ σ.π
  smooth a := (σ.smooth a).preimage continuous_invTranspose₄
  irr := by
    exact (subIso σ.π).isSimpleOrder_iff.1 σ.irr

def InverseCharacterMeasureDatum (D : LocalCorrespondence.Ms x) : LocalCorrespondence.Ms x where
  ψ := D.ψ⁻¹
  cont := by
    have : (fun a => D.ψ⁻¹ a) = fun a => D.ψ (-a) := funext fun a => AddChar.inv_apply D.ψ a
    show Continuous fun a => D.ψ⁻¹ a
    rw [this]; exact D.cont.comp continuous_neg
  ne := inv_ne_one.2 D.ne
  dx := D.dx
  haar := D.haar
  self := by
    have e : {b : x.K | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ⁻¹ (a * b) = 1} = {b | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} := by
      ext b
      simp only [AddChar.inv_apply, AddChar.map_neg_eq_inv, inv_eq_one]
    rw [e]; exact D.self
  ϖ := D.ϖ
  unif := D.unif
  dk := D.dk
  haarK := D.haarK

theorem Dinv_psi_eq_inv (D : LocalCorrespondence.Ms x) : (InverseCharacterMeasureDatum D).ψ = D.ψ⁻¹ := rfl

theorem wt_mem (D : LocalCorrespondence.Ms x) {m : ℕ} (hm : m < n) (σ : LocalCorrespondence.Irr x n) {V : x.G n → ℂ} (hV : V ∈ σ.Wh D.ψ) :
    LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde V) ∈ (tIrr σ).Wh (InverseCharacterMeasureDatum D).ψ ∧
      ∃ V₀ ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K), ∀ g h : x.G n, h.val ∈ V₀ →
        LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde V) (g * h) = LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde V) g := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hV
  have ew : LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde (fun g => Λ (σ.π g a))) =
      fun g => tΛ σ.π Λ ((tIrr σ).π g ((tIrr σ).π (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v) a)) := by
    rw [LocalCorrespondence.LocalFunctionalEquation.partialLongWeylTranslate_eq_rt hm, LocalCorrespondence.LocalFunctionalEquation.tilde_eq, show (fun g => Λ (σ.π g a)) = Wf σ.π Λ a from rfl,
      tilde_Wf, rt_Wf_eq_Wf_apply]
    rfl
  obtain ⟨V₀, hV₀, hfix⟩ := ArtinGaloisProofs.a5x_wg1.level (tIrr σ) ((tIrr σ).π (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v) a)
  refine ⟨?_, V₀, hV₀, fun g h hh => ?_⟩
  · by_cases h0 : Λ = 0
    · refine ⟨0, 0, fun u _ _ b => by simp, ?_⟩
      rw [ew, h0]
      funext g
      simp [tΛ]
    · have S := (ArtinGaloisProofs.RowSmoothingIdentity.whittakerSystem_of_functional_ne_zero D σ Λ hΛ h0).tilde_whittakerData
      refine ⟨tΛ σ.π Λ, (tIrr σ).π (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m x.v) a, fun u hu1 hu2 b => ?_, ew⟩
      have := S.w u ((ArtinGaloisProofs.RowSmoothingIdentity.unitriangular_iff_blockTriangular_and_diag u).2 ⟨hu1, hu2⟩) b
      rw [ArtinGaloisProofs.RowSmoothingIdentity.superdiagonalSum_eq_sum_ite₂] at this
      exact this
  · rw [ew]
    show tΛ σ.π Λ ((tIrr σ).π (g * h) _) = _
    rw [map_mul, Module.End.mul_apply, hfix h hh]

end ArtinGaloisProofs.ColumnSmoothingIdentity

import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitFlickerIntegrals.FiniteSumKernel
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.Injectivity
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaComparison
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerType
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceFold
open SymplecticTransfer LocalCorrespondence LocalCorrespondence.LF LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

def ConvergesForLargeRe (Φ : (Fin (m + 1) → x.K) → ℂ) (W W' : x.G (m + 1) → ℂ) : Prop :=
  (Continuous fun a : x.G (m + 1) => Φ (eA (m + 1) _ ᵥ* a.val) * W a * W' a) ∧
  (∀ u : x.G (m + 1), UniT u → ∀ a : x.G (m + 1),
    Φ (eA (m + 1) _ ᵥ* (u * a).val) * W (u * a) * W' (u * a) = Φ (eA (m + 1) _ ᵥ* a.val) * W a * W' a) ∧
  ∃ C : ℝ, ∀ s : ℂ, C < s.re →
    Integrable (fun a => Φ (eA (m + 1) _ ᵥ* a.val) * W a * W' a * ((‖a.val.det‖ : ℝ) : ℂ) ^ s) (μN x (m + 1))

theorem cvI_Wf_of_locallyConstant_compactSupport {ψ : AddChar x.K Circle} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ρ : Representation ℂ (x.G (m + 1)) V} {ρ' : Representation ℂ (x.G (m + 1)) V'} {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
    (S : LocalHarmonicAnalysis.WhittakerTypeLFactors.WhittakerTypeFunctional ρ ψ Λ) (S' : LocalHarmonicAnalysis.WhittakerTypeLFactors.WhittakerTypeFunctional ρ' ψ⁻¹ Λ') (y : V) (y' : V') {Φ : (Fin (m + 1) → x.K) → ℂ}
    (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) :
    ConvergesForLargeRe Φ (Wf ρ Λ y) (Wf ρ' Λ' y') := by
  have cv := LocalHarmonicAnalysis.WhittakerTypeLFactors.convergent_fE S S' (y, y', ⟨Φ, hl, hc⟩)
  have e : (fun a : x.G (m + 1) => Φ (eA (m + 1) _ ᵥ* a.val) * Wf ρ Λ y a * Wf ρ' Λ' y' a) =
      fE ρ Λ ρ' Λ' (y, y', ⟨Φ, hl, hc⟩) := funext fun a => by
    rw [fE, mul_comm (Wf ρ Λ y a * _), ← mul_assoc]
  obtain ⟨C, hC⟩ := ev_lR.1 (cv.int 0)
  refine ⟨e ▸ cv.1, fun u hu a => (congrFun e _).trans ((cv.2.1 u hu a).trans (congrFun e _).symm), C, fun s hs => (hC s hs).congr (.of_forall fun a => ?_)⟩
  show fE ρ Λ ρ' Λ' _ a * _ = _
  rw [sub_zero, fE, mul_comm (Wf ρ Λ y a * _), ← mul_assoc]
  rfl

theorem convergesForLargeRe_whittaker_and_tilde (D : LocalCorrespondence.Ms x) {σ σ' : LocalCorrespondence.Irr x (m + 1)} {W W' : x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh D.ψ)
    (hW' : W' ∈ σ'.Wh D.ψ⁻¹) {Φ : (Fin (m + 1) → x.K) → ℂ} (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) :
    ConvergesForLargeRe Φ W W' ∧ ConvergesForLargeRe Φ (LocalCorrespondence.tilde W) (LocalCorrespondence.tilde W') := by
  have z : ∀ f f' : x.G (m + 1) → ℂ, (f = 0 ∨ f' = 0) → ConvergesForLargeRe Φ f f' := fun f f' h =>
    ⟨by rcases h with rfl | rfl <;> simpa using continuous_const, fun u _ a => by rcases h with rfl | rfl <;> simp,
      0, fun s _ => by rcases h with rfl | rfl <;> simp⟩
  obtain ⟨Λ, y, hu, rfl⟩ := hW
  obtain ⟨Λ', y', hu', rfl⟩ := hW'
  by_cases h : Λ = 0 ∨ Λ' = 0
  · refine ⟨z _ _ ?_, z _ _ ?_⟩ <;> rcases h with rfl | rfl
    · exact .inl (funext fun _ => rfl)
    · exact .inr (funext fun _ => rfl)
    · exact .inl (funext fun g => by simp [LocalCorrespondence.tilde, LocalCorrespondence.ev])
    · exact .inr (funext fun g => by simp [LocalCorrespondence.tilde, LocalCorrespondence.ev])
  push_neg at h
  have hw : ∀ (τ : LocalCorrespondence.Irr x (m + 1)) (ψ : AddChar x.K Circle) (L : τ.V →ₗ[ℂ] ℂ),
      (∀ u : x.G (m + 1), u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ v : τ.V,
        L (τ.π u v) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * L v) → IsWhittakerFunctionalGL τ.π ψ L :=
    fun τ ψ L hL u hu' v => by
      rw [hL u ((ArtinGaloisProofs.KirillovInjectivity₂.unitriangular_iff_blockTriangular u).1 hu').1 ((ArtinGaloisProofs.KirillovInjectivity₂.unitriangular_iff_blockTriangular u).1 hu').2 v, ArtinGaloisProofs.KirillovInjectivity₂.superdiagonalSum_eq₂]
  have c' : Continuous (D.ψ⁻¹ : AddChar x.K Circle) := D.cont.comp continuous_neg
  have ne' : (D.ψ⁻¹ : AddChar x.K Circle) ≠ 1 := inv_ne_one.2 D.ne
  have S : LocalHarmonicAnalysis.WhittakerTypeLFactors.WhittakerTypeFunctional σ.π D.ψ Λ :=
    LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerTypeFunctional_of_mirabolic ⟨D.cont, D.ne, σ.smooth, ArtinGaloisProofs.KirillovInjectivity₂.irred_of σ, hw σ _ Λ hu, h.1⟩
  have S' : LocalHarmonicAnalysis.WhittakerTypeLFactors.WhittakerTypeFunctional σ'.π D.ψ⁻¹ Λ' :=
    LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerTypeFunctional_of_mirabolic ⟨c', ne', σ'.smooth, ArtinGaloisProofs.KirillovInjectivity₂.irred_of σ', hw σ' _ Λ' hu', h.2⟩
  refine ⟨cvI_Wf_of_locallyConstant_compactSupport S S' y y' hl hc, ?_⟩
  have e : ∀ (τ : LocalCorrespondence.Irr x (m + 1)) (L : τ.V →ₗ[ℂ] ℂ) (a : τ.V),
      LocalCorrespondence.tilde (fun g => L (τ.π g a)) = Wf (tρ τ.π) (tΛ τ.π L) a := fun τ L a => funext fun g => by
    rw [← tilde_Wf, LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.tilde_eq_antidiagonal_mul_inverseTranspose]
    show LocalCorrespondence.ev _ _ = _
    rw [show ((g⁻¹).valᵀ).submatrix Fin.rev id = (Jn (m + 1) (AdelicSymplecticBasics.Fv x.F x.v) * invTranspose g).val from
      Matrix.ext fun i j => ?_, LocalCorrespondence.LocalFunctionalEquation.ev_val]
    · rfl
    · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i.rev (fun c _ hc => by simp [Jn_val, hc]) (by simp)]
      simp [Jn_val]
      rw [← Matrix.coe_units_inv]
      rfl
  rw [show (fun g => Λ (σ.π g y)) = _ from rfl, e σ Λ y, e σ' Λ' y']
  exact cvI_Wf_of_locallyConstant_compactSupport S.tilde_whittakerType S'.tilde_whittakerType y y' hl hc

end ArtinGaloisProofs.SplitPlaceFold

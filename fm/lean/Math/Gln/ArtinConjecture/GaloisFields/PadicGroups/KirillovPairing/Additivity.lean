import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovConvergence
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.Hermitian
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.Uniqueness
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.KirillovFormInvariance
open ArtinGalois.AutomorphicHeckeAnalysis.KirillovProductConvergence

theorem ev_sub {x : LocalCorrespondence.LF} {n : ℕ} (f f' : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (f - f') M = LocalCorrespondence.ev f M - LocalCorrespondence.ev f' M := by
  unfold LocalCorrespondence.ev; split_ifs <;> simp

theorem kirillovPairing_eq_tsum {x : LocalCorrespondence.LF} {m : ℕ} (D : LocalCorrespondence.Ms x) (W W₁ : x.G (m + 1) → ℂ) :
    ArtinGalois.EllipticWhittakerLocal.kirD D W W₁ = ∑' a, iwasawaIntegralTerm D (kf W W₁) a := rfl

theorem kf_sub {x : LocalCorrespondence.LF} {m : ℕ} (X Y Z : x.G (m + 1) → ℂ) : kf (m := m) (X - Y) Z = kf X Z - kf Y Z := by
  funext h; simp only [kf, ev_sub, Pi.sub_apply, sub_mul]

theorem iwasawaIntegralTerm_sub {x : LocalCorrespondence.LF} {m : ℕ} (D : LocalCorrespondence.Ms x) (f f' : x.G m → ℂ) (a : Fin m → ℤ)
    (hf : Integrable (fun k : RamanujanSelberg.KO x.v m => LocalCorrespondence.ev f
      (Matrix.diagonal (fun i => (((D.ϖ ^ a i : x.Kˣ)) : x.K)) * ((k : x.G m) : Matrix (Fin m) (Fin m) x.K))) (D.dk m))
    (hf' : Integrable (fun k : RamanujanSelberg.KO x.v m => LocalCorrespondence.ev f'
      (Matrix.diagonal (fun i => (((D.ϖ ^ a i : x.Kˣ)) : x.K)) * ((k : x.G m) : Matrix (Fin m) (Fin m) x.K))) (D.dk m)) :
    iwasawaIntegralTerm D (f - f') a = iwasawaIntegralTerm D f a - iwasawaIntegralTerm D f' a := by
  unfold iwasawaIntegralTerm
  simp only [ev_sub]
  rw [integral_sub hf hf', mul_sub]

theorem kirillovPairing_sub_left {x : LocalCorrespondence.LF} {m : ℕ} (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x (m + 1)) (hg : σ.Generic)
    (hu : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.Unit σ) (hKC : KirillovProductConverges) (X Y Z : x.G (m + 1) → ℂ) (hX : X ∈ σ.Wh D.ψ) (hY : Y ∈ σ.Wh D.ψ)
    (hZ : Z ∈ σ.Wh D.ψ) : ArtinGalois.EllipticWhittakerLocal.kirD D (X - Y) Z = ArtinGalois.EllipticWhittakerLocal.kirD D X Z - ArtinGalois.EllipticWhittakerLocal.kirD D Y Z := by
  obtain ⟨hi, hs, -⟩ := hKC x D m σ hg hu
  rw [kirillovPairing_eq_tsum, kirillovPairing_eq_tsum, kirillovPairing_eq_tsum, kf_sub]
  rw [← Summable.tsum_sub (Summable.of_norm (hs X hX Z hZ)) (Summable.of_norm (hs Y hY Z hZ))]
  congr 1; funext a
  exact iwasawaIntegralTerm_sub D _ _ a (hi X hX Z hZ a) (hi Y hY Z hZ a)

theorem sub_mem_whittakerModel {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1)
    (X Y : x.G n → ℂ) (hX : X ∈ σ.Wh ψ) (hY : Y ∈ σ.Wh ψ) : X - Y ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hX
  obtain ⟨Λ', b, hΛ', rfl⟩ := hY
  by_cases h0 : Λ = 0
  · subst h0
    refine ⟨Λ', -b, hΛ', ?_⟩
    funext g; simp
  · obtain ⟨c, hc'⟩ := ArtinGalois.EllipticWhittakerLocal.whittakerFunctionalUnique_holds x ψ hc h1 n σ Λ Λ' hΛ hΛ' h0
    subst hc'
    refine ⟨Λ, a - c • b, hΛ, ?_⟩
    funext g; simp [map_sub, map_smul]

end ArtinGaloisProofs.KirillovFormInvariance

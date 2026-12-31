import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.NumeratorOperator
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.LatticeIdentity
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.LatticeDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.InverseNormEmbeddings
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.LatticeMembership
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N]
  (F : Model 𝔈 K)

def monQ (a b : GL (Fin N) K) (m : Emb p K → Fin N → Fin N → ℕ) (σ : Emb p K) : MvPolynomial (Fin N × Fin N) ℂ_[p] :=
  let Y : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ_[p]) :=
    ((b⁻¹ : GL (Fin N) K).1.map fun z => MvPolynomial.C (embIn ℂ_[p] σ z)) * Matrix.mvPolynomialX (Fin N) (Fin N) ℂ_[p] *
      ((a⁻¹ : GL (Fin N) K).1.map fun z => MvPolynomial.C (embIn ℂ_[p] σ z))
  ∏ i, ∏ j, Y i j ^ m σ i j

theorem lattice_eq (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N,
    ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K),
    algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b m D → ∀ x : Vec.Pt K, (∀ σ, (N : ℤ) + D σ ≤ integerWeights x.χ σ) →
    ∀ k : Vec.Two N F →₀ ℕ,
      algebraMap (NormalClosureIntegers K) ℂ_[p] (gOf 𝔉 j Ω k) * ext0 (fun v => (x.χ v : ℂ_[p])) (Vec.latPt (𝔉.b j) k).det =
        ext0 (fun u => (sm x.χ u : ℂ_[p])) (Vec.latPt (𝔉.b j) k).det *
          ((algHom D (Matrix.GeneralLinearGroup.det (a * b)) : ℂ_[p]) *
            latticePolynomial (monQ a b m) (fun σ => (integerWeights x.χ σ - D σ - N).toNat) (Vec.latPt (𝔉.b j) k)) := by
  filter_upwards [eventually_latPt_inv_mem 𝔉, eventually_norm_det_latPt 𝔉] with j hj hd
  intro a _ b _ m D Ω hΩ x hD k
  by_cases hk : IsUnit (Vec.latPt (𝔉.b j) k)
  swap
  · have hd' : ¬ IsUnit (Vec.latPt (𝔉.b j) k).det := mt (Matrix.isUnit_iff_isUnit_det _).2 hk
    simp only [gOf, Vec.Val.extendZero_of_not_isUnit _ hk, Vec.Val.extendZero_of_not_isUnit _ hd', map_zero, zero_mul]
  obtain ⟨g, hg⟩ := hk
  have hm := hj k g hg
  have e2 : (Vec.latPt (𝔉.b j) k).det = ((Matrix.GeneralLinearGroup.det g : Kˣ) : K) := by rw [← hg]; rfl
  have e1 : gOf 𝔉 j Ω k = Ω (g⁻¹, 1) * nrmInv g := by simp only [gOf]; rw [← hg, Vec.Val.extendZero_val]
  have e3 : algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω (g⁻¹, 1)) = monom m D (a * (g⁻¹ * 1) * b) := by
    have := congrFun hΩ (g⁻¹, 1)
    simp only [Function.comp_apply] at this
    rw [this, stdFn, Set.indicator_of_mem hm]
  have e4 := algebraMap_nrmInv_aux g (by rw [hg]; exact hd k)
  rw [e1, map_mul, e3, e4, e2, Vec.Val.extendZero_val, Vec.Val.extendZero_val, ← hg]
  exact lattice_core a b g m D x hD (monQ a b m) (fun g σ => eval_monomialPolynomial a b g m σ)

end ArtinAllFieldsProofs.AnalyticPairing.Frame

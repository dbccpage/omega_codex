import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.ContinuationRootBounds
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.Eigenvalues
import Gln.ArtinConjecture.GaloisFields.LFunctions.GammaFactors.StripBound
set_option autoImplicit false
open Complex MeasureTheory

namespace ArtinGaloisProofs.GammaFactorHolomorphy₂
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

theorem frob_ex {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) : ∃ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 := by
  obtain ⟨Φ, hΦ⟩ := (ha x).1 D.ϖ
  exact ⟨Φ, ArtinGaloisProofs.l4.deg_Phi ha D.ϖ D.unif Φ (by rw [hΦ])⟩

theorem dual_ex {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : ∃ Vd : LocalCorrespondence.WD x n, V.IsDual Vd :=
  ⟨WeilDeligneDictionary.WeilDeligneDualParameter.dualWeilDeligne V, ⟨1, by simp [WeilDeligneDictionary.WeilDeligneDualParameter.dualWD_monodromy_eq_neg_transpose], fun w => by
    rw [WeilDeligneDictionary.WeilDeligneDualParameter.dualWD_rho_eq_transpose_inv, Units.val_one, Matrix.mul_one, ← Matrix.transpose_mul, ← map_mul, inv_mul_cancel,
      map_one, Matrix.transpose_one]⟩⟩

theorem charpoly_roots_of_unitary {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : star g * g = 1) :
    Multiset.card g.charpoly.roots = N ∧ (∀ t ∈ g.charpoly.roots, ‖t‖ = 1) ∧
      (fun m : ℕ => (g ^ m).trace) = psum g.charpoly.roots := by
  refine ⟨?_, fun t ht => ?_, funext fun m => ArtinGaloisProofs.SpecialUnitaryWeylMoments.trace_pow' g m⟩
  · rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · have h := ArtinGaloisProofs.SpecialUnitaryWeylMoments.unit_root g hg t ht
    have h2 : (‖t‖ : ℂ) ^ 2 = 1 := by
      rw [← Complex.mul_conj', mul_comm]
      exact h
    have h3 : ‖t‖ ^ 2 = 1 := by exact_mod_cast h2
    have h4 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖t‖ - 1), sq_nonneg (‖t‖ + 1)]

theorem norm_inv_eq_one_and_ne_zero_of_norm_eq_one (ts : Multiset ℂ) (h : ∀ t ∈ ts, ‖t‖ = 1) :
    (∀ t ∈ ts.map (·⁻¹), ‖t‖ = 1) ∧ (∀ t ∈ ts, t ≠ 0) ∧ ∀ t ∈ ts.map (·⁻¹), t ≠ 0 := by
  refine ⟨fun t ht => ?_, fun t ht h0 => ?_, fun t ht h0 => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 ht
    rw [norm_inv, h u hu, inv_one]
  · have := h t ht
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 ht
    have := h u hu
    rw [inv_eq_zero] at h0
    rw [h0, norm_zero] at this
    exact zero_ne_one this

theorem prod_norm_one (ts : Multiset ℂ) (h : ∀ t ∈ ts, ‖t‖ = 1) (e : ℤ) : ‖ts.prod ^ e‖ = 1 := by
  rw [norm_zpow, Multiset.prod_eq_foldr]
  suffices ‖ts.prod‖ = 1 by rw [← Multiset.prod_eq_foldr, this, one_zpow]
  induction ts using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self a s),
      ih fun t ht => h t (Multiset.mem_cons_of_mem ht), one_mul]

noncomputable def gammaFactorBound (q : ℕ) (θ K : ℝ) (c₀ : ℂ) (N : ℕ) (mz : ℤ) (A₁ : ℝ) (d₁ d₂ : ℕ) : ℝ :=
  ‖c₀‖ ^ N * (q : ℝ) ^ (|(mz : ℝ)| * (K + θ + 1)) * (1 + A₁ * (q : ℝ) ^ K) ^ (d₁ * N) /
    (1 - (q : ℝ) ^ (-(7 / 8 * θ))) ^ (d₂ * N)

theorem fac_strip {x : LocalCorrespondence.LF} (hq : 2 ≤ x.q) {θ K : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (D : LocalCorrespondence.Ms x) {m N : ℕ}
    (σ : LocalCorrespondence.Irr x m) (V Vd : LocalCorrespondence.WD x m) (Φ : x.W) (c₀ : ℂ) (e f : ℤ) {A₁ A₂ : ℝ} {d₁ d₂ : ℕ}
    (hN : Good A₁ d₁ (fun X => LocalCorrespondence.detOn (1 - X • V.ρ Φ) V.inertiaInvariantsKerMonodromy))
    (hD : Good A₂ d₂ (fun X => LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy)) (hA₁ : 0 ≤ A₁)
    (hA₂ : A₂ ≤ (x.q : ℝ) ^ ((1 : ℝ) / 2 - θ))
    (τ : LocalCorrespondence.Irr x N) (ts : Multiset ℂ) (hts : ∀ t ∈ ts, ‖t‖ = 1) (hcard : Multiset.card ts = N)
    (hform : ∀ s, ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ s = rankinSelbergEpsilon D τ σ s * frobeniusDetProduct V Φ ts s / dualFrobeniusDetProduct Vd Φ ts s)
    (heps : ∀ s, rankinSelbergEpsilon D τ σ s = c₀ ^ N * ts.prod ^ e * (x.q : ℂ) ^ (((N : ℤ) * f : ℤ) * s)) :
    DifferentiableOn ℂ (fun s => ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ (1 / 2 + s)) (strip K θ) ∧
      ∀ s ∈ strip K θ, ‖ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ (1 / 2 + s)‖ ≤ gammaFactorBound x.q θ K c₀ N ((N : ℤ) * f) A₁ d₁ d₂ := by
  have hNum := good_twist hN ts hts
  have hDen := good_twist hD (ts.map (·⁻¹)) (norm_inv_eq_one_and_ne_zero_of_norm_eq_one ts hts).1
  rw [hcard] at hNum
  rw [Multiset.card_map, hcard] at hDen
  have hG := gam_strip hq hθ hK c₀ (ts.prod ^ e) N ((N : ℤ) * f) (prod_norm_one ts hts e) hNum hDen hA₁ hA₂
  have heq : (fun s => ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ (1 / 2 + s)) = fun s : ℂ => c₀ ^ N * ts.prod ^ e *
      (x.q : ℂ) ^ ((((N : ℤ) * f : ℤ) : ℂ) * (1 / 2 + s)) *
      (ts.map fun t => LocalCorrespondence.detOn (1 - (t * (x.q : ℂ) ^ (-(1 / 2 + s))) • V.ρ Φ) V.inertiaInvariantsKerMonodromy).prod /
      ((ts.map (·⁻¹)).map fun t => LocalCorrespondence.detOn (1 - (t * (x.q : ℂ) ^ (-(1 - (1 / 2 + s)))) • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy).prod := by
    funext s
    rw [hform, heps, Multiset.map_map]
    rfl
  refine ⟨?_, fun s hs => ?_⟩
  · rw [heq]
    exact hG.1
  · have := hG.2 s hs
    rw [show ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ (1 / 2 + s) = _ from congrFun heq s]
    exact this

end ArtinGaloisProofs.GammaFactorHolomorphy₂

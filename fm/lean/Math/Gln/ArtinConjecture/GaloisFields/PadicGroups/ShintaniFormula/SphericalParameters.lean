import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.GeneralLinearTransfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.HeckeEigenvalueBound
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.PolynomialFamilies
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.CasselmanShalikaInert
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.BialternantJacobiTrudi
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.CasselmanShalikaJacobiTrudi
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces

variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem sup_eq' (u : Matrix (Fin N) (Fin N) x.K) :
    SymplecticTransfer.supA u = ∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0 := by
  classical
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl
  rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]

theorem deg_pow (w : x.W) (j : ℕ) : LocalCorrespondence.LF.deg (w ^ j) = j * LocalCorrespondence.LF.deg w := by
  simp [LocalCorrespondence.LF.deg]

theorem avg_vec (σ : LocalCorrespondence.Irr x N) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V)
    (hK : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin N), ∀ g, Λ (σ.π (g * k) a) = Λ (σ.π g a)) :
    ∃ y : σ.V, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin N), σ.π k y = y) ∧ ∀ g, Λ (σ.π g y) = Λ (σ.π g a) := by
  let L : σ.V →ₗ[ℂ] (x.G N → σ.V) := LinearMap.pi fun g => σ.π g
  let T : (x.G N → σ.V) →ₗ[ℂ] (x.G N → ℂ) := LinearMap.pi fun g => Λ ∘ₗ LinearMap.proj g
  have hL : ∀ b g, L b g = σ.π g b := fun _ _ => rfl
  have hrt : ∀ h b, SymplecticTransfer.rt h (L b) = L (σ.π h b) := fun h b => funext fun g => by
    simp only [SymplecticTransfer.rt, hL, map_mul, Module.End.mul_apply]
  have hs : SymplecticTransfer.FSmooth (L a) := by
    have e : {h | SymplecticTransfer.rt h (L a) = L a} = {h | σ.π h a = a} := by
      ext h
      simp only [Set.mem_ofPred_eq, hrt]
      constructor
      · intro e
        have := congrFun e 1
        simpa [hL] using this
      · intro e
        rw [e]
    show IsOpen {h | SymplecticTransfer.rt h (L a) = L a}
    rw [e]
    exact σ.smooth a
  have hT : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin N), T (SymplecticTransfer.rt k (L a)) = T (L a) := fun k hk => funext fun g => hK k hk g
  obtain ⟨f0, ⟨y, rfl⟩, e1, e2⟩ := MaassForm.exists_avg (SymplecticTransfer.IntegralGLSubgroup x.v (Fin N)) (LinearMap.range L)
    (fun h f ⟨b, hb⟩ => ⟨σ.π h b, by rw [← hb, hrt]⟩) T (L a) ⟨a, rfl⟩ hs hT
  refine ⟨y, fun k hk => ?_, fun g => congrFun e1 g⟩
  have := congrFun (e2 k hk) 1
  rw [hrt] at this
  simpa [hL] using this

theorem norm_u {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (k : ℤ) : ‖(((ϖ * (SymplecticTransfer.unif x.v)⁻¹) ^ k : x.Kˣ) : x.K)‖ = 1 := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
    SymplecticTransfer.norm_unif, SymplecticTransfer.norm_of_val x.v hϖ, _root_.zpow_neg_one, inv_inv, inv_mul_cancel₀ (SymplecticTransfer.residueCard_pos₃ x.v).ne', _root_.one_zpow]

theorem sum_map_pow_multiset_eq_powerSum (γ : Fin N → ℂ) (k : ℕ) : ((AutomorphicRepresentationsGL.ms γ).map (· ^ k)).sum = ∑ i, γ i ^ k := by
  simp only [AutomorphicRepresentationsGL.ms, Multiset.map_map, Function.comp_def, Finset.sum_map_val]

theorem csin : ShintaniFormulaUnramified := by
  unfold ShintaniFormulaUnramified
  intro x N σ α hP hα0 ψ hψ W hW hK ϖ hϖ l
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  have hK' : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin N), ∀ g, Λ (σ.π (g * k) a) = Λ (σ.π g a) := fun k hk g => by
    obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hk
    exact hK g k h1 h2
  obtain ⟨y, hyK, hyW⟩ := avg_vec σ Λ a hK'
  obtain ⟨-, hSan, ⟨A, ε, r, hL⟩, -⟩ := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  obtain ⟨hU, htr⟩ := hP A ε r hL
  obtain ⟨h1, -, h3⟩ := ((WeilDeligneDictionary.checksS LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) A ε r hL).1 x N σ
  obtain ⟨y0, y00, hy0⟩ := h1.2 hU
  have hko : RamanujanSelberg.KO x.v N = SymplecticTransfer.IntegralGLSubgroup x.v (Fin N) := RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL
  obtain ⟨β, hβ⟩ := RankinSelbergTheory.hecke_ex (WeilDeligneDictionary.GenericRepresentationComparison.good σ) ⟨y0, y00, fun k hk => hy0 k (hko ▸ hk)⟩
  obtain ⟨Φ, hΦ⟩ := (hSan.1 x).2.2
  have hroots := h3 _ (WeilDeligneDictionary.GenericRepresentationComparison.sph_of σ hβ y00 hy0) Φ hΦ
  have hms : AutomorphicRepresentationsGL.ms β = AutomorphicRepresentationsGL.ms α := by
    apply AutomorphicRepresentationsGL.psum_inj
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [sum_map_pow_multiset_eq_powerSum, sum_map_pow_multiset_eq_powerSum]
      simp
    · have hd : LocalCorrespondence.LF.deg (Φ ^ k) = -(k : ℤ) := by rw [deg_pow, hΦ]; ring
      have := htr (Φ ^ k) k hd hk
      unfold LocalCorrespondence.WD.tr at this
      rw [map_pow] at this
      rw [← hroots, ← AutomorphicRepresentationsGL.tr_pow, this, sum_map_pow_multiset_eq_powerSum]
  obtain ⟨s, hs⟩ := UnitaryBaseChange.SphericalGeneralLinearTransfer.exists_perm_of_multiset_eq₂ hms
  have hψ' : SymplecticTransfer.Unram x.v ψ := hψ
  obtain ⟨W', hW'⟩ := LocalHarmonicAnalysis.Sph.exists_isCasselmanShalika hψ' β
  have hWl : LocalHarmonicAnalysis.MirabolicRankinSelberg.IsWhittakerFunctionalGL σ.rp.π ψ Λ := fun u hu b => by
    have hb : u.val.BlockTriangular id := fun i j hji => by
      rw [hu i j hji.le]
      exact Matrix.one_apply_ne (show i ≠ j from hji.ne')
    have hd : ∀ i, u.val i i = 1 := fun i => by rw [hu i i le_rfl, Matrix.one_apply_eq]
    show Λ (σ.π u b) = _
    rw [hΛ u hb hd b, sup_eq']
    congr
  have key : ∀ g, Λ (σ.π g y) = Λ y * W' g := RankinSelbergTheory.hecke_cs (WeilDeligneDictionary.GenericRepresentationComparison.good σ).1 hβ hψ' hWl hyK hW'
  have hdet : (diagonal fun i => ((ϖ ^ l i : x.Kˣ) : x.K)).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _
  simp only [LocalCorrespondence.ev, dif_pos hdet]
  rw [← hyW, ← hyW 1, key, key, RankinSelbergTheory.cs_one hW', mul_one, mul_comm]
  congr 1
  set u : x.Kˣ := ϖ * (SymplecticTransfer.unif x.v)⁻¹ with hu
  have hpow : ∀ k : ℤ, SymplecticTransfer.unif x.v ^ k * u ^ k = ϖ ^ k := fun k => by
    rw [← mul_zpow]
    congr 1
    rw [hu, mul_comm ϖ, ← mul_assoc, mul_inv_cancel, one_mul]
  have hg : GeneralLinearGroup.mkOfDetNeZero _ hdet = SymplecticTransfer.tμ N x.v l * SymplecticTransfer.dg (fun i => u ^ l i) := by
    apply Units.ext
    show (diagonal fun i => ((ϖ ^ l i : x.Kˣ) : x.K)) =
      diagonal (fun i => ((SymplecticTransfer.unif x.v ^ l i : x.Kˣ) : x.K)) * diagonal (fun i => ((u ^ l i : x.Kˣ) : x.K))
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Units.val_mul, hpow]
  have nu : ∀ k : ℤ, ‖((u ^ k : x.Kˣ) : x.K)‖ = 1 := fun k => by rw [hu]; exact norm_u hϖ k
  have hk : SymplecticTransfer.dg (fun i => u ^ l i) ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin N) := by
    rw [SymplecticTransfer.mem_integralGLSubgroup]
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · show ‖(diagonal fun k => ((u ^ l k : x.Kˣ) : x.K)) i j‖ ≤ 1
      rw [diagonal_apply]
      split_ifs
      · rw [nu]
      · simp
    · show ‖(diagonal fun k => (((u ^ l k)⁻¹ : x.Kˣ) : x.K)) i j‖ ≤ 1
      rw [diagonal_apply]
      split_ifs
      · rw [← _root_.zpow_neg, nu]
      · simp
  rw [hg, RankinSelbergTheory.cs_t hW' l hk, LocalHarmonicAnalysis.Sph.dominantSchur]
  split_ifs with hl
  · rw [← hs, SymplecticTransfer.PolynomialSectionFamilies.schur_perm, ← schur_eq l hl α]
    congr 1
    rw [borelModulusSqrt]
    congr 1
    rw [SymplecticTransfer.δnh, ← Real.rpow_sum_of_pos (SymplecticTransfer.residueCard_pos₃ x.v)]
    have hq : SymplecticTransfer.qv x.v = (x.q : ℝ) := rfl
    rw [hq]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · simp

end ArtinGaloisProofs.CasselmanShalikaJacobiTrudi

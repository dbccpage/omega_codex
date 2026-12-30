import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.CentralCharacterLocalLaws
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.IntegralMatrices
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.UnramifiedCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.FrobeniusPowerSums
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalCentralDeterminant

theorem det_of_tr {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ k : ℕ, 0 < k → (A ^ k).trace = (B ^ k).trace) : A.det = B.det := by
  have h' : ∀ k : ℕ, (A ^ k).trace = (B ^ k).trace := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact h k hk
  have hc : A.charpoly = B.charpoly := by
    rw [AutomorphicRepresentationsGL.charpoly_eq_polyOf_roots A, AutomorphicRepresentationsGL.charpoly_eq_polyOf_roots B]
    refine congrArg _ (AutomorphicRepresentationsGL.psum_inj fun k => ?_)
    rw [← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow, h' k]
  rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, hc]

theorem deg_pow {x : LocalCorrespondence.LF} (w : x.W) (j : ℕ) : LocalCorrespondence.LF.deg (w ^ j) = j * LocalCorrespondence.LF.deg w := by
  simp [LocalCorrespondence.LF.deg]

theorem deg_mul {x : LocalCorrespondence.LF} (w w' : x.W) : LocalCorrespondence.LF.deg (w * w') = LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w' := by
  simp [LocalCorrespondence.LF.deg]

variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem det_ne (V : LocalCorrespondence.WD x N) (w : x.W) : (V.ρ w).det ≠ 0 := by
  intro h
  have e : V.ρ w * V.ρ w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have := congrArg Matrix.det e
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem det_m1 {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {σ : LocalCorrespondence.Irr x N} {ζ : ℂ}
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.det = 1) (hU : ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums σ fun j => ((ζ • P) ^ j).trace)
    {w : x.W} (hw : LocalCorrespondence.LF.deg w = -1) : ((r x N σ).ρ w).det = ζ ^ N := by
  have e := det_of_tr ((r x N σ).ρ w) (ζ • P) fun k hk => by
    rw [← map_pow]
    exact (hU a ε r hL).2 (w ^ k) k (by rw [deg_pow, hw]; ring) hk
  rw [e, Matrix.det_smul, hP, mul_one, Fintype.card_fin]

theorem det_0 (hLLC : LocalCorrespondence.LLC) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {σ : LocalCorrespondence.Irr x N}
    {ζ : ℂ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.det = 1)
    (hU : ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums σ fun j => ((ζ • P) ^ j).trace)
    {w : x.W} (hw : LocalCorrespondence.LF.deg w = 0) : ((r x N σ).ρ w).det = 1 := by
  obtain ⟨w0, h0⟩ := (hLLC.2.1.1 x).2.2
  have e1 := det_m1 hL hP hU h0
  have e2 := det_m1 hL hP hU (w := w * w0) (by rw [deg_mul, hw, h0]; ring)
  rw [map_mul, Matrix.det_mul, e1] at e2
  have hz : ζ ^ N ≠ 0 := e1 ▸ det_ne _ w0
  exact (mul_eq_right₀ hz).1 e2

theorem q_gt (x : LocalCorrespondence.LF) : (1 : ℝ) < (x.q : ℝ) := ArtinGaloisProofs.TorusConjugationUnipotent.one_lt_q (x := x)

theorem deg_of_norm {a : LocalCorrespondence.ArtinMapFamily} (hA : LocalCorrespondence.IsArt a) {w : x.W} {d : ℤ} (h : ‖((a x w : x.Kˣ) : x.K)‖ = (x.q : ℝ) ^ d) :
    LocalCorrespondence.LF.deg w = d := by
  have e := (hA x).2.1 w
  rw [h] at e
  exact (zpow_right_injective₀ (lt_trans one_pos (q_gt x)) (q_gt x).ne' e).symm

theorem cc_unr (hLLC : LocalCorrespondence.LLC) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {σ : LocalCorrespondence.Irr x N}
    {ζ : ℂ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.det = 1)
    (hU : ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums σ fun j => ((ζ • P) ^ j).trace) {χ : x.Kˣ →* ℂˣ} (hχ : σ.IsCentralCharacter χ) :
    ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ := by
  intro z hz
  obtain ⟨w, rfl⟩ := (hL.1 x).1 z
  have hn : ‖((a x w : x.Kˣ) : x.K)‖ = (x.q : ℝ) ^ (0 : ℤ) := by
    rw [zpow_zero]
    have := SymplecticTransfer.norm_of_val (v := x.v) (k := 0) (x := ((a x w : x.Kˣ) : x.K)) (by rw [hz]; rfl)
    rw [this, zpow_zero]
  have hd := deg_of_norm hL.1 hn
  apply Units.ext
  rw [← hL.2.2.cc x N σ χ hχ w, Units.val_one]
  exact det_0 hLLC hL hP hU hd

theorem cc_unif {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {σ : LocalCorrespondence.Irr x N}
    {ζ : ℂ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.det = 1)
    (hU : ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums σ fun j => ((ζ • P) ^ j).trace) {χ : x.Kˣ →* ℂˣ} (hχ : σ.IsCentralCharacter χ)
    {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) : (χ ϖ : ℂ) = ζ ^ N := by
  obtain ⟨w, rfl⟩ := (hL.1 x).1 ϖ
  have hn : ‖((a x w : x.Kˣ) : x.K)‖ = (x.q : ℝ) ^ (-1 : ℤ) := by
    rw [ArtinGaloisProofs.TorusConjugationUnipotent.norm_unif' hϖ, zpow_neg_one]
  have hd := deg_of_norm hL.1 hn
  rw [← hL.2.2.cc x N σ χ hχ w]
  exact det_m1 hL hP hU hd

end ArtinGaloisProofs.LocalCentralDeterminant

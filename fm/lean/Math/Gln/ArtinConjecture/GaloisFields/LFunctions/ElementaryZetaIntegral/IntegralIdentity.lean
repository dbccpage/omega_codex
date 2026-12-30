import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.AveragingOverUnits
import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.WhittakerModelMembership
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ElementaryZetaIntegral
variable {x : LF} {n : ℕ}
open ArtinGaloisProofs.GodementJacquetBox (dgG dgH firstDiagonalHom_apply)

def e1 (n : ℕ) (k : ℤ) : Fin n → ℤ := fun i => if i.val = 0 then k else 0

theorem e1_inj (hn : 1 ≤ n) : Function.Injective (e1 n) := fun k l h => by
  have := congrFun h ⟨0, hn⟩; simpa [e1] using this

theorem diag_e1 (D : Ms x) (k : ℤ) :
    (diagonal fun i => ((D.ϖ ^ e1 n k i : x.Kˣ) : x.K)) = (dgG n (D.ϖ ^ k)).val := by
  show _ = diagonal _
  congr 1; funext i; simp only [e1]; split_ifs <;> simp

theorem delta_e1 (hn : 1 ≤ n) (k : ℤ) :
    (∏ i : Fin n, (x.q : ℂ) ^ (((n : ℤ) - 1 - 2 * i.val) * e1 n k i)) = (x.q : ℂ) ^ (((n : ℤ) - 1) * k) := by
  rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [e1]
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [e1, this]
  · simp

theorem pow_id (hn : 1 ≤ n) (k : ℤ) (s : ℂ) :
    (x.q : ℂ) ^ (((n : ℤ) - 1) * k) * (((x.q : ℝ) ^ (-k) : ℝ) : ℂ) ^ (s + ((n : ℂ) - 1) / 2) =
      (((x.q : ℝ) ^ (-k) : ℝ) : ℂ) ^ (s - ((n : ℂ) - 1) / 2) := by
  have h0 : (0 : ℝ) < x.q := SymplecticTransfer.residueCard_pos₃ x.v
  have hq : (x.q : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hr : (((x.q : ℝ) ^ (-k) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_zpow]; exact zpow_ne_zero _ (by exact_mod_cast hq)
  have hs : s + ((n : ℂ) - 1) / 2 = (s - ((n : ℂ) - 1) / 2) + ((n - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [hs, Complex.cpow_add _ _ hr, Complex.cpow_natCast, Complex.ofReal_zpow, Complex.ofReal_natCast,
    ← zpow_natCast, ← _root_.zpow_mul, mul_left_comm, ← zpow_add₀ hq]
  have : ((n : ℤ) - 1) * k + -k * ((n - 1 : ℕ) : ℤ) = 0 := by rw [Nat.cast_sub hn]; push_cast; ring
  rw [this, zpow_zero, mul_one]

theorem term_e1 {σ : Irr x n} {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hn : 2 ≤ n)
    (hW : W ∈ σ.Wh D.ψ) (hinv : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) (hΦ : IsElementaryFunction D f m Φ) (s : ℂ) (k : ℤ) :
    (∏ i : Fin n, (x.q : ℂ) ^ (((n : ℤ) - 1 - 2 * i.val) * e1 n k i)) *
      ∫ kk : RamanujanSelberg.KO x.v n, ev (fun g : x.G n => W g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * Φ g.val)
        (diagonal (fun i => ((D.ϖ ^ e1 n k i : x.Kˣ) : x.K)) * kk.1.val) ∂D.dk n =
    cst D n m * ((∫ kk : RamanujanSelberg.KO x.v 1, FourierSmoothedWhittaker D f W (dgG n (D.ϖ ^ k * GeneralLinearGroup.det kk.1)) ∂D.dk 1) *
      ((‖(D.ϖ : x.K)‖ ^ k : ℝ) : ℂ) ^ (s - ((n : ℂ) - 1) / 2)) := by
  have hn1 : 1 ≤ n := by omega
  rw [delta_e1 hn1, diag_e1]
  set c : x.Kˣ := D.ϖ ^ k with hc
  have hint : ∀ kk : RamanujanSelberg.KO x.v n,
      ev (fun g : x.G n => W g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * Φ g.val) ((dgG n c).val * kk.1.val) =
        ((‖(D.ϖ : x.K)‖ ^ k : ℝ) : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * (W (dgG n c * kk.1) * Φ (dgG n c * kk.1).val) := by
    intro kk
    rw [← Units.val_mul, ArtinGaloisProofs.GodementJacquetCases.ev_val]
    have hk1 : ‖kk.1.val.det‖ = 1 := by
      have : kk.1 ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact kk.2
      exact (SymplecticTransfer.mem_integralGL_iff_norm_det.1 this).2
    have hd : ‖(dgG n c * kk.1).val.det‖ = ‖(D.ϖ : x.K)‖ ^ k := by
      rw [Units.val_mul, det_mul, firstDiagonalGL_val_eq, det_firstDiagonal₂ hn1, norm_mul, hk1, mul_one, hc, Units.val_zpow_eq_zpow_val,
        norm_zpow]
    rw [hd]; ring
  simp only [hint]
  rw [integral_const_mul, avg hn hW hinv hΦ c]
  have hv : ∀ kk1 : RamanujanSelberg.KO x.v 1, FourierSmoothedWhittaker D f W (dgG n (c * GeneralLinearGroup.det kk1.1)) =
      f ((c * GeneralLinearGroup.det kk1.1 : x.Kˣ) : x.K) * W (dgG n (c * GeneralLinearGroup.det kk1.1)) :=
    fun kk1 => Vf_diagonal_eq_mul hn hW hΦ.2.1 hΦ.2.2.1 _
  simp only [hv]
  have hr : ‖(D.ϖ : x.K)‖ ^ k = (x.q : ℝ) ^ (-k) := by
    rw [ArtinGaloisProofs.GodementJacquetCases.norm_pi, _root_.inv_zpow']; rfl
  rw [hr, ← pow_id hn1 k s]
  ring

theorem sd1_eq_const_mul_psiJ {σ : Irr x n} {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hn : 2 ≤ n)
    (hW : W ∈ σ.Wh D.ψ) (hinv : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) (hΦ : IsElementaryFunction D f m Φ) (s : ℂ) :
    WhittakerZetaIntegral D W Φ s = cst D n m * RankinSelbergIntegralLowerRank D 0 (FourierSmoothedWhittaker D f W) (fun _ : x.G 1 => 1) s := by
  have hn1 : 1 ≤ n := by omega
  rw [ArtinGaloisProofs.GodementJacquetBox.psi_eq D n (FourierSmoothedWhittaker D f W) s, ← tsum_mul_left]
  unfold WhittakerZetaIntegral iwasawaIntegral₂
  have hz : ∀ a : Fin n → ℤ, a ∉ Set.range (e1 n) →
      (∏ i : Fin n, (x.q : ℂ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i)) *
        ∫ kk : RamanujanSelberg.KO x.v n, ev (fun g : x.G n => W g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * Φ g.val)
          (diagonal (fun i => ((D.ϖ ^ a i : x.Kˣ) : x.K)) * kk.1.val) ∂D.dk n = 0 := by
    intro a ha
    have h0 : ∀ kk : RamanujanSelberg.KO x.v n, ev (fun g : x.G n => W g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * Φ g.val)
        (diagonal (fun i => ((D.ϖ ^ a i : x.Kˣ) : x.K)) * kk.1.val) = 0 := by
      intro kk
      by_contra hne
      apply ha
      have hΦne : Φ (diagonal (fun i => ((D.ϖ ^ a i : x.Kˣ) : x.K)) * kk.1.val) ≠ 0 := by
        intro hΦ0
        apply hne
        unfold ev
        split_ifs with hd
        · show _ * _ * Φ (diagonal (fun i => ((D.ϖ ^ a i : x.Kˣ) : x.K)) * kk.1.val) = 0
          rw [hΦ0, mul_zero]
        · rfl
      have hza := supp_e hΦ a kk.1 kk.2 hΦne
      refine ⟨a ⟨0, hn1⟩, funext fun i => ?_⟩
      simp only [e1]
      split_ifs with hi
      · exact congrArg a (Fin.ext hi.symm)
      · exact (hza i hi).symm
    simp only [h0, integral_zero, mul_zero]
  rw [← (e1_inj hn1).tsum_eq (fun a ha => by_contra fun h => ha (hz a h))]
  congr 1
  funext k
  exact term_e1 hn hW hinv hΦ s k

end ArtinGaloisProofs.ElementaryZetaIntegral

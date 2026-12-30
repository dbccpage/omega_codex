import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Triangularity
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakePowerSums.NewtonIdentities
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakePowerSumExpansion
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph

variable {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k)

theorem heckeEigenvalue_dia_eq_sqrt_pow_mul_esymm {N : ℕ} [NeZero N] {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {r : ℕ} (hr : r ≤ N)
    {t : Fin N → ℂ} (ht : ∀ i, t i ≠ 0) :
    ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t (RamanujanSelberg.blockScalarDiagonal r ϖ) = ((√(RamanujanSelberg.q w) ^ (r * (N - r)) : ℝ) : ℂ) * (univ.val.map t).esymm r := by
  obtain ⟨k1, k2, J, h1, h2, e, hJ⟩ := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := N) (v := w) ϖ hϖ r hr
  have hJ' : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N r))) J := by
    rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ
  have hJd : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (RamanujanSelberg.blockScalarDiagonal r ϖ) J :=
    ArtinGaloisProofs.a12_satake.reps_congr (by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact h1) (by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact h2) e hJ'
  rw [ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction w t _ hJd]
  have := (ArtinGaloisProofs.a12_satake.isHeckeEigenfunction_sphericalFunction (v := w) ht).2 r hr J hJ' 1
  simp only [one_mul] at this
  rw [this, iwasawaSphericalFunction_of_integral (one_mem _), mul_one, ArtinGaloisProofs.a12_satake.cc, RamanujanSelberg.HeckeCosetSatake.delta r hr, Finset.esymm_map_val]

def Vat {N : ℕ} (ϖ : (w.adicCompletion k)ˣ) (x : Bool × Fin (N + 1)) (a : (Fin N → ℂ) × (Fin N → ℂ)) : ℂ :=
  ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w (if x.1 then a.2 else a.1) (RamanujanSelberg.blockScalarDiagonal x.2.val ϖ)

def Pnz {N : ℕ} (a : (Fin N → ℂ) × (Fin N → ℂ)) : Prop := (∀ b, a.1 b ≠ 0) ∧ ∀ b, a.2 b ≠ 0

def selectComponent {N : ℕ} (b : Bool) (a : (Fin N → ℂ) × (Fin N → ℂ)) : Fin N → ℂ := if b then a.2 else a.1

theorem esymm_rep {N : ℕ} [NeZero N] {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) (b : Bool) (r : ℕ) :
    Rep (Vat w (N := N) ϖ) (fun x => x.2.val) Pnz (fun a => (univ.val.map (selectComponent b a)).esymm r) r 1 := by
  by_cases hr : r ≤ N
  · have q1 : (1 : ℝ) ≤ √(RamanujanSelberg.q w) := Real.one_le_sqrt.2 (SymplecticTransfer.one_lt_residueCard₇ w).le
    have q0 : ((√(RamanujanSelberg.q w) ^ (r * (N - r)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (zero_lt_one.trans_le q1) _).ne'
    have T := rep_smul ((((√(RamanujanSelberg.q w) ^ (r * (N - r)) : ℝ) : ℂ))⁻¹)
      (rep_atom (V := Vat w (N := N) ϖ) (wt := fun x => x.2.val) (P := Pnz) (b, ⟨r, Nat.lt_succ_of_le hr⟩))
    refine rep_congr (rep_mono T le_rfl ?_) fun a ha => ?_
    · rw [mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ q1)
    · have ht : ∀ i, selectComponent b a i ≠ 0 := fun i => by
        unfold selectComponent; split_ifs
        · exact ha.2 i
        · exact ha.1 i
      show _ = _ * ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w (selectComponent b a) (RamanujanSelberg.blockScalarDiagonal r ϖ)
      rw [heckeEigenvalue_dia_eq_sqrt_pow_mul_esymm w hϖ hr ht, ← mul_assoc, inv_mul_cancel₀ q0, one_mul]
  · refine rep_congr (rep_mono (rep_zero r) le_rfl zero_le_one) fun a _ => ?_
    rw [Multiset.esymm, Multiset.powersetCard_eq_empty]
    · simp
    · simp; omega

def minusculeExponent (ϖ : (w.adicCompletion k)ˣ) {N : ℕ} (g : GL (Fin N) (w.adicCompletion k)) : Fin N → ℤ :=
  fun i => if g.val i i = ϖ.val then 1 else 0

theorem unif_ne_one {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) : (ϖ : w.adicCompletion k) ≠ 1 := by
  intro h
  have := hϖ
  unfold RamanujanSelberg.Unif at this
  rw [h, map_one, ← WithZero.exp_zero] at this
  have := WithZero.exp_injective this
  omega

theorem mexp_dia_of_uniformizer {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {N : ℕ} (r : ℕ) :
    minusculeExponent w ϖ (RamanujanSelberg.blockScalarDiagonal (n := N) r ϖ) = fun i => if i.val < r then 1 else 0 := by
  funext i
  have h1 := unif_ne_one w hϖ
  unfold minusculeExponent RamanujanSelberg.blockScalarDiagonal
  simp only [diagonal_apply_eq]
  split_ifs with h2 h3 h3 <;> simp_all

theorem antitone_mexp_dia {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {N : ℕ} (r : ℕ) (hr : r ≤ N) :
    Antitone (minusculeExponent w ϖ (RamanujanSelberg.blockScalarDiagonal (n := N) r ϖ)) ∧ (∀ i, 0 ≤ minusculeExponent w ϖ (RamanujanSelberg.blockScalarDiagonal (n := N) r ϖ) i) ∧
      ArtinGalois.AutomorphicAnalyticInputs.dpow w ϖ (minusculeExponent w ϖ (RamanujanSelberg.blockScalarDiagonal (n := N) r ϖ)) (RamanujanSelberg.blockScalarDiagonal r ϖ) ∧
      ∑ i, minusculeExponent w ϖ (RamanujanSelberg.blockScalarDiagonal (n := N) r ϖ) i = r := by
  rw [mexp_dia_of_uniformizer w hϖ]
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_, ?_⟩
  · have : i.val ≤ j.val := hij
    simp only; split_ifs <;> omega
  · simp only; split_ifs <;> norm_num
  · unfold ArtinGalois.AutomorphicAnalyticInputs.dpow
    show (diagonal fun a : Fin N => if a.val < r then (ϖ : w.adicCompletion k) else 1) = _
    congr 1; funext i; split_ifs with h <;> simp [h]
  · rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hr]

end ArtinGaloisProofs.SatakePowerSumExpansion

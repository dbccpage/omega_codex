import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerZetaIntegral.AbsoluteConvergence
import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryDecomposition.Main
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerZetaUnfolding
variable {x : LF} {n : ℕ}

local instance borelK'' : BorelSpace x.K := ⟨rfl⟩

theorem det_cm (m : ℕ) (c : Fin (m + 1) → x.K) : (cm (n := m + 1) c).det = (-1) ^ m * c 0 := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last m)]
  · have h1 : cm (n := m + 1) c 0 (Fin.last m) = c 0 := by simp [cm]
    have h2 : (cm (n := m + 1) c).submatrix Fin.succ (Fin.last m).succAbove = 1 := by
      ext i j
      simp only [submatrix_apply, cm, of_apply, Fin.succAbove_last]
      have hj : (Fin.castSucc j).val + 1 ≠ m + 1 := by simp; omega
      rw [if_neg hj]
      by_cases hij : i = j
      · subst hij; simp
      · have : ¬ ((Fin.succ i).val = (Fin.castSucc j).val + 1) := by
          simp; exact fun h => hij (Fin.ext h)
        rw [if_neg this, Matrix.one_apply_ne hij]
    rw [h1, h2, det_one, mul_one, Fin.val_last]
  · intro b _ hb
    have : ¬ (b.val + 1 = m + 1) := fun h => hb (Fin.ext (by simp; omega))
    have h0 : cm (n := m + 1) c 0 b = 0 := by
      simp only [cm, of_apply]; rw [if_neg this, if_neg (by simp)]
    rw [h0]; simp
  · simp

theorem ae_det (D : Ms x) (hn : 1 ≤ n) :
    ∀ᵐ c ∂(Measure.pi fun _ : Fin n => D.dx), (cm (n := n) c).det ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := D.haar
  have h0 : D.dx {(0 : x.K)} = 0 := measure_singleton 0
  have h1 : (Measure.pi fun _ : Fin (m + 1) => D.dx) (Function.eval 0 ⁻¹' {(0 : x.K)}) = 0 :=
    Measure.pi_eval_preimage_null _ h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with c hc
  rw [det_cm]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hc

theorem phi_cont {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hEl : IsElementaryFunction D f m Φ) :
    Continuous (fun g : x.G n => Φ g.val) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g => ?_)
  refine ⟨(fun h => g⁻¹ * h) ⁻¹' (SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m : Set (x.G n)), (SymplecticTransfer.principalCongruenceSubgroupGL_open m).preimage (by fun_prop),
    by simp [one_mem], fun h hh => ?_⟩
  have e : h = g * (g⁻¹ * h) := by group
  show Φ h.val = Φ g.val
  rw [e]; exact ArtinGaloisProofs.ElementaryZetaIntegral.phi_mul hEl g _ hh

theorem eln {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hEl : IsElementaryFunction D f m Φ) (v : UnipotentIndex n → x.K) (g : x.G n) :
    Φ (unipotentGL₂ v * g).val = (psiN D v)⁻¹ * Φ g.val := by
  by_cases h : Φ g.val = 0
  · rw [h, mul_zero]
    by_contra h2
    obtain ⟨w, t, j, ht, hj, e⟩ := hEl.2.2.2.2 (unipotentGL₂ v * g) h2
    have hf : f t ≠ 0 := by
      intro h0; apply h2; rw [e, hEl.2.2.2.1 w t j ht hj, h0, mul_zero]
    have eg : g.val = unip (ArtinGaloisProofs.z6dec.pm (ArtinGaloisProofs.HessenbergFourierIdentity.unipotentInverseCoords v) w) * dg t * j := by
      rw [ArtinGaloisProofs.z6dec.unip_mulCoords, Matrix.mul_assoc (unip _) (unip w), Matrix.mul_assoc (unip _),
        Matrix.mul_assoc (unip w), ← Matrix.mul_assoc (unip w) (dg t), ← e, Units.val_mul, val_unipotentGL,
        ← Matrix.mul_assoc, ArtinGaloisProofs.z6dec.unip_inv_mul, Matrix.one_mul]
    have hne : Φ g.val ≠ 0 := by
      rw [eg, hEl.2.2.2.1 _ t j ht hj]
      exact mul_ne_zero (inv_ne_zero (ArtinGaloisProofs.ElementaryZetaIntegral.psiN_ne_zero D _)) hf
    exact hne h
  · obtain ⟨w, t, j, ht, hj, e⟩ := hEl.2.2.2.2 g h
    have eg : (unipotentGL₂ v * g).val = unip (ArtinGaloisProofs.z6dec.pm v w) * dg t * j := by
      rw [Units.val_mul, val_unipotentGL, e, ArtinGaloisProofs.z6dec.unip_mulCoords]
      simp only [Matrix.mul_assoc]
    rw [eg, e, hEl.2.2.2.1 _ t j ht hj, hEl.2.2.2.1 w t j ht hj, ArtinGaloisProofs.z6dec.unipotentCharacter_mulCoords, mul_inv]
    ring

theorem lowerIntegral_const_mul (D : Ms x) (c : ℂ) (F : x.G n → ℂ) :
    iwasawaLintegral D (fun M => ‖ev (fun g => c * F g) M‖ₑ) = ‖c‖ₑ * iwasawaLintegral D (fun M => ‖ev F M‖ₑ) := by
  simp only [ArtinGaloisProofs.WhittakerGodementJacquetUnfold.ev_mul, enorm_mul]
  unfold iwasawaLintegral
  rw [← ENNReal.tsum_mul_left]
  congr 1; funext a
  rw [lintegral_const_mul' _ _ enorm_ne_top]
  ring

def CharacterTwistedIntegral₂ (D : Ms x) (Φ : Fn x n) (g : x.G n) : ℂ := ∫ c, psiL D c * Φ (cm c * g.val) ∂Measure.pi fun _ => D.dx

def mkG (M : Matrix (Fin n) (Fin n) x.K) (h : M.det ≠ 0) : x.G n := GeneralLinearGroup.mkOfDetNeZero M h

theorem mkGL_val (M : Matrix (Fin n) (Fin n) x.K) (h : M.det ≠ 0) : (mkG M h).val = M := rfl

theorem det_cm_mul (c : Fin n → x.K) (g : x.G n) (hc : (cm (n := n) c).det ≠ 0) : (cm c * g.val).det ≠ 0 := by
  rw [det_mul]
  refine mul_ne_zero hc ?_
  rw [← GeneralLinearGroup.val_det_apply]; exact (GeneralLinearGroup.det g).ne_zero

theorem Hc_right (D : Ms x) (hn : 1 ≤ n) {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hEl : IsElementaryFunction D f m Φ) (g j : x.G n)
    (hj : j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m) : CharacterTwistedIntegral₂ D Φ (g * j) = CharacterTwistedIntegral₂ D Φ g := by
  unfold CharacterTwistedIntegral₂
  refine integral_congr_ae ?_
  filter_upwards [ae_det D hn] with c hc
  have e : cm c * (g * j).val = (mkG _ (det_cm_mul c g hc) * j).val := by
    rw [Units.val_mul, Units.val_mul, mkGL_val, Matrix.mul_assoc]
  rw [e, ArtinGaloisProofs.ElementaryZetaIntegral.phi_mul hEl _ j hj, mkGL_val]

theorem Hc_cont (D : Ms x) (hn : 1 ≤ n) {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hEl : IsElementaryFunction D f m Φ) :
    Continuous (CharacterTwistedIntegral₂ D Φ) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g => ?_)
  refine ⟨(fun h => g⁻¹ * h) ⁻¹' (SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m : Set (x.G n)), (SymplecticTransfer.principalCongruenceSubgroupGL_open m).preimage (by fun_prop),
    by simp [one_mem], fun h hh => ?_⟩
  have e : h = g * (g⁻¹ * h) := by group
  rw [e]; exact Hc_right D hn hEl g _ hh

theorem continuous_lastCoordCharacter (D : Ms x) : Continuous (fun c : Fin n → x.K => psiL D c) := by
  unfold psiL
  exact continuous_subtype_val.comp (D.cont.comp (continuous_finsetSum _ fun i _ => by
    split_ifs
    · exact continuous_apply i
    · exact continuous_const))

theorem norm_lastCoordCharacter (D : Ms x) (c : Fin n → x.K) : ‖psiL D c‖ = 1 := by
  unfold psiL; exact Circle.norm_coe _

theorem hs_dec (D : Ms x) (hn : 2 ≤ n) (hHsF : HsF) (hI2 : CompanionIntegrable) {φ : Fn x n} (hφ : IsSchwartzVanishingIf false φ) {r m : ℕ}
    (f : Fin r → x.K → ℂ) (Φ : Fin r → Fn x n) (h : Fin r → x.G n) (hEl : ∀ i, IsElementaryFunction D (f i) m (Φ i))
    (hsum : ∀ g : x.G n, PsiUnipotentIntegral D φ g.val = ∑ i, Φ i (g * (h i)⁻¹).val) (g : x.G n) :
    HessenbergTraceIntegral D φ g.val = ∑ i, CharacterTwistedIntegral₂ D (Φ i) (g * (h i)⁻¹) := by
  rw [hHsF x n D φ hn hφ g]
  unfold CharacterTwistedIntegral₂
  have hint : ∀ i, Integrable (fun c => psiL D c * Φ i (cm c * (g * (h i)⁻¹).val)) (Measure.pi fun _ => D.dx) :=
    fun i => (hI2 x n D (f i) m (Φ i) (g * (h i)⁻¹) hn (hEl i)).bdd_mul
      (continuous_lastCoordCharacter D).aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall fun c => (norm_lastCoordCharacter D c).le)
  rw [← integral_finsetSum _ fun i _ => hint i]
  refine integral_congr_ae ?_
  filter_upwards [ae_det D (by omega)] with c hc
  have e1 : cm c * g.val = (mkG _ (det_cm_mul c g hc)).val := rfl
  rw [e1, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.val_mul, Units.val_mul, mkGL_val, Matrix.mul_assoc]

end ArtinGaloisProofs.WhittakerZetaUnfolding

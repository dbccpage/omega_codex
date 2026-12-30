import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.UnitaryDerivative
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.IdeleNormCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
namespace ArtinGaloisProofs.twNorm

open ArtinGaloisProofs.IdeleNormCharacters₂ in
theorem sat_chi {F : Type} [Field F] [NumberField F] (t : ℝ) (v : RamanujanSelberg.Pl F) :
    RamanujanSelberg.Sat v (ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi (F := F) t)) {((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I)} := by
  have hK : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi (F := F) t) (g * RamanujanSelberg.finitePlaceEmbedding v k) =
      ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi t) g := by
    rintro _ ⟨k, rfl⟩ g
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.gl1 k, ArtinGaloisProofs.HeckeCharacterOfForm.map_diagonalUnit, ArtinGaloisProofs.HeckeCharacterOfForm.formOfCharacter_mul]
    conv_lhs => arg 2; rw [ArtinGaloisProofs.HeckeCharacterOfForm.toG, ← ArtinGaloisProofs.HeckeCharacterOfForm.uF]; erw [chi_local_unit_eq_norm_cpow, norm_unit]
    simp
  refine ⟨rfl, hK, fun ϖ hϖ i hi x => ?_⟩
  interval_cases i
  · rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (fun k => by rw [ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_zero]; simp) _ hK, ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_zero]
    simp [Multiset.esymm, Multiset.powersetCard_zero_left]
  · rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (ArtinGaloisProofs.HeckeCharacterOfForm.scalarMatrix_mul_comm₆ _) _ hK, ArtinGaloisProofs.HeckeCharacterOfForm.formOfCharacter_mul]
    have e' : ArtinGaloisProofs.HeckeCharacterOfForm.toG (chi (F := F) t) (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 ϖ)) = ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I) := by
      show ((chi t (ArtinGaloisProofs.HeckeCharacterOfForm.uF v ϖ) : Circle) : ℂ) = _
      rw [chi_local_unit_eq_norm_cpow, norm_unif v ϖ hϖ, cpow_inv_q]
    rw [e']
    simp [Multiset.esymm, Multiset.powersetCard_one]
    ring

theorem chr_chi {F : Type} [Field F] [NumberField F] (t : ℝ) (d : (RamanujanSelberg.Ad F)ˣ) :
    ArtinGaloisProofs.e_tw.chr (ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := F) t)) d = (ArtinGaloisProofs.IdeleNormCharacters₂.chi t d : ℂ) := by
  show ArtinGaloisProofs.HeckeCharacterOfForm.toG (ArtinGaloisProofs.IdeleNormCharacters₂.chi t) (RamanujanSelberg.blockScalarDiagonal 1 d) / ArtinGaloisProofs.HeckeCharacterOfForm.toG (ArtinGaloisProofs.IdeleNormCharacters₂.chi t) 1 = _
  simp [ArtinGaloisProofs.HeckeCharacterOfForm.toG, ArtinGaloisProofs.e_tw.det_diagonal_embedding]

theorem cen_twist {F : Type} [Field F] [NumberField F] {χ : RamanujanSelberg.G F 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ) (f : RamanujanSelberg.Form F)
    {c : (RamanujanSelberg.Ad F)ˣ →* ℂ} (hc : CyclicBaseChange.CentralCharacterForm.IsCentralCharacter₃ f c) {c' : (RamanujanSelberg.Ad F)ˣ →* ℂ}
    (hc' : CyclicBaseChange.CentralCharacterForm.IsCentralCharacter₃ (⟨f.n, f.pos, ArtinGaloisProofs.e_tw.twist hχ f.φ, ArtinGaloisProofs.e_tw.cusp_twist hχ f.cusp⟩ : RamanujanSelberg.Form F) c')
    (z : (RamanujanSelberg.Ad F)ˣ) : c' z = c z * ArtinGaloisProofs.e_tw.chr hχ z ^ f.n := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 f.cusp.ne
  have h1 : ArtinGaloisProofs.e_tw.twist hχ f.φ (RamanujanSelberg.blockScalarDiagonal f.n z * x) = c' z * ArtinGaloisProofs.e_tw.twist hχ f.φ x := hc'.cen z x
  unfold ArtinGaloisProofs.e_tw.twist at h1
  rw [hc.cen, map_mul, ArtinGaloisProofs.e_tw.det_diagonal_dia_eq_pow le_rfl, map_mul, map_pow] at h1
  have hn : ArtinGaloisProofs.e_tw.chr hχ (Matrix.GeneralLinearGroup.det x) ≠ 0 := by
    intro h
    have := ArtinGaloisProofs.e_tw.chr_norm hχ (Matrix.GeneralLinearGroup.det x)
    rw [h, norm_zero] at this
    exact zero_ne_one this
  apply mul_right_cancel₀ (mul_ne_zero hx hn)
  rw [← h1]
  ring

theorem psi_all (hCD : ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat) {F : Type} [Field F] [NumberField F] (h : RamanujanSelberg.Form F)
    (hs : ArtinGalois.Aut.Sph h.φ) {c : (RamanujanSelberg.Ad F)ˣ →* ℂ} (hc : CyclicBaseChange.CentralCharacterForm.IsCentralCharacter₃ h c) :
    ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ (CyclicBaseChange.CentralCharacterForm.psi c) {(ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter h τ).sum} := fun τ => by
  have hex : ∃ l, ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter h τ l := ((hCD _ h hs).2.1 τ).exists
  have hsp : ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter h τ (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter h τ) := by
    simp only [ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter, dif_pos hex]
    exact hex.choose_spec
  obtain ⟨ψ, hψ, hne, hI⟩ := hsp
  exact inf_psi hs hc hψ hne hI

theorem prod_infinitePlace_at_zero_eq_one {F : Type} [Field F] [NumberField F] {c : (RamanujanSelberg.Ad F)ˣ →* ℂ} {D : InfinitePlace F → ℂ}
    {Z : InfinitePlace F → ℝ → (RamanujanSelberg.Ad F)ˣ} (hZ : ∀ w, CyclicBaseChange.CentralCharacterForm.PlaceZ w c (D w) (Z w)) : ∏ w, Z w 0 = 1 := by
  simp [(hZ _).zero]

theorem ideleNorm_prod_eq_exp_finrank_mul {F : Type} [Field F] [NumberField F] {c : (RamanujanSelberg.Ad F)ˣ →* ℂ} {D : InfinitePlace F → ℂ}
    {Z : InfinitePlace F → ℝ → (RamanujanSelberg.Ad F)ˣ} (hZ : ∀ w, CyclicBaseChange.CentralCharacterForm.PlaceZ w c (D w) (Z w)) (s : ℝ) :
    ArtinGaloisProofs.IdeleNormCharacters₂.nA (∏ w, Z w s) = Real.exp (Module.finrank ℚ F * s) := by
  have hfin : ArtinGaloisProofs.IdeleNormCharacters₂.fin (∏ w, Z w s) = 1 :=
    Units.ext (CyclicBaseChange.CentralCharacterForm.prod_snd _ _ fun w => (hZ w).snd s)
  have hw : ∀ w, ‖(∏ w', Z w' s).val.1 w‖ = Real.exp s := fun w => by
    rw [CyclicBaseChange.CentralCharacterForm.prod_fst, Finset.prod_eq_single w (fun b _ h => (hZ b).ne s w h.symm) (by simp)]
    rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _), (hZ w).self s]
    simp
  rw [ArtinGaloisProofs.IdeleNormCharacters₂.nA, hfin, AutomorphicRepresentationsGL.finiteIdelicNorm_one, mul_one]
  simp only [hw]
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]

theorem ps_map_mul (a : Multiset ℂ) (z : ℂ) (m : ℕ) :
    ArtinGalois.Pair.ps (a.map fun x => z * x) m = z ^ m * ArtinGalois.Pair.ps a m := by
  simp [ArtinGalois.Pair.ps, Multiset.map_map, mul_pow, Multiset.sum_map_mul_left]

theorem q_pow (q : ℝ) (hq : 0 < q) (t : ℝ) (m : ℕ) :
    ((q : ℂ) ^ ((t : ℂ) * I)) ^ m * (q : ℂ) ^ (-((t : ℂ) * I) * (m : ℂ)) = 1 := by
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hq.ne')]
  have : (m : ℂ) * ((t : ℂ) * I) + -((t : ℂ) * I) * (m : ℂ) = 0 := by ring
  rw [this, Complex.cpow_zero]

theorem q_pos {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) : 0 < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem exp_cpow (r : ℝ) (y : ℂ) : ((Real.exp r : ℝ) : ℂ) ^ y = Complex.exp (r * y) := by
  rw [cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos r).ne'), ← Complex.ofReal_log (Real.exp_pos r).le,
    Real.log_exp]

end ArtinGaloisProofs.twNorm

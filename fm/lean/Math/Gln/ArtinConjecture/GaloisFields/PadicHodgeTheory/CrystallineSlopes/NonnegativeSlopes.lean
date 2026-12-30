import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineSlopes.WeilDeligneFrobenius
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineSlopes.IntegralPeriods
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.Part01
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped TensorProduct Matrix
open Polynomial

noncomputable section
namespace ArtinGaloisProofs.UnramifiedSlopeZero
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem left_eig (A : Matrix (Fin n) (Fin n) (Qp p)) (hA : IsUnit A) {α : Qp p} (hα : α ∈ A.charpoly.roots)
    (k : ℕ) : α ≠ 0 ∧ ∃ c : Fin n → Qp p, c ≠ 0 ∧ c ᵥ* (A ^ k)⁻¹ = (α ^ k)⁻¹ • c := by
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly] at hα
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hα
  have h1 : A *ᵥ v = α • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    exact hv.symm
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h1
    apply hv0
    rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul _ hd, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  refine ⟨hα0, ?_⟩
  have h2 : (A ^ k) *ᵥ v = α ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
  have hdk : IsUnit (A ^ k).det := by rw [Matrix.det_pow]; exact hd.pow k
  have h3 : (A ^ k)⁻¹ *ᵥ v = (α ^ k)⁻¹ • v := by
    have e : v = (A ^ k)⁻¹ *ᵥ ((A ^ k) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdk, Matrix.one_mulVec]
    conv_rhs => rw [e, h2, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hα0), one_smul]
  have h4 : (Matrix.scalar (Fin n) (α ^ k)⁻¹ - (A ^ k)⁻¹).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1
    ⟨v, hv0, by rw [Matrix.sub_mulVec, h3, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_self]⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h4
  refine ⟨c, hc0, ?_⟩
  rw [Matrix.vecMul_sub, sub_eq_zero, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.vecMul_smul,
    Matrix.vecMul_one] at hc
  exact hc.symm


theorem vecMul_zero_of {m : ℕ} (A : GL (Fin m) (TT p)) (v : Fin m → TT p) (h : v ᵥ* A⁻¹.val = 0) : v = 0 := by
  have e : (v ᵥ* A⁻¹.val) ᵥ* A.val = v := by
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
  rw [← e, h, Matrix.zero_vecMul]

theorem slNonneg (hv : NoNegativeSlopeEigenvectors) : ArtinGalois.AutomorphyLiftingGlobalData.SlNonneg := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.SlNonneg
  intro p _ n H W hc hw s hs x hx
  obtain ⟨r, N, hwd, hsl⟩ := hs
  have hN : N = 0 := cris_N hwd hc
  subst hN
  obtain ⟨γ, hγ, f, hf, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hc.1.1
  rw [hsl γ hγ f hf hd] at hx
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hx
  have hU : IsUnit (r γ) := (SemistableCompatibility.wd_str n H W r 0 hwd).2.1 γ hγ ⟨0, f, hd⟩
  obtain ⟨H', V, k, hH', hle, hk, hinv, hfr⟩ := wd_frob hwd hγ hd
  obtain ⟨hα0, c, hc0, hce⟩ := left_eig (r γ) hU hα k
  by_contra hneg
  push_neg at hneg
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpos : 0 < ‖α‖ := norm_pos_iff.2 hα0
  have hlog : Real.logb p ‖α‖ < 0 := by
    by_contra h
    push_neg at h
    exact absurd hneg (not_lt.2 (div_nonneg h hf'.le))
  have hnα : ‖α‖ < 1 := (Real.logb_neg_iff hp1 hpos).1 hlog
  have hβ : 1 < ‖(α ^ k)⁻¹‖ := by
    rw [norm_inv, norm_pow]
    exact (one_lt_inv₀ (pow_pos hpos k)).2 (pow_lt_one₀ hpos.le hnα hk.ne')
  have hht : IsHodgeTateLocal H W := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ H W ((PadicHodge.local_admissibility_laws p).cris_dR _ H W hc)
  have hT' : ∀ δ M, HasHT H' W δ M → ∀ m ∈ M, m ≤ 0 := fun δ M hM => by
    have h2 := (((PadicHodge.local_admissibility_laws p).res n H H' W W 1 1 hH' (fun g hg => by simpa using hle hg)
      (fun g _ => by simp)).2.2.2.1 hht).2 δ M
    rw [mul_one] at h2
    exact hw δ M (h2.2 hM)
  let Vm : ℕ → GL (Fin n) (TT p) := fun m => Matrix.GeneralLinearGroup.map ((algClosureTensorMap φT) ^ m).toRingHom V
  have hVm : ∀ m i j, (Vm m)⁻¹.val i j = (algClosureTensorMap φT)^[m] (V⁻¹.val i j) := fun m i j => by
    have e : (Vm m)⁻¹ = Matrix.GeneralLinearGroup.map ((algClosureTensorMap φT) ^ m).toRingHom V⁻¹ := (map_inv _ V).symm
    rw [e]
    show ((algClosureTensorMap φT) ^ m) (V⁻¹.val i j) = _
    rw [AlgHom.coe_pow]
  have hinvm : ∀ m, ∀ g ∈ H', matrixPeriodAction W g (Vm m).val = (Vm m).val := fun m g hg => by
    have hv : (Vm m).val = V.val.map ((algClosureTensorMap φT) ^ m) := rfl
    rw [hv]
    conv_rhs => rw [← hinv g hg]
    simp only [matrixPeriodAction, acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes]
    congr 1
    ext i j
    simp only [Matrix.map_apply, AlgHom.coe_pow]
    exact Function.Semiconj.iterate_right (tmap_tmap_eq_of_comm_sq (σT_φ g)) m _
  have hF0 : ∀ m i j, (algClosureTensorMap φT)^[m] (V⁻¹.val i j) ∈ F0 p := fun m i j => by
    rw [← hVm]
    exact inv_F0 hc.1 hH' hle hT' (Vm m) (hinvm m) i j
  have hJ : ∀ ij : Fin n × Fin n, ∃ J, Plus ((algClosureTensorMap φT)^[J] (V⁻¹.val ij.1 ij.2)) := fun ij =>
    plus_of (fun m => hF0 m ij.1 ij.2)
  choose Jf hJf using hJ
  obtain ⟨J, hJ⟩ : ∃ J, J = Finset.univ.sup Jf := ⟨_, rfl⟩
  have hplus : ∀ i j, Plus ((Vm J)⁻¹.val i j) := fun i j => by
    rw [hVm]
    have hle' : Jf (i, j) ≤ J := hJ ▸ Finset.le_sup (f := Jf) (Finset.mem_univ (i, j))
    rw [show J = (J - Jf (i, j)) + Jf (i, j) by omega, Function.iterate_add_apply]
    exact plus_φi (hJf (i, j)) _
  obtain ⟨F, hF⟩ : ∃ F, F = f * k := ⟨_, rfl⟩
  have hFpos : 0 < F := hF ▸ Nat.mul_pos hf hk
  let φF : TT p →ₐ[Qp p] TT p := (algClosureTensorMap (φT (p := p))) ^ F
  have hφF : ∀ x, φF x = (algClosureTensorMap φT)^[F] x := fun x => by simp [φF, AlgHom.coe_pow]
  have hfrJ : (Vm J).val.map φF = (Vm J).val * (r γ ^ k).map (algebraMap (Qp p) (TT p)) := by
    have hv : (Vm J).val = V.val.map ((algClosureTensorMap φT) ^ J) := rfl
    have e := congrArg (·.map ((algClosureTensorMap φT) ^ J)) hfr
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes] at e
    rw [hv, Matrix.map_map, ← e]
    congr 1
    funext x
    simp only [Function.comp_apply, hφF, AlgHom.coe_pow, hF, ← Function.iterate_add_apply, add_comm]
  obtain ⟨Vj, hVj⟩ : ∃ Vj, Vj = (Vm J).val := ⟨_, rfl⟩
  obtain ⟨Zm, hZm⟩ : ∃ Zm, Zm = (Vm J)⁻¹.val := ⟨_, rfl⟩
  have hVZ : Vj * Zm = 1 := by rw [hVj, hZm, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hZV : Zm * Vj = 1 := by rw [hVj, hZm, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [← hVj] at hfrJ
  let Rm := (r γ ^ k).map (algebraMap (Qp p) (TT p))
  let Ri := ((r γ ^ k)⁻¹).map (algebraMap (Qp p) (TT p))
  have hRR : Ri * Rm = 1 := by
    have hdk : IsUnit (r γ ^ k).det := by rw [Matrix.det_pow]; exact ((Matrix.isUnit_iff_isUnit_det _).1 hU).pow k
    have := map_mul (algebraMap (Qp p) (TT p)).mapMatrix ((r γ ^ k)⁻¹) (r γ ^ k)
    rw [Matrix.nonsing_inv_mul _ hdk, map_one] at this
    exact this.symm
  have hm1 : Vj.map φF * Zm.map φF = 1 := by
    have := map_mul φF.toRingHom.mapMatrix Vj Zm
    rw [hVZ, map_one] at this
    exact this.symm
  rw [hfrJ] at hm1
  have hRZ : Rm * Zm.map φF = Zm := by
    have := congrArg (Zm * ·) hm1
    simp only [← Matrix.mul_assoc, hZV, Matrix.one_mul, Matrix.mul_one] at this
    exact this
  have hZ : Zm.map φF = Ri * Zm := by
    rw [← Matrix.one_mul (Zm.map φF), ← hRR, Matrix.mul_assoc, hRZ]
  let v : Fin n → TT p := fun i => algebraMap (Qp p) (TT p) (c i)
  let y : Fin n → TT p := v ᵥ* Zm
  have hyp : ∀ j, Plus (y j) := fun j => by
    simp only [y, Matrix.vecMul, dotProduct]
    exact plus_sum _ _ fun i _ => plus_smul (hZm ▸ hplus i j) _
  have hyf : ∀ j, (algClosureTensorMap φT)^[F] (y j) = algebraMap _ _ (α ^ k)⁻¹ * y j := fun j => by
    rw [← hφF]
    have e1 : φF (y j) = (v ᵥ* Zm.map φF) j := by
      have := RingHom.map_vecMul φF.toRingHom Zm v j
      refine this.trans ?_
      have hv' : (⇑φF.toRingHom ∘ v) = v := funext fun i => φF.commutes (c i)
      rw [hv']
      rfl
    rw [e1, hZ, ← Matrix.vecMul_vecMul]
    have e2 : v ᵥ* Ri = (algebraMap (Qp p) (TT p) (α ^ k)⁻¹) • v := by
      funext l
      have := RingHom.map_vecMul (algebraMap (Qp p) (TT p)) ((r γ ^ k)⁻¹) c l
      rw [hce] at this
      simp only [Pi.smul_apply, smul_eq_mul, map_mul] at this
      rw [Pi.smul_apply, smul_eq_mul]
      exact this.symm
    rw [e2, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
  have hy0 : ∀ j, y j = 0 := fun j => hv p F _ (y j) hFpos hβ (hyp j) (hyf j)
  have hv0 : v = 0 := vecMul_zero_of (Vm J) v (by rw [← hZm]; funext j; exact hy0 j)
  apply hc0
  funext i
  have := congrFun hv0 i
  exact (algebraMap (Qp p) (TT p)).injective (by simpa [v] using this)

end ArtinGaloisProofs.UnramifiedSlopeZero

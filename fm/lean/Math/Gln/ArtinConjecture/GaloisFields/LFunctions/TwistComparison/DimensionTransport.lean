import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.ArtinMapCharacters
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD)
open Matrix
variable {x : LocalCorrespondence.LF}

def weilDeligneCast {n n' : ℕ} (h : n' = n) (V : WD x n') : WD x n := h ▸ V

theorem weilDeligneCast_tr {n n' : ℕ} (h : n' = n) (V : WD x n') : (weilDeligneCast h V).tr = V.tr := by subst h; rfl
theorem weilDeligneCast_det {n n' : ℕ} (h : n' = n) (V : WD x n') (w : x.W) : ((weilDeligneCast h V).ρ w).det = (V.ρ w).det := by
  subst h; rfl
theorem weilDeligneCast_eps {n n' : ℕ} (h : n' = n) (V : WD x n') (ε : LocalCorrespondence.EpsilonFactorFunction) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) :
    (weilDeligneCast h V).eps ε Φ ψ s = V.eps ε Φ ψ s := by subst h; rfl

theorem condLe_of_eps {ε : LocalCorrespondence.EpsilonFactorFunction} (D : LocalCorrespondence.Ms x) {n m : ℕ} (V : WD x n) (U : WD x m) (c : ℕ)
    (h : ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ∀ s, U.eps ε Φ D.ψ s = V.eps ε Φ D.ψ s) (hV : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D V c) :
    ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D U c := by
  intro Φ hΦ
  obtain ⟨b, f, hf, hs⟩ := hV Φ hΦ
  exact ⟨b, f, hf, fun s => by rw [h Φ hΦ s, hs]⟩

theorem condLe_mono {ε : LocalCorrespondence.EpsilonFactorFunction} (D : LocalCorrespondence.Ms x) {n : ℕ} (V : WD x n) {c c' : ℕ} (hc : c ≤ c')
    (hV : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D V c) : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D V c' := by
  intro Φ hΦ
  obtain ⟨b, f, hf, hs⟩ := hV Φ hΦ
  exact ⟨b, f, hf.trans (by exact_mod_cast hc), hs⟩

theorem trace_tensor_eq_mul {n m l : ℕ} {V : WD x n} {V' : WD x m} {T : WD x l} (h : V.IsTensorProductWD V' T) : T.tr = V.tr * V'.tr := by
  obtain ⟨e, he, -⟩ := isTensor_intertwines_kronecker h
  funext w
  rw [Pi.mul_apply, WD.tr, (he w).trace, Matrix.trace_kronecker]; rfl

theorem det_tensor_eq_pow_mul_pow {n m l : ℕ} {V : WD x n} {V' : WD x m} {T : WD x l} (h : V.IsTensorProductWD V' T) (w : x.W) :
    (T.ρ w).det = (V.ρ w).det ^ m * (V'.ρ w).det ^ n := by
  obtain ⟨e, he, -⟩ := isTensor_intertwines_kronecker h
  rw [(he w).det, Matrix.det_kronecker]; simp

theorem deep_mono {q : ℝ} (hq : 1 ≤ q) {M M' : ℕ} (h : M' ≤ M) {z : ℝ} (hz : z ≤ q ^ (-(M : ℤ))) :
    z ≤ q ^ (-(M' : ℤ)) :=
  hz.trans (zpow_le_zpow_right₀ hq (by omega))

theorem isSum_inj {k n : ℕ} {d : Fin k → ℕ} {V : ∀ i, WD x (d i)} {z : Fin k → ℂ} {U : WD x n}
    (h : WD.IsSum V z U) : ∃ j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ, (∀ i, Function.Injective (j i).mulVecLin) ∧
      ∀ i, U.N * j i = j i * (V i).N ∧ ∀ w, U.ρ w * j i = LocalCorrespondence.LF.nrm (z i) w • (j i * (V i).ρ w) := by
  obtain ⟨hn, j, hj, hρ⟩ := h
  refine ⟨j, fun i => ?_, hρ⟩
  let Φm : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i
  have hΦs : ∀ i f, Φm (Pi.single i f) = (j i).mulVecLin f := by
    intro i f
    simp only [Φm, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.coe_proj, Function.eval]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  have hsurj : Function.Surjective Φm := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hj, iSup_le_iff]
    intro i y hy
    obtain ⟨f, rfl⟩ := hy
    exact ⟨Pi.single i f, hΦs i f⟩
  have hinj : Function.Injective Φm := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hsurj
    · rw [Module.finrank_pi_fintype, Module.finrank_fin_fun, hn]; simp
  intro f f' hff
  have := hinj (a₁ := Pi.single i f) (a₂ := Pi.single i f') (by rw [hΦs, hΦs]; exact hff)
  have := congrFun this i
  simpa using this

theorem iso_cast_eqv {n n' : ℕ} (h : n = n') (V : WD x n) (U : WD x n') (hI : (h ▸ V : WD x n').Iso U) :
    ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n' → ℂ), ∀ w, IntertwinesMatrices e (V.ρ w) (U.ρ w) := by
  subst h
  obtain ⟨X, -, hX⟩ := hI
  exact ⟨linearEquivOfInverseMatrices X.val (X⁻¹ : GL (Fin n) ℂ).val (by simp) (by simp), fun w => intertwines_eqvM _ _ _ _ (hX w).symm⟩

theorem iso_dual_diag {k : ℕ} (cs : Fin k → WD x 1) (P Pd : WD x k) (hP : (diagonalWeilDeligne cs).Iso P) (hd : P.IsDual Pd) :
    (diagonalWeilDeligne fun i => invOne (cs i)).Iso Pd := by
  obtain ⟨g, hgN, hg⟩ := hP
  obtain ⟨B, hBN, hB⟩ := hd
  have hPN : P.N = 0 := by
    have : P.N * g.val = 0 := by rw [hgN, diagonal_weilDeligne_monodromy, Matrix.mul_zero]
    have := congrArg (· * (g⁻¹ : GL (Fin k) ℂ).val) this
    simpa [Matrix.mul_assoc] using this
  let gT : GL (Fin k) ℂ := ⟨((g⁻¹ : GL (Fin k) ℂ).val)ᵀ, g.valᵀ,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  refine ⟨B⁻¹ * gT, ?_, fun w => ?_⟩
  · have : B.val * Pd.N = 0 := by rw [← neg_eq_zero, ← hBN, hPN, Matrix.transpose_zero, Matrix.zero_mul]
    have hPdN : Pd.N = 0 := by
      have := congrArg ((B⁻¹ : GL (Fin k) ℂ).val * ·) this
      simpa [← Matrix.mul_assoc] using this
    simp [hPdN, diagonal_weilDeligne_monodromy]
  · have hA : Pd.ρ w = (B⁻¹ : GL (Fin k) ℂ).val * (P.ρ w⁻¹)ᵀ * B.val := by
      have e1 := hB w
      have e2 : (P.ρ w⁻¹)ᵀ * (P.ρ w)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
      calc Pd.ρ w = (B⁻¹ : GL (Fin k) ℂ).val * ((P.ρ w⁻¹)ᵀ * ((P.ρ w)ᵀ * B.val * Pd.ρ w)) := by
            rw [← Matrix.mul_assoc (P.ρ w⁻¹)ᵀ, ← Matrix.mul_assoc (P.ρ w⁻¹)ᵀ, e2, Matrix.one_mul,
              ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        _ = (B⁻¹ : GL (Fin k) ℂ).val * (P.ρ w⁻¹)ᵀ * B.val := by rw [e1, Matrix.mul_assoc]
    have hgi : (g⁻¹ : GL (Fin k) ℂ).val * P.ρ w⁻¹ = (diagonalWeilDeligne cs).ρ w⁻¹ * (g⁻¹ : GL (Fin k) ℂ).val := by
      have := hg w⁻¹
      calc (g⁻¹ : GL (Fin k) ℂ).val * P.ρ w⁻¹ = (g⁻¹ : GL (Fin k) ℂ).val * (P.ρ w⁻¹ * g.val) *
            (g⁻¹ : GL (Fin k) ℂ).val := by simp [Matrix.mul_assoc]
        _ = _ := by rw [this, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have hD : (diagonalWeilDeligne fun i => invOne (cs i)).ρ w = ((diagonalWeilDeligne cs).ρ w⁻¹)ᵀ := by
      rw [diagonal_weilDeligne_rho, diagonal_weilDeligne_rho, diagonal_transpose]; congr 1
    show Pd.ρ w * ((B⁻¹ : GL (Fin k) ℂ).val * ((g⁻¹ : GL (Fin k) ℂ).val)ᵀ) =
      (B⁻¹ : GL (Fin k) ℂ).val * ((g⁻¹ : GL (Fin k) ℂ).val)ᵀ * (diagonalWeilDeligne fun i => invOne (cs i)).ρ w
    rw [hA, hD]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B.val, Units.mul_inv, Matrix.one_mul, ← Matrix.transpose_mul, hgi, Matrix.transpose_mul]

theorem loc_out_L (Φ : x.W) {m1 m2 k l1 l2 : ℕ} (V1 : WD x m1) (V2 : WD x m2) (c : Fin k → WD x 1) (P : WD x k)
    (hP : (diagonalWeilDeligne c).Iso P) (T1 : WD x l1) (T2 : WD x l2) (h1 : V1.IsTensorProductWD P T1) (h2 : V2.IsTensorProductWD P T2)
    (hc : ∀ i s, (weilDeligneTwistByChar V1 (c i)).WeilDeligneLFactorInv Φ s = (weilDeligneTwistByChar V2 (c i)).WeilDeligneLFactorInv Φ s) (s : ℂ) :
    T1.WeilDeligneLFactorInv Φ s = T2.WeilDeligneLFactorInv Φ s := by
  rw [(diag_L c hP h1 Φ s).1, (diag_L c hP h2 Φ s).1]
  exact Finset.prod_congr rfl fun i _ => hc i s

theorem det_one_dim {n : ℕ} (h : n = 1) (V : WD x n) (w : x.W) : (V.ρ w).det = ch (weilDeligneCast h V) w := by
  subst h; simp [ch, weilDeligneCast, Matrix.det_unique]

theorem isTen_cast_right {n m l : ℕ} (h : m = 1) (V : WD x n) (c : WD x m) (T : WD x l) (hT : V.IsTensorProductWD c T) :
    V.IsTensorProductWD (weilDeligneCast h c) T := by subst h; exact hT

theorem isTen_cast_left {n m l : ℕ} (h : n = 1) (c : WD x n) (V : WD x m) (T : WD x l) (hT : c.IsTensorProductWD V T) :
    (weilDeligneCast h c).IsTensorProductWD V T := by subst h; exact hT

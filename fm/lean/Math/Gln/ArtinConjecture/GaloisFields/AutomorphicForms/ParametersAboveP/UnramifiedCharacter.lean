import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.Statement
set_option autoImplicit false
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.DescentLocalUnramified
open LocalCorrespondence

theorem mat_eq_zero {n : ℕ} (M : Mat n) (h : ∀ y : Fin n → ℂ, M *ᵥ y = 0) : M = 0 := by
  ext i k
  have := congrFun (h (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem mat_zero_of_span {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} (M : Mat n)
    (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (hsp : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤)
    (h : ∀ i, M * j i = 0) : M = 0 := by
  apply mat_eq_zero
  have hle : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ LinearMap.ker M.mulVecLin := by
    rw [← hsp]
    refine iSup_le fun i => ?_
    rintro y ⟨z, rfl⟩
    simp [LinearMap.mem_ker, Matrix.mulVec_mulVec, h i]
  intro y
  simpa using hle (Submodule.mem_top (x := y))

theorem nrm_zero' {x : LF} (w : x.W) : LF.nrm 0 w = 1 := by
  simp [LF.nrm]

theorem unr_rho {x : LF} {n : ℕ} {V : WD x n} (h : V.Unr) {w : x.W} (hw : LF.deg w = 0) : V.ρ w = 1 := by
  have hsub : ∀ y : Fin n → ℂ, (V.ρ w - 1) *ᵥ y = 0 := by
    intro y
    have hy : y ∈ V.inv := h.2 ▸ Submodule.mem_top
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hy w) hw
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using this
  exact sub_eq_zero.1 (mat_eq_zero _ hsub)

theorem unr_of {x : LF} {n : ℕ} {V : WD x n} (hN : V.N = 0) (h : ∀ w : x.W, LF.deg w = 0 → V.ρ w = 1) :
    V.Unr := by
  refine ⟨hN, ?_⟩
  rw [eq_top_iff]
  intro y _
  refine (Submodule.mem_iInf _).2 fun w => (Submodule.mem_iInf _).2 fun hw => ?_
  simp [h w hw]

theorem deg_mul {x : LF} (a b : x.W) : LF.deg (a * b) = LF.deg a + LF.deg b := by
  simp [LF.deg]

theorem deg_one {x : LF} : LF.deg (1 : x.W) = 0 := by
  simp [LF.deg]

theorem deg_zpow {x : LF} (a : x.W) (k : ℤ) : LF.deg (a ^ k) = k * LF.deg a := by
  simp [LF.deg]

theorem deg_inv {x : LF} (a : x.W) : LF.deg a⁻¹ = - LF.deg a := by
  simp [LF.deg]

theorem rho_zpow_eig {x : LF} {n : ℕ} (V : WD x n) (Φ : x.W) (v : Fin n → ℂ) (μ : ℂ) (hμ : μ ≠ 0)
    (hv : V.ρ Φ *ᵥ v = μ • v) (k : ℤ) : V.ρ (Φ ^ k) *ᵥ v = μ ^ k • v := by
  have hinv : V.ρ Φ⁻¹ *ᵥ v = μ⁻¹ • v := by
    have h1 : V.ρ Φ⁻¹ * V.ρ Φ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    rw [hv, Matrix.mulVec_smul] at h2
    calc V.ρ Φ⁻¹ *ᵥ v = μ⁻¹ • (μ • V.ρ Φ⁻¹ *ᵥ v) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = μ⁻¹ • v := by rw [h2]
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, map_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul,
      zpow_add_one₀ hμ, mul_comm]
  | pred m ih =>
    rw [zpow_sub_one, map_mul, ← Matrix.mulVec_mulVec, hinv, Matrix.mulVec_smul, ih, smul_smul,
      zpow_sub_one₀ hμ, mul_comm]

theorem rho_unr_eig {x : LF} {n : ℕ} {V : WD x n} (hU : V.Unr) {Φ : x.W} (hΦ : LF.deg Φ = -1)
    {v : Fin n → ℂ} {μ : ℂ} (hμ : μ ≠ 0) (hv : V.ρ Φ *ᵥ v = μ • v) (w : x.W) :
    V.ρ w *ᵥ v = μ ^ (-LF.deg w) • v := by
  have hw : (w * Φ ^ (LF.deg w)) * Φ ^ (-LF.deg w) = w := by
    rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  have h0 : LF.deg (w * Φ ^ (LF.deg w)) = 0 := by rw [deg_mul, deg_zpow, hΦ]; ring
  have hρ : V.ρ w = V.ρ (Φ ^ (-LF.deg w)) := by
    rw [← congrArg V.ρ hw, map_mul, unr_rho hU h0, one_mul]
  rw [hρ, rho_zpow_eig V Φ v μ hμ hv]

def uch (x : LF) (μ : ℂ) (hμ : μ ≠ 0) : WD x 1 where
  ρ := { toFun := fun w => Matrix.scalar (Fin 1) (μ ^ (-LF.deg w))
         map_one' := by simp [deg_one]
         map_mul' := fun a b => by
           rw [deg_mul, neg_add, zpow_add₀ hμ, map_mul] }
  N := 0
  smooth := by
    have : {w : x.W | Matrix.scalar (Fin 1) (μ ^ (-LF.deg w)) = 1} =
        (fun w : x.W => w.1.2) ⁻¹' {d | Matrix.scalar (Fin 1) (μ ^ (-Multiplicative.toAdd d)) = 1} := rfl
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [this]
    exact (isOpen_discrete _).preimage (continuous_snd.comp continuous_subtype_val)
  nil := IsNilpotent.zero
  rel := by intro w; simp
  ss := by
    intro w
    have : (Matrix.scalar (Fin 1) (μ ^ (-LF.deg w))).mulVecLin = (μ ^ (-LF.deg w)) • LinearMap.id := by
      ext y i
      fin_cases y; fin_cases i
      simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [this]
    exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id

theorem uch_unramified (x : LF) (μ : ℂ) (hμ : μ ≠ 0) : (uch x μ hμ).Unr := by
  refine unr_of rfl fun w hw => ?_
  show Matrix.scalar (Fin 1) (μ ^ (-LF.deg w)) = 1
  simp [hw]

end ArtinGaloisProofs.DescentLocalUnramified

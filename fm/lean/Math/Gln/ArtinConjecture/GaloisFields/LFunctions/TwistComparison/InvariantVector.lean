import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.DualInertiaInvariants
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

theorem loc_in {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hWDa : ArtinGalois.EL.WDa)
    (hWDb1 : ∀ μ : x.W →* ℂˣ, IsOpen {w | μ w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} → ∃ c : WD x 1, c.N = 0 ∧ c.tr = fun w => (μ w : ℂ))
    (hsurj : Function.Surjective (a x))
    (hPsi : ∀ (D D' : LocalCorrespondence.Ms x), ∃ b : x.Kˣ, (∀ y, D'.ψ y = D.ψ (b * y)) ∧ ∀ (w : x.W) (n : ℕ) (V : WD x n) Φ s,
      a x w = b → LocalCorrespondence.LF.deg Φ = -1 →
      V.eps ε Φ D'.ψ s = (V.ρ w).det * (x.q : ℂ) ^ ((LocalCorrespondence.LF.deg w : ℂ) * n * (s - 1 / 2)) * V.eps ε Φ D.ψ s)
    (D D' : LocalCorrespondence.Ms x) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    {l l1 l2 : ℕ} (U U' : WD x l) (hU : ∀ s, U.WeilDeligneLFactorInv Φ s = 1) (hU' : ∀ s, U'.WeilDeligneLFactorInv Φ s = 1)
    (hUe : ∀ s, U.eps ε Φ D.ψ s = U'.eps ε Φ D.ψ s) (hdet : ∀ w, (U.ρ w).det = (U'.ρ w).det)
    (Z Zd : WD x l1) (Z' Z'd : WD x l2) (hZd : Z.IsDual Zd) (hZ'd : Z'.IsDual Z'd)
    (htr : Z.tr = U.tr) (htr' : Z'.tr = U'.tr) :
    Z.inv = ⊥ ∧ Z'.inv = ⊥ ∧ ∀ s, Z.WeilDeligneLFactorInv Φ s = Z'.WeilDeligneLFactorInv Φ s ∧ Z.eps ε Φ D'.ψ s = Z'.eps ε Φ D'.ψ s ∧
      Zd.WeilDeligneLFactorInv Φ s = Z'd.WeilDeligneLFactorInv Φ s := by
  have hUi : U.inv = ⊥ := inv_bot_of_monodromy_invariants_bot U (monodromy_invariants_bot_of_lFactor_one U Φ hU)
  have hUi' : U'.inv = ⊥ := inv_bot_of_monodromy_invariants_bot U' (monodromy_invariants_bot_of_lFactor_one U' Φ hU')
  have hZ : Z.inv = ⊥ := (inv_bot_of_tr hWDa Z U htr).mpr hUi
  have hZ' : Z'.inv = ⊥ := (inv_bot_of_tr hWDa Z' U' htr').mpr hUi'
  have hZd' : Zd.inv = ⊥ := dual_inv_bot hWDa hWDb1 Z Zd hZd Φ hΦ hZ
  have hZ'd' : Z'd.inv = ⊥ := dual_inv_bot hWDa hWDb1 Z' Z'd hZ'd Φ hΦ hZ'
  refine ⟨hZ, hZ', fun s => ⟨?_, ?_, ?_⟩⟩
  · rw [(L_eps_of_inv_bot Z hZ ε Φ D.ψ s).1, (L_eps_of_inv_bot Z' hZ' ε Φ D.ψ s).1]
  · obtain ⟨b, -, hb⟩ := hPsi D D'
    obtain ⟨w, hw⟩ := hsurj b
    have e1 : Z.eps ε Φ D'.ψ s = U.eps ε Φ D'.ψ s := by
      rw [(L_eps_of_inv_bot Z hZ ε Φ D'.ψ s).2, (L_eps_of_inv_bot U hUi ε Φ D'.ψ s).2, htr]
    have e2 : Z'.eps ε Φ D'.ψ s = U'.eps ε Φ D'.ψ s := by
      rw [(L_eps_of_inv_bot Z' hZ' ε Φ D'.ψ s).2, (L_eps_of_inv_bot U' hUi' ε Φ D'.ψ s).2, htr']
    rw [e1, e2, hb w l U Φ s hw hΦ, hb w l U' Φ s hw hΦ, hdet, hUe]
  · rw [(L_eps_of_inv_bot Zd hZd' ε Φ D.ψ s).1, (L_eps_of_inv_bot Z'd hZ'd' ε Φ D.ψ s).1]

def colMap {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] (L : (ι → ℂ) →ₗ[ℂ] (ι' → ℂ)) :
    (ι × κ → ℂ) →ₗ[ℂ] (ι' × κ → ℂ) where
  toFun g p := L (fun i => g (i, p.2)) p.1
  map_add' g h := by funext p; simp only [Pi.add_apply]; rw [show (fun i => g (i, p.2) + h (i, p.2)) =
    (fun i => g (i, p.2)) + (fun i => h (i, p.2)) from rfl, map_add]; rfl
  map_smul' c g := by funext p; simp only [Pi.smul_apply, RingHom.id_apply]; rw [show (fun i => c • g (i, p.2)) =
    c • (fun i => g (i, p.2)) from rfl, map_smul]; rfl

theorem colMap_outer {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] (L : (ι → ℂ) →ₗ[ℂ] (ι' → ℂ)) (u : ι → ℂ) (v : κ → ℂ) :
    colMap L (outer u v) = outer (L u) v := by
  funext p
  simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk, outer]
  rw [show (fun i => u i * v p.2) = v p.2 • u by funext i; simp [mul_comm], map_smul]
  simp [mul_comm]

theorem colMap_kronecker_mulVec {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (L : (ι → ℂ) →ₗ[ℂ] (ι' → ℂ)) (A : Matrix ι ι ℂ) (A' : Matrix ι' ι' ℂ) (B : Matrix κ κ ℂ)
    (h : ∀ f, L (A *ᵥ f) = A' *ᵥ L f) (g : ι × κ → ℂ) :
    colMap L ((A ⊗ₖ B) *ᵥ g) = (A' ⊗ₖ B) *ᵥ colMap L g := by
  have : (colMap L) ∘ₗ (A ⊗ₖ B).mulVecLin = (A' ⊗ₖ B).mulVecLin ∘ₗ colMap L := by
    refine LinearMap.pi_ext fun p c => ?_
    simp only [LinearMap.comp_apply, mulVecLin_apply]
    rw [← outer_single, kron_mulVec_outer, colMap_outer, colMap_outer, kron_mulVec_outer, h]
  exact LinearMap.congr_fun this g

theorem colMap_inj {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] (L : (ι → ℂ) →ₗ[ℂ] (ι' → ℂ))
    (hL : Function.Injective L) : Function.Injective (colMap (κ := κ) L) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro g hg
  rw [LinearMap.mem_ker] at hg
  rw [Submodule.mem_bot]
  funext p
  have h1 : L (fun i => g (i, p.2)) = 0 := by
    funext i'; exact congrFun hg (i', p.2)
  have h2 := hL (h1.trans (map_zero L).symm)
  exact congrFun h2 p.1

theorem inv_ne_bot_map {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ1 : x.W → Matrix ι ι ℂ) (ρ2 : x.W → Matrix κ κ ℂ) (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hL : Function.Injective L)
    (h : ∀ w, LocalCorrespondence.LF.deg w = 0 → ∀ f, L (ρ1 w *ᵥ f) = ρ2 w *ᵥ L f) (z : ι → ℂ) (hz0 : z ≠ 0)
    (hz : ∀ w, LocalCorrespondence.LF.deg w = 0 → ρ1 w *ᵥ z = z) : gInv ρ2 ≠ ⊥ := by
  intro hb
  have : L z ∈ gInv ρ2 := by
    simp only [gInv, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
    intro w hw; rw [← h w hw, hz w hw]
  rw [hb, Submodule.mem_bot] at this
  exact hz0 (hL (this.trans (map_zero L).symm))

theorem dual_pair_inv {k : ℕ} (P Pd : WD x k) (hd : P.IsDual Pd) (ct : WD x 1)
    (hct : ∀ w, LocalCorrespondence.LF.deg w = 0 → ch ct w = 1) (hk : 0 < k) :
    ∃ z : (Fin k × Fin 1) × Fin k → ℂ, z ≠ 0 ∧
      ∀ w, LocalCorrespondence.LF.deg w = 0 → ((Pd.ρ w ⊗ₖ ct.ρ w) ⊗ₖ P.ρ w) *ᵥ z = z := by
  obtain ⟨B, -, hB⟩ := hd
  let Z : Matrix (Fin k) (Fin k) ℂ := (B⁻¹ : GL (Fin k) ℂ).val
  refine ⟨fun p => Z p.1.1 p.2, ?_, fun w hw => ?_⟩
  · intro h0
    have hZ : Z = 0 := by ext a b; exact congrFun h0 ((a, 0), b)
    have : (B : Matrix (Fin k) (Fin k) ℂ) * Z = 1 := by simp [Z]
    rw [hZ, Matrix.mul_zero] at this
    have := congrFun (congrFun this ⟨0, hk⟩) ⟨0, hk⟩
    simp at this
  · have hA : Pd.ρ w = Z * (P.ρ w⁻¹)ᵀ * B.val := by
      have e1 := hB w
      have e2 : (P.ρ w⁻¹)ᵀ * (P.ρ w)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
      calc Pd.ρ w = Z * ((P.ρ w⁻¹)ᵀ * ((P.ρ w)ᵀ * B.val * Pd.ρ w)) := by
            rw [← Matrix.mul_assoc (P.ρ w⁻¹)ᵀ, ← Matrix.mul_assoc (P.ρ w⁻¹)ᵀ, e2, Matrix.one_mul,
              ← Matrix.mul_assoc, show Z * B.val = 1 by simp [Z], Matrix.one_mul]
        _ = Z * (P.ρ w⁻¹)ᵀ * B.val := by rw [e1, Matrix.mul_assoc]
    have e2' : (P.ρ w⁻¹)ᵀ * (P.ρ w)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
    have hinv : Pd.ρ w * Z * (P.ρ w)ᵀ = Z := by
      rw [hA]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc B.val Z, show B.val * Z = 1 by simp [Z], Matrix.one_mul, e2', Matrix.mul_one]
    have hC : ct.ρ w = 1 := by rw [rho_one_dim, hct w hw, one_smul]
    funext p
    obtain ⟨⟨a, o⟩, b⟩ := p
    have hab : (Pd.ρ w * Z * (P.ρ w)ᵀ) a b = Z a b := by rw [hinv]
    rw [Matrix.mul_apply] at hab
    fin_cases o
    simp only [mulVec, dotProduct, kroneckerMap_apply, hC, Fintype.sum_prod_type, Fin.sum_univ_one, Matrix.one_apply_eq,
      mul_one]
    rw [← hab]
    have h1 : ∀ p q : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) p q = 1 := by
      intro p q; fin_cases p; fin_cases q; rfl
    simp only [h1, mul_one, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    ring

theorem no_dual_member {k lt d kX l : ℕ} (P Pd : WD x k) (hd : P.IsDual Pd) (ct : WD x 1)
    (hct : ∀ w, LocalCorrespondence.LF.deg w = 0 → ch ct w = 1) (hk : 0 < k) (ψt : WD x lt) (hψ : Pd.IsTensorProductWD ct ψt)
    (θi : WD x d) (ei : (Fin d → ℂ) ≃ₗ[ℂ] (Fin lt → ℂ)) (hei : ∀ w, IntertwinesMatrices ei (θi.ρ w) (ψt.ρ w))
    (X : WD x kX) (J : Matrix (Fin kX) (Fin d) ℂ) (hJ : Function.Injective J.mulVecLin)
    (hXJ : ∀ w, X.ρ w * J = J * θi.ρ w) (Z' : WD x l) (hZ' : X.IsTensorProductWD P Z') : Z'.inv ≠ ⊥ := by
  obtain ⟨z, hz0, hz⟩ := dual_pair_inv P Pd hd ct hct hk
  obtain ⟨e1, he1, -⟩ := isTensor_intertwines_kronecker hψ
  obtain ⟨e4, he4, -⟩ := isTensor_intertwines_kronecker hZ'
  let L : ((Fin k × Fin 1) × Fin k → ℂ) →ₗ[ℂ] (Fin l → ℂ) :=
    (e4 : (Fin kX × Fin k → ℂ) →ₗ[ℂ] (Fin l → ℂ)) ∘ₗ colMap J.mulVecLin ∘ₗ
      colMap (ei.symm : (Fin lt → ℂ) →ₗ[ℂ] (Fin d → ℂ)) ∘ₗ colMap (e1 : (Fin k × Fin 1 → ℂ) →ₗ[ℂ] (Fin lt → ℂ))
  have hL : Function.Injective L := by
    refine e4.injective.comp ((colMap_inj _ hJ).comp ((colMap_inj _ ei.symm.injective).comp
      (colMap_inj _ e1.injective)))
  rw [inv_eq]
  refine inv_ne_bot_map (fun w => (Pd.ρ w ⊗ₖ ct.ρ w) ⊗ₖ P.ρ w) (fun w => Z'.ρ w) L hL (fun w _ f => ?_) z hz0 hz
  simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [colMap_kronecker_mulVec _ _ (ψt.ρ w) _ (fun f => he1 w f), colMap_kronecker_mulVec _ _ (θi.ρ w) _ (fun f => (IntertwinesMatrices.symm ei (hei w)) f),
    colMap_kronecker_mulVec _ _ (X.ρ w) _ (fun f => by simp only [mulVecLin_apply, mulVec_mulVec, hXJ w]), he4 w]

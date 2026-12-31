import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.UnramifiedCharacter
set_option autoImplicit false
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.DescentLocalUnramified
open LocalCorrespondence

theorem eig_basis {n : ℕ} (M : Mat n) (hf : Module.End.IsSemisimple M.mulVecLin) :
    ∃ (v : Fin n → (Fin n → ℂ)) (μ : Fin n → ℂ), Submodule.span ℂ (Set.range v) = ⊤ ∧
      (∀ i, M *ᵥ v i = μ i • v i) ∧ ∀ i, v i ≠ 0 := by
  set s : Set (Fin n → ℂ) := ⋃ μ : ℂ, (Module.End.eigenspace M.mulVecLin μ : Set (Fin n → ℂ)) with hs_def
  have hs : Submodule.span ℂ s = ⊤ := by
    rw [hs_def, Submodule.span_iUnion]
    simp only [Submodule.span_eq]
    exact hf.iSup_eigenspace_eq_top
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℂ s
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range fun y : b => (y : Fin n → ℂ)) := by
    rw [Subtype.range_coe, hspan, hs]
  let Bs : Module.Basis b ℂ (Fin n → ℂ) := Module.Basis.mk hli htop
  have : Finite b := hli.finite
  letI : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = n := by
    have := Module.finrank_eq_card_basis Bs
    simpa using this.symm
  let e : b ≃ Fin n := Fintype.equivFinOfCardEq hcard
  have hmem : ∀ y : b, ∃ μ : ℂ, M *ᵥ (y : Fin n → ℂ) = μ • (y : Fin n → ℂ) := by
    intro y
    obtain ⟨μ, hμ⟩ := Set.mem_iUnion.1 (hbs y.2)
    exact ⟨μ, by simpa [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] using hμ⟩
  refine ⟨fun i => (e.symm i : Fin n → ℂ), fun i => (hmem (e.symm i)).choose, ?_, fun i => (hmem _).choose_spec,
    fun i => ?_⟩
  · have : Set.range (fun i => (e.symm i : Fin n → ℂ)) = b := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hy; exact ⟨e ⟨y, hy⟩, by simp⟩
    rw [this, hspan, hs]
  · have := Bs.ne_zero (e.symm i)
    simpa [Bs] using this

theorem unr_split (hL : LLC) {x : LF} {n : ℕ} (V : WD x n) (hU : V.Unr) :
    ∃ U : Fin n → WD x 1, WD.IsSum U 0 V ∧ ∀ i, (U i).Unr := by
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 x).2.2
  obtain ⟨v, μ, hsp, hv, hne⟩ := eig_basis (V.ρ Φ) (V.ss Φ)
  have hμ : ∀ i, μ i ≠ 0 := by
    intro i h0
    have h1 : V.ρ Φ⁻¹ * V.ρ Φ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ v i) = v i := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    rw [hv, h0, zero_smul, Matrix.mulVec_zero] at h2
    exact hne i h2.symm
  refine ⟨fun i => uch x (μ i) (hμ i), ⟨by simp, fun i => Matrix.of fun k _ => v i k, ?_, fun i => ⟨?_, fun w => ?_⟩⟩,
    fun i => uch_unramified x (μ i) (hμ i)⟩
  · rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_iSup_of_mem i ⟨fun _ => 1, ?_⟩
    ext k
    simp [Matrix.mulVec, dotProduct]
  · rw [hU.1]
    show 0 * _ = _ * 0
    simp
  · have h := rho_unr_eig hU hΦ (hμ i) (hv i) w
    ext k l
    have hk := congrFun h k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
    simp only [Matrix.mul_apply, Matrix.of_apply, Pi.zero_apply, nrm_zero', one_smul]
    show _ = ∑ m : Fin 1, v i k * (Matrix.scalar (Fin 1) (μ i ^ (-LF.deg w))) m l
    fin_cases l
    simp
    convert hk using 1
    rw [zpow_neg, mul_comm]

theorem unr_of_split {x : LF} {n : ℕ} (V : WD x n) (U : Fin n → WD x 1) (hs : WD.IsSum U 0 V)
    (hU : ∀ i, (U i).Unr) : V.Unr := by
  obtain ⟨-, j, hsp, hj⟩ := hs
  refine unr_of (mat_zero_of_span V.N j hsp fun i => by rw [(hj i).1, (hU i).1, Matrix.mul_zero]) fun w hw => ?_
  refine sub_eq_zero.1 (mat_zero_of_span (V.ρ w - 1) j hsp fun i => ?_)
  rw [Matrix.sub_mul, (hj i).2 w, unr_rho (hU i) hw, Pi.zero_apply, nrm_zero', one_smul, Matrix.mul_one,
    Matrix.one_mul, sub_self]

theorem unr_of_dual {x : LF} {n : ℕ} (V V' : WD x n) (hd : WD.IsDual V V') (hU : V'.Unr) : V.Unr := by
  obtain ⟨B, hN, hρ⟩ := hd
  have hBi : B.val * (B⁻¹ : GL (Fin n) ℂ).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine unr_of ?_ fun w hw => ?_
  · have h1 : V.Nᵀ * B.val = 0 := by rw [hN, hU.1, Matrix.mul_zero, neg_zero]
    have h2 : V.Nᵀ = 0 := by
      calc V.Nᵀ = V.Nᵀ * B.val * (B⁻¹ : GL (Fin n) ℂ).val := by rw [Matrix.mul_assoc, hBi, Matrix.mul_one]
        _ = 0 := by rw [h1, Matrix.zero_mul]
    simpa using congrArg Matrix.transpose h2
  · have h1 := hρ w
    rw [unr_rho hU hw, Matrix.mul_one] at h1
    have h2 : (V.ρ w)ᵀ = 1 := by
      calc (V.ρ w)ᵀ = (V.ρ w)ᵀ * B.val * (B⁻¹ : GL (Fin n) ℂ).val := by rw [Matrix.mul_assoc, hBi, Matrix.mul_one]
        _ = 1 := by rw [h1, hBi]
    simpa using congrArg Matrix.transpose h2

theorem unr_roots {x : LF} {n : ℕ} (V : WD x n) (hU : V.Unr) :
    ∃ a : Multiset ℂ, ∀ Φ : x.W, LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a := by
  by_cases hex : ∃ Φ0 : x.W, LF.deg Φ0 = -1
  · obtain ⟨Φ0, h0⟩ := hex
    refine ⟨(V.ρ Φ0).charpoly.roots, fun Φ hΦ => ?_⟩
    have hd : LF.deg (Φ0⁻¹ * Φ) = 0 := by rw [deg_mul, deg_inv, h0, hΦ]; ring
    have : V.ρ Φ = V.ρ Φ0 := by
      rw [show Φ = Φ0 * (Φ0⁻¹ * Φ) by group, map_mul, unr_rho hU hd, Matrix.mul_one]
    rw [this]
  · exact ⟨0, fun Φ hΦ => absurd ⟨Φ, hΦ⟩ hex⟩

theorem weilDeligne_unramified_iff_sum : ArtinGalois.Fam.DescentLocalUnramified.WeilDeligneUnramifiedSum := by
  intro hL x n V
  exact ⟨⟨unr_split hL V, fun ⟨U, hs, hU⟩ => unr_of_split V U hs hU⟩, fun V' hd hU => unr_of_dual V V' hd hU,
    unr_roots V⟩

end ArtinGaloisProofs.DescentLocalUnramified

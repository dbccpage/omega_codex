import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeepRestriction.WeilDeligneCharacter
set_option autoImplicit false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.deepRes

theorem key {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hC : ArtinGalois.ConductorsOfSums.CondSumGe)
    {z : LocalCorrespondence.LF} {n : ℕ} (M : ℕ) (U : LocalCorrespondence.WD z n) (χ : Fin n → (z.W →* ℂˣ)) (X : GL (Fin n) ℂ)
    (hX : ∀ w, U.ρ w * X.val = X.val * diagonal fun b => ((χ b w : ℂˣ) : ℂ))
    (hch : ∀ b, (∃ w : z.W, LocalCorrespondence.LF.deg w = 0 ∧ ((χ b w : ℂˣ) : ℂ) ≠ 1) ∧
      ∀ ψ : LocalCorrespondence.WD z 1, (∀ w, ψ.ρ w = ((χ b w : ℂˣ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) → M ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε ψ)
    {m : ℕ} (V : LocalCorrespondence.WD z m) (hm : 0 < m) (J : Matrix (Fin n) (Fin m) ℂ) (hJ : Function.Injective J.mulVecLin)
    (t : ℂ) (hJV : ∀ w, U.ρ w * J = LocalCorrespondence.LF.nrm t w • (J * V.ρ w)) : M ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V := by
  classical
  set Xi : Matrix (Fin n) (Fin n) ℂ := (X⁻¹ : GL (Fin n) ℂ).val with hXi
  have hXiX : Xi * X.val = 1 := by simp [Xi]
  have hXXi : X.val * Xi = 1 := by simp [Xi]
  let D : z.W → Fin n → ℂ := fun w b => ((χ b w : ℂˣ) : ℂ)
  let A : Matrix (Fin n) (Fin m) ℂ := Xi * J
  have hA : Function.Injective A.mulVecLin := by
    intro v v' h
    apply hJ
    have h2 := congrArg (fun u => X.val *ᵥ u) h
    simp only [A, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, hXXi, Matrix.one_mul] at h2
    exact h2
  have hUX : ∀ w, Xi * U.ρ w = diagonal (D w) * Xi := by
    intro w
    calc Xi * U.ρ w = Xi * U.ρ w * (X.val * Xi) := by rw [hXXi, Matrix.mul_one]
      _ = Xi * (U.ρ w * X.val) * Xi := by simp only [Matrix.mul_assoc]
      _ = Xi * (X.val * diagonal (D w)) * Xi := by rw [hX w]
      _ = diagonal (D w) * Xi := by rw [← Matrix.mul_assoc Xi, hXiX, Matrix.one_mul]
  have hAV : ∀ w, diagonal (D w) * A = LocalCorrespondence.LF.nrm t w • (A * V.ρ w) := by
    intro w
    simp only [A]
    rw [← Matrix.mul_assoc, ← hUX, Matrix.mul_assoc, hJV, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  have hspan := span_eig D A hA (fun w => LocalCorrespondence.LF.nrm t w) (nrm_ne_zero t) V.ρ hAV
  obtain ⟨B, hBS, hBsp, hBli⟩ := exists_linearIndependent ℂ
    {v : Fin m → ℂ | v ≠ 0 ∧ ∃ b, ∀ w, V.ρ w *ᵥ v = ((LocalCorrespondence.LF.nrm t w)⁻¹ * D w b) • v}
  rw [hspan] at hBsp
  haveI : Finite B := hBli.finite
  letI : Fintype B := Fintype.ofFinite B
  have hinv : V.inv = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    have hfix : ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w *ᵥ v = v := by
      intro w hw
      have h1 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hv w) hw
      rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at h1
      exact h1
    apply hA
    rw [map_zero]
    ext c
    obtain ⟨⟨w, hw, hne⟩, -⟩ := hch c
    have h1 : diagonal (D w) *ᵥ (A *ᵥ v) = LocalCorrespondence.LF.nrm t w • (A *ᵥ (V.ρ w *ᵥ v)) := by
      rw [mulVec_mulVec, hAV w, smul_mulVec, mulVec_mulVec]
    rw [hfix w hw, nrm_deg0 t w hw, one_smul] at h1
    have h2 := congrFun h1 c
    rw [mulVec_diagonal] at h2
    have h3 : (D w c - 1) * (A *ᵥ v) c = 0 := by rw [sub_mul, h2, one_mul, sub_self]
    simp only [mulVecLin_apply, Pi.zero_apply]
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
  have hopen : ∀ b, IsOpen {w : z.W | χ b w = 1} := by
    intro b
    have hle : MonoidHom.ker U.ρ ≤ MonoidHom.ker (χ b) := by
      intro w hw
      rw [MonoidHom.mem_ker] at hw ⊢
      have h1 := hX w
      rw [hw, Matrix.one_mul] at h1
      have h3 : Xi * X.val = Xi * (X.val * diagonal (D w)) := by rw [← h1]
      rw [← Matrix.mul_assoc, hXiX, Matrix.one_mul] at h3
      have h4 := congrFun (congrFun h3 b) b
      simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, D] at h4
      exact Units.ext h4.symm
    exact Subgroup.isOpen_mono hle U.smooth
  have hmem : ∀ v : B, (v : Fin m → ℂ) ∈
      {v : Fin m → ℂ | v ≠ 0 ∧ ∃ b, ∀ w, V.ρ w *ᵥ v = ((LocalCorrespondence.LF.nrm t w)⁻¹ * D w b) • v} := fun v => hBS v.2
  let bof : B → Fin n := fun v => (hmem v).2.choose
  have hbof : ∀ v : B, ∀ w, V.ρ w *ᵥ (v : Fin m → ℂ) = ((LocalCorrespondence.LF.nrm t w)⁻¹ * D w (bof v)) • (v : Fin m → ℂ) :=
    fun v => (hmem v).2.choose_spec
  let ψ : ∀ _ : B, LocalCorrespondence.WD z 1 := fun v => weilDeligneOfCharacter (χ (bof v)) (hopen (bof v))
  have hsum : LocalCorrespondence.WD.IsSum ψ (fun _ => -t) (ss0 V) := by
    refine ⟨?_, fun v => Matrix.of fun r _ => (v : Fin m → ℂ) r, ?_, fun v => ⟨?_, fun w => ?_⟩⟩
    · simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      have h1 := finrank_span_set_eq_card (R := ℂ) (s := B) hBli
      rw [hBsp, finrank_top, Module.finrank_fin_fun, Set.toFinset_card] at h1
      exact h1
    · rw [eq_top_iff, ← hBsp, Submodule.span_le]
      intro v hv
      refine Submodule.mem_iSup_of_mem ⟨v, hv⟩ ⟨fun _ => 1, ?_⟩
      ext r
      simp [mulVecLin_apply, mulVec, dotProduct]
    · simp [ss0, ψ, weilDeligneOfCharacter]
    · ext r c
      fin_cases c
      have h1 := congrFun (hbof v w) r
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
      simp only [ψ, ss0, weilDeligneOfCharacter_rho, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_one]
      rw [h1, nrm_neg]
      simp only [D]
      rw [Matrix.one_apply]
      split_ifs with hc
      · ring
      · exact absurd (Fin.ext rfl) hc
  obtain ⟨v0, hv0⟩ : B.Nonempty := by
    by_contra hB
    rw [Set.not_nonempty_iff_eq_empty] at hB
    rw [hB, Submodule.span_empty] at hBsp
    have h1 : (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℂ)) ∈ (⊥ : Submodule ℂ (Fin m → ℂ)) := hBsp ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    have h2 := congrFun h1 ⟨0, hm⟩
    simp at h2
  have hle1 := hC a ε r hL z (fun _ : B => 1) ψ (fun _ => -t) (ss0 V) hsum ⟨v0, hv0⟩
  have hle2 := (hch (bof ⟨v0, hv0⟩)).2 (ψ ⟨v0, hv0⟩) (weilDeligneOfCharacter_rho _ _)
  rw [aW_eq_aW_ss0_of_inv_eq_bot ε V hinv]
  exact hle2.trans hle1

end ArtinGaloisProofs.deepRes

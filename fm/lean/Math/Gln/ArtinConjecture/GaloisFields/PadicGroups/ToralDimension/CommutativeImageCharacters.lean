import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.RamifiedTwists
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ToralDimension.PrincipalSeriesAveraging
set_option autoImplicit false
open Matrix LocalCorrespondence LocalCorrespondence.LF Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesFixedDimension
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem nrm_zero (w : x.W) : nrm (0 : ℂ) w = 1 := by simp [LocalCorrespondence.LF.nrm]

def ev1 (U : WD x 1) : x.W →* ℂ where
  toFun w := U.ρ w 0 0
  map_one' := by simp
  map_mul' a b := by simp [Matrix.mul_apply]

theorem nil_one (W : WD x 1) : W.N = 0 := by
  obtain ⟨k, hk⟩ := W.nil
  have e : ∀ j, (W.N ^ j) 0 0 = (W.N 0 0) ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => simp [pow_succ, Matrix.mul_apply, ih]
  have h0 : W.N 0 0 = 0 := eq_zero_of_pow_eq_zero (n := k) (by rw [← e, hk]; rfl)
  ext i j
  simp [Subsingleton.elim i 0, Subsingleton.elim j 0, h0]

theorem one_mulVec (W : WD x 1) (w : x.W) : W.ρ w *ᵥ (fun _ => (1 : ℂ)) = W.ρ w 0 0 • fun _ => (1 : ℂ) := by
  funext i; fin_cases i; simp [Matrix.mulVec, dotProduct]

theorem sum_eig {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) :
    V.N = 0 ∧ ∃ b : Basis (Fin n) ℂ (Fin n → ℂ), ∀ k w, V.ρ w *ᵥ b k = (U k).ρ w 0 0 • b k := by
  obtain ⟨-, j, hj, hU⟩ := h
  let v : Fin n → Fin n → ℂ := fun k => j k *ᵥ fun _ => 1
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← hj]
    refine iSup_le fun k => ?_
    rintro _ ⟨z, rfl⟩
    have : z = z 0 • fun _ => (1 : ℂ) := by funext i; fin_cases i; simp
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let b := basisOfTopLeSpanOfCardEqFinrank v hspan (by simp)
  have hb : ∀ k, b k = v k := fun k => by simp [b, coe_basisOfTopLeSpanOfCardEqFinrank]
  refine ⟨?_, b, fun k w => ?_⟩
  · have : V.N.mulVecLin = 0 := b.ext fun k => by
      rw [hb]
      show V.N *ᵥ (j k *ᵥ _) = 0
      rw [Matrix.mulVec_mulVec, (hU k).1, nil_one]
      simp
    exact Matrix.ext_of_mulVec_single fun i => by
      simpa [Matrix.col, funext_iff] using LinearMap.congr_fun this (Pi.single i 1)
  · rw [hb]
    show V.ρ w *ᵥ (j k *ᵥ _) = _ • (j k *ᵥ _)
    rw [Matrix.mulVec_mulVec, (hU k).2 w]
    simp only [Pi.zero_apply, nrm_zero, one_smul]
    rw [← Matrix.mulVec_mulVec, one_mulVec, Matrix.mulVec_smul]

theorem open_one {ρ : x.W →* Mat n} (hs : IsOpen {w | ρ w = 1}) (μ : x.W →* ℂ) (h : ∀ w, ρ w = 1 → μ w = 1) :
    IsOpen {w | μ w = 1} := by
  let H1 : Subgroup x.W :=
    { carrier := {w | ρ w = 1}
      one_mem' := map_one ρ
      mul_mem' := fun {a b} (ha : ρ a = 1) (hb : ρ b = 1) => show ρ (a * b) = 1 by rw [map_mul, ha, hb, one_mul]
      inv_mem' := fun {a} (ha : ρ a = 1) => show ρ a⁻¹ = 1 by
        have : ρ a * ρ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        rwa [ha, one_mul] at this }
  let H2 : Subgroup x.W :=
    { carrier := {w | μ w = 1}
      one_mem' := map_one μ
      mul_mem' := fun {a b} (ha : μ a = 1) (hb : μ b = 1) => show μ (a * b) = 1 by rw [map_mul, ha, hb, one_mul]
      inv_mem' := fun {a} (ha : μ a = 1) => show μ a⁻¹ = 1 by
        have : μ a * μ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        rwa [ha, one_mul] at this }
  exact Subgroup.isOpen_mono (H₁ := H1) (H₂ := H2) (fun w hw => h w hw) hs

theorem sum_of_basis (V : WD x n) (hN : V.N = 0) (b : Basis (Fin n) ℂ (Fin n → ℂ))
    (hb : ∀ k, ∃ c : x.W → ℂ, ∀ w, V.ρ w *ᵥ b k = c w • b k) : ∃ U : Fin n → WD x 1, WD.IsSum U 0 V := by
  choose c hc using hb
  have inj : ∀ k {p q : ℂ}, p • b k = q • b k → p = q := fun k p q h => smul_left_injective ℂ (b.ne_zero k) h
  let μ : Fin n → x.W →* ℂ := fun k =>
    { toFun := c k
      map_one' := inj k (by rw [← hc, map_one, Matrix.one_mulVec, one_smul])
      map_mul' := fun p q => inj k (by
        rw [← hc, map_mul, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hc, smul_smul, mul_comm]) }
  refine ⟨fun k => ArtinGaloisProofs.l4.ofChar (μ k) (open_one V.smooth _ fun w h => inj k (p := c k w) (q := 1)
    (by rw [← hc, h, Matrix.one_mulVec, one_smul])), by simp, fun k => Matrix.of fun r _ => b k r, ?_, fun k => ⟨?_, ?_⟩⟩
  · rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine (le_iSup (fun t => LinearMap.range (Matrix.of fun r (_ : Fin 1) => b t r).mulVecLin) k) ⟨fun _ => 1, ?_⟩
    funext r; simp [Matrix.mulVec, dotProduct]
  · simp [hN, ArtinGaloisProofs.l4.ofChar]
  · intro w
    simp only [Pi.zero_apply, nrm_zero, one_smul]
    ext r q
    have h1 := congrFun (hc k w) r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    simp only [Matrix.mul_apply, Matrix.of_apply, ArtinGaloisProofs.l4.ofChar, MonoidHom.coe_comp, Function.comp_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [h1]
    simp [μ, Fin.fin_one_eq_zero, Matrix.scalar_apply, mul_comm]

theorem sum_of_comm (V : WD x n) (hN : V.N = 0) (hc : ∀ a b, V.ρ a * V.ρ b = V.ρ b * V.ρ a) :
    ∃ U : Fin n → WD x 1, WD.IsSum U 0 V := by
  let f : x.W → Module.End ℂ (Fin n → ℂ) := fun w => (V.ρ w).mulVecLin
  have hf : ∀ a b, Commute (f a) (f b) := fun a b => by
    show (V.ρ a).mulVecLin * (V.ρ b).mulVecLin = (V.ρ b).mulVecLin * (V.ρ a).mulVecLin
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hc]
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
    (fun a b _ => hf a b) (fun w => Module.End.iSup_maxGenEigenspace_eq_top _)
  let S : Set (Fin n → ℂ) := {v | v ≠ 0 ∧ ∃ c : x.W → ℂ, ∀ w, V.ρ w *ᵥ v = c w • v}
  have hS : ⊤ ≤ Submodule.span ℂ S := by
    rw [← htop]
    refine iSup_le fun c v hv => ?_
    by_cases h0 : v = 0
    · rw [h0]; exact zero_mem _
    refine Submodule.subset_span ⟨h0, c, fun w => ?_⟩
    have h := (Submodule.mem_iInf _).1 hv w
    have hss : (f w).IsFinitelySemisimple := (V.ss w).isFinitelySemisimple
    rw [hss.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at h
    exact h
  let b0 := Basis.ofSpan hS
  have hb0 : Set.range b0 ⊆ S := Basis.ofSpan_subset hS
  haveI := Module.Finite.finite_basis b0
  letI := Fintype.ofFinite ↥((linearIndepOn_empty ℂ id).extend (Set.empty_subset S))
  exact sum_of_basis V hN (b0.reindex (Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis b0, Module.finrank_fin_fun]))) fun k => by
      rw [Basis.reindex_apply]; exact (hb0 ⟨_, rfl⟩).2

end ArtinGaloisProofs.PrincipalSeriesFixedDimension

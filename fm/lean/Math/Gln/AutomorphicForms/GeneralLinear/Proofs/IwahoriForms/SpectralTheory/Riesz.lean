import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.UnramifiedPrincipalSeriesMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriRieszTheory
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms

variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem riesz (b : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (hb : ∀ y, b y y = 0 → y = 0) (l : E →ₗ[ℂ] ℂ) : ∃ ξ, ∀ y, l y = b y ξ := by
  set B := Module.finBasis ℂ E with hB
  set Gm : Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ := fun i j => b (B i) (B j) with hG
  have hval : ∀ (w : Fin (Module.finrank ℂ E) → ℂ) i, b (B i) (∑ j, conj (w j) • B j) = (Gm.mulVec w) i := by
    intro w i
    rw [map_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smulₛₗ, Complex.conj_conj, smul_eq_mul, mul_comm]
  have hinj : Function.Injective Gm.mulVec := by
    intro w w' hww
    have h0 : Gm.mulVec (w - w') = 0 := by rw [Matrix.mulVec_sub, hww, sub_self]
    set ξ := ∑ j, conj ((w - w') j) • B j with hξ
    have h1 : b.flip ξ = 0 := B.ext fun i => by
      rw [LinearMap.flip_apply, hval, h0]; rfl
    have h2 : ξ = 0 := hb ξ (by have := LinearMap.congr_fun h1 ξ; simpa using this)
    have h3 := (Fintype.linearIndependent_iff.mp B.linearIndependent) (fun j => conj ((w - w') j)) h2
    funext j
    have h4 := h3 j
    rw [map_eq_zero, Pi.sub_apply, sub_eq_zero] at h4
    exact h4
  have hsurj : Function.Surjective Gm.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨w, hw⟩ := hsurj fun i => l (B i)
  refine ⟨∑ j, conj (w j) • B j, fun y => ?_⟩
  have h5 : l = b.flip (∑ j, conj (w j) • B j) := B.ext fun i => by
    rw [LinearMap.flip_apply, hval, hw]
  rw [h5, LinearMap.flip_apply]

theorem pow_eval (T : Module.End ℂ E) (x : E) (c a : ℂ) (hx : T x = c • x) : ∀ (K : ℕ) (l : Module.Dual ℂ E), (((T.dualMap - a • (1 : Module.End ℂ (Module.Dual ℂ E))) ^ K) l) x = (c - a) ^ K * l x := by
  intro K
  induction K with
  | zero => intro l; simp
  | succ K ih =>
    intro l
    rw [pow_succ, Module.End.mul_apply, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.dualMap_apply, hx, map_smul, smul_eq_mul]
    ring

theorem main : GeneralLinearForms.LocalZetaFunction.CommutingJointEigenvector → JointEigenvalueAnisotropicForm := by
  intro hjev E _ _ _ b ι T c x hb hcomm hx0 hx
  set S : ι → Module.End ℂ (Module.Dual ℂ E) := fun i => (T i).dualMap with hS
  have hSc : ∀ i j, Commute (S i) (S j) := by
    intro i j
    ext l y
    have := LinearMap.congr_fun (hcomm j i).eq y
    simp only [hS, Module.End.mul_apply, LinearMap.dualMap_apply] at this ⊢
    rw [this]
  have hsup := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute S (fun i j _ => hSc i j) (fun i => Module.End.iSup_maxGenEigenspace_eq_top (S i))
  set U : Submodule ℂ (Module.Dual ℂ E) := ⨅ i, (S i).maxGenEigenspace (c i) with hU
  have hUne : U ≠ ⊥ := by
    intro hbot
    apply hx0
    rw [← Module.forall_dual_apply_eq_zero_iff ℂ x]
    intro l
    have hl : l ∈ ⨆ χ : ι → ℂ, ⨅ i, (S i).maxGenEigenspace (χ i) := by rw [hsup]; exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun l => l x = 0) hl (fun χ l hl => ?_) (by simp) (fun l l' h1 h2 => by simp [h1, h2])
    by_cases hχ : χ = c
    · subst hχ
      have : l ∈ U := hl
      rw [hbot, Submodule.mem_bot] at this
      rw [this]; rfl
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hχ
      obtain ⟨K, hK⟩ := (Module.End.mem_maxGenEigenspace (S i) (χ i) l).mp ((Submodule.mem_iInf _).mp hl i)
      have h1 := pow_eval (T i) x (c i) (χ i) (hx i) K l
      rw [hK] at h1
      have h2 : (c i - χ i) ^ K ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hi))
      exact (mul_eq_zero.mp h1.symm).resolve_left h2
  have hmaps : ∀ j, ∀ l ∈ U, S j l ∈ U := fun j l hl => (Submodule.mem_iInf _).mpr fun i =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (hSc i j) (c i) ((Submodule.mem_iInf _).mp hl i)
  haveI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hUne
  obtain ⟨l0, hl0, d, hd⟩ := hjev U ι (fun j => (S j).restrict (hmaps j)) (fun i j => by
    ext l y
    have := LinearMap.congr_fun (LinearMap.congr_fun (hSc i j).eq (l : Module.Dual ℂ E)) y
    simpa [Module.End.mul_apply, LinearMap.restrict_apply] using this)
  have hd' : ∀ j, S j (l0 : Module.Dual ℂ E) = d j • (l0 : Module.Dual ℂ E) := fun j => by
    have := congrArg Subtype.val (hd j)
    simpa [LinearMap.restrict_apply] using this
  have hl0' : (l0 : Module.Dual ℂ E) ≠ 0 := fun h => hl0 (Subtype.ext h)
  have hdc : ∀ j, d j = c j := by
    intro j
    obtain ⟨K, hK⟩ := (Module.End.mem_maxGenEigenspace (S j) (c j) _).mp ((Submodule.mem_iInf _).mp l0.2 j)
    have h1 : ∀ K : ℕ, ((S j - c j • (1 : Module.End ℂ (Module.Dual ℂ E))) ^ K) (l0 : Module.Dual ℂ E) = (d j - c j) ^ K • (l0 : Module.Dual ℂ E) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hd' j]
        rw [← sub_smul, smul_smul, pow_succ]
    rw [h1] at hK
    have h2 := (smul_eq_zero.mp hK).resolve_right hl0'
    exact sub_eq_zero.mp (pow_eq_zero_iff (fun h => by subst h; simp at h2) |>.mp h2)
  obtain ⟨ξ, hξ⟩ := riesz b hb (l0 : Module.Dual ℂ E)
  refine ⟨ξ, fun h0 => hl0' (LinearMap.ext fun y => by rw [hξ y, h0, map_zero]; rfl), fun i y => ?_⟩
  rw [← hξ, ← hξ]
  have := LinearMap.congr_fun (hd' i) y
  rw [hdc i] at this
  simpa [hS] using this

end GeneralLinearForms.Proofs₂.IwahoriRieszTheory

import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.DominantDiagonalOperators
set_option autoImplicit false
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_LineEig
open ThetaMeasures

theorem common_eigen {V ι : Type} [AddCommGroup V] [Module ℂ V] (H : Submodule ℂ V) [FiniteDimensional ℂ H]
    (hH : H ≠ ⊥) (f : ι → Module.End ℂ V) (hf : ∀ i, ∀ x ∈ H, f i x ∈ H)
    (hc : ∀ i k, ∀ x ∈ H, f i (f k x) = f k (f i x)) :
    ∃ y ∈ H, y ≠ 0 ∧ ∀ i, ∃ c : ℂ, f i y = c • y := by
  let Q : ℕ → Prop := fun n => ∃ W : Submodule ℂ V, W ≤ H ∧ W ≠ ⊥ ∧ (∀ i, ∀ x ∈ W, f i x ∈ W) ∧
    Module.finrank ℂ W = n
  have hQ : ∃ n, Q n := ⟨_, H, le_rfl, hH, hf, rfl⟩
  obtain ⟨W, hWH, hW0, hWf, hWn⟩ := Nat.find_spec hQ
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWH
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW0
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  refine ⟨y, hWH hy, hy0, fun i => ?_⟩
  obtain ⟨c, hcv⟩ := Module.End.exists_eigenvalue ((f i).restrict (hWf i))
  obtain ⟨⟨z, hz⟩, hzv⟩ := hcv.exists_hasEigenvector
  let W' : Submodule ℂ V := W ⊓ Module.End.eigenspace (f i) c
  have hzW' : z ∈ W' := ⟨hz, Module.End.mem_eigenspace_iff.2 (by
    simpa using congrArg Subtype.val hzv.apply_eq_smul)⟩
  have hW'0 : W' ≠ ⊥ := fun e => hzv.2 (Subtype.ext ((Submodule.mem_bot ℂ).1 (e ▸ hzW' : z ∈ (⊥ : Submodule ℂ V))))
  have hmin : Module.finrank ℂ W ≤ Module.finrank ℂ W' := by
    rw [hWn]
    refine Nat.find_le ⟨W', inf_le_left.trans hWH, hW'0, fun k x hx => ?_, rfl⟩
    refine ⟨hWf k x hx.1, Module.End.mem_eigenspace_iff.2 ?_⟩
    rw [hc i k x (hWH hx.1), Module.End.mem_eigenspace_iff.1 hx.2, map_smul]
  have e : W' = W := Submodule.eq_of_le_of_finrank_le inf_le_left hmin
  exact ⟨c, Module.End.mem_eigenspace_iff.1 (e.symm ▸ hy : y ∈ W').2⟩

theorem gen_stable {V : Type} [AddCommGroup V] [Module ℂ V] {M : Submodule ℂ V} {T f : Module.End ℂ V}
    (hT : ∀ x ∈ M, T x ∈ M) (hc : ∀ x ∈ M, T (f x) = f (T x)) {μ : ℂ} {y : V} (hy : y ∈ M)
    (h : y ∈ T.maxGenEigenspace μ) : f y ∈ T.maxGenEigenspace μ := by
  rw [Module.End.mem_maxGenEigenspace] at h ⊢
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have key : ∀ k, ∀ x ∈ M, ((T - μ • (1 : Module.End ℂ V)) ^ k) (f x) = f (((T - μ • (1 : Module.End ℂ V)) ^ k) x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      have hx' : (T - μ • (1 : Module.End ℂ V)) x ∈ M := M.sub_mem (hT x hx) (M.smul_mem μ hx)
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih _ hx']
      congr 1
      simp [hc x hx, map_sub, map_smul]
  rw [key k y hy, hk, map_zero]

theorem eig_eq {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {μ c : ℂ} {y : V} (hy0 : y ≠ 0)
    (hT : T y = c • y) (h : y ∈ T.maxGenEigenspace μ) : c = μ := by
  rw [Module.End.mem_maxGenEigenspace] at h
  obtain ⟨k, hk⟩ := h
  have key : ((T - μ • (1 : Module.End ℂ V)) ^ k) y = (c - μ) ^ k • y := by
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        hT, ← sub_smul, map_smul, ih, smul_smul, pow_succ']
  rw [key, smul_eq_zero] at hk
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero (hk.resolve_right hy0))

end ArtinAllFieldsLemmas.JO3_d11_LineEig

open ArtinAllFieldsLemmas.JO3_d11_LineEig in
theorem ThetaMeasures.lineEig_holds : ThetaMeasures.LineEig := by
  unfold ThetaMeasures.LineEig
  intro E _ N P r V _ _ π v x hyp hHP
  have := hyp.fin
  have : FiniteDimensional ℂ (OrdinaryGeneralisedEigenspace π r x) := Submodule.finiteDimensional_of_le inf_le_left
  have hmem : ∀ {y}, y ∈ OrdinaryGeneralisedEigenspace π r x ↔ y ∈ levelInvariants π (PrincipalCongruenceProduct N P r) ∧ ∀ e, IsDominantAtPlaces e →
      y ∈ Module.End.maxGenEigenspace (hk π (PrincipalCongruenceProduct N P r) (tP N P e)) (xiP x e) := by
    intro y
    simp [OrdinaryGeneralisedEigenspace, Submodule.mem_iInf]
  obtain ⟨y, hy, hy0, hc⟩ := common_eigen (OrdinaryGeneralisedEigenspace π r x) hHP
    (fun g : {g : LocalGLProduct₂ E N P // IsDominantDiagonal₅ g} => hk π (PrincipalCongruenceProduct N P r) g.1)
    (fun g y hy => by
      rw [hmem] at hy ⊢
      exact ⟨hk_mem hy.1, fun e he => gen_stable (M := levelInvariants π (PrincipalCongruenceProduct N P r)) (fun m hm => hk_mem hm)
        (fun m hm => doubleCosetOp_comm_of_dominant (dm_tP_of_domP he) g.2 hm) hy.1 (hy.2 e he)⟩)
    (fun g k y hy => doubleCosetOp_comm_of_dominant g.2 k.2 (hmem.1 hy).1)
  refine ⟨y, hy, (hmem.1 hy).1, hy0, fun e he => ?_, fun d hd => ?_⟩
  · obtain ⟨c, h⟩ := hc ⟨tP N P e, dm_tP_of_domP he⟩
    rw [h, eig_eq hy0 h ((hmem.1 hy).2 e he)]
  · obtain ⟨c, h⟩ := hc ⟨d, dominant_of_mem_integralTorus hd⟩
    exact ⟨c, (doubleCosetOperator_of_normalises (J := PrincipalCongruenceProduct N P r) (π := π) (integralTorus_normalises_congruence hd) (hmem.1 hy).1).symm.trans h⟩

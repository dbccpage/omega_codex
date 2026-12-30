import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.Intertwining
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData
open PadicSections.G.MinpolyKernelDimension

variable {F L : Type} [Field F] [Field L] [Algebra F L] (D : D2 F L)

theorem D2.clause3b (ψ : D.W →ₗ[F] D.W') (Ψ : Matrix (Fin D.w') (Fin D.w) F) (hψ : ψ ≠ 0)
    (hΨ : ∀ v, (ψ v).1 = Ψ *ᵥ v.1) (h2 : ∀ j, ψ ∘ₗ D.g (some j) = D.g' (some j) ∘ₗ ψ)
    (v : Fin D.w → L) (hv : D.OperatorMatrixOverL *ᵥ v = D.θ • v) (h0 : D.IntertwinerOverL Ψ *ᵥ v = 0) : v = 0 := by
  by_contra hv0
  have hvE : v ∈ D.E := by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hv
  set S : Submodule L (Fin D.w → L) := D.E ⊓ LinearMap.ker (Matrix.toLin' (D.IntertwinerOverL Ψ))
  have hSE : S ≤ D.E := inf_le_left
  have hst : ∀ p, ∀ x ∈ S, D.evL p *ᵥ x ∈ S := by
    intro p x hx
    obtain ⟨hxE, hxK⟩ := Submodule.mem_inf.mp hx
    obtain ⟨h1', h2'⟩ := D.mulVec_mem_and_intertwines ψ Ψ hΨ h2 p x hxE
    refine Submodule.mem_inf.mpr ⟨h1', ?_⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hxK ⊢
    rw [h2', hxK, Matrix.mulVec_zero]
  have hS0 : S ≠ ⊥ := by
    intro h
    have : v ∈ S := Submodule.mem_inf.mpr ⟨hvE, by rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact h0⟩
    rw [h] at this
    exact hv0 ((Submodule.mem_bot L).mp this)
  have hES := D.irr S hSE hst hS0
  have hk : ∀ k, D.IntertwinerOverK Ψ *ᵥ (D.bK k).1 = 0 := by
    intro k
    have := (Submodule.mem_inf.mp (hES (D.e_mem k))).2
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, D.intertwinerOverL_mulVec_embed Ψ] at this
    apply em_inj
    rw [this, em_zero]
  have hall : ∀ u : D.EigenspaceOverK, D.IntertwinerOverK Ψ *ᵥ u.1 = 0 := by
    intro u
    have h := congrArg Subtype.val (D.bK.sum_repr u)
    rw [Fin.sum_univ_two] at h
    simp only [Submodule.coe_add, Submodule.coe_smul] at h
    rw [← h, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hk, hk, smul_zero, smul_zero,
      add_zero]
  apply hψ
  refine LinearMap.ext fun w => ?_
  obtain ⟨u, rfl⟩ := D.EigenspaceEquivSubspace.surjective w
  apply Subtype.ext
  rw [hΨ, D.Le_apply, D.Lm_apply, ← lv_map_mulVec, hall u, map_zero, LinearMap.zero_apply, Submodule.coe_zero]

theorem D2.clause3a (ψ : D.W →ₗ[F] D.W') (Ψ : Matrix (Fin D.w') (Fin D.w) F)
    (hΨ : ∀ v, (ψ v).1 = Ψ *ᵥ v.1) (h1 : D.N • (ψ ∘ₗ D.g none) = D.g' none ∘ₗ ψ)
    (h2 : ∀ j, ψ ∘ₗ D.g (some j) = D.g' (some j) ∘ₗ ψ) :
    ∃ c : Fin D.nB → L, D.IntertwinerOverL Ψ * D.A = ∑ n, c n • D.B n := by
  have hf : ∀ k, ∃ f, D.A *ᵥ f = D.e k := fun k => D.A_surj _ (D.e_mem k)
  choose f hf using hf
  have unit : ∀ i j : Fin 2, ∃ p, (∀ k, D.evL p *ᵥ D.e k = if j = k then D.e i else 0) ∧
      (∀ k, D.evR p *ᵥ f k = if j = k then f i else 0) := by
    intro i j
    obtain ⟨p, hp⟩ := D.exists_evL_mulVec_em_bK i j
    refine ⟨p, hp, fun k => ?_⟩
    apply sub_eq_zero.mp
    apply D.A_inj
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← D.evalOverL_mul_eq_mul_evalRankTwo, ← Matrix.mulVec_mulVec, hf, hp k]
    split_ifs <;> simp [hf]
  have hli : LinearIndependent L f := by
    apply LinearIndependent.of_comp (Matrix.toLin' D.A)
    have : (Matrix.toLin' D.A) ∘ f = fun k => em (D.bK k).1 := by
      funext k
      rw [Function.comp_apply, Matrix.toLin'_apply, hf]
    rw [this]
    exact D.linearIndependent_em_bK
  set bf := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbf : ∀ k, bf k = f k := fun k => by simp [bf]
  have hE' := D.intertwinerOverL_mulVec_mem_eigenspace ψ Ψ hΨ h1 (D.e 0) (D.e_mem 0)
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hE'
  obtain ⟨c0, hc0⟩ := D.Bsp _ hE'
  set α : Fin D.nB → L := fun n => bf.repr (c0 n) 0
  have hcomp : ∀ (i : Fin 2) (p : D.Fr), (∀ k, D.evR p *ᵥ f k = if 0 = k then f i else 0) →
      ∀ n, D.evR p *ᵥ c0 n = α n • f i := by
    intro i p hp n
    have h := bf.sum_repr (c0 n)
    rw [Fin.sum_univ_two, hbf, hbf] at h
    rw [← h, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hp 0, hp 1]
    simp [α]
  have hY : ∀ i, (D.IntertwinerOverL Ψ * D.A) *ᵥ f i = (∑ n, α n • D.B n) *ᵥ f i := by
    intro i
    obtain ⟨p, hpe, hpf⟩ := unit i 0
    have he : D.e i = D.evL p *ᵥ D.e 0 := by rw [hpe 0, if_pos rfl]
    rw [← Matrix.mulVec_mulVec, hf, he, (D.mulVec_mem_and_intertwines ψ Ψ hΨ h2 p (D.e 0) (D.e_mem 0)).2, hc0,
      Matrix.mulVec_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Matrix.mulVec_mulVec, D.evL'_B, ← Matrix.mulVec_mulVec, hcomp i p hpf n, Matrix.mulVec_smul,
      Matrix.smul_mulVec]
  refine ⟨α, Matrix.toLin'.injective (bf.ext fun k => ?_)⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hbf, hY]

end PadicSections.G.EigenspaceIntertwinerData

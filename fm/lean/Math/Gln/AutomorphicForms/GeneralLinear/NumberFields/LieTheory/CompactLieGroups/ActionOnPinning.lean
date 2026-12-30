import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.WeightLemmas

open Matrix Function Complex Module Topology
open GaussianFoundations.Lie (IsLie Exp Ad diff dmap)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.ActP
attribute [local instance 100] LieRing.ofAssociativeRing
open McMullenTheorem₂ GaussianFoundations.Lie
variable {G : Cpt} [IsLie G] {d r l : ℕ} {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G} {H : RealCoordinateSpace₂ r} {g : G}

theorem Ad_inj (g : G) : Injective (Ad g : CompactLieAlgebra G → CompactLieAlgebra G) := fun X Y e => by rw [← Ad_inv_Ad g X, e, Ad_inv_Ad]

theorem exists_beta (i : Injective j) (h : ∀ Z, Ad g (j Z) ∈ Set.range j) : ∃ β : RealCoordinateSpace₂ r ≃ₗ[ℝ] RealCoordinateSpace₂ r, ∀ Z, Ad g (j Z) = j (β Z) := by
  choose b e using h
  let f : RealCoordinateSpace₂ r →ₗ[ℝ] RealCoordinateSpace₂ r := ⟨⟨b, fun x y => i (by simp [e])⟩, fun t x => i (by simp [e])⟩
  exact ⟨.ofInjectiveEndo f fun x y q => i (Ad_inj g (by rw [← e, ← e]; exact congrArg j q)), fun Z => (e Z).symm⟩

theorem keeps (h19 : St_roots) (R : Reg j H) (h : Ad g (j H) = j H) (Z) : Ad g (j Z) ∈ Set.range j :=
  (((h19 G).2.2 r j R.1).2 H).1 R _ (by rw [← h, ← Ad_lie, R.1.lie, map_zero])

variable {β : RealCoordinateSpace₂ r ≃ₗ[ℝ] RealCoordinateSpace₂ r}
theorem beta_inv (b : ∀ Z, Ad g (j Z) = j (β Z)) (Z) : Ad g⁻¹ (j Z) = j (β.symm Z) := by
  rw [← Ad_inv_Ad g (j (β.symm Z)), b, β.apply_symm_apply]

theorem root_Ad (b : ∀ Z, Ad g (j Z) = j (β Z)) {c X Y} (h : Root j c X Y) : Root j (c ∘ₗ β.symm.toLinearMap) (Ad g X) (Ad g Y) := fun Z => by
  obtain ⟨Z, rfl⟩ := β.surjective Z
  simp [← b, ← Ad_lie, h Z]

theorem roots_Ad (b : ∀ Z, Ad g (j Z) = j (β Z)) {c} (h : c ∈ Roots j) : c ∘ₗ β.symm.toLinearMap ∈ Roots j := by
  obtain ⟨n, X, Y, x, q⟩ := h
  refine ⟨fun e => n (LinearMap.ext fun Z => ?_), _, _, fun e => x (Ad_inj g (by simpa using e)), root_Ad b q⟩
  simpa using LinearMap.congr_fun e (β Z)

theorem X_ne (P : Pin j H) (i) : P.X i ≠ 0 := fun e => by
  have := (P.cross i i).2
  rw [e, ite_eq_left rfl, zero_lie, lie_zero, sub_zero, ← map_zero j] at this
  simpa [← P.reg.1.1 this] using (P.pos i).2

theorem a_mem (P : Pin j H) (i) : P.a i ∈ Roots j := ⟨fun e => by simpa [e] using (P.pos i).1, _, _, X_ne P i, P.root i⟩

theorem solve {a : Fin l → RealWeightSpace r} (h : LinearIndependent ℝ a) (θ : Fin l → ℝ) : ∃ Z, ∀ i, a i Z = θ i := by
  obtain ⟨f, e⟩ := LinearMap.exists_extend ((Basis.span h).constr ℝ θ)
  obtain ⟨Z, rfl⟩ := (evalEquiv ℝ (RealCoordinateSpace₂ r)).surjective f
  refine ⟨Z, fun i => ?_⟩
  have := LinearMap.congr_fun e (Basis.span h i)
  rw [Basis.constr_basis] at this
  simpa [Basis.span_apply] using this

theorem split (i : Injective j) (b : ∀ Z, Ad g (j Z) = j (β Z)) (Z) : ∃ Z₁ Z₂, β Z₂ = Z₂ ∧ Z = Z₂ + Z₁ - β.symm Z₁ := by
  let N : RealCoordinateSpace₂ r →ₗ[ℝ] RealCoordinateSpace₂ r := .id - β.symm.toLinearMap
  have k : ∀ x ∈ N.ker, β x = x := fun x m => by
    have : x = β.symm x := sub_eq_zero.1 m
    exact (β.eq_symm_apply.1 this)
  have : N.range ⊔ N.ker = ⊤ := Submodule.eq_top_of_disjoint _ _ N.finrank_range_add_finrank_ker.ge (Submodule.disjoint_def.2 (by
    rintro x ⟨y, e⟩ m
    have e : x = y - β.symm y := e.symm
    refine i (by
      rw [map_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
      nth_rw 2 [e]
      rw [map_sub, inner_sub_right, ← inner_Ad g (j x) (j (β.symm y)), b, b, k x m, β.apply_symm_apply, sub_self])))
  obtain ⟨_, ⟨y, rfl⟩, x, m, e⟩ := Submodule.mem_sup.1 (this ▸ Submodule.mem_top (x := Z))
  exact ⟨y, x, k x m, by rw [← e]; simp [N]; abel⟩

theorem mulVec_mem_weightSpace_comp_symm (b : ∀ Z, Ad g (j Z) = j (β Z)) (ρ : Rep G d) {μ v} (h : v ∈ sp (HermitianGenerator ρ ∘ j) μ) : (ρ g).1 *ᵥ v ∈ sp (HermitianGenerator ρ ∘ j) (μ ∘ₗ β.symm.toLinearMap) := by
  rw [mem_weightSpace_iff_mulVec] at h ⊢
  intro Z
  obtain ⟨Z, rfl⟩ := β.surjective Z
  have := h Z
  simp only [Function.comp_apply] at this
  simp only [Function.comp_apply, ← b, Hm_Ad_eq_conj, mulVec_mulVec]
  rw [mul_assoc, ← val_mul, inv_mul_cancel, val_one, mul_one, ← mulVec_mulVec, this, mulVec_smul]; simp

omit [IsLie G] in
theorem vec_ne (ρ : Rep G d) (g : G) {v : Fin d → ℂ} (h : v ≠ 0) : (ρ g).1 *ᵥ v ≠ 0 := fun e => h (by
  rw [← one_mulVec v, ← val_one ρ, ← inv_mul_cancel g, val_mul, ← mulVec_mulVec, e, mulVec_zero])

theorem gen_cone (h14 : St_wt) (h17 : St_words) {T : RealCoordinateSpace₂ r → Mat d} {a : Fin l → RealWeightSpace r} {h e μ v} (L : Ladder T a h e) (hv : High T e μ v) {x ν} (m : x ∈ gen e v)
    (s : x ∈ sp T ν) (n : x ≠ 0) : μ - ν ∈ cone a := by
  by_contra c
  refine n (Submodule.disjoint_def.1 (((h14 r).2 d T L.1).1.submodule_iSupIndep ν) x s (Submodule.span_le.2 ?_ m))
  rintro _ ⟨w, rfl⟩
  refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (fun q => c ?_) ((h17 _ _ _ _ _ _ _ _ _ L hv).1 w))
  rw [← q, sub_sub_cancel]
  exact list_sum_mem fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy; exact AddSubmonoid.subset_closure ⟨i, rfl⟩

end GeneralLinearForms.Unique.ActP

namespace GeneralLinearForms.Unique
open McMullenTheorem₂ ActP GaussianFoundations.Lie
theorem s_act (h14 : St_wt) (h16 : St_indep) (h17 : St_words) (h19 : St_roots) (h21 : St_top) (h23 : SatoTateAuxiliaryProperty) (h24 : St_inner) : St_act := by
  intro G _ r j H P g h
  obtain ⟨β, b⟩ := exists_beta P.reg.1.1 (keeps h19 P.reg h)
  have bH : β H = H := P.reg.1.1 (by rw [← b, h])
  have bH' : β.symm H = H := β.symm_apply_eq.2 bH.symm
  refine ⟨fun m => ?_, ?_⟩
  · have : ∀ Z, β Z = Z := fun Z => by
      by_contra n
      obtain ⟨d, ρ, μ, v, hv, q⟩ := (h23 G r j H P).1 _ (sub_ne_zero.2 n)
      have t := h21 G r j H P d ρ
      have := gen_cone h14 h17 t.1 hv ((t.2.2 μ v hv).1 g m v (Submodule.subset_span ⟨[], by simp [word]⟩)) (mulVec_mem_weightSpace_comp_symm b ρ hv.2.1) (vec_ne ρ g hv.1)
      rcases cone_eval (fun i => (P.pos i).1) this with e | e
      · exact q (by simpa using LinearMap.congr_fun e (β Z))
      · simp [bH'] at e
    obtain ⟨Z, e⟩ := (h24.1 G r j H P).2 ⟨(Ad g).toLinearMap, Ad_lie g _ _⟩ fun Z => (b Z).trans (by rw [this])
    exact ⟨Z, ContinuousLinearMap.ext e⟩
  obtain ⟨σ, a⟩ := h16.2 r _ _ (β.symm.dualMap ∘ P.a) P.a (P.indep.map' β.symm.dualMap.toLinearMap (LinearEquiv.ker _)) P.indep (le_antisymm
    (AddSubmonoid.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact P.mem _ (roots_Ad b (a_mem P i)) (by simpa [bH'] using (P.pos i).1)))
    (AddSubmonoid.closure_le.2 (by
      rintro _ ⟨i, rfl⟩
      have := P.mem _ (roots_Ad (beta_inv b) (a_mem P i)) (by simpa [bH] using (P.pos i).1)
      have := AddSubmonoid.mem_map_of_mem β.symm.dualMap this
      rw [cone, AddMonoidHom.map_mclosure, ← Set.range_comp] at this
      rwa [show β.symm.dualMap (P.a i ∘ₗ β.symm.symm.toLinearMap) = P.a i from LinearMap.ext fun Z => by simp] at this)))
  have a' : ∀ i Z, P.a (σ i) (β Z) = P.a i Z := fun i Z => by simpa using LinearMap.congr_fun (congrFun a i) (β Z)
  refine ⟨β, σ, b, a', fun d ρ i => ?_, split P.reg.1.1 b, fun θ e => ?_⟩
  · obtain ⟨p, q, x, y⟩ := P.line (σ i) _ _ ((show P.a i ∘ₗ β.symm.toLinearMap = P.a (σ i) from (congrFun a i).symm) ▸ root_Ad b (P.root i))
    refine ⟨p + q * I, fun e => X_ne P i (Ad_inj g ?_), ?_⟩
    · have e1 : p = 0 := by simpa using congrArg re e
      have e2 : q = 0 := by simpa using congrArg im e
      simp [x, e1, e2]
    have : (ρ g).1 * P.e ρ i * (ρ g⁻¹).1 = ((p : ℂ) + q * I) • P.e ρ (σ i) := by
      rw [Pin.e, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← Hm_Ad_eq_conj, ← Hm_Ad_eq_conj, x, y, Pin.e]
      simp only [hermitianGenerator_add, Hm_map_sub, hermitianGenerator_smul, ← Complex.coe_smul]
      match_scalars
      · ring
      · linear_combination (q : ℂ) * I_mul_I
    rw [← smul_mul_assoc, ← this, mul_assoc, ← val_mul, inv_mul_cancel, val_one, mul_one]
  · obtain ⟨Z, z⟩ := solve P.indep θ
    obtain ⟨Z₁, Z₂, f, rfl⟩ := split P.reg.1.1 b Z
    refine ⟨Z₂, f, fun i => sub_eq_zero.1 ?_⟩
    let u i := P.a i Z₂ - θ i
    have u1 : ∀ i, u (σ i) = u i := fun i => by simp only [u]; rw [← a' i, f, ← congrFun e i]; rfl
    have u2 : ∀ i, u i = P.a (σ i) Z₁ - P.a i Z₁ := fun i => by
      simp only [u]; rw [← z, map_sub, map_add, ← a' i (β.symm Z₁), β.apply_symm_apply]; ring
    have : ∑ i, u i * u i = 0 := calc
      _ = ∑ i, u (σ i) * P.a (σ i) Z₁ - ∑ i, u i * P.a i Z₁ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [u1, ← mul_sub, ← u2]
      _ = 0 := sub_eq_zero.2 (σ.sum_comp fun i => u i * P.a i Z₁)
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).1 this i (Finset.mem_univ i))
end GeneralLinearForms.Unique

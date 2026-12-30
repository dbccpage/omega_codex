import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.GeneralisedEigenspaces
set_option autoImplicit false
open Module
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceTensorSums
variable {W : Type*} [Fintype W] [DecidableEq W] {V : W → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]

omit [Fintype W] in
theorem factorEnd_mul (w : W) (A B : End ℂ (V w)) : upd w (A * B) = upd w A * upd w B := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp [factorEnd_tprod, Module.End.mul_apply]

omit [Fintype W] in
theorem factorEnd_add (w : W) (A B : End ℂ (V w)) : upd w (A + B) = upd w A + upd w B := PiTensorProduct.map_update_add _ _ _ _

omit [Fintype W] in
theorem factorEnd_smul (w : W) (r : ℂ) (A : End ℂ (V w)) : upd w (r • A) = r • upd w A := PiTensorProduct.map_update_smul _ _ _ _

omit [Fintype W] in
theorem factorEnd_one (w : W) : upd w (1 : End ℂ (V w)) = 1 := by
  simp [upd, Module.End.one_eq_id, Function.update_eq_self, PiTensorProduct.map_id]

omit [Fintype W] in
theorem factorEnd_sub (w : W) (A B : End ℂ (V w)) : upd w (A - B) = upd w A - upd w B := by
  rw [eq_sub_iff_add_eq, ← factorEnd_add, sub_add_cancel]

theorem tensor_ker [∀ w, FiniteDimensional ℂ (V w)] (K : W → Type*) (L : ∀ w, K w → End ℂ (V w))
    (X : ∀ w, Submodule ℂ (V w)) (hX : ∀ w v, v ∈ X w ↔ ∀ k, L w k v = 0) :
    finrank ℂ ↥(⨅ w, ⨅ k, LinearMap.ker (upd w (L w k))) = ∏ w, finrank ℂ (X w) := by
  classical
  choose p hp using fun w => Submodule.exists_isCompl (X w)
  let π : ∀ w, V w →ₗ[ℂ] X w := fun w => (X w).projectionOnto (p w) (hp w)
  let i : ∀ w, X w →ₗ[ℂ] V w := fun w => (X w).subtype
  have hid : (PiTensorProduct.map π).comp (PiTensorProduct.map i) = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    have h : (fun w => (π w).comp (i w)) = fun w => LinearMap.id :=
      funext fun w => LinearMap.ext fun x => Submodule.projectionOnto_apply_left (hp w) x
    rw [h, PiTensorProduct.map_id]
  have hinj : Function.Injective (PiTensorProduct.map i) :=
    Function.LeftInverse.injective (g := PiTensorProduct.map π) fun z => LinearMap.congr_fun hid z
  suffices h : (⨅ w, ⨅ k, LinearMap.ker (upd w (L w k))) = LinearMap.range (PiTensorProduct.map i) by
    rw [h, LinearMap.finrank_range_of_inj hinj,
      finrank_eq_card_basis (Basis.piTensorProduct fun w => finBasis ℂ (X w))]
    simp [Fintype.card_pi]
  refine le_antisymm (fun y hy => ?_) ?_
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hy
    have h1 : ∀ w, upd w ((i w).comp (π w) : End ℂ (V w)) y = y := by
      intro w
      let S : Submodule ℂ (End ℂ (V w)) := Submodule.span ℂ (Set.range (L w))
      have hS : ∀ A ∈ S, upd w A y = 0 := by
        intro A hA
        induction hA using Submodule.span_induction with
        | mem A hA => obtain ⟨k, rfl⟩ := hA; exact hy w k
        | zero => rw [show upd w (0 : End ℂ (V w)) = 0 from by simpa using factorEnd_smul w 0 (0 : End ℂ (V w))]; rfl
        | add A B _ _ ha hb => rw [factorEnd_add, LinearMap.add_apply, ha, hb, add_zero]
        | smul r A _ ha => rw [factorEnd_smul, LinearMap.smul_apply, ha, smul_zero]
      let b := finBasis ℂ S
      let q : V w →ₗ[ℂ] (Fin (finrank ℂ S) → V w) := LinearMap.pi fun j => (b j : End ℂ (V w))
      let r : End ℂ (V w) := 1 - (i w).comp (π w)
      have hker : LinearMap.ker q ≤ LinearMap.ker r := by
        intro v hv
        have hz : ∀ A ∈ S, A v = 0 := by
          intro A hA
          have e := congrArg Subtype.val (b.sum_repr ⟨A, hA⟩)
          rw [Submodule.coe_sum] at e
          change _ = A at e
          rw [← e, LinearMap.sum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          have := congrFun (LinearMap.mem_ker.1 hv) j
          simp only [q, LinearMap.pi_apply, Pi.zero_apply] at this
          simp [this]
        have hvX : v ∈ X w := (hX w v).2 fun k => hz _ (Submodule.subset_span ⟨k, rfl⟩)
        have := Submodule.projectionOnto_apply_left (hp w) ⟨v, hvX⟩
        simp [r, i, π, this]
      obtain ⟨g, hg⟩ := LinearMap.exists_extend
        (((LinearMap.ker q).liftQ r hker).comp q.quotKerEquivRange.symm.toLinearMap)
      have hgq : g.comp q = r := by
        refine LinearMap.ext fun v => ?_
        have := LinearMap.congr_fun hg ⟨q v, LinearMap.mem_range_self q v⟩
        simpa [LinearMap.quotKerEquivRange_symm_apply_image] using this
      have hr : r = ∑ j, (g.comp (LinearMap.single ℂ (fun _ => V w) j) : End ℂ (V w)) * (b j : End ℂ (V w)) := by
        refine LinearMap.ext fun v => ?_
        rw [← hgq, LinearMap.sum_apply, LinearMap.comp_apply]
        conv_lhs => rw [← Finset.univ_sum_single (q v)]
        rw [map_sum]
        rfl
      have h0 : upd w r y = 0 := by
        rw [hr, show upd w _ = (AddMonoidHom.mk' (upd w) (factorEnd_add w)) _ from rfl, map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [AddMonoidHom.mk'_apply, factorEnd_mul, Module.End.mul_apply, hS _ (b j).2, map_zero]
      simp only [r, factorEnd_sub, factorEnd_one, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h0
      exact h0.symm
    have h2 : ∀ s : Finset W,
        PiTensorProduct.map (fun w => if w ∈ s then (i w).comp (π w) else LinearMap.id) y = y := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [PiTensorProduct.map_id]
      | insert a s ha ih =>
        conv_rhs => rw [← h1 a, ← ih, upd, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
        congr 2
        funext w
        by_cases h : w = a
        · subst h; simp [ha]
        · simp [h]
    refine ⟨PiTensorProduct.map π y, ?_⟩
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simpa using h2 Finset.univ
  · rintro _ ⟨z, rfl⟩
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro w k
    rw [upd, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      rw [map_smul, PiTensorProduct.map_tprod]
      rw [(PiTensorProduct.tprod ℂ).map_coord_zero (i := w), smul_zero]
      simpa [i] using (hX w _).1 (f w).2 k
    | add a b ha hb => rw [map_add, ha, hb, add_zero]

theorem finrank_tensor_ker_inf_genEigenspaceSum [∀ w, FiniteDimensional ℂ (V w)] (K K' : W → Type*) (L : ∀ w, K w → End ℂ (V w))
    (T : ∀ w, K' w → End ℂ (V w)) (P : ∀ w, K' w → Set ℂ) :
    finrank ℂ ↥(⨅ w, ((⨅ k, LinearMap.ker (upd w (L w k))) ⊓ ⨅ k, gp (upd w (T w k)) (P w k))) =
      ∏ w, finrank ℂ ↥((⨅ k, LinearMap.ker (L w k)) ⊓ ⨅ k, gp (T w k) (P w k)) := by
  let M : ∀ w, K w ⊕ K' w → End ℂ (V w) := fun w => Sum.elim (L w)
    fun k => 1 - (gp (T w k) (P w k)).projection (gp (T w k) (P w k)ᶜ) (isCompl_genEigenspaceSum _ _)
  have h1 : ∀ w k (v : V w), M w (.inr k) v = 0 ↔ v ∈ gp (T w k) (P w k) := by
    intro w k v
    simp only [M, Sum.elim_inr, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    exact ⟨fun h => h ▸ Submodule.projection_apply_mem _ v, fun h => (Submodule.projection_apply_left _ ⟨v, h⟩).symm⟩
  have h2 : ∀ w k, LinearMap.ker (upd w (M w (.inr k))) = gp (upd w (T w k)) (P w k) := by
    intro w k
    refine Submodule.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
    · simp only [M, Sum.elim_inr, LinearMap.mem_ker, factorEnd_sub, factorEnd_one, LinearMap.sub_apply, Module.End.one_apply,
        sub_eq_zero] at h
      rw [h]
      exact upd_mem_gp_of_range w _ _ _ (fun v => Submodule.projection_apply_mem _ v) y
    · simp only [M, Sum.elim_inr, LinearMap.mem_ker, factorEnd_sub, factorEnd_one, LinearMap.sub_apply, Module.End.one_apply]
      rw [upd_projection_eq_self_of_mem_gp w _ _ h, sub_self]
  have key := tensor_ker (fun w => K w ⊕ K' w) M (fun w => (⨅ k, LinearMap.ker (L w k)) ⊓ ⨅ k, gp (T w k) (P w k))
    fun w v => by
      simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Sum.forall, h1]
      rfl
  refine Eq.trans ?_ key
  refine LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (iInf_congr fun w => ?_))
  rw [iInf_sum]
  simp only [h2]
  rfl

end ArtinGaloisProofs.GenEigenspaceTensorSums

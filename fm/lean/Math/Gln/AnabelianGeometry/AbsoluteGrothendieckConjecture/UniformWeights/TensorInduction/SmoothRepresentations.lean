import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
open PiTensorProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem smooth_of_open_stabilizer {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M]
    [Module (ZMod p) M] (ρ : Representation (ZMod p) G M)
    (h : ∀ m : M, ∃ W : Subgroup G, IsOpen (W : Set G) ∧ ∀ g ∈ W, ρ g m = m) : HasOpenStabilizers p ρ := by
  intro m
  obtain ⟨W, hW, hWm⟩ := h m
  let S : Subgroup G :=
    { carrier := {y : G | ρ y m = m}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at *
        rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  exact Subgroup.isOpen_mono (H₁ := W) (H₂ := S) (fun g hg => hWm g hg) hW

theorem smooth_iff_open_stabilizer {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M]
    [Module (ZMod p) M] (ρ : Representation (ZMod p) G M) :
    HasOpenStabilizers p ρ ↔ ∀ m : M, ∃ W : Subgroup G, IsOpen (W : Set G) ∧ ∀ g ∈ W, ρ g m = m := by
  refine ⟨fun h m => ?_, smooth_of_open_stabilizer ρ⟩
  refine ⟨{ carrier := {y : G | ρ y m = m}, one_mem' := by simp, mul_mem' := ?_, inv_mem' := ?_ },
    h m, fun g hg => hg⟩
  · intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_mul, Module.End.mul_apply, hb, ha]
  · intro a ha
    simp only [Set.mem_setOf_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

section sub
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod p) M] (ρ : Representation (ZMod p) G M)
  (N : Submodule (ZMod p) M) (hN : ∀ (g : G), ∀ m ∈ N, ρ g m ∈ N)

def stableSubmoduleRep : Representation (ZMod p) G N where
  toFun g := (ρ g).restrict (hN g)
  map_one' := by ext m; simp
  map_mul' g h := by ext m; simp

theorem coe_stableSubmoduleRep_apply (g : G) (m : N) : ((stableSubmoduleRep ρ N hN g m : N) : M) = ρ g m := rfl

def stableQuotientRep : Representation (ZMod p) G (M ⧸ N) where
  toFun g := N.mapQ N (ρ g) (fun m hm => hN g m hm)
  map_one' := by ext m; simp
  map_mul' g h := by ext m; simp

theorem stableQuotientRep_mkQ (g : G) (m : M) : stableQuotientRep ρ N hN g (N.mkQ m) = N.mkQ (ρ g m) := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem smooth_subrepresentation (h : HasOpenStabilizers p ρ) : HasOpenStabilizers p (stableSubmoduleRep ρ N hN) := by
  rw [smooth_iff_open_stabilizer] at h ⊢
  intro m
  obtain ⟨W, hW, hWm⟩ := h m
  exact ⟨W, hW, fun g hg => Subtype.ext (hWm g hg)⟩

theorem smooth_quotientRepresentation (h : HasOpenStabilizers p ρ) : HasOpenStabilizers p (stableQuotientRep ρ N hN) := by
  rw [smooth_iff_open_stabilizer] at h ⊢
  intro m
  induction m using Submodule.Quotient.induction_on with
  | H m =>
    obtain ⟨W, hW, hWm⟩ := h m
    refine ⟨W, hW, fun g hg => ?_⟩
    change stableQuotientRep ρ N hN g (N.mkQ m) = N.mkQ m
    rw [stableQuotientRep_mkQ, hWm g hg]

end sub

section ti
variable {G : Type} [Group G] {U : Subgroup G} (F : normalisedCyclicCharacter p G U)
variable {B : Type} [AddCommGroup B] [Module (ZMod p) B] (r : Representation (ZMod p) U B)
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem smooth_tensorInduction (hU : IsOpen (U : Set G)) (hr : HasOpenStabilizers p r) : HasOpenStabilizers p (tensorInducedRep F r) := by
  classical
  rw [smooth_iff_open_stabilizer] at hr
  apply smooth_of_open_stabilizer
  intro m
  induction m using PiTensorProduct.induction_on with
  | smul_tprod c b =>
    choose W hW hWb using fun q => hr (b q)
    let H : ZMod p → Subgroup G := fun q =>
      ((W q).map U.subtype).comap (MulAut.conj (characterPowerSection F q)⁻¹).toMonoidHom
    have hHo : ∀ q, IsOpen (H q : Set G) := by
      intro q
      have h1 : IsOpen (((W q).map U.subtype : Subgroup G) : Set G) := by
        rw [Subgroup.coe_map]
        exact hU.isOpenMap_subtype_val _ (hW q)
      have hc : Continuous (fun g : G => (characterPowerSection F q)⁻¹ * g * (characterPowerSection F q)⁻¹⁻¹) := by fun_prop
      exact h1.preimage hc
    refine ⟨(⨅ q, H q) ⊓ U, ?_, ?_⟩
    · rw [Subgroup.coe_inf]
      refine IsOpen.inter ?_ hU
      rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite hHo
    · intro g hg
      rw [Subgroup.mem_inf, Subgroup.mem_iInf] at hg
      rw [map_smul, tensorInduction_apply, op_tprod, χ_U F g hg.2]
      congr 2; funext q
      rw [sub_zero]
      have hq := hg.1 q
      simp only [H, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
        Subgroup.mem_map, Subgroup.coe_subtype] at hq
      obtain ⟨w, hw, hwg⟩ := hq
      have : sectionCocycle F g q = w := by
        apply Subtype.ext; rw [coe_sectionCocycle_of_mem F g hg.2, hwg]
      rw [this, hWb q w hw]
  | add m m' hm hm' =>
    obtain ⟨W, hW, h⟩ := hm
    obtain ⟨W', hW', h'⟩ := hm'
    refine ⟨W ⊓ W', by rw [Subgroup.coe_inf]; exact hW.inter hW', fun g hg => ?_⟩
    rw [map_add, h g hg.1, h' g hg.2]

end ti

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃

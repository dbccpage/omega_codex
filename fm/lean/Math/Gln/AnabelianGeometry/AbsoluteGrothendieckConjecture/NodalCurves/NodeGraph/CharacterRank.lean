import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.VertexGroupTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem surface_relation_eq_prod_of_comm₂ {g n : ℕ} (a b : Fin g → Multiplicative (ZMod p)) (ξ : Fin n → Multiplicative (ZMod p)) :
    rel a b ξ = ∏ j, ξ j := by
  have h : (List.ofFn fun j => a j * b j * (a j)⁻¹ * (b j)⁻¹) =
      List.ofFn fun _ : Fin g => (1 : Multiplicative (ZMod p)) := by
    congr 1
    funext j
    rw [mul_comm (a j) (b j), mul_inv_cancel_right, mul_inv_cancel]
  unfold rel
  rw [h, List.prod_ofFn, List.prod_ofFn]
  simp

theorem pre_rank : characterRankOfType p := by
  intro H _ _ _ g n α β y hM
  have hp : IsPGroup p (Multiplicative (ZMod p)) := by
    apply IsPGroup.of_card (n := 1)
    rw [pow_one]
    exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
  have hU := hM.2.2.2 (Multiplicative (ZMod p)) hp
  let toM : locallyConstantHomsZMod p H → (H →* Multiplicative (ZMod p)) := fun χ =>
    { toFun := fun z => Multiplicative.ofAdd ((χ : H → ZMod p) z)
      map_one' := by
        have := χ.2.2 1 1
        rw [mul_one] at this
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
        congr 1
        linear_combination -this
      map_mul' := fun a b => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
        rw [χ.2.2]
        rfl }
  have hval : ∀ χ z, toM χ z = Multiplicative.ofAdd ((χ : H → ZMod p) z) := fun _ _ => rfl
  let L : locallyConstantHomsZMod p H →ₗ[ZMod p] ((Fin g → ZMod p) × (Fin g → ZMod p)) × (Fin n → ZMod p) :=
    { toFun := fun χ => ((fun j => (χ : H → ZMod p) (α j), fun j => (χ : H → ZMod p) (β j)),
        fun j => (χ : H → ZMod p) (y j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φ : (((Fin g → ZMod p) × (Fin g → ZMod p)) × (Fin n → ZMod p)) →ₗ[ZMod p] ZMod p :=
    { toFun := fun v => ∑ j, v.2 j
      map_add' := fun v w => by simp [Finset.sum_add_distrib]
      map_smul' := fun s v => by simp [Finset.mul_sum] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro χ hχ
    have ha : ∀ j, (χ : H → ZMod p) (α j) = 0 := fun j => congrFun (congrArg (fun v => v.1.1) hχ) j
    have hb : ∀ j, (χ : H → ZMod p) (β j) = 0 := fun j => congrFun (congrArg (fun v => v.1.2) hχ) j
    have hy : ∀ j, (χ : H → ZMod p) (y j) = 0 := fun j => congrFun (congrArg (fun v => v.2) hχ) j
    obtain ⟨T, -, hT⟩ := hU (fun _ => 1) (fun _ => 1) (fun _ => 1) (by rw [surface_relation_eq_prod_of_comm₂]; simp)
    have hlc : IsLocallyConstant (toM χ) := IsLocallyConstant.comp (f := (χ : H → ZMod p)) χ.2.1
      (fun s => Multiplicative.ofAdd s)
    have e1 := hT (toM χ) ⟨hlc, fun j => by rw [hval, ha]; rfl, fun j => by rw [hval, hb]; rfl,
      fun j => by rw [hval, hy]; rfl⟩
    have e2 := hT 1 ⟨IsLocallyConstant.const _, fun j => rfl, fun j => rfl, fun j => rfl⟩
    apply Subtype.ext
    funext z
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun (e1.trans e2.symm) z)
  have hrk : LinearMap.range L = LinearMap.ker φ := by
    apply le_antisymm
    · rintro _ ⟨χ, rfl⟩
      rw [LinearMap.mem_ker]
      show ∑ j, (χ : H → ZMod p) (y j) = 0
      have h1 := map_surface_relator₂ (toM χ) α β y
      rw [hM.2.2.1, map_one, surface_relation_eq_prod_of_comm₂] at h1
      have h2 : Multiplicative.ofAdd (∑ j, (χ : H → ZMod p) (y j)) = 1 := by
        rw [ofAdd_sum]
        exact h1.symm
      exact congrArg Multiplicative.toAdd h2
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      change ∑ j, v.2 j = 0 at hv
      obtain ⟨T, ⟨hlc, ha, hb, hx⟩, -⟩ := hU (fun j => Multiplicative.ofAdd (v.1.1 j))
        (fun j => Multiplicative.ofAdd (v.1.2 j)) (fun j => Multiplicative.ofAdd (v.2 j))
        (by rw [surface_relation_eq_prod_of_comm₂, ← ofAdd_sum, hv]; rfl)
      refine ⟨⟨fun z => Multiplicative.toAdd (T z), hlc.comp _,
        fun a b => congrArg Multiplicative.toAdd (map_mul T a b)⟩, ?_⟩
      refine Prod.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) (funext fun j => ?_)
      · show Multiplicative.toAdd (T (α j)) = v.1.1 j
        rw [ha]; rfl
      · show Multiplicative.toAdd (T (β j)) = v.1.2 j
        rw [hb]; rfl
      · show Multiplicative.toAdd (T (y j)) = v.2 j
        rw [hx]; rfl
  have e1 := LinearMap.finrank_range_of_inj hinj
  have e2 := LinearMap.finrank_range_add_finrank_ker φ
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro s
    refine ⟨((0, 0), Pi.single ⟨0, hM.1⟩ s), ?_⟩
    show ∑ j, Pi.single (⟨0, hM.1⟩ : Fin n) s j = s
    simp
  rw [hsurj, finrank_top, Module.finrank_self, ← hrk, e1, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Fintype.card_fin] at e2
  omega

end
end AbsoluteGrothendieck.MarkedGraphOfGroups

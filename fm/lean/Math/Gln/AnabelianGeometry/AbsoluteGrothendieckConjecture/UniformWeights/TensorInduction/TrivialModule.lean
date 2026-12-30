import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.ShortExactSequences

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
open PiTensorProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U : Subgroup G} (F : normalisedCyclicCharacter p G U)

def tensorPowerProduct : primeTensorPower p (ZMod p) →ₗ[ZMod p] ZMod p :=
  lift (MultilinearMap.mkPiAlgebra (ZMod p) (ZMod p) (ZMod p))

theorem φ_tprod (b : ZMod p → ZMod p) : tensorPowerProduct (tprod (ZMod p) b) = ∏ q, b q := by
  simp [tensorPowerProduct]

theorem eq_tensorPowerProduct_smul_tprod_one (y : primeTensorPower p (ZMod p)) : y = tensorPowerProduct y • tprod (ZMod p) (fun _ => (1 : ZMod p)) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c b =>
    rw [map_smul, φ_tprod, smul_eq_mul, mul_smul]
    congr 1
    have := (tprod (ZMod p) : MultilinearMap (ZMod p) (fun _ : ZMod p => ZMod p) _).map_smul_univ
      (fun q => b q) (fun _ => 1)
    simp only [smul_eq_mul, mul_one] at this
    exact this
  | add a b ha hb => rw [map_add, add_smul, ← ha, ← hb]

theorem trivial_mem_thick_class_of_tensorInducedRep (hU : IsOpen (U : Set G)) (T : ModuleClass p G) (hT : Thick p U F.x T)
    (h : T _ (tensorInducedRep F (Representation.trivial (ZMod p) U (ZMod p)))) :
    T (ZMod p) (Representation.trivial (ZMod p) G (ZMod p)) := by
  have hsk : ∀ (H : Type) [Group H] [TopologicalSpace H], HasOpenStabilizers p (Representation.trivial (ZMod p) H (ZMod p)) := by
    intro H _ _ m; convert isOpen_univ; ext y; simp
  refine (hT.2 PUnit _ (ZMod p) (Representation.trivial (ZMod p) G PUnit)
    (tensorInducedRep F (Representation.trivial (ZMod p) U (ZMod p))) (Representation.trivial (ZMod p) G (ZMod p))
    0 tensorPowerProduct ?_ (smooth_tensorInduction F _ hU (hsk U)) (hsk G) (fun a b _ => Subsingleton.elim a b) ?_ ?_ ?_ ?_).1
    (zero_T F.x T hT) h
  · intro m; convert isOpen_univ; ext y; simp
  · intro c; refine ⟨c • tprod (ZMod p) (fun _ => (1 : ZMod p)), ?_⟩
    rw [map_smul, φ_tprod]; simp
  · intro y
    constructor
    · intro hy
      refine ⟨0, ?_⟩
      rw [LinearMap.zero_apply, eq_tensorPowerProduct_smul_tprod_one y, hy, zero_smul]
    · rintro ⟨z, rfl⟩; simp
  · intro y m; simp
  · intro g m
    have : tensorPowerProduct ∘ₗ tensorInducedRep F (Representation.trivial (ZMod p) U (ZMod p)) g = tensorPowerProduct := by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro b
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, tensorInduction_apply, op_tprod,
        φ_tprod, Representation.trivial_apply]
      exact Fintype.prod_equiv (Equiv.subRight (F.χ g)) _ _ (fun q => rfl)
    rw [Representation.trivial_apply, ← LinearMap.comp_apply, this]

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃

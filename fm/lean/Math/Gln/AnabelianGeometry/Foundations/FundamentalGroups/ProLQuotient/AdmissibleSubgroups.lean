import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.InertiaFixesConstants

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

def IsAdmissibleSubgroup (X : Cv K) (U : Subgroup (HE.GK K)) : Prop :=
  IsOpen (U : Set (HE.GK K)) ∧ U ≤ X.G ∧ (∀ h ∈ X.G, ∀ u ∈ U, h * u * h⁻¹ ∈ U) ∧
  (∀ w, Gd X.F X.S w → ∀ i ∈ X.G, HE.InertAt i w → i ∈ U) ∧
  (∀ h ∈ HE.barPart (K := K) p X.G, ∃ e : ℕ, h ^ l ^ e ∈ U)

theorem mem_geometricProLKernelSet_iff {X : Cv K} {g : HE.GK K} :
    g ∈ GeometricProLKernelSet p l X ↔ ∀ U, IsAdmissibleSubgroup p l X U → g ∈ U := by
  constructor
  · rintro h U ⟨h1, h2, h3, h4, h5⟩
    exact h U h1 h2 h3 h4 h5
  · intro h U h1 h2 h3 h4 h5
    exact h U ⟨h1, h2, h3, h4, h5⟩

theorem isAdmissibleSubgroup_group {X : Cv K} (hX : FiniteDimensional K X.F) : IsAdmissibleSubgroup p l X X.G := by
  refine ⟨X.F.fixingSubgroup_isOpen, le_rfl, fun h hh u hu => X.G.mul_mem (X.G.mul_mem hh hu) (X.G.inv_mem hh),
    fun w _ i hi _ => hi, fun h hh => ⟨0, by simpa using hh.1⟩⟩

theorem adm_inf {X : Cv K} {U V : Subgroup (HE.GK K)} (hU : IsAdmissibleSubgroup p l X U)
    (hV : IsAdmissibleSubgroup p l X V) : IsAdmissibleSubgroup p l X (U ⊓ V) := by
  obtain ⟨u1, u2, u3, u4, u5⟩ := hU
  obtain ⟨v1, v2, v3, v4, v5⟩ := hV
  refine ⟨?_, inf_le_left.trans u2, fun h hh x hx => ⟨u3 h hh x hx.1, v3 h hh x hx.2⟩,
    fun w hw i hi hi' => ⟨u4 w hw i hi hi', v4 w hw i hi hi'⟩, fun h hh => ?_⟩
  · simpa using u1.inter v1
  · obtain ⟨e1, he1⟩ := u5 h hh
    obtain ⟨e2, he2⟩ := v5 h hh
    refine ⟨e1 + e2, ?_, ?_⟩
    · have : h ^ l ^ (e1 + e2) = (h ^ l ^ e1) ^ l ^ e2 := by rw [pow_add, pow_mul]
      rw [this]; exact U.pow_mem he1 _
    · have : h ^ l ^ (e1 + e2) = (h ^ l ^ e2) ^ l ^ e1 := by rw [pow_add, mul_comm, pow_mul]
      rw [this]; exact V.pow_mem he2 _

theorem mem_group_of_mem_geometricProLKernelSet {X : Cv K} (hX : FiniteDimensional K X.F) {g : HE.GK K} (hg : g ∈ GeometricProLKernelSet p l X) :
    g ∈ X.G :=
  (mem_geometricProLKernelSet_iff p l).1 hg _ (isAdmissibleSubgroup_group p l hX)

theorem one_mem_geometricProLKernelSet (X : Cv K) : (1 : HE.GK K) ∈ GeometricProLKernelSet p l X :=
  (mem_geometricProLKernelSet_iff p l).2 fun U _ => U.one_mem

theorem mul_mem_geometricProLKernelSet {X : Cv K} {g h : HE.GK K} (hg : g ∈ GeometricProLKernelSet p l X) (hh : h ∈ GeometricProLKernelSet p l X) :
    g * h ∈ GeometricProLKernelSet p l X :=
  (mem_geometricProLKernelSet_iff p l).2 fun U hU => U.mul_mem ((mem_geometricProLKernelSet_iff p l).1 hg U hU) ((mem_geometricProLKernelSet_iff p l).1 hh U hU)

theorem inv_mem_geometricProLKernelSet {X : Cv K} {g : HE.GK K} (hg : g ∈ GeometricProLKernelSet p l X) : g⁻¹ ∈ GeometricProLKernelSet p l X :=
  (mem_geometricProLKernelSet_iff p l).2 fun U hU => U.inv_mem ((mem_geometricProLKernelSet_iff p l).1 hg U hU)

theorem conj_mem_geometricProLKernelSet {X : Cv K} {g h : HE.GK K} (hh : h ∈ X.G) (hg : g ∈ GeometricProLKernelSet p l X) :
    h * g * h⁻¹ ∈ GeometricProLKernelSet p l X :=
  (mem_geometricProLKernelSet_iff p l).2 fun U hU => hU.2.2.1 h hh g ((mem_geometricProLKernelSet_iff p l).1 hg U hU)

theorem inertia_mem_geometricProLKernelSet {X : Cv K} {w : ValuationSubring (HE.Cl K)} (hw : Gd X.F X.S w) {i : HE.GK K}
    (hi : i ∈ X.G) (hin : HE.InertAt i w) : i ∈ GeometricProLKernelSet p l X :=
  (mem_geometricProLKernelSet_iff p l).2 fun U hU => hU.2.2.2.1 w hw i hi hin

theorem isClosed_geometricProLKernelSet (X : Cv K) : IsClosed (GeometricProLKernelSet p l X) := by
  have : GeometricProLKernelSet p l X = ⋂ U ∈ {U : Subgroup (HE.GK K) | IsAdmissibleSubgroup p l X U}, (U : Set (HE.GK K)) := by
    ext g; simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]; exact mem_geometricProLKernelSet_iff p l
  rw [this]
  exact isClosed_biInter fun U hU => Subgroup.isClosed_of_isOpen U hU.1

end AffineCurveCorrespondences
end G
end PadicSections

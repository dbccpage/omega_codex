import Mathlib
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
variable (K J : Type) [NormedField K]

@[ext] structure LegGrp where
  u : J → Kˣ
  w : Equiv.Perm J

variable {K J}
theorem PerfectoidCovers.isCompact_units [ProperSpace K] {S : Set ℝ} (c : IsCompact S) (h : 0 ∉ S) : IsCompact {u : Kˣ | ‖(u : K)‖ ∈ S} := by
  obtain ⟨M, hM⟩ := c.bddAbove
  exact Units.isEmbedding_val₀.isInducing.isCompact_preimage' (K := {k : K | ‖k‖ ∈ S})
    ((isCompact_closedBall 0 M).of_isClosed_subset (c.isClosed.preimage continuous_norm) fun k hk => mem_closedBall_zero_iff.2 (hM hk))
    fun k hk => ⟨.mk0 k fun e => h (by simpa [e] using hk), rfl⟩

namespace LegGrp
instance instMul : Mul (LegGrp K J) := ⟨fun a b => ⟨a.u ∘ b.w * b.u, a.w * b.w⟩⟩
instance instOne : One (LegGrp K J) := ⟨1, 1⟩
instance instInv : Inv (LegGrp K J) := ⟨fun a => ⟨(a.u ∘ a.w.symm)⁻¹, a.w⁻¹⟩⟩
section
variable (a b : LegGrp K J)
@[simp] theorem mul_u : (a * b).u = a.u ∘ b.w * b.u := rfl
@[simp] theorem mul_w : (a * b).w = a.w * b.w := rfl
@[simp] theorem one_u : (1 : LegGrp K J).u = 1 := rfl
@[simp] theorem one_w : (1 : LegGrp K J).w = 1 := rfl
@[simp] theorem inv_u : a⁻¹.u = (a.u ∘ a.w.symm)⁻¹ := rfl
@[simp] theorem inv_w : a⁻¹.w = a.w⁻¹ := rfl
end
instance instGroup : Group (LegGrp K J) := .ofLeftAxioms (fun _ _ _ => by ext <;> simp [mul_assoc]) (fun _ => by ext <;> simp) fun _ => by ext <;> simp

@[simps] def inl : (J → Kˣ) →* LegGrp K J := ⟨⟨fun u => ⟨u, 1⟩, rfl⟩, fun _ _ => rfl⟩
variable (K J) in
@[simps] def prod [Fintype J] : LegGrp K J →* Kˣ :=
  ⟨⟨fun a => ∏ j, a.u j, by simp⟩, fun a b => by simp [Finset.prod_mul_distrib, Equiv.prod_comp]⟩
variable (K J) in
def units : Subgroup (LegGrp K J) where
  carrier := {a | (∀ j, ‖(a.u j : K)‖ = 1) ∧ a.w = 1}
  one_mem' := by simp
  mul_mem' h k := by simp [h.1, h.2, k.1, k.2]
  inv_mem' h := by simp [h.1, h.2]
theorem mem_units {a : LegGrp K J} : a ∈ units K J ↔ (∀ j, ‖(a.u j : K)‖ = 1) ∧ a.w = 1 := .rfl
instance : (units K J).Normal := ⟨fun a h b => by simp [mem_units, h.1, h.2]⟩

local instance permTop : TopologicalSpace (Equiv.Perm J) := ⊥
local instance permDisc : DiscreteTopology (Equiv.Perm J) := ⟨rfl⟩
instance instTopologicalSpace : TopologicalSpace (LegGrp K J) := .induced (fun a => (a.u, a.w)) inferInstance
def homeo : LegGrp K J ≃ₜ (J → Kˣ) × Equiv.Perm J :=
  Equiv.toHomeomorphOfIsInducing ⟨fun a => (a.u, a.w), fun a => ⟨a.1, a.2⟩, fun _ => rfl, fun _ => rfl⟩ ⟨rfl⟩
@[fun_prop] theorem continuous_u : Continuous (u : LegGrp K J → _) := homeo.continuous.fst
theorem continuous_w : Continuous (w : LegGrp K J → _) := homeo.continuous.snd
theorem isLocallyConstant_w : IsLocallyConstant (w : LegGrp K J → _) := (IsLocallyConstant.iff_continuous _).2 continuous_w
theorem isClosedEmbedding_inl : IsClosedEmbedding (inl : _ →* LegGrp K J) :=
  haveI := (homeo (K := K) (J := J)).symm.t2Space
  Function.LeftInverse.isClosedEmbedding (f := u) (fun _ => rfl) continuous_u (homeo.symm.continuous.comp (Continuous.prodMk_left 1))
instance instT2Space : T2Space (LegGrp K J) := homeo.symm.t2Space
instance instIsTopologicalGroup : IsTopologicalGroup (LegGrp K J) :=
  have c : Continuous fun a : (J → Kˣ) × Equiv.Perm J => a.1 ∘ a.2 :=
    continuous_prod_of_discrete_right.2 fun w => continuous_pi fun j => continuous_apply (w j)
  { continuous_mul := continuous_induced_rng.2 (((c.comp (continuous_u.prodMap continuous_w)).mul continuous_u.snd').prodMk
      (continuous_w.fst'.mul continuous_w.snd'))
    continuous_inv := continuous_induced_rng.2 ((c.comp (continuous_u.prodMk continuous_w.inv)).inv.prodMk continuous_w.inv) }
instance [IsUltrametricDist K] : TotallyDisconnectedSpace (LegGrp K J) :=
  haveI : TotallyDisconnectedSpace Kˣ := Units.isEmbedding_val₀.isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  homeo.symm.totallyDisconnectedSpace

variable [Fintype J]
@[fun_prop] theorem continuous_prod : Continuous (prod K J) := continuous_finset_prod _ fun j _ => (continuous_apply j).comp continuous_u
theorem isCompact_u {C : Set (J → Kˣ)} (h : IsCompact C) : IsCompact {a : LegGrp K J | a.u ∈ C} := by
  have := homeo.isCompact_preimage.2 (h.prod (isCompact_univ (X := Equiv.Perm J)))
  rwa [Set.prod_univ] at this
theorem isCompact_units [ProperSpace K] : IsCompact (units K J : Set (LegGrp K J)) :=
  (isCompact_u (isCompact_pi_infinite fun _ => PerfectoidCovers.isCompact_units (isCompact_singleton (x := 1)) (by simp))).inter_right
    (isLocallyConstant_w.isClosed_fiber 1)
theorem isOpen_units [IsUltrametricDist K] : IsOpen (units K J : Set (LegGrp K J)) := by
  refine IsOpen.and ?_ (isLocallyConstant_w.isOpen_fiber 1)
  simp only [Set.setOf_forall, ← mem_sphere_zero_iff_norm]
  exact isOpen_iInter_of_finite fun j => (IsUltrametricDist.isOpen_sphere _ one_ne_zero).preimage
    (Units.continuous_val.comp ((continuous_apply j).comp continuous_u))
instance [ProperSpace K] : LocallyCompactSpace (LegGrp K J) := homeo.isClosedEmbedding.locallyCompactSpace
end LegGrp

variable {p : ℕ} [Fact p.Prime] (E : IntermediateField ℚ_[p] (PadicAlgCl p))
instance PerfectoidCovers.ultra : IsUltrametricDist E := ⟨fun a b c => dist_triangle_max a.1 b.1 c.1⟩
instance PerfectoidCovers.proper [FiniteDimensional ℚ_[p] E] : ProperSpace E := FiniteDimensional.proper ℚ_[p] E
end ArtinSoluble.L.BerkovichSpaces

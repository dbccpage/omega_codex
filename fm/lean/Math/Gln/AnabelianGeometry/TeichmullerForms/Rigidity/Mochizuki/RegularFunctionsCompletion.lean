import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Banach
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Completion
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.CousinProblem
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.AxLemma

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Filter Topology Metric

variable {k C Ω B : Type} [NormedField k] [NontriviallyNormedField C] [NormedAlgebra k C] [Field Ω] [Algebra k Ω]
  [NormedCommRing B] [NormedAlgebra C B] [Algebra Ω B] [Algebra k B] [IsScalarTower k C B] [IsScalarTower k Ω B]
  (hC : DenseRange (algebraMap k C))

variable (B) in
def completed (A : Subalgebra k Ω) : Subalgebra C B where
  __ := (A.map (IsScalarTower.toAlgHom k Ω B)).topologicalClosure.toSubsemiring
  algebraMap_mem' c := map_mem_closure (continuous_algebraMap C B) (hC c) <| by
    rintro _ ⟨c, rfl⟩
    exact ⟨_, A.algebraMap_mem c, by simp [← IsScalarTower.algebraMap_apply]⟩

variable {hC} {A : Subalgebra k Ω}

theorem algebraMap_mem_completed {x : Ω} (hx : x ∈ A) : algebraMap Ω B x ∈ completed B hC A :=
  subset_closure ⟨x, hx, rfl⟩

theorem map_mem_completed {t : Ω} [IsParameter k t] {S : Set k} {f : B → B} (hf : Continuous f) (ε : Ω →+* Ω)
    (σ : k ≃+* k) (hε : ∀ c, ε (algebraMap k Ω c) = algebraMap k Ω (σ c)) (hS : ∀ c, σ c ∈ S ↔ c ∈ S)
    (ht : ε t = t) (h : ∀ x, f (algebraMap Ω B x) = algebraMap Ω B (ε x)) {x : B}
    (hx : x ∈ completed B hC (regular k t S)) : f x ∈ completed B hC (regular k t S) :=
  map_mem_closure hf hx <| by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ε x, by simpa [ht] using (map_mem_regular_iff ε σ hε hS).2 hx, (h x).symm⟩

variable {G : Type} [Group G] [MulSemiringAction G Ω] [MulSemiringAction G B] [SMulDistribClass G Ω B]

theorem conj_algebraMap (γ : G) (x : Ω) : γ • algebraMap Ω B x = algebraMap Ω B (γ • x) := by
  simp [Algebra.algebraMap_eq_smul_one, smul_distrib_smul]

variable [SMulCommClass G k Ω] [IsIsometricSMul G B] {t : Ω} [IsParameter k t]

theorem smul_mem_completed {S : Set k} {γ : G} (ht : γ • t = t) {x : B}
    (hx : x ∈ completed B hC (regular k t S)) : γ • x ∈ completed B hC (regular k t S) :=
  map_mem_completed (continuous_const_smul γ) (MulSemiringAction.toRingHom G Ω γ) (.refl k) (smul_algebraMap γ)
    (fun _ => .rfl) ht (conj_algebraMap γ) hx

namespace IsCompletion
variable [IsUltrametricDist k] [IsAlgClosed k] [CompleteSpace B] (h : IsCompletion k t B)
include h

omit [Algebra k B] [IsScalarTower k Ω B] [IsParameter k t] [IsUltrametricDist k] [IsAlgClosed k] in
theorem inv : IsCompletion k t⁻¹ B := ⟨gaussNorm_inv_parameter k t ▸ h.1, h.2⟩

variable [CharZero k] {p : ℕ} [Fact p.Prime] (hp : ‖(p : k)‖ < 1)
include hp

variable (hC) in
theorem isConnectedPair [CompleteSpace C] :
    IsConnectedPair (completed B hC (inside k t)) (completed B hC (outside k t)) := by
  obtain ⟨K, hK, conn⟩ := exists_constant_near k t hp
  refine ⟨isClosed_closure, isClosed_closure, 2 * K, by positivity, fun u hu v hv => ?_⟩
  have : infDist u (C ∙ (1 : B)) ≤ K * ‖u - v‖ := by
    have cont : Continuous fun x : B × B => infDist x.1 (C ∙ (1 : B)) - K * ‖x.1 - x.2‖ :=
      (continuous_infDist_pt _).fst'.sub (continuous_sub.norm.const_mul K)
    rw [← sub_nonpos, ← Set.mem_Iic, ← closure_Iic]
    refine map_mem_closure₂ (f := fun u v : B => infDist u (C ∙ (1 : B)) - K * ‖u - v‖)
      (s := algebraMap Ω B '' inside k t) (t := algebraMap Ω B '' outside k t) cont hu hv ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [Set.mem_Iic, sub_nonpos]
    obtain ⟨c, hc⟩ := conn u hu v hv
    refine (infDist_le_dist_of_mem (Submodule.smul_of_tower_mem _ c (Submodule.mem_span_singleton_self _))).trans ?_
    simpa [← h.1, dist_eq_norm, Algebra.smul_def, ← IsScalarTower.algebraMap_apply] using hc
  obtain h0 | h0 := (norm_nonneg (u - v)).eq_or_lt'
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 <| ((C ∙ (1 : B)).closed_of_finiteDimensional.mem_iff_infDist_zero
      ⟨0, zero_mem _⟩).2 (le_antisymm (by simpa [h0] using this) infDist_nonneg)
    exact ⟨c, by simp [hc, h0]⟩
  obtain ⟨y, hy, hlt⟩ := (infDist_lt_iff ⟨0, zero_mem _⟩).1 (this.trans_lt (lt_two_mul_self (mul_pos hK h0)))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  exact ⟨c, by simpa [dist_eq_norm, mul_assoc] using hlt.le⟩

omit [Algebra k B] [IsScalarTower k Ω B] in
theorem ax [IsAlgClosed Ω] [IsUltrametricDist B] (ht : ∀ γ : G, γ • t = t) :
    ∃ K > 0, ∀ (S : Set G) (x : B), ∀ δ > 0, (∀ γ ∈ S, ‖γ • x - x‖ ≤ δ) →
      ∃ y : Ω, (∀ γ ∈ S, γ • y = y) ∧ ‖x - algebraMap Ω B y‖ ≤ K * δ := by
  obtain ⟨K, hK, ax⟩ := exists_invariant_near hp t
  refine ⟨1 + K, by positivity, fun S x δ hδ hx => ?_⟩
  obtain ⟨z, hz⟩ := h.2.exists_dist_lt x hδ
  rw [dist_eq_norm] at hz
  obtain ⟨y, hy, near⟩ := ax (MulSemiringAction.toAlgEquiv k Ω '' S) (Set.forall_mem_image.2 fun γ _ => ht γ) z δ hδ <|
    Set.forall_mem_image.2 fun γ hγ => by
      rw [← h.1]
      convert norm_sub_le_of_le (hx γ hγ) ((norm_conj_sub_le γ _).trans hz.le) using 2
      simp [smul_sub, conj_algebraMap]
      ring
  exact ⟨y, fun γ hγ => hy _ ⟨γ, hγ, rfl⟩, by simpa [add_mul] using _root_.norm_add_le_of_le hz.le ((h.1 _).trans_le near)⟩

end IsCompletion

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism

import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas
import Gln.AnabelianGeometry.Foundations.GroupTheory.LowerCentralSeries.Commutators

noncomputable section

open scoped commutatorElement

namespace PadicSections
namespace G
namespace NrLE

section HelpE0
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem mul_inv_mem_iff_quotient_mk_eq {N : Subgroup G} [hN : N.Normal] {a b : G} :
    a * b⁻¹ ∈ N ↔ (QuotientGroup.mk' N a = QuotientGroup.mk' N b) := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, hN.mem_comm_iff]
  constructor <;> intro h <;> simpa using N.inv_mem h

theorem commutator_mem_closedLowerCentralSeries_succ {k : ℕ} (hk : 1 ≤ k) {y : G} (hy : y ∈ ClosedLowerCentralTerm G k) (h : G) : ⁅y, h⁆ ∈ ClosedLowerCentralTerm G (k + 1) := by
  rw [commutatorElement_def]; exact mul_mul_inv_mul_inv_mem_closedLowerCentralSeries_succ hk hy h

theorem commutator_mem_closedLowerCentralSeries_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {y v : G} (hy : y ∈ ClosedLowerCentralTerm G a)
    (hv : v ∈ ClosedLowerCentralTerm G b) : ⁅y, v⁆ ∈ ClosedLowerCentralTerm G (a + b) := by
  have hL : ∀ y' ∈ (⊤ : Subgroup G).lowerCentralSeries (a - 1),
      ∀ v' ∈ (⊤ : Subgroup G).lowerCentralSeries (b - 1), ⁅y', v'⁆ ∈ ClosedLowerCentralTerm G (a + b) := by
    intro y' hy' v' hv'
    have h := PadicSections.G.commutator_lowerCentralSeries_le (G := G) (b - 1) (a - 1)
      (Subgroup.commutator_mem_commutator hy' hv')
    have e : a - 1 + (b - 1) + 1 = a + b - 1 := by omega
    rw [e] at h
    unfold ClosedLowerCentralTerm; exact Subgroup.le_topologicalClosure _ h
  have h1 : ∀ v' ∈ (⊤ : Subgroup G).lowerCentralSeries (b - 1), ⁅y, v'⁆ ∈ ClosedLowerCentralTerm G (a + b) := by
    intro v' hv'
    have hsub : ((⊤ : Subgroup G).lowerCentralSeries (a - 1) : Set G) ⊆
        (fun z : G => ⁅z, v'⁆) ⁻¹' (ClosedLowerCentralTerm G (a + b) : Set G) := fun z hz => hL z hz v' hv'
    have hcl := (closedLowerCentralSeries_isClosed (G := G) (a + b)).preimage
      (show Continuous fun z : G => ⁅z, v'⁆ by simp only [commutatorElement_def]; fun_prop)
    have := closure_minimal hsub hcl
    unfold ClosedLowerCentralTerm at hy
    rw [← Subgroup.topologicalClosure_coe] at this
    exact this hy
  have hsub : ((⊤ : Subgroup G).lowerCentralSeries (b - 1) : Set G) ⊆
      (fun z : G => ⁅y, z⁆) ⁻¹' (ClosedLowerCentralTerm G (a + b) : Set G) := fun z hz => h1 z hz
  have hcl := (closedLowerCentralSeries_isClosed (G := G) (a + b)).preimage
    (show Continuous fun z : G => ⁅y, z⁆ by simp only [commutatorElement_def]; fun_prop)
  have := closure_minimal hsub hcl
  unfold ClosedLowerCentralTerm at hv
  rw [← Subgroup.topologicalClosure_coe] at this
  exact this hv

def powerCongruenceSubgroup (N K : Subgroup G) [N.Normal] (hK : ∀ y ∈ K, ∀ g : G, ⁅y, g⁆ ∈ N)
    (α : G →* G) (n : ℕ) : Subgroup G where
  carrier := {y | y ∈ K ∧ α y * (y ^ n)⁻¹ ∈ N}
  one_mem' := ⟨K.one_mem, by simp⟩
  mul_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨K.mul_mem hy hz, ?_⟩
    rw [mul_inv_mem_iff_quotient_mk_eq] at hy' hz' ⊢
    have hc : Commute (QuotientGroup.mk' N y) (QuotientGroup.mk' N z) := by
      have := (mul_inv_mem_iff_quotient_mk_eq (N := N) (a := ⁅y, z⁆) (b := 1)).mp (by simpa using hK y hy z)
      rw [map_commutatorElement, map_one, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    have e1 : QuotientGroup.mk' N (α (y * z)) =
        QuotientGroup.mk' N (α y) * QuotientGroup.mk' N (α z) := by simp
    rw [e1, hy', hz', map_pow, map_pow, map_pow, map_mul, hc.mul_pow]
  inv_mem' := by
    rintro y ⟨hy, hy'⟩
    refine ⟨K.inv_mem hy, ?_⟩
    rw [mul_inv_mem_iff_quotient_mk_eq] at hy' ⊢
    simp only [map_inv, inv_pow, hy']

theorem isClosed_powerCongruenceSubgroup (N K : Subgroup G) [N.Normal] (hK : ∀ y ∈ K, ∀ g : G, ⁅y, g⁆ ∈ N)
    (α : G →* G) (n : ℕ) (hKc : IsClosed (K : Set G)) (hNc : IsClosed (N : Set G))
    (hα : Continuous α) : IsClosed ((powerCongruenceSubgroup N K hK α n : Subgroup G) : Set G) :=
  hKc.inter (hNc.preimage (hα.mul ((continuous_pow n).inv)))

theorem map_commutator_eq_commutator_pow_mod {P : Type} [Group P] (π : G →* P) {k : ℕ} (hk : 1 ≤ k)
    (hπ : ∀ z ∈ ClosedLowerCentralTerm G (k + 2), π z = 1) (be : G →* G) (Q : ℕ) {a h u v : G}
    (ha : a ∈ ClosedLowerCentralTerm G k) (hu : u ∈ ClosedLowerCentralTerm G (k + 1)) (hv : v ∈ ClosedLowerCentralTerm G 2)
    (hba : be a = u * a ^ (Q ^ k)) (hbh : be h = v * h ^ Q) :
    π (be ⁅a, h⁆) = π (⁅a, h⁆ ^ (Q ^ (k + 1))) := by
  have hcz : ∀ z ∈ ClosedLowerCentralTerm G (k + 1), ∀ t, π (t * z * t⁻¹) = π z := by
    intro z hz t
    have e : t * z * t⁻¹ = ⁅z, t⁆⁻¹ * z := by simp only [commutatorElement_def]; group
    rw [e, map_mul, map_inv, hπ _ (commutator_mem_closedLowerCentralSeries_succ (by omega) hz t), inv_one, one_mul]
  have hbl : ∀ c ∈ ClosedLowerCentralTerm G k, ∀ t, ∀ M : ℕ, π ⁅c ^ M, t⁆ = π ⁅c, t⁆ ^ M := by
    intro c hc t M
    induction M with
    | zero => simp
    | succ M ih =>
      have e : ⁅c ^ (M + 1), t⁆ = (c ^ M * ⁅c, t⁆ * (c ^ M)⁻¹) * ⁅c ^ M, t⁆ := by
        rw [pow_succ]; simp only [commutatorElement_def]; group
      rw [e, map_mul, hcz _ (commutator_mem_closedLowerCentralSeries_succ hk hc t), ih, pow_succ']
  have hbr : ∀ c ∈ ClosedLowerCentralTerm G k, ∀ t, ∀ M : ℕ, π ⁅c, t ^ M⁆ = π ⁅c, t⁆ ^ M := by
    intro c hc t M
    induction M with
    | zero => simp
    | succ M ih =>
      have e : ⁅c, t ^ (M + 1)⁆ = ⁅c, t ^ M⁆ * (t ^ M * ⁅c, t⁆ * (t ^ M)⁻¹) := by
        rw [pow_succ]; simp only [commutatorElement_def]; group
      rw [e, map_mul, hcz _ (commutator_mem_closedLowerCentralSeries_succ hk hc t), ih, pow_succ]
  have hA : a ^ (Q ^ k) ∈ ClosedLowerCentralTerm G k := (ClosedLowerCentralTerm G k).pow_mem ha _
  have hAB : ⁅a ^ (Q ^ k), h ^ Q⁆ ∈ ClosedLowerCentralTerm G (k + 1) := commutator_mem_closedLowerCentralSeries_succ hk hA _
  have e : ⁅u * a ^ (Q ^ k), v * h ^ Q⁆ =
      (u * (⁅a ^ (Q ^ k), v⁆ * (v * ⁅a ^ (Q ^ k), h ^ Q⁆ * v⁻¹)) * u⁻¹) * ⁅u, v * h ^ Q⁆ := by
    simp only [commutatorElement_def]; group
  have hAv : ⁅a ^ (Q ^ k), v⁆ ∈ ClosedLowerCentralTerm G (k + 2) := commutator_mem_closedLowerCentralSeries_add hk (by omega) hA hv
  have hX : ⁅a ^ (Q ^ k), v⁆ * (v * ⁅a ^ (Q ^ k), h ^ Q⁆ * v⁻¹) ∈ ClosedLowerCentralTerm G (k + 1) :=
    (ClosedLowerCentralTerm G (k + 1)).mul_mem (closedLowerCentralSeries_antitone (by omega) hAv)
      ((closedLowerCentralSeries_normal (G := G) (k + 1)).conj_mem _ hAB v)
  rw [map_commutatorElement, hba, hbh, e, map_mul, hcz _ hX, map_mul,
    hπ _ hAv, one_mul, hcz _ hAB, hπ _ (commutator_mem_closedLowerCentralSeries_succ (by omega) hu (v * h ^ Q)), mul_one,
    hbl _ ha, hbr _ ha, map_pow, ← pow_mul, pow_succ, mul_comm Q]

theorem apply_mul_pow_inv_mem_lowerCentral_succ {ι : Type} {x : ι → G} (hG : Gen x) (be : G ≃ₜ* G) (Q : ℕ) (g : ι → G)
    (hbe : ∀ i, be (x i) = g i * x i ^ Q * (g i)⁻¹) :
    ∀ k, 1 ≤ k → ∀ y ∈ ClosedLowerCentralTerm G k, be y * (y ^ (Q ^ k))⁻¹ ∈ ClosedLowerCentralTerm G (k + 1) := by
  have descentField1 : ∀ k, 1 ≤ k → ∀ y ∈ ClosedLowerCentralTerm G k, ∀ h : G, ⁅y, h⁆ ∈ ClosedLowerCentralTerm G (k + 1) :=
    fun k hk y hy h => commutator_mem_closedLowerCentralSeries_succ hk hy h
  let α : G →* G := be.toMulEquiv.toMonoidHom
  have hα : Continuous α := continuous_toMonoidHom_continuousMulEquiv be
  have base : ∀ y : G, be y * (y ^ Q)⁻¹ ∈ ClosedLowerCentralTerm G 2 := by
    intro y
    haveI := closedLowerCentralSeries_normal (G := G) 2
    have hS := mem_of_isClosed_of_generators_mem₃ hG (powerCongruenceSubgroup (ClosedLowerCentralTerm G 2) (ClosedLowerCentralTerm G 1) (descentField1 1 le_rfl) α Q)
      (isClosed_powerCongruenceSubgroup _ _ _ _ _ (closedLowerCentralSeries_isClosed 1) (closedLowerCentralSeries_isClosed 2) hα) (fun i => by
        show x i ∈ ClosedLowerCentralTerm G 1 ∧ be (x i) * (x i ^ Q)⁻¹ ∈ ClosedLowerCentralTerm G 2
        refine ⟨mem_closedLowerCentralSeries_one _, ?_⟩
        rw [hbe i]; exact mul_mul_inv_mul_inv_mem_closedLowerCentralSeries_succ le_rfl (mem_closedLowerCentralSeries_one (g i)) (x i ^ Q)) y
    exact (show y ∈ ClosedLowerCentralTerm G 1 ∧ be y * (y ^ Q)⁻¹ ∈ ClosedLowerCentralTerm G 2 from hS).2
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro y _; simpa using base y
  | succ k hk ih =>
    haveI := closedLowerCentralSeries_normal (G := G) (k + 2)
    have hle : (⊤ : Subgroup G).lowerCentralSeries k ≤
        powerCongruenceSubgroup (ClosedLowerCentralTerm G (k + 2)) (ClosedLowerCentralTerm G (k + 1)) (descentField1 (k + 1) (by omega)) α (Q ^ (k + 1)) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro a ha h _
      have haG : a ∈ ClosedLowerCentralTerm G (m + 1) := by
        unfold ClosedLowerCentralTerm; simpa using Subgroup.le_topologicalClosure _ ha
      show ⁅a, h⁆ ∈ ClosedLowerCentralTerm G (m + 1 + 1) ∧
        be ⁅a, h⁆ * (⁅a, h⁆ ^ (Q ^ (m + 1 + 1)))⁻¹ ∈ ClosedLowerCentralTerm G (m + 1 + 2)
      refine ⟨descentField1 (m + 1) hk a haG h, ?_⟩
      rw [mul_inv_mem_iff_quotient_mk_eq]
      exact map_commutator_eq_commutator_pow_mod (QuotientGroup.mk' (ClosedLowerCentralTerm G (m + 1 + 2))) hk
        (fun z hz => by rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hz)
        α Q haG (ih a haG) (base h) (by show be a = be a * _ * _; group)
        (by show be h = be h * _ * _; group)
    intro y hy
    have hy' : y ∈ ((⊤ : Subgroup G).lowerCentralSeries k).topologicalClosure := by
      simpa [ClosedLowerCentralTerm] using hy
    have hS := Subgroup.topologicalClosure_minimal _ hle (isClosed_powerCongruenceSubgroup _ _ _ _ _
      (closedLowerCentralSeries_isClosed _) (closedLowerCentralSeries_isClosed _) hα) hy'
    exact (show y ∈ ClosedLowerCentralTerm G (k + 1) ∧ be y * (y ^ (Q ^ (k + 1)))⁻¹ ∈ ClosedLowerCentralTerm G (k + 2) from hS).2

end HelpE0

theorem powerMapOnLowerCentralGraded_holds : PowerMapOnLowerCentralGraded := by
  intro G _ _ _ _ ι x i0 hG
  exact ⟨fun be Q g hbe j hj y hy => apply_mul_pow_inv_mem_lowerCentral_succ hG be Q g hbe j hj y hy,
    apply_mul_inv_mem_lowerCentral_succ_of_base_eq_one G ι x i0 hG⟩

end NrLE
end G
end PadicSections

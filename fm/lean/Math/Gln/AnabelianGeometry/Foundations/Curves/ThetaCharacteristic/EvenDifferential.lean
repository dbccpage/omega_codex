import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch

noncomputable section
open Classical

namespace PadicSections.G
open B K

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem repartition_sq_mem_two_smul {D : HDiv k F} {a : HPlace k F → F} (ha : a ∈ RrA D) :
    (a ^ 2) ∈ RrA (2 • D) := by
  rw [mem_repartitions_iff] at ha ⊢
  intro V t ht
  have h := ha V t ht
  rw [Pi.pow_apply, map_pow]
  calc V.1.valuation (a V) ^ 2 ≤ (V.1.valuation t ^ (-(D V))) ^ 2 :=
        pow_le_pow_left₀ zero_le h 2
    _ = V.1.valuation t ^ (-((2 • D) V)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; simp; ring

theorem sq_mem_repartitions (hb : FunctionFieldBasicFacts k F) (a : RepartitionSpace k F) :
    (a : HPlace k F → F) ^ 2 ∈ RepartitionSpace k F := by
  obtain ⟨D, hD⟩ := repartition_mem_some_bound k F hb a a.2
  exact mem_repartitionSpace_of_mem_repartitions (repartition_sq_mem_two_smul hD)

def RepartitionSquare (hb : FunctionFieldBasicFacts k F) (a : RepartitionSpace k F) : RepartitionSpace k F :=
  ⟨(a : HPlace k F → F) ^ 2, sq_mem_repartitions hb a⟩

theorem repartitionSquare_coe (hb : FunctionFieldBasicFacts k F) (a : RepartitionSpace k F) :
    ((RepartitionSquare hb a : RepartitionSpace k F) : HPlace k F → F) = (a : HPlace k F → F) ^ 2 := rfl

theorem update_one_mem_repartition_zero (V : HPlace k F) :
    Function.update (0 : HPlace k F → F) V 1 ∈ RrA (0 : HDiv k F) := by
  rw [mem_repartitions_iff]
  intro U t' _
  by_cases h : U = V
  · subst h; simp
  · rw [Function.update_of_ne h]; simp

theorem even_divisor_of_weilDifferential_sq_eq_zero (hb : FunctionFieldBasicFacts k F) {ω : Module.Dual k (RepartitionSpace k F)} {W : HDiv k F}
    (hW : ∀ D, ω ∈ WeilDifferentialsOfDivisor D ↔ D ≤ W) (h0 : ∀ a : RepartitionSpace k F, ω (RepartitionSquare hb a) = 0)
    (V : HPlace k F) : Even (W V) := by
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  obtain ⟨j, hj⟩ := hodd
  obtain ⟨t, ht⟩ := hb.1 V
  have ht0 : t ≠ 0 := by
    intro h; exact Voc_unif_ne_zero V ht (by rw [h, map_zero])
  obtain ⟨he1, -, heq⟩ := repartitionSpace_add_place k F hb W V t ht
  have hn : ω ∉ WeilDifferentialsOfDivisor (W + Finsupp.single V 1) := by
    rw [hW]; intro hle; have := hle V; simp at this
  have hin : ω ∈ WeilDifferentialsOfDivisor W := (hW W).2 le_rfl
  let e : RepartitionSpace k F := ⟨RrE W V t, mem_repartitionSpace_of_mem_repartitions he1⟩
  have hne : ω e ≠ 0 := by
    intro hz; apply hn
    intro a ha
    rcases ha with ha | ha
    · rw [heq, Submodule.mem_sup] at ha
      obtain ⟨x, hx, y, hy, hxy⟩ := ha
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have : a = ⟨x, mem_repartitionSpace_of_mem_repartitions hx⟩ + c • e := Subtype.ext (by rw [← hxy]; rfl)
      rw [this, map_add, map_smul, hz, smul_zero, add_zero]
      exact hin _ (Or.inl hx)
    · exact hin a (Or.inr ha)
  let u : RepartitionSpace k F := ⟨_, mem_repartitionSpace_of_mem_repartitions (update_one_mem_repartition_zero V)⟩
  apply hne
  have hs : e = RepartitionSquare hb ((t ^ (-(j + 1)) : F) • u) := by
    apply Subtype.ext
    funext U
    rw [repartitionSquare_coe]
    show RrE W V t U = ((t ^ (-(j + 1)) : F) • (Function.update (0 : HPlace k F → F) V 1)) U ^ 2
    unfold RrE
    by_cases h : U = V
    · subst h
      simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, mul_one]
      rw [hj, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    · simp [Function.update_of_ne h]
  rw [hs]; exact h0 _

end PadicSections.G

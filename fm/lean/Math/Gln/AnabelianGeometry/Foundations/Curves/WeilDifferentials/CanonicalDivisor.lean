import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.RankOne

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.K

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mem_repartitions_of_mem_adeleSpace₂ {D : HDiv k F} {x : HPlace k F → F} (hx : x ∈ RrA D) : x ∈ RepartitionSpace k F :=
  Submodule.subset_span (Set.mem_iUnion.2 ⟨D, hx⟩)

theorem weilDifferentialsOfDivisor_anti {D D' : HDiv k F} (h : D ≤ D') {ω : Module.Dual k (RepartitionSpace k F)}
    (hω : ω ∈ WeilDifferentialsOfDivisor D') : ω ∈ WeilDifferentialsOfDivisor D := by
  intro a ha
  apply hω a
  rcases ha with ha | ha
  · exact Or.inl (repartitions_le_of_le h ha)
  · exact Or.inr ha

theorem mem_weilDifferentialsOfDivisor_sup {D D' : HDiv k F} {ω : Module.Dual k (RepartitionSpace k F)} (hω : ω ∈ WeilDifferentialsOfDivisor D)
    (hω' : ω ∈ WeilDifferentialsOfDivisor D') : ω ∈ WeilDifferentialsOfDivisor (D ⊔ D') := by
  intro a ha
  rcases ha with ha | ha
  · rw [repartitionSpace_sup k F D D'] at ha
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ha
    have e : a = ⟨x, mem_repartitions_of_mem_adeleSpace₂ hx⟩ + ⟨y, mem_repartitions_of_mem_adeleSpace₂ hy⟩ := Subtype.ext hxy.symm
    rw [e, map_add, hω _ (Or.inl hx), hω' _ (Or.inl hy), add_zero]
  · exact hω a (Or.inr ha)

theorem exists_mem_weilDifferentialsOfDivisor_iff_le {g : ℤ} (hH : WeilDifferentialHypotheses k F g) (ω : Module.Dual k (RepartitionSpace k F))
    (D₁ : HDiv k F) (hD₁ : ω ∈ WeilDifferentialsOfDivisor D₁) (hω0 : ω ≠ 0) :
    ∃ K : HDiv k F, ∀ D : HDiv k F, ω ∈ WeilDifferentialsOfDivisor D ↔ D ≤ K := by
  obtain ⟨m, ⟨K, hK, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : HDiv k F, ω ∈ WeilDifferentialsOfDivisor D ∧ HDiv.deg D = z)
    ⟨2 * g - 2, fun z ⟨D, hD, hz⟩ => hz ▸ deg_le_of_weilDifferential_ne_zero hH D ω hD hω0⟩ ⟨_, D₁, hD₁, rfl⟩
  refine ⟨K, fun D => ⟨fun hD => ?_, fun hle => weilDifferentialsOfDivisor_anti hle hK⟩⟩
  have hdeg : HDiv.deg (D ⊔ K) ≤ HDiv.deg K := hmax _ ⟨_, mem_weilDifferentialsOfDivisor_sup hD hK, rfl⟩
  have hEdeg : HDiv.deg (D ⊔ K - K) = HDiv.deg (D ⊔ K) - HDiv.deg K :=
    map_sub (degHom k F) (D ⊔ K) K
  have hE : ∀ W, (D ⊔ K - K) W = D W ⊔ K W - K W := fun W => by
    rw [Finsupp.sub_apply, Finsupp.sup_apply]
  rw [Finsupp.le_def]
  intro V
  by_contra hlt0
  have hlt := not_le.1 hlt0
  have hEV : 0 < (D ⊔ K - K) V := by
    rw [hE]; exact sub_pos.2 (lt_of_lt_of_le hlt le_sup_left)
  have hVs : V ∈ (D ⊔ K - K).support := Finsupp.mem_support_iff.2 hEV.ne'
  have hsum : (D ⊔ K - K) V * ((V.deg : ℕ) : ℤ) ≤ HDiv.deg (D ⊔ K - K) := by
    unfold HDiv.deg Finsupp.sum
    exact Finset.single_le_sum (f := fun W => (D ⊔ K - K) W * ((W.deg : ℕ) : ℤ))
      (fun W _ => mul_nonneg (by rw [hE]; exact sub_nonneg.2 le_sup_right)
        (Int.natCast_nonneg _)) hVs
  have h1 : (1 : ℤ) ≤ V.deg := by exact_mod_cast hH.2.2.2.1 V
  nlinarith

theorem exists_mem_riemannRochSpace_eq_repartitionDualSmul {g : ℤ} (hH : WeilDifferentialHypotheses k F g) (ω : Module.Dual k (RepartitionSpace k F))
    (K : HDiv k F) (hω : ω ≠ 0) (hK : ∀ D : HDiv k F, ω ∈ WeilDifferentialsOfDivisor D ↔ D ≤ K) (D : HDiv k F) :
    ∀ μ ∈ WeilDifferentialsOfDivisor D, ∃ f ∈ LSp (K - D), μ = RepartitionDualSmul f ω := by
  have h4 := weilDifferential_smul_mem.{0}
  have h4a := functional_action_module.{0}
  intro ω' hω'
  have hωm : ω ∈ WeilDifferentialsOfDivisor (D ⊓ K) := (hK _).2 inf_le_right
  have hω'm : ω' ∈ WeilDifferentialsOfDivisor (D ⊓ K) := weilDifferentialsOfDivisor_anti inf_le_left hω'
  obtain ⟨f, rfl⟩ := exists_weilDifferential_eq_repartitionDualSmul hH (D ⊓ K) ω ω' hωm hω'm hω
  by_cases hf : f = 0
  · subst hf
    exact ⟨0, Submodule.zero_mem _, rfl⟩
  · obtain ⟨E, hE⟩ := hH.2.1 f hf
    have hinv : f⁻¹ ∈ LSp E := Submodule.subset_span (show InL E f⁻¹ from fun V t ht =>
      le_of_eq (by rw [map_inv₀, hE V t ht, zpow_neg]))
    have h1 := h4 k F D E f⁻¹ _ hinv hω'
    rw [← (h4a k F f⁻¹ f 1 ω ω).2.1, inv_mul_cancel₀ hf, (h4a k F 1 1 1 ω ω).1] at h1
    have hle : D - E ≤ K := (hK _).1 h1
    refine ⟨f, Submodule.subset_span (show InL (K - D) f from fun V t ht => ?_), rfl⟩
    rw [hE V t ht]
    have hm : -((K - D) V) ≤ E V := by
      have := Finsupp.le_def.1 hle V
      simp only [Finsupp.coe_sub, Pi.sub_apply] at this ⊢
      omega
    obtain ⟨j, hj⟩ : ∃ j : ℕ, E V = -((K - D) V) + j := ⟨(E V + (K - D) V).toNat, by omega⟩
    rw [hj, zpow_add₀ (Voc_unif_ne_zero V ht), zpow_natCast]
    exact mul_le_of_le_one_right' (pow_le_one' ht.1.le j)

theorem exists_weilDifferential_ne_zero {g : ℤ} (hH : WeilDifferentialHypotheses k F g) :
    ∃ (D : HDiv k F) (ω : Module.Dual k (RepartitionSpace k F)), ω ∈ WeilDifferentialsOfDivisor D ∧ ω ≠ 0 := by
  have h3 := weilDifferentialDimFormula_of_hypotheses hH
  obtain ⟨-, -, -, hdeg1, ⟨V⟩, -⟩ := hH
  set D : HDiv k F := Finsupp.single V (-(((2 - g).toNat : ℕ) : ℤ)) with hD
  obtain ⟨_, hr⟩ := h3 D
  have hdeg : HDiv.deg D = -(((2 - g).toNat : ℕ) : ℤ) * V.deg := deg_single_eq_mul_deg₃ V _
  have hn : (2 - g) ≤ (((2 - g).toNat : ℕ) : ℤ) := Int.self_le_toNat _
  have h1 : (1 : ℤ) ≤ V.deg := by exact_mod_cast hdeg1 V
  have h0 : (0 : ℤ) ≤ (((2 - g).toNat : ℕ) : ℤ) := Int.natCast_nonneg _
  have hpos : 0 < Module.finrank k (WeilDifferentialsOfDivisor D) := by
    have : (0 : ℤ) < Module.finrank k (WeilDifferentialsOfDivisor D) := by
      rw [hr, hdeg]
      have : (0 : ℤ) ≤ Module.finrank k (LSp D) := Int.natCast_nonneg _
      nlinarith
    exact_mod_cast this
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨ω, hω⟩ := exists_ne (0 : WeilDifferentialsOfDivisor D)
  exact ⟨D, ω, ω.2, fun h => hω (Subtype.ext h)⟩

theorem weilDifferentialMaxDivisor_of_hypotheses {g : ℤ} (hH : WeilDifferentialHypotheses k F g) : WeilDifferentialMaxDivisor k F := by
  obtain ⟨D₁, ω, hω, hω0⟩ := exists_weilDifferential_ne_zero hH
  obtain ⟨K, hK⟩ := exists_mem_weilDifferentialsOfDivisor_iff_le hH ω D₁ hω hω0
  exact ⟨K, ω, hω0, hK, exists_mem_riemannRochSpace_eq_repartitionDualSmul hH ω K hω0 hK⟩

end G
end PadicSections

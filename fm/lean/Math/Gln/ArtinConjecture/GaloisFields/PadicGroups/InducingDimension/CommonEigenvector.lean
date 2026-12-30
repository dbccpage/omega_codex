import Mathlib
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducingDimensionUpperBound

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem common_eig (F : Set (V →ₗ[ℂ] V)) : ∀ (d : ℕ) (W : Submodule ℂ V), Module.finrank ℂ W = d → W ≠ ⊥ →
    (∀ f ∈ F, ∀ w ∈ W, f w ∈ W) → (∀ f ∈ F, ∀ g ∈ F, ∀ w ∈ W, f (g w) = g (f w)) →
    ∃ a ∈ W, a ≠ 0 ∧ ∀ f ∈ F, ∃ c : ℂ, f a = c • a := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro W hd hW hst hc
  by_cases hs : ∀ f ∈ F, ∃ c : ℂ, ∀ w ∈ W, f w = c • w
  · obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    refine ⟨a, ha, ha0, fun f hf => ?_⟩
    obtain ⟨c, hc'⟩ := hs f hf
    exact ⟨c, hc' a ha⟩
  push Not at hs
  obtain ⟨f, hf, hns⟩ := hs
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
  let fW : Module.End ℂ W := f.restrict (fun w hw => hst f hf w hw)
  obtain ⟨c, hcv⟩ := Module.End.exists_eigenvalue fW
  obtain ⟨w0, hw0⟩ := hcv.exists_hasEigenvector
  let W' : Submodule ℂ V := W ⊓ LinearMap.ker (f - c • LinearMap.id)
  have mem' : ∀ w, w ∈ W' ↔ w ∈ W ∧ f w = c • w := fun w => by
    simp only [W', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
  have hW'0 : W' ≠ ⊥ := by
    intro h0
    have hm : (w0 : V) ∈ W' := by
      rw [mem']
      refine ⟨w0.2, ?_⟩
      have := hw0.apply_eq_smul
      exact congrArg Subtype.val this
    rw [h0, Submodule.mem_bot] at hm
    exact hw0.2 (Subtype.ext hm)
  have hlt : W' < W := by
    refine lt_of_le_of_ne inf_le_left fun e => ?_
    obtain ⟨w, hw, hne⟩ := hns c
    have : w ∈ W' := e ▸ hw
    exact hne ((mem' w).1 this).2
  have hdlt : Module.finrank ℂ W' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
  refine (ih _ hdlt W' rfl hW'0 ?_ ?_).imp fun a ha => ⟨(mem' a).1 ha.1 |>.1, ha.2.1, ha.2.2⟩
  · intro g hg w hw
    obtain ⟨hwW, hfw⟩ := (mem' w).1 hw
    rw [mem']
    refine ⟨hst g hg w hwW, ?_⟩
    rw [hc f hf g hg w hwW, hfw, map_smul]
  · intro g hg h hh w hw
    exact hc g hg h hh w ((mem' w).1 hw).1

theorem common_eig' (F : Set (V →ₗ[ℂ] V)) (W : Submodule ℂ V) (hW : W ≠ ⊥)
    (hst : ∀ f ∈ F, ∀ w ∈ W, f w ∈ W) (hc : ∀ f ∈ F, ∀ g ∈ F, ∀ w ∈ W, f (g w) = g (f w)) :
    ∃ a ∈ W, a ≠ 0 ∧ ∀ f ∈ F, ∃ c : ℂ, f a = c • a :=
  common_eig F _ W rfl hW hst hc

theorem dim_le_index {G : Type} [Group G] (r : G → V →ₗ[ℂ] V) (hr : ∀ g h, r (g * h) = r g ∘ₗ r h)
    (N : Subgroup G) [N.FiniteIndex] (a : V) (ha : ∀ m ∈ N, ∃ c : ℂ, r m a = c • a)
    (hspan : Submodule.span ℂ (Set.range fun g => r g a) = ⊤) : Module.finrank ℂ V ≤ N.index := by
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  let b : G ⧸ N → V := fun c => r c.out a
  have hsub : Set.range (fun g => r g a) ⊆ Submodule.span ℂ (Set.range b) := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul N g
    have eg : g = (QuotientGroup.mk g : G ⧸ N).out * (h : G)⁻¹ := by rw [e, mul_assoc, mul_inv_cancel, mul_one]
    obtain ⟨c, hc⟩ := ha (h : G)⁻¹ (N.inv_mem h.2)
    have : r g a = c • b (QuotientGroup.mk g) := by
      conv_lhs => rw [eg]
      rw [hr, LinearMap.comp_apply, hc, map_smul]
    show r g a ∈ _
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have htop : Submodule.span ℂ (Set.range b) = ⊤ := by
    rw [eq_top_iff, ← hspan]
    exact Submodule.span_le.2 hsub
  have h1 := finrank_range_le_card (R := ℂ) b
  rw [Set.finrank, htop, finrank_top] at h1
  rw [Subgroup.index, Nat.card_eq_fintype_card]
  exact h1

end ArtinGaloisProofs.InducingDimensionUpperBound

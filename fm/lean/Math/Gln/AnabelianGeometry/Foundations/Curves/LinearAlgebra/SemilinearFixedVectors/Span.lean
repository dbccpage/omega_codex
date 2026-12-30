import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearAlgebra.SemilinearFixedVectors.Existence

noncomputable section

namespace PadicSections
namespace K

open Polynomial

theorem span_fixed_eq_top_of_semilinear_injective (q : ℕ) {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [IsAlgClosed k] [CharP k q] (hq : q.Prime) (ph : W →+ W)
    (hinj : Function.Injective ph) (hsl : ∀ (c : k) (v : W), ph (c • v) = c ^ q • ph v) :
    Submodule.span k {w | ph w = w} = ⊤ := by
  classical
  set S : Submodule k W := Submodule.span k {w | ph w = w} with hS
  have hroot : ∀ c : k, ∃ d : k, d ^ q = c := fun c => IsAlgClosed.exists_pow_nat_eq c hq.pos
  have hAS : ∀ c : k, ∃ d : k, d - d ^ q = c := by
    intro c
    have hnd : (X ^ q - X + C c : k[X]).natDegree = q := by
      rw [natDegree_add_C, FiniteField.X_pow_card_sub_X_natDegree_eq k hq.one_lt]
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_root (X ^ q - X + C c : k[X])
      (ne_of_gt (natDegree_pos_iff_degree_pos.1 (by rw [hnd]; exact hq.pos)))
    refine ⟨d, ?_⟩
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C] at hd
    linear_combination -hd
  have hmemS : ∀ {n : ℕ} (d : Fin n → k) (g : Fin n → {w | ph w = w}),
      ∑ i, d i • (g i : W) ∈ S :=
    fun d g => Submodule.sum_mem _
      (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (g i).2))
  have P1 : ∀ w ∈ S, ∃ w' ∈ S, ph w' = w := by
    intro w hw
    obtain ⟨n, f, g, rfl⟩ := (Submodule.mem_span_set').1 hw
    have hg : ∀ i, ph (g i : W) = g i := fun i => (g i).2
    choose d hd using fun i => hroot (f i)
    refine ⟨∑ i, d i • (g i : W), hmemS d g, ?_⟩
    rw [map_sum]; apply Finset.sum_congr rfl; intro i _
    rw [hsl, hg, hd]
  have P2 : ∀ w, ph w ∈ S → w ∈ S := by
    intro w hw
    obtain ⟨w', hw'S, hw'⟩ := P1 _ hw
    rw [← hinj hw']; exact hw'S
  have P3 : ∀ w, ph w - w ∈ S → w ∈ S := by
    intro w hw
    obtain ⟨n, f, g, hfg⟩ := (Submodule.mem_span_set').1 hw
    have hg : ∀ i, ph (g i : W) = g i := fun i => (g i).2
    choose d hd using fun i => hAS (f i)
    have hfix : ph (w + ∑ i, d i • (g i : W)) = w + ∑ i, d i • (g i : W) := by
      rw [map_add, map_sum]
      simp only [hsl, hg]
      have : ph w = w + ∑ i, f i • (g i : W) := by rw [hfg]; abel
      rw [this, add_assoc, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro i _
      rw [← add_smul, ← hd, sub_add_cancel]
    have hu : w + ∑ i, d i • (g i : W) ∈ S := Submodule.subset_span hfix
    have := Submodule.sub_mem _ hu (hmemS d g)
    simpa using this
  by_contra hne
  obtain ⟨C, hSC⟩ := Submodule.exists_isCompl S
  let π : W →ₗ[k] C := LinearMap.linearProjOfIsCompl S C.subtype C.injective_subtype
    (by rw [Submodule.range_subtype]; exact hSC.symm)
  have hπC : ∀ c : C, π (c : W) = c := fun c =>
    LinearMap.linearProjOfIsCompl_apply_left _ _ _ _ c
  have hπS : ∀ w, π w = 0 ↔ w ∈ S := by
    intro w; rw [← LinearMap.mem_ker, LinearMap.ker_linearProjOfIsCompl]
  let ph' : C →+ C := π.toAddMonoidHom.comp (ph.comp C.subtype.toAddMonoidHom)
  have hph' : ∀ c : C, ph' c = π (ph (c : W)) := fun _ => rfl
  have hsl' : ∀ (a : k) (c : C), ph' (a • c) = a ^ q • ph' c := by
    intro a c; rw [hph', hph', Submodule.coe_smul, hsl, map_smul]
  have hdis : ∀ w ∈ S, w ∈ C → w = 0 := Submodule.disjoint_def.1 hSC.disjoint
  have hinj' : Function.Injective ph' := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    rw [hph', hπS] at hc
    exact Submodule.coe_eq_zero.1 (hdis _ (P2 _ hc) c.2)
  have hCbot : C ≠ ⊥ := by
    intro hC; apply hne; rw [← hSC.sup_eq_top, hC, sup_bot_eq]
  obtain ⟨x, hxC, hx0⟩ := (Submodule.ne_bot_iff C).1 hCbot
  obtain ⟨w, hw0, hw⟩ := exists_ne_zero_fixed_of_semilinear_injective₂ q hq ph' hinj' hsl' ⟨x, hxC⟩
    (by intro h; apply hx0; have := congrArg Subtype.val h; simpa using this)
  have h1 : ph (w : W) - w ∈ S := by
    rw [← hπS, map_sub, hπC]; rw [hph'] at hw; rw [hw, sub_self]
  exact hw0 (Submodule.coe_eq_zero.1 (hdis _ (P3 _ h1) w.2))

end K
end PadicSections

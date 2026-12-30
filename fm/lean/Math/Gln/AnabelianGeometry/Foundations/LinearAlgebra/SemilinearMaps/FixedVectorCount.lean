import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearMaps.FixedVectors

noncomputable section

namespace PadicSections
namespace G
namespace SemilinearFixedCount

open Polynomial

theorem span (q : ℕ) {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [IsAlgClosed k] (hq2 : 2 ≤ q) (hq0 : (q : k) = 0) (ph : W →+ W)
    (hinj : Function.Injective ph) (hsl : ∀ (c : k) (v : W), ph (c • v) = c ^ q • ph v) :
    Submodule.span k {w | ph w = w} = ⊤ := by
  classical
  set S : Submodule k W := Submodule.span k {w | ph w = w} with hS
  have hroot : ∀ c : k, ∃ d : k, d ^ q = c := fun c => IsAlgClosed.exists_pow_nat_eq c (by omega)
  have hAS : ∀ c : k, ∃ d : k, d - d ^ q = c := by
    intro c
    have hnd : (X ^ q - X + C c : k[X]).natDegree = q := by
      rw [natDegree_add_C, FiniteField.X_pow_card_sub_X_natDegree_eq k (by omega)]
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_root (X ^ q - X + C c : k[X])
      (ne_of_gt (natDegree_pos_iff_degree_pos.1 (by rw [hnd]; omega)))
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
  obtain ⟨w, hw0, hw⟩ := SemilinearFixedVectorExists.fix q hq2 hq0 ph' hinj' hsl' ⟨x, hxC⟩
    (by intro h; apply hx0; have := congrArg Subtype.val h; simpa using this)
  have h1 : ph (w : W) - w ∈ S := by
    rw [← hπS, map_sub, hπC]; rw [hph'] at hw; rw [hw, sub_self]
  exact hw0 (Submodule.coe_eq_zero.1 (hdis _ (P3 _ h1) w.2))

theorem basis (q : ℕ) {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [IsAlgClosed k] (hq2 : 2 ≤ q) (hq0 : (q : k) = 0) (ph : W →+ W)
    (hinj : Function.Injective ph) (hsl : ∀ (c : k) (v : W), ph (c • v) = c ^ q • ph v) :
    ∃ b : Module.Basis (Fin (Module.finrank k W)) k W, (∀ i, ph (b i) = b i) ∧
      ∀ v, ph v = v → ∀ i, b.repr v i ^ q = b.repr v i := by
  classical
  have hspan := span q hq2 hq0 ph hinj hsl
  obtain ⟨B, hBF, hBspan, hBli⟩ := exists_linearIndependent k {w : W | ph w = w}
  have hsp : ⊤ ≤ Submodule.span k (Set.range ((↑) : B → W)) := by
    rw [Subtype.range_coe, hBspan, hspan]
  let bB := Module.Basis.mk hBli hsp
  let b := bB.reindex (bB.indexEquiv (Module.finBasis k W))
  have hb : ∀ i, ph (b i) = b i := by
    intro i
    have : (b i : W) ∈ B := by
      simp only [b, bB, Module.Basis.reindex_apply, Module.Basis.mk_apply]
      exact Subtype.mem _
    exact hBF this
  refine ⟨b, hb, ?_⟩
  intro v hv i
  have hsum : ∑ j, (b.repr v j ^ q - b.repr v j) • b j = 0 := by
    have h1 : ph v = ∑ j, b.repr v j ^ q • b j := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]; apply Finset.sum_congr rfl; intro j _; rw [hsl, hb]
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← h1, hv, b.sum_repr, sub_self]
  exact sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 b.linearIndependent) _ hsum i)

theorem card_S (q : ℕ) (k : Type) [Field k] [IsAlgClosed k] (hq2 : 2 ≤ q) (hq0 : (q : k) = 0) :
    Nat.card {c : k // c ^ q = c} = q := by
  classical
  set P : k[X] := X ^ q - X with hP
  have hdeg : P.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq k (by omega)
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k (by omega)
  have hsep : P.Separable := by
    rw [separable_def]
    have : derivative P = -1 := by simp [hP, derivative_X_pow, hq0]
    rw [this]; exact isCoprime_one_right.neg_right
  have hnd := nodup_roots hsep
  have hcard : P.roots.toFinset.card = q := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have e : {c : k // c ^ q = c} ≃ P.roots.toFinset := Equiv.subtypeEquivRight (fun c => by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, hP, eval_sub, eval_pow, eval_X, sub_eq_zero])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hcard]

theorem count (q : ℕ) {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [IsAlgClosed k] (hq2 : 2 ≤ q) (hq0 : (q : k) = 0) (ph : W →+ W)
    (hinj : Function.Injective ph) (hsl : ∀ (c : k) (v : W), ph (c • v) = c ^ q • ph v) :
    Finite {w : W // ph w = w} ∧ Nat.card {w : W // ph w = w} = q ^ Module.finrank k W := by
  obtain ⟨b, hbfix, hbrep⟩ := basis q hq2 hq0 ph hinj hsl
  let S := {c : k // c ^ q = c}
  let T : {w : W // ph w = w} ≃ (Fin (Module.finrank k W) → S) :=
    { toFun := fun w i => ⟨b.repr w.1 i, hbrep w.1 w.2 i⟩
      invFun := fun a => ⟨∑ i, (a i : k) • b i, by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsl, hbfix, (a i).2]⟩
      left_inv := fun w => Subtype.ext (b.sum_repr w.1)
      right_inv := fun a => funext fun i => Subtype.ext (by
        simp only
        rw [b.repr_sum_self]) }
  have hS : Nat.card S = q := card_S q k hq2 hq0
  have hSf : Finite S := Nat.finite_of_card_ne_zero (by rw [hS]; omega)
  refine ⟨Finite.of_equiv _ T.symm, ?_⟩
  rw [Nat.card_congr T, Nat.card_fun, hS, Nat.card_eq_fintype_card, Fintype.card_fin]

end SemilinearFixedCount
end G
end PadicSections

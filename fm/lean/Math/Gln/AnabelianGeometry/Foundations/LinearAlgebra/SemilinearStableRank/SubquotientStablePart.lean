import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.Statements

namespace PadicSections
namespace G

section CoreAux
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V] (T : V →+ V)

private lemma addMonoidHom_iterate_map_zero₂ (i : ℕ) : T^[i] 0 = 0 := Function.iterate_fixed (map_zero T) i

private lemma addMonoidHom_iterate_map_add₂ : ∀ (i : ℕ) (a b : V), T^[i] (a + b) = T^[i] a + T^[i] b := by
  intro i
  induction i with
  | zero => intro a b; rfl
  | succ i ih =>
    intro a b
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      map_add, ih]

private lemma exists_surjective_iterate_map_smul {σ : RingAut k} (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) :
    ∀ i : ℕ, ∃ f : k → k, Function.Surjective f ∧ ∀ (c : k) (v : V), T^[i] (c • v) = f c • T^[i] v := by
  intro i
  induction i with
  | zero => exact ⟨id, Function.surjective_id, fun c v => rfl⟩
  | succ i ih =>
    obtain ⟨f, hf, hfe⟩ := ih
    refine ⟨f ∘ σ, hf.comp σ.surjective, fun c v => ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hT, hfe]
    rfl

private def coreImS {σ : RingAut k} (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (W : Submodule k V) (i : ℕ) : Submodule k V where
  carrier := T^[i] '' (W : Set V)
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, W.add_mem ha hb, addMonoidHom_iterate_map_add₂ T i a b⟩
  zero_mem' := ⟨0, W.zero_mem, addMonoidHom_iterate_map_zero₂ T i⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    obtain ⟨f, hf, hfe⟩ := exists_surjective_iterate_map_smul T hT i
    obtain ⟨c', rfl⟩ := hf c
    exact ⟨c' • a, W.smul_mem c' ha, hfe c' a⟩

private lemma coreImS_coe {σ : RingAut k} (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (W : Submodule k V) (i : ℕ) : (coreImS T hT W i : Set V) = T^[i] '' (W : Set V) := rfl

private def coreKer {σ : RingAut k} (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (i : ℕ) : Submodule k V where
  carrier := {v | T^[i] v = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [addMonoidHom_iterate_map_add₂, ha, hb, add_zero]
  zero_mem' := addMonoidHom_iterate_map_zero₂ T i
  smul_mem' := by
    intro c v hv
    obtain ⟨f, -, hfe⟩ := exists_surjective_iterate_map_smul T hT i
    simp only [Set.mem_ofPred_eq] at *
    rw [hfe, hv, smul_zero]

private lemma core_img_succ_sub (W : Set V) (hW : Set.MapsTo T W W) (i : ℕ) :
    T^[i+1] '' W ⊆ T^[i] '' W := by
  rw [Function.iterate_succ, Set.image_comp]
  exact Set.image_mono hW.image_subset

private lemma core_iter_img (W : Set V) (hW : T '' W = W) : ∀ i : ℕ, T^[i] '' W = W := by
  intro i
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ, Set.image_comp, hW, ih]

private lemma core_range_anti {i j : ℕ} (h : i ≤ j) : Set.range (T^[j]) ⊆ Set.range (T^[i]) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rintro _ ⟨x, rfl⟩
  exact ⟨T^[d] x, (Function.iterate_add_apply T i d x).symm⟩

end CoreAux


section CoreMain
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (T : V →+ V)

private lemma core_stab {σ : RingAut k} (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (W : Submodule k V) (hW : Set.MapsTo T (W : Set V) W) :
    ∃ n, ∀ m, n ≤ m → coreImS T hT W m = coreImS T hT W n := by
  have hanti : Antitone (coreImS T hT W) :=
    antitone_nat_of_succ_le (fun i x hx => core_img_succ_sub T (W : Set V) hW i hx)
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := k) (M := V)
    ⟨fun i => OrderDual.toDual (coreImS T hT W i), fun a b h => hanti h⟩
  exact ⟨n, fun m hm => (congrArg OrderDual.ofDual (hn m hm)).symm⟩

omit [FiniteDimensional k V] in
private lemma core_range_eq {σ : RingAut k} (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (i : ℕ) : (coreImS T hT ⊤ i : Set V) = Set.range (T^[i]) := by
  rw [coreImS_coe, Submodule.top_coe, Set.image_univ]

private lemma core_n {σ : RingAut k} (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) :
    ∃ n, (∀ m, n ≤ m → Set.range (T^[m]) = Set.range (T^[n])) ∧ stablePartSet T = Set.range (T^[n]) := by
  have hM : Set.MapsTo T ((⊤ : Submodule k V) : Set V) ((⊤ : Submodule k V) : Set V) := by
    intro x _; simp
  obtain ⟨n, hn⟩ := core_stab T hT ⊤ hM
  have hst : ∀ m, n ≤ m → Set.range (T^[m]) = Set.range (T^[n]) := fun m hm => by
    rw [← core_range_eq T hT m, ← core_range_eq T hT n, hn m hm]
  refine ⟨n, hst, ?_⟩
  ext x
  simp only [stablePartSet, Set.mem_iInter]
  constructor
  · intro hx; exact hx n
  · intro hx i
    rcases le_total i n with h | h
    · exact core_range_anti T h hx
    · rw [hst i h]; exact hx

private lemma core_inj_of_surj {σ : RingAut k} (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (W : Submodule k V) (hW : T '' (W : Set V) = W) : Set.InjOn T (W : Set V) := by
  have hWi := core_iter_img T (W : Set V) hW
  have hmono : Monotone (coreKer T hT) := by
    intro i j h v hv
    have hv' : T^[i] v = 0 := hv
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    show T^[i + d] v = 0
    rw [add_comm, Function.iterate_add_apply, hv', addMonoidHom_iterate_map_zero₂]
  obtain ⟨j, hj⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance
    (⟨coreKer T hT, hmono⟩ : ℕ →o Submodule k V)
  have hk : coreKer T hT j = coreKer T hT (j + 1) := hj (j + 1) (Nat.le_succ j)
  intro a ha b hb hab
  have hv : T (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hab' : a - b ∈ T^[j] '' (W : Set V) := by rw [hWi j]; exact W.sub_mem ha hb
  obtain ⟨u, -, hue⟩ := hab'
  have hu1 : u ∈ coreKer T hT (j + 1) := by
    show T^[j + 1] u = 0
    rw [Function.iterate_succ_apply', hue, hv]
  rw [← hk] at hu1
  have hu0 : T^[j] u = 0 := hu1
  rw [hu0] at hue
  exact (sub_eq_zero.mp hue.symm)

private lemma core_surj_of_inj {σ : RingAut k} (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (W : Submodule k V) (hM : Set.MapsTo T (W : Set V) W) (hI : Set.InjOn T (W : Set V)) :
    T '' (W : Set V) = W := by
  refine Set.Subset.antisymm hM.image_subset ?_
  obtain ⟨j, hj⟩ := core_stab T hT W hM
  intro w hw
  have hc : (coreImS T hT W (j + 1) : Set V) = coreImS T hT W j :=
    congrArg (fun S : Submodule k V => (S : Set V)) (hj (j + 1) (Nat.le_succ j))
  have h1 : T^[j] w ∈ (coreImS T hT W (j + 1) : Set V) := by
    rw [hc]; exact ⟨w, hw, rfl⟩
  rw [coreImS_coe] at h1
  obtain ⟨u, hu, hue⟩ := h1
  rw [Function.iterate_succ_apply] at hue
  exact ⟨u, hu, hI.iterate hM j (hM hu) hw hue⟩

end CoreMain

theorem stableRank_core (k : Type) [Field k] (σ : RingAut k) (V : Type) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) :
    ∃ U : Submodule k V, (U : Set V) = stablePartSet T ∧ T '' (U : Set V) = U ∧
      ∀ U' : Submodule k V, T '' (U' : Set V) = U' → U' ≤ U := by
  obtain ⟨n, hst, hS⟩ := core_n T hT
  refine ⟨coreImS T hT ⊤ n, ?_, ?_, ?_⟩
  · rw [core_range_eq, hS]
  · rw [core_range_eq, ← Set.range_comp, ← Function.iterate_succ', hst (n + 1) (Nat.le_succ n)]
  · intro U' hU'
    have hsub : ∀ i : ℕ, (U' : Set V) ⊆ Set.range (T^[i]) := by
      intro i
      induction i with
      | zero => intro x _; exact ⟨x, rfl⟩
      | succ i ih =>
        intro x hx
        rw [← hU'] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨z, rfl⟩ := ih hy
        exact ⟨z, Function.iterate_succ_apply' T i z⟩
    intro x hx
    rw [← SetLike.mem_coe, core_range_eq]
    exact hsub n hx

theorem stableRank_sub (k : Type) [Field k] (σ : RingAut k) (V : Type) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) :
    ∀ U' : Submodule k V, (∀ v ∈ U', T v ∈ U') →
      (⋂ i : ℕ, T^[i] '' (U' : Set V)) = stablePartSet T ∩ U' ∧
      (⋂ i : ℕ, (Submodule.mkQ U') '' Set.range (T^[i])) = (Submodule.mkQ U') '' stablePartSet T := by
  intro U' hU'
  obtain ⟨n, hst, hS⟩ := core_n T hT
  have hsubS : ∀ i : ℕ, stablePartSet T ⊆ Set.range (T^[i]) := fun i z hz => by
    simp only [stablePartSet, Set.mem_iInter] at hz; exact hz i
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · intro hx
      have hx' := Set.mem_iInter.1 hx
      refine ⟨?_, ?_⟩
      · simp only [stablePartSet, Set.mem_iInter]
        exact fun i => Set.image_subset_range _ _ (hx' i)
      · simpa using hx' 0
    · rintro ⟨hxS, hxU⟩
      obtain ⟨W, hWc⟩ : ∃ W : Submodule k V, (W : Set V) = Set.range (T^[n]) ∩ U' :=
        ⟨coreImS T hT ⊤ n ⊓ U', by rw [Submodule.coe_inf, core_range_eq]⟩
      have hsurjU : T '' Set.range (T^[n]) = Set.range (T^[n]) := by
        rw [← Set.range_comp, ← Function.iterate_succ', hst (n + 1) (Nat.le_succ n)]
      have hinjU : Set.InjOn T (Set.range (T^[n])) := by
        have := core_inj_of_surj T hT (coreImS T hT ⊤ n) (by rw [core_range_eq]; exact hsurjU)
        rwa [core_range_eq] at this
      have hM : Set.MapsTo T (W : Set V) W := by
        rw [hWc]
        rintro v ⟨hv1, hv2⟩
        refine ⟨?_, hU' v hv2⟩
        rw [← hsurjU]
        exact Set.mem_image_of_mem T hv1
      have hI : Set.InjOn T (W : Set V) := hinjU.mono (by rw [hWc]; exact Set.inter_subset_left)
      have hWi := core_iter_img T (W : Set V) (core_surj_of_inj T hT W hM hI)
      have hxW : x ∈ (W : Set V) := by rw [hWc, ← hS]; exact ⟨hxS, hxU⟩
      refine Set.mem_iInter.2 fun i => ?_
      rw [← hWi i] at hxW
      exact Set.image_mono (by rw [hWc]; exact Set.inter_subset_right) hxW
  · ext y
    constructor
    · intro hy
      have := Set.mem_iInter.1 hy n
      rw [hS]; exact this
    · intro hy
      exact Set.mem_iInter.2 fun i => Set.image_mono (hsubS i) hy

end G
end PadicSections

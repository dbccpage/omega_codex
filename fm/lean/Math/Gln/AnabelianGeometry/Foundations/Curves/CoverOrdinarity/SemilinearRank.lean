import Mathlib

noncomputable section
open Classical
namespace PadicSections.G.Mv

theorem injOn_iff_finrank_span_image_eq {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (p : ℕ) [Fact p.Prime]
    [CharP Ω p] [PerfectRing Ω p] (T : F → F) (hadd : ∀ x y, T (x + y) = T x + T y)
    (hsm : ∀ (c : Ω) (x : F), T ((c ^ p) • x) = c • T x) (V : Submodule Ω F) [FiniteDimensional Ω V] :
    (Set.InjOn T V ↔
      Module.finrank Ω (Submodule.span Ω (T '' V)) = Module.finrank Ω V) := by
  let σ : Ω → Ω := fun c => (frobeniusEquiv Ω p).symm c
  have hσ : ∀ c, σ c ^ p = c := fun c => by
    show ((frobeniusEquiv Ω p).symm c) ^ p = c
    rw [← frobenius_def, ← frobeniusEquiv_apply, RingEquiv.apply_symm_apply]
  have hσ0 : ∀ c, σ c = 0 ↔ c = 0 := fun c => by
    constructor
    · intro h; rw [← hσ c, h, zero_pow (Fact.out : p.Prime).ne_zero]
    · intro h; rw [h]; simp [σ]
  have hT0 : T 0 = 0 := by
    have := hadd 0 0; rw [add_zero] at this; exact (add_eq_left.mp this.symm)
  have hTs : ∀ (c : Ω) (x : F), T (c • x) = σ c • T x := fun c x => by
    conv_lhs => rw [← hσ c]
    exact hsm _ _
  have hTsum : ∀ (s : Finset (Fin (Module.finrank Ω V))) (c : Fin (Module.finrank Ω V) → Ω)
      (b : Fin (Module.finrank Ω V) → F), T (∑ i ∈ s, c i • b i) = ∑ i ∈ s, σ (c i) • T (b i) := by
    intro s c b
    induction s using Finset.induction_on with
    | empty => simpa using hT0
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, hTs, ih]
  set n := Module.finrank Ω V
  let bV := Module.finBasis Ω V
  let b : Fin n → F := fun i => (bV i : F)
  have hmemV : ∀ x ∈ V, ∃ c : Fin n → Ω, x = ∑ i, c i • b i := fun x hx => by
    refine ⟨fun i => bV.repr ⟨x, hx⟩ i, ?_⟩
    have := bV.sum_repr ⟨x, hx⟩
    have h2 := congrArg Subtype.val this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  have hbV : ∀ c : Fin n → Ω, ∑ i, c i • b i ∈ V := fun c =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bV i).2
  have hspan : Submodule.span Ω (T '' V) = Submodule.span Ω (Set.range (T ∘ b)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := hmemV x hx
      rw [hTsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨b i, (bV i).2, rfl⟩
  have hli : LinearIndependent Ω (T ∘ b) ↔ Module.finrank Ω (Submodule.span Ω (Set.range (T ∘ b))) = n := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    constructor <;> intro h <;> exact h.symm
  have hσp : ∀ d, σ (d ^ p) = d := fun d => by
    show (frobeniusEquiv Ω p).symm (d ^ p) = d
    rw [← frobenius_def, ← frobeniusEquiv_apply, RingEquiv.symm_apply_apply]
  have hb : LinearIndependent Ω b := bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hsub : ∀ x y, T (x - y) = T x - T y := fun x y => by
    have := hadd (x - y) y; rw [sub_add_cancel] at this; rw [this, add_sub_cancel_right]
  rw [hspan, ← hli, Fintype.linearIndependent_iff]
  constructor
  · intro hinj d hd
    have hx : T (∑ i, (d i ^ p) • b i) = T 0 := by
      rw [hTsum, hT0]
      simp only [hσp]
      exact hd
    have hx0 := hinj (hbV _) (Submodule.zero_mem V) hx
    intro i
    have := (Fintype.linearIndependent_iff.mp hb) (fun i => d i ^ p) hx0 i
    exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp this
  · intro hind x hx y hy hxy
    obtain ⟨c, hc⟩ := hmemV (x - y) (V.sub_mem hx hy)
    have h1 : T (x - y) = 0 := by rw [hsub, hxy, sub_self]
    rw [hc, hTsum] at h1
    have h2 := hind (fun i => σ (c i)) h1
    have h3 : ∀ i, c i = 0 := fun i => (hσ0 (c i)).mp (h2 i)
    have h4 : x - y = 0 := by rw [hc]; simp [h3]
    exact sub_eq_zero.mp h4

end PadicSections.G.Mv

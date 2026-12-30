import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Matrix Function Module Complex
open GaussianFoundations.Lie (IsLie Exp Ad)
open ModelCorollaries.Statement (Rep)

noncomputable section
namespace GeneralLinearForms.Unique
attribute [local instance 100] LieRing.ofAssociativeRing
namespace PinP
variable {G : Cpt} [IsLie G] {r d : ℕ} (π : Rep G d) (X Y X' Y' : CompactLieAlgebra G)

def C : Mat d := HermitianGenerator π X - I • HermitianGenerator π Y
theorem C_zero : C π X 0 = HermitianGenerator π X := by simp [C, hermitianGenerator_zero]
theorem C_add : C π X Y + C π X' Y' = C π (X + X') (Y + Y') := by simp only [C, hermitianGenerator_add, smul_add]; abel
theorem C_star : (C π X Y)ᴴ = C π X (-Y) := by
  simp [C, Hm_map_neg, conjTranspose_sub, conjTranspose_smul, (isHermitian_Hm π X).eq, (isHermitian_Hm π Y).eq]
theorem C_smul (z : ℂ) : z • C π X Y = C π (z.re • X + z.im • Y) (z.re • Y - z.im • X) := by
  simp only [C, hermitianGenerator_add, Hm_map_sub, hermitianGenerator_smul, ← Complex.coe_smul]
  conv_lhs => rw [← re_add_im z]
  match_scalars <;> ring_nf <;> simp
theorem C_real_smul (t : ℝ) : t • C π X Y = C π (t • X) (t • Y) := by rw [← Complex.coe_smul, C_smul]; simp
theorem C_lie : ⁅C π X Y, C π X' Y'⁆ = C π (-(⁅X, Y'⁆ + ⁅Y, X'⁆)) (⁅X, X'⁆ - ⁅Y, Y'⁆) := by
  simp only [C, hermitianGenerator_add, Hm_map_sub, Hm_map_neg, sub_lie, lie_sub, smul_lie, lie_smul, lie_Hm_Hm_eq_neg_I_smul]
  match_scalars <;> ring_nf <;> simp
variable {π X Y X' Y'}
theorem C_inj (i : Injective π) (h : C π X Y = C π X' Y') : X = X' ∧ Y = Y' := by
  have h' := congrArg conjTranspose h
  simp only [C_star] at h'
  have a := congrArg₂ (· + ·) h h'
  simp only [C_add, add_neg_cancel, C_zero, ← two_smul ℝ] at a
  obtain rfl : X = X' := smul_right_injective _ two_ne_zero (Hm_injective_of_injective π i a)
  exact ⟨rfl, Hm_injective_of_injective π i (smul_right_injective _ I_ne_zero (sub_right_inj.1 h))⟩
theorem lie_Hm_C_eq (Z : CompactLieAlgebra G) : ⁅HermitianGenerator π Z, C π X Y⁆ = C π (-⁅Z, Y⁆) ⁅Z, X⁆ := by rw [← C_zero, C_lie]; simp only [zero_lie, add_zero, sub_zero]
variable {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G} {c : RealWeightSpace r}
theorem Root.wt (π : Rep G d) (h : Root j c X Y) : HasWt (HermitianGenerator π ∘ j) c (C π X Y) := fun Z => by
  rw [Function.comp, lie_Hm_C_eq, (h Z).1, (h Z).2, C_real_smul, neg_smul, neg_neg]
theorem root (i : Injective π) (h : HasWt (HermitianGenerator π ∘ j) c (C π X Y)) : Root j c X Y := fun Z => by
  have := h Z
  rw [Function.comp, lie_Hm_C_eq, C_real_smul] at this
  obtain ⟨a, b⟩ := C_inj i this
  exact ⟨b, by rw [neg_smul, ← a, neg_neg]⟩

variable (π) in
def L (S : LieSubalgebra ℝ (CompactLieAlgebra G)) : LieSubalgebra ℂ (Mat d) where
  carrier := {x | ∃ X ∈ S, ∃ Y ∈ S, C π X Y = x}
  add_mem' := by rintro _ _ ⟨X, x, Y, y, rfl⟩ ⟨X', x', Y', y', rfl⟩; exact ⟨_, add_mem x x', _, add_mem y y', (C_add ..).symm⟩
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by rw [C_zero, hermitianGenerator_zero]⟩
  smul_mem' := by
    rintro z _ ⟨X, x, Y, y, rfl⟩
    exact ⟨_, add_mem (S.smul_mem _ x) (S.smul_mem _ y), _, sub_mem (S.smul_mem _ y) (S.smul_mem _ x), (C_smul ..).symm⟩
  lie_mem' := by
    rintro _ _ ⟨X, x, Y, y, rfl⟩ ⟨X', x', Y', y', rfl⟩
    exact ⟨_, neg_mem (add_mem (S.lie_mem x y') (S.lie_mem y x')), _, sub_mem (S.lie_mem x x') (S.lie_mem y y'), (C_lie ..).symm⟩
theorem mem_top : C π X Y ∈ L π ⊤ := ⟨X, trivial, Y, trivial, rfl⟩

theorem cartan (i : Injective π) {H} (t : Torus j) (g : ∀ W, ⁅j H, W⁆ = 0 → W ∈ Set.range j) : Cartan (HermitianGenerator π ∘ j) (L π ⊤) H := by
  refine ⟨toral_hermitianGenerator_comp π j t.lie, (Hm_injective_of_injective π i).comp t.1, fun Z => ⟨_, trivial, _, trivial, C_zero ..⟩, ?_, ?_⟩
  · rintro _ ⟨X, -, Y, -, rfl⟩; rw [C_star]; exact mem_top
  · rintro _ ⟨X, -, Y, -, rfl⟩ h
    rw [Function.comp, lie_Hm_C_eq, ← hermitianGenerator_zero π, ← C_zero] at h
    obtain ⟨a, b⟩ := C_inj i h
    obtain ⟨Z, rfl⟩ := g _ b
    obtain ⟨Z', rfl⟩ := g _ (neg_eq_zero.1 a)
    exact sub_mem (Submodule.subset_span ⟨Z, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Z', rfl⟩))
end PinP

open PinP in
theorem s_pin (h15 : St_simple) (h16 : St_indep) (h19 : St_roots) : St_pin := fun G _ r d j H π i g => by
  have ca := cartan i g.1 ((((h19 G).2.2 r j g.1).2 H).1 g)
  obtain ⟨l, a, h, e, la, no, po, sp, co⟩ := h15 d r _ _ H ca
  have m (k) : e k ∈ L π ⊤ := by rw [sp]; exact LieSubalgebra.subset_lieSpan (.inl (.inr ⟨k, rfl⟩))
  obtain ⟨li, k⟩ := h16.1 d r l _ _ H a h e ca la no fun k => ⟨m k, po k⟩
  choose X _ Y _ E using m
  obtain rfl : (fun k => C π (X k) (Y k)) = e := funext E
  refine ⟨⟨l, a, h, X, Y, g, fun s => ⟨po s, (k s).1⟩, li, fun s => root i (la.2.1 s), fun s t => ?_, fun s X' Y' w => ?_, ?_, ?_⟩, no⟩
  · have := la.2.2 s t
    have e : (if s = t then (HermitianGenerator π ∘ j) (h s) else 0) = C π (if s = t then j (h s) else 0) 0 := by
      rw [C_zero]; split_ifs; exacts [rfl, (hermitianGenerator_zero π).symm]
    simp only [C_star, C_lie] at this
    obtain ⟨p, q⟩ := C_inj i (this.trans (by convert e))
    simp only [lie_neg] at p q
    exact ⟨by rw [← q]; abel, by rw [← p]; abel⟩
  · obtain ⟨z, e⟩ := Submodule.mem_span_singleton.1 ((k s).2 _ mem_top (Root.wt π w))
    rw [C_smul] at e
    exact ⟨z.re, z.im, (C_inj i e).1.symm, (C_inj i e).2.symm⟩
  · rintro c ⟨-, X', Y', n, w⟩
    refine co c _ mem_top (fun z => n ?_) (Root.wt π w)
    rw [← hermitianGenerator_zero π, ← C_zero] at z
    exact (C_inj i z).1
  · refine eq_top_iff.2 fun W _ => ?_
    set S := LieSubalgebra.lieSpan ℝ (CompactLieAlgebra G) (Set.range j ∪ Set.range X ∪ Set.range Y)
    have x (s) : X s ∈ S := LieSubalgebra.subset_lieSpan (.inl (.inr ⟨s, rfl⟩))
    have y (s) : Y s ∈ S := LieSubalgebra.subset_lieSpan (.inr ⟨s, rfl⟩)
    have : L π ⊤ ≤ L π S := by
      rw [sp, LieSubalgebra.lieSpan_le]
      rintro _ ((⟨Z, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩)
      · exact ⟨_, LieSubalgebra.subset_lieSpan (.inl (.inl ⟨Z, rfl⟩)), _, zero_mem _, C_zero ..⟩
      · exact ⟨_, x s, _, y s, rfl⟩
      · exact ⟨_, x s, _, neg_mem (y s), (C_star ..).symm⟩
    obtain ⟨X', x', Y', -, e⟩ := this (mem_top (X := W) (Y := 0))
    exact (C_inj i e).1 ▸ x'

end GeneralLinearForms.Unique

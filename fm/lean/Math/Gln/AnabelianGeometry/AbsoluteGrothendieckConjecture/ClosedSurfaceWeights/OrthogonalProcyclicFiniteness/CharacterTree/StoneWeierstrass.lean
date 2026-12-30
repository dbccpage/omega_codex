import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.Defs

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.CharacterTree
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {X : Type} [TopologicalSpace X] (S : Set (locallyConstantModP p X))

structure isFunctionSubalgebra : Prop where
  one : (1 : locallyConstantModP p X) ∈ S
  add : ∀ f h, f ∈ S → h ∈ S → f + h ∈ S
  mul : ∀ f h, f ∈ S → h ∈ S → f * h ∈ S
  smul : ∀ (s : ZMod p) f, f ∈ S → s • f ∈ S

variable {p S}

theorem isFunctionSubalgebra_const_mem (hS : isFunctionSubalgebra p S) (s : ZMod p) : s • (1 : locallyConstantModP p X) ∈ S :=
  hS.smul s 1 hS.one

theorem isFunctionSubalgebra_sub_mem (hS : isFunctionSubalgebra p S) {f h : locallyConstantModP p X} (hf : f ∈ S) (hh : h ∈ S) : f - h ∈ S := by
  have : f - h = f + (-1 : ZMod p) • h := by
    ext w
    change f w - h w = f w + (-1 : ZMod p) * h w
    ring
  rw [this]; exact hS.add _ _ hf (hS.smul _ _ hh)

theorem isFunctionSubalgebra_pow_mem (hS : isFunctionSubalgebra p S) {f : locallyConstantModP p X} (hf : f ∈ S) (n : ℕ) : f ^ n ∈ S := by
  induction n with
  | zero => simpa using hS.one
  | succ n ih => rw [pow_succ]; exact hS.mul _ _ ih hf

theorem isFunctionSubalgebra_prod_mem (hS : isFunctionSubalgebra p S) {ι : Type} (t : Finset ι) (g : ι → locallyConstantModP p X)
    (hg : ∀ i ∈ t, g i ∈ S) : (∏ i ∈ t, g i) ∈ S := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hS.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact hS.mul _ _ (hg a (Finset.mem_insert_self a t))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem isFunctionSubalgebra_sum_mem (hS : isFunctionSubalgebra p S) {ι : Type} (t : Finset ι) (g : ι → locallyConstantModP p X)
    (hg : ∀ i ∈ t, g i ∈ S) : (∑ i ∈ t, g i) ∈ S := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have e : (0 : ZMod p) • (1 : locallyConstantModP p X) = 0 := by
      ext w
      change (0 : ZMod p) * 1 = 0
      ring
    rw [Finset.sum_empty, ← e]
    exact isFunctionSubalgebra_const_mem hS 0
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hS.add _ _ (hg a (Finset.mem_insert_self a t))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem tr_prod_apply {ι : Type} (t : Finset ι) (g : ι → locallyConstantModP p X) (w : X) :
    (∏ i ∈ t, g i) w = ∏ i ∈ t, g i w :=
  map_prod (LocallyConstant.evalRingHom w) g t

theorem tr_sum_apply {ι : Type} (t : Finset ι) (g : ι → locallyConstantModP p X) (w : X) :
    (∑ i ∈ t, g i) w = ∑ i ∈ t, g i w :=
  map_sum (LocallyConstant.evalRingHom w) g t

def isZeroOneValued (g : locallyConstantModP p X) : Prop := ∀ w, g w = 0 ∨ g w = 1

theorem exists_isZeroOneValued_separating (hS : isFunctionSubalgebra p S) {r : locallyConstantModP p X} (hr : r ∈ S) (x z : X) (hxz : r x ≠ r z) :
    ∃ g ∈ S, g x = 1 ∧ g z = 0 ∧ isZeroOneValued g := by
  have hp := (Fact.out : p.Prime)
  let g : locallyConstantModP p X := 1 - (r - (r x) • (1 : locallyConstantModP p X)) ^ (p - 1)
  have hgv : ∀ w, g w = if r w = r x then 1 else 0 := by
    intro w
    have e1 : g w = 1 - (r w - r x) ^ (p - 1) := by
      show LocallyConstant.evalRingHom w g = _
      simp only [g, map_sub, map_one, map_pow, LocallyConstant.evalRingHom_apply,
        LocallyConstant.smul_apply, LocallyConstant.one_apply, smul_eq_mul, mul_one]
    rw [e1]
    split_ifs with h
    · rw [h, sub_self, zero_pow (by have := hp.two_le; omega), sub_zero]
    · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.2 h), sub_self]
  refine ⟨g, isFunctionSubalgebra_sub_mem hS hS.one (isFunctionSubalgebra_pow_mem hS (isFunctionSubalgebra_sub_mem hS hr (isFunctionSubalgebra_const_mem hS _)) _), ?_, ?_, ?_⟩
  · rw [hgv, if_pos rfl]
  · rw [hgv, if_neg (Ne.symm hxz)]
  · intro w; rw [hgv]; split_ifs <;> simp

theorem tr_B_prod {ι : Type} (t : Finset ι) (g : ι → locallyConstantModP p X) (hg : ∀ i ∈ t, isZeroOneValued (g i)) :
    isZeroOneValued (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => intro w; right; simp
  | insert a t ha ih =>
    intro w
    rw [Finset.prod_insert ha, LocallyConstant.coe_mul, Pi.mul_apply]
    rcases hg a (Finset.mem_insert_self a t) w with h | h
    · left; rw [h, zero_mul]
    · rw [h, one_mul]; exact ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) w

variable [CompactSpace X]

theorem exists_fibre_indicator_mem (hS : isFunctionSubalgebra p S) (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ S, f x ≠ f y)
    (f : locallyConstantModP p X) (s : ZMod p) :
    ∃ H ∈ S, ∀ w, H w = if f w = s then 1 else 0 := by
  classical
  set U : Set X := f ⁻¹' {s} with hU
  have hUo : IsOpen U := f.isLocallyConstant {s}
  have hUc : IsClosed U := f.isLocallyConstant.isClosed_fiber s
  have hA : ∀ x ∈ U, ∃ G ∈ S, G x = 1 ∧ (∀ z ∉ U, G z = 0) ∧ isZeroOneValued G := by
    intro x hx
    have h1 : ∀ z : (Uᶜ : Set X), ∃ g ∈ S, g x = 1 ∧ g z = 0 ∧ isZeroOneValued g := by
      intro z
      have hne : x ≠ z := fun h => z.2 (h ▸ hx)
      obtain ⟨r, hr, hrxz⟩ := hsep x z hne
      exact exists_isZeroOneValued_separating hS hr x z hrxz
    choose g hgS hgx hgz hgB using h1
    have hcov : (Uᶜ : Set X) ⊆ ⋃ z : (Uᶜ : Set X), (g z) ⁻¹' {0} := by
      intro w hw
      exact Set.mem_iUnion.2 ⟨⟨w, hw⟩, hgz ⟨w, hw⟩⟩
    obtain ⟨t, ht⟩ := hUo.isClosed_compl.isCompact.elim_finite_subcover
      (fun z : (Uᶜ : Set X) => (g z) ⁻¹' {0}) (fun z => (g z).isLocallyConstant {0}) hcov
    refine ⟨∏ z ∈ t, g z, isFunctionSubalgebra_prod_mem hS t g (fun z _ => hgS z), ?_, ?_,
      tr_B_prod t g (fun z _ => hgB z)⟩
    · rw [tr_prod_apply]
      exact Finset.prod_eq_one (fun z _ => hgx z)
    · intro w hw
      obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.1 (ht hw)
      rw [tr_prod_apply]
      exact Finset.prod_eq_zero hz hwz
  choose G hGS hGx hGz hGB using hA
  have hcov : U ⊆ ⋃ x : U, (G x x.2) ⁻¹' {1} := by
    intro w hw
    exact Set.mem_iUnion.2 ⟨⟨w, hw⟩, hGx w hw⟩
  obtain ⟨t, ht⟩ := hUc.isCompact.elim_finite_subcover
    (fun x : U => (G x x.2) ⁻¹' {1}) (fun x => (G x x.2).isLocallyConstant {1}) hcov
  let Gt : U → locallyConstantModP p X := fun x => G x x.2
  refine ⟨1 - ∏ x ∈ t, (1 - Gt x),
    isFunctionSubalgebra_sub_mem hS hS.one (isFunctionSubalgebra_prod_mem hS t _ (fun x _ => isFunctionSubalgebra_sub_mem hS hS.one (hGS x x.2))), ?_⟩
  intro w
  have e1 : (1 - ∏ x ∈ t, (1 - Gt x)) w = 1 - ∏ x ∈ t, (1 - Gt x w) := by
    show LocallyConstant.evalRingHom w (1 - ∏ x ∈ t, (1 - Gt x)) = _
    rw [map_sub, map_one, map_prod]
    simp only [map_sub, map_one, LocallyConstant.evalRingHom_apply]
  rw [e1]
  split_ifs with hw
  · obtain ⟨x, hx, hwx⟩ := Set.mem_iUnion₂.1 (ht hw)
    rw [Finset.prod_eq_zero hx, sub_zero]
    rw [show (Gt x) w = 1 from hwx, sub_self]
  · have : ∀ x ∈ t, (1 : ZMod p) - Gt x w = 1 := by
      intro x _
      rw [show (Gt x) w = 0 from hGz x x.2 w hw, sub_zero]
    rw [Finset.prod_eq_one this, sub_self]

theorem stoneWeierstrass_locallyConstant_zmod (hS : isFunctionSubalgebra p S) (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ S, f x ≠ f y)
    (f : locallyConstantModP p X) : f ∈ S := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  choose H hHS hH using fun s : ZMod p => exists_fibre_indicator_mem hS hsep f s
  have he : f = ∑ s : ZMod p, s • H s := by
    ext w
    rw [tr_sum_apply]
    simp only [LocallyConstant.smul_apply, hH, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  rw [he]
  exact isFunctionSubalgebra_sum_mem hS _ _ (fun s _ => hS.smul s _ (hHS s))

end

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.CharacterTree

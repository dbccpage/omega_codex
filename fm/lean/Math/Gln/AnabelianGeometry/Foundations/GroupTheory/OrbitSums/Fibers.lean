import Gln.AnabelianGeometry.Foundations.GroupTheory.OrbitSums.Stabilizers
noncomputable section
open Classical MulAction
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

section
variable {Γ X Y Om : Type} [Group Γ] [MulAction Γ X] [MulAction Γ Y] [Field Om]

theorem fiber_indicator_stabilizer_smul (p : X → Y) (f : X → Om) (hp : ∀ (γ : Γ) x, p (γ • x) = γ • p x)
    (hinv : ∀ (γ : Γ) x, f (γ • x) = f x) (y : Y) (s : stabilizer Γ y) (x : X) :
    {x | p x = y}.indicator f (s • x) = {x | p x = y}.indicator f x := by
  have hs : (s : Γ) • y = y := mem_stabilizer_iff.1 s.2
  rw [Subgroup.smul_def]
  have key : p ((s : Γ) • x) = y ↔ p x = y := by
    rw [hp]
    constructor
    · intro h
      rw [← inv_smul_smul (s : Γ) (p x), h, inv_smul_eq_iff, hs]
    · intro h
      rw [h, hs]
  by_cases h : p x = y
  · rw [Set.indicator_of_mem (s := {x | p x = y}) (key.2 h), Set.indicator_of_mem (s := {x | p x = y}) h, hinv]
  · rw [Set.indicator_of_notMem (s := {x | p x = y}) (fun h' => h (key.1 h')),
      Set.indicator_of_notMem (s := {x | p x = y}) h]

theorem orbitSum_fiber_indicator_eq_sum_filter (p : X → Y) (f : X → Om) (hp : ∀ (γ : Γ) x, p (γ • x) = γ • p x)
    (hinv : ∀ (γ : Γ) x, f (γ • x) = f x) (R : Finset X)
    (hR1 : ∀ r1 ∈ R, ∀ r2 ∈ R, ∀ g : Γ, g • r1 = r2 → r1 = r2)
    (hR2 : ∀ x, f x ≠ 0 → ∃ g : Γ, g • x ∈ R) (O : orbitRel.Quotient Γ Y) :
    gs (stabilizer Γ O.out) ({x | p x = O.out}.indicator f)
      = ∑ r ∈ R.filter (fun r => (Quotient.mk _ (p r) : orbitRel.Quotient Γ Y) = O),
          f r / (Nat.card (stabilizer Γ r) : Om) := by
  let δ : X → Γ := fun r => if h : ∃ γ : Γ, γ • p r = O.out then h.choose else 1
  have hδ : ∀ r, (Quotient.mk _ (p r) : orbitRel.Quotient Γ Y) = O → δ r • p r = O.out := by
    intro r hr
    have ex : ∃ γ : Γ, γ • p r = O.out := exists_smul_eq_of_orbitQuotient_mk_eq (by rw [Quotient.out_eq, hr])
    simp only [δ, dif_pos ex]
    exact ex.choose_spec
  let h' : X → Om := fun x => {x | p x = O.out}.indicator f x
    / (Nat.card (stabilizer (stabilizer Γ O.out) x) : Om)
  have hinv' : ∀ (s : stabilizer Γ O.out) x, h' (s • x) = h' x := by
    intro s x
    simp only [h']
    rw [fiber_indicator_stabilizer_smul p f hp hinv, card_stabilizer_smul₂]
  let P : X → Prop := fun r => (Quotient.mk _ (p r) : orbitRel.Quotient Γ Y) = O
  have hinj : ∀ r1 ∈ R.filter P, ∀ r2 ∈ R.filter P, δ r1 • r1 = δ r2 • r2 → r1 = r2 := by
    intro r1 h1 r2 h2 he
    exact hR1 r1 (Finset.mem_filter.1 h1).1 r2 (Finset.mem_filter.1 h2).1 ((δ r2)⁻¹ * δ r1)
      (by rw [mul_smul, he, inv_smul_smul])
  have Q := finsum_orbit_eq_sum_representatives (G := stabilizer Γ O.out) h' hinv' ((R.filter P).image fun r => δ r • r)
    (by
      intro r1' h1 r2' h2 s hs
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨r1, h1, rfl⟩ := h1
      obtain ⟨r2, h2, rfl⟩ := h2
      have : r1 = r2 := hR1 r1 (Finset.mem_filter.1 h1).1 r2 (Finset.mem_filter.1 h2).1
        ((δ r2)⁻¹ * (s : Γ) * δ r1) (by rw [mul_smul, mul_smul, ← Subgroup.smul_def, hs, inv_smul_smul])
      subst this
      rfl)
    (by
      intro x hx
      have hx' : {x | p x = O.out}.indicator f x ≠ 0 := fun h => hx (by simp only [h', h, zero_div])
      have hpx : p x = O.out := by
        by_contra hn
        exact hx' (Set.indicator_of_notMem (s := {x | p x = O.out}) hn f)
      have hfx : f x ≠ 0 := by rwa [Set.indicator_of_mem (s := {x | p x = O.out}) hpx] at hx'
      obtain ⟨γ, hγ⟩ := hR2 x hfx
      have hO : P (γ • x) := by
        show (Quotient.mk _ (p (γ • x)) : orbitRel.Quotient Γ Y) = O
        rw [hp, hpx, orbitQuotient_mk_smul, Quotient.out_eq]
      have hmem : δ (γ • x) * γ ∈ stabilizer Γ O.out := by
        rw [mem_stabilizer_iff, mul_smul]
        conv_lhs => rw [← hpx, ← hp]
        exact hδ _ hO
      refine ⟨⟨δ (γ • x) * γ, hmem⟩, ?_⟩
      rw [Subgroup.smul_def]
      simp only [mul_smul]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hγ, hO⟩))
  unfold gs
  refine Q.trans ?_
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hO : P r := (Finset.mem_filter.1 hr).2
  have hp' : p (δ r • r) = O.out := by rw [hp, hδ r hO]
  have hle : stabilizer Γ (δ r • r) ≤ stabilizer Γ O.out := by
    intro γ hγ
    rw [mem_stabilizer_iff] at hγ ⊢
    rw [← hp', ← hp, hγ]
  simp only [h']
  rw [Set.indicator_of_mem (s := {x | p x = O.out}) hp', hinv, card_stabilizer_subgroup_of_le _ _ hle, card_stabilizer_smul₂]

end

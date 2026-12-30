import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Bounded.Density
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Norms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Bounded
open Transfer
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {v : AbsoluteValue Qbar ℝ} {m n : ℕ} {c : ℝ}

def IsBound (v : AbsoluteValue Qbar ℝ) (n : ℕ) (c : ℝ) : Prop :=
  IsNonarchimedean v ∧ (v n)⁻¹ ≤ c ∨ (∀ m : ℕ, v m = m) ∧ n ≤ c

theorem IsBound.nonneg (h : IsBound v n c) : 0 ≤ c := by
  obtain h | h := h <;> exact le_trans (by positivity) h.2

theorem IsBound.of_dvd (h : IsBound v n c) (hn : 0 < n) (hm : m ∣ n) : IsBound v m c := by
  refine Or.imp (fun h => ⟨h.1, le_trans ?_ h.2⟩) (.imp_right (le_trans (mod_cast Nat.le_of_dvd hn hm))) h
  refine inv_anti₀ (v.pos (mod_cast hn.ne')) ?_
  obtain ⟨l, rfl⟩ := hm
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (h.1.apply_natCast_le_one (by simp) (by simp))

theorem exists_small {T : Set F} (hT : T.Finite) (h : ∀ z : Point F, ∃ f ∈ T, f ∈ z.ring) :
    ∃ n > 0, ∀ v c, IsBound v n c → ∀ z : Point F, ∃ f ∈ T, f ∈ z.ring ∧ v (z f) ≤ c := by
  by_cases zero : 0 ∈ T
  · exact ⟨1, one_pos, fun v c hc z => ⟨0, zero, zero_mem _, by simpa using hc.nonneg⟩⟩
  have ne : T.Nonempty := (h (Classical.arbitrary _)).imp fun _ => And.left
  have : 1 ∈ sections ⊤ T⁻¹ := Submodule.subset_span ⟨trivial, fun z =>
    have ⟨f, hf, hz⟩ := h z
    ⟨f⁻¹, by simpa, f, hz, (mul_inv_cancel₀ (ne_of_mem_of_not_mem hf zero)).symm⟩⟩
  obtain ⟨n, hn, dom⟩ := exists_dominated hT.inv ne.inv this
  refine ⟨n, hn, fun v c hc z => ?_⟩
  have : Dominated v T⁻¹ c 1 := hc.elim (fun h => ((dom v).1 h.1).mono h.2) fun h => ((dom v).2 h.1).mono h.2
  obtain ⟨s, hs, f, hf, eq, le⟩ := this z
  exact ⟨f, eq_inv_of_mul_eq_one_left eq.symm ▸ hs, hf, le⟩

theorem exists_bounded_cover {ι : Type*} {u : ι → Set F} (hu : ∀ i, (u i).Finite)
    (h : ∀ z : Point F, ∃ i, u i ⊆ z.ring) : ∃ I : Finset ι, ∃ n > 0, ∀ v c, IsBound v n c →
      ∀ z : Point F, ∃ i ∈ I, ∀ f ∈ u i, f ∈ z.ring ∧ v (z f) ≤ c := by
  classical
  obtain ⟨I, hI⟩ := Point.exists_finite_cover Set.finite_empty hu fun z _ => h z
  let (i : ι) := (hu i).fintype
  choose n pos hn using fun x : ∀ i : I, u i => exists_small (Set.finite_range fun i => (x i).1) fun z =>
    have ⟨i, hi, h⟩ := hI z.ring z.algebraMap_mem (Set.empty_subset _)
    ⟨_, ⟨⟨i, hi⟩, rfl⟩, h (x ⟨i, hi⟩).2⟩
  have : 0 < ∏ x, n x := Finset.prod_pos fun x _ => pos x
  refine ⟨I, _, this, fun v c hc z => ?_⟩
  by_contra! h
  choose x mem large using h
  obtain ⟨_, ⟨i, rfl⟩, hz, le⟩ := hn (fun i => ⟨_, mem i i.2⟩) v c
    (hc.of_dvd this (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))) z
  exact (large i i.2 hz).not_ge le

theorem exists_pow_eq_mul {u : Set F} (hu : u.Finite) {a b : F} (ha : a ∈ u) (hb : b ∈ u)
    (h : ∀ z : Point F, u ⊆ z.ring → z b = 0 → z a = 0) :
    ∃ m > 0, ∃ y ∈ Algebra.adjoin Qbar u, a ^ m = b * y := by
  let B := Algebra.adjoin Qbar u
  have : Algebra.FiniteType Qbar B := .adjoin_of_finite hu
  obtain ⟨m, hm⟩ := Density.exists_dvd_pow (k := Qbar) (B := B) (a := ⟨a, Algebra.subset_adjoin ha⟩)
    (b := ⟨b, Algebra.subset_adjoin hb⟩) fun t => by
      obtain ⟨z, le, hz⟩ := Point.exists_of_algHom B t
      simpa only [← hz] using h z (Algebra.adjoin_le_iff.1 le)
  obtain ⟨y, hy⟩ := hm.trans (pow_dvd_pow _ m.le_succ)
  exact ⟨m + 1, m.succ_pos, y, y.2, congrArg Subtype.val hy⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli.Bounded

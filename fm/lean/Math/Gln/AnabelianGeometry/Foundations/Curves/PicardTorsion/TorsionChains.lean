import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AdditiveMapVector

noncomputable section
open Classical

namespace PadicSections.G.ArtinSchreierPicard

variable {l : ℕ} [hl : Fact l.Prime]

def lTorsionSubgroup (l : ℕ) (A : Type) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | l • x = 0}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_add, hx, hy, add_zero]
  neg_mem' := fun {x} hx => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_neg, hx, neg_zero]

theorem lTorsionSubgroup_nsmul (A : Type) [AddCommGroup A] (x : lTorsionSubgroup l A) : l • x = 0 :=
  Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact x.2)

theorem exists_int_basis_of_finite_zmod_module (M : Type) [AddCommGroup M] [Module (ZMod l) M] [Finite M] :
    ∃ (w : ℕ) (e : Fin w → M), (∀ x, ∃ a : Fin w → ℤ, x = ∑ i, a i • e i) ∧
      (∀ a : Fin w → ℤ, ∑ i, a i • e i = 0 → ∀ i, (l : ℤ) ∣ a i) := by
  have bs := Module.finBasis (ZMod l) M
  have hsm : ∀ (c : ZMod l) (y : M), c • y = (c.val : ℤ) • y := by
    intro c y
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod l), ZMod.natCast_zmod_val]
  refine ⟨_, fun i => bs i, fun x => ?_, fun a ha i => ?_⟩
  · refine ⟨fun i => ((bs.repr x i).val : ℤ), ?_⟩
    have h := bs.sum_repr x
    simp only [hsm] at h
    exact h.symm
  · have h1 : ∑ j, (a j : ZMod l) • bs j = 0 := by
      simp only [Int.cast_smul_eq_zsmul]
      exact ha
    have h2 := (Fintype.linearIndependent_iff.1 bs.linearIndependent) _ h1 i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2

theorem exists_basis_prime_torsion {A : Type} [AddCommGroup A] (hfin : Finite {x : A // l • x = 0}) :
    ∃ (w : ℕ) (e : Fin w → A), (∀ i, l • e i = 0) ∧
      (∀ x, l • x = 0 → ∃ a : Fin w → ℤ, x = ∑ i, a i • e i) ∧
      (∀ a : Fin w → ℤ, ∑ i, a i • e i = 0 → ∀ i, (l : ℤ) ∣ a i) := by
  have hP := lTorsionSubgroup_nsmul (l := l) A
  letI : Module (ZMod l) (lTorsionSubgroup l A) := AddCommGroup.zmodModule hP
  haveI : Finite (lTorsionSubgroup l A) := hfin
  obtain ⟨w, e, hsp, hind⟩ := exists_int_basis_of_finite_zmod_module (l := l) (lTorsionSubgroup l A)
  refine ⟨w, fun i => (e i : A), fun i => (e i).2, fun x hx => ?_, fun a ha i => ?_⟩
  · obtain ⟨a, h⟩ := hsp ⟨x, hx⟩
    refine ⟨a, ?_⟩
    have h2 := congrArg Subtype.val h
    simpa using h2
  · refine hind a (Subtype.ext ?_) i
    simpa using ha

section chain
variable {A : Type} [AddCommGroup A]

def chosenLthPart (l : ℕ) (x : A) : A := epsilon fun y : A => l • y = x

theorem chosenLthPart_spec (hdiv : ∀ (x : A) (r : ℕ), l ^ r • x = 0 → ∃ y, l • y = x)
    (x : A) (r : ℕ) (hx : l ^ r • x = 0) : l • chosenLthPart l x = x :=
  epsilon_spec (p := fun y : A => l • y = x) (hdiv x r hx)

theorem smul_iterate_chosenLthPart (hdiv : ∀ (x : A) (r : ℕ), l ^ r • x = 0 → ∃ y, l • y = x)
    (x : A) (hx : l • x = 0) : ∀ r : ℕ,
    l • (chosenLthPart l)^[r + 1] x = (chosenLthPart l)^[r] x ∧ l ^ (r + 1) • (chosenLthPart l)^[r] x = 0 := by
  intro r
  induction r with
  | zero =>
    refine ⟨?_, by simpa using hx⟩
    simpa using chosenLthPart_spec hdiv x 1 (by simpa using hx)
  | succ r ih =>
    have h2 : l ^ (r + 2) • (chosenLthPart l)^[r + 1] x = 0 := by
      rw [pow_succ, mul_smul, ih.1, ih.2]
    refine ⟨?_, h2⟩
    rw [Function.iterate_succ_apply' (chosenLthPart l) (r + 1)]
    exact chosenLthPart_spec hdiv _ (r + 2) h2

def torsionChain (l : ℕ) {w : ℕ} (e : Fin w → A) : ℕ → Fin w → A
  | 0 => fun _ => 0
  | r + 1 => fun i => (chosenLthPart l)^[r] (e i)

variable (hdiv : ∀ (x : A) (r : ℕ), l ^ r • x = 0 → ∃ y, l • y = x) {w : ℕ} {e : Fin w → A}
  (he : ∀ i, l • e i = 0)
include hdiv he

theorem torsionChain_tors (r : ℕ) (i : Fin w) : l ^ r • torsionChain l e r i = 0 := by
  cases r with
  | zero => simp [torsionChain]
  | succ r => exact (smul_iterate_chosenLthPart hdiv _ (he i) r).2

theorem torsionChain_step (r : ℕ) (i : Fin w) : l • torsionChain l e (r + 1) i = torsionChain l e r i := by
  cases r with
  | zero => simpa [torsionChain] using he i
  | succ r => exact (smul_iterate_chosenLthPart hdiv _ (he i) r).1

theorem torsionChain_lift (r s : ℕ) (i : Fin w) : l ^ s • torsionChain l e (r + s) i = torsionChain l e r i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, mul_smul, ← Nat.add_assoc, torsionChain_step hdiv he, ih]

theorem torsionChain_one (i : Fin w) : torsionChain l e 1 i = e i := rfl

end chain

end PadicSections.G.ArtinSchreierPicard

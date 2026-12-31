import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionCosetCover.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

section Chain

variable {G : Type} [AddCommGroup G]

def AddMonoidHomIterate (f : G →+ G) : ℕ → (G →+ G)
  | 0 => AddMonoidHom.id G
  | n + 1 => f.comp (AddMonoidHomIterate f n)

theorem addMonoidHomIterate_zero (f : G →+ G) (y : G) : AddMonoidHomIterate f 0 y = y := rfl

theorem addMonoidHomIterate_succ (f : G →+ G) (n : ℕ) (y : G) :
    AddMonoidHomIterate f (n + 1) y = f (AddMonoidHomIterate f n y) := rfl

theorem addMonoidHomIterate_coe (f : G →+ G) (n : ℕ) : ⇑(AddMonoidHomIterate f n) = (⇑f)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y
    rw [addMonoidHomIterate_succ, Function.iterate_succ_apply', ih]

theorem addMonoidHomIterate_comm (f : G →+ G) (n : ℕ) (y : G) :
    AddMonoidHomIterate f n (f y) = f (AddMonoidHomIterate f n y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [addMonoidHomIterate_succ, ih, addMonoidHomIterate_succ]

theorem addMonoidHomIterate_mul (f : G →+ G) (m n : ℕ) (y : G) :
    AddMonoidHomIterate f (m * n) y = AddMonoidHomIterate (AddMonoidHomIterate f m) n y := by
  rw [addMonoidHomIterate_coe, addMonoidHomIterate_coe, addMonoidHomIterate_coe, Function.iterate_mul]

def IsTrivialOnSquareTorsion (l : ℕ) (R S : AddSubgroup G) (h : G →+ G) : Prop :=
  (∀ y ∈ R, h y ∈ R) ∧ (∀ y ∈ S, h y ∈ S) ∧ (∀ y ∈ R, l ^ 2 • y ∈ S → h y - y ∈ S)

theorem isTrivialOnSquareTorsion_iterate {l : ℕ} {R S : AddSubgroup G} {f : G →+ G} (hf : IsTrivialOnSquareTorsion l R S f) (n : ℕ) :
    IsTrivialOnSquareTorsion l R S (AddMonoidHomIterate f n) := by
  obtain ⟨hR, hS, h2⟩ := hf
  have hRn : ∀ n, ∀ y ∈ R, AddMonoidHomIterate f n y ∈ R := by
    intro n
    induction n with
    | zero => exact fun y hy => hy
    | succ n ih => exact fun y hy => hR _ (ih y hy)
  have hSn : ∀ n, ∀ y ∈ S, AddMonoidHomIterate f n y ∈ S := by
    intro n
    induction n with
    | zero => exact fun y hy => hy
    | succ n ih => exact fun y hy => hS _ (ih y hy)
  refine ⟨hRn n, hSn n, ?_⟩
  intro y hy hy2
  induction n with
  | zero => simp [addMonoidHomIterate_zero]
  | succ n ih =>
    have e : AddMonoidHomIterate f (n + 1) y - y =
        (f (AddMonoidHomIterate f n y) - AddMonoidHomIterate f n y) + (AddMonoidHomIterate f n y - y) := by
      rw [addMonoidHomIterate_succ]; abel
    rw [e]
    refine S.add_mem (h2 _ (hRn n y hy) ?_) ih
    rw [← map_nsmul]
    exact hSn n _ hy2

theorem iterate_succ_sub_eq_add (h : G →+ G) (y : G) (i : ℕ) :
    AddMonoidHomIterate h (i + 1) y - y = (AddMonoidHomIterate h i y - y) + AddMonoidHomIterate h i (h y - y) := by
  rw [map_sub, addMonoidHomIterate_comm, addMonoidHomIterate_succ]; abel

theorem pow_smul_iterate_sub_mem {l : ℕ} {R S : AddSubgroup G} {h : G →+ G} (hh : IsTrivialOnSquareTorsion l R S h) (y : G)
    (e : ℕ) (ha : l ^ e • (h y - y) ∈ S) (i : ℕ) : l ^ e • (AddMonoidHomIterate h i y - y) ∈ S := by
  induction i with
  | zero => simp [addMonoidHomIterate_zero]
  | succ i ih =>
    rw [iterate_succ_sub_eq_add, smul_add, ← map_nsmul]
    exact S.add_mem ih ((isTrivialOnSquareTorsion_iterate hh i).2.1 _ ha)

theorem iterate_sub_mem₂ {l : ℕ} {R S : AddSubgroup G} {h : G →+ G} (hh : IsTrivialOnSquareTorsion l R S h) {y : G}
    (hy : y ∈ R) (i : ℕ) : AddMonoidHomIterate h i y - y ∈ R :=
  R.sub_mem ((isTrivialOnSquareTorsion_iterate hh i).1 y hy) hy

theorem iterate_sub_eq_nsmul_add_sum (h : G →+ G) (y : G) (n : ℕ) :
    AddMonoidHomIterate h n y - y = n • (h y - y) +
      (h (∑ i ∈ Finset.range n, (AddMonoidHomIterate h i y - y)) - ∑ i ∈ Finset.range n, (AddMonoidHomIterate h i y - y)) := by
  induction n with
  | zero => simp [addMonoidHomIterate_zero]
  | succ n ih =>
    have step : AddMonoidHomIterate h (n + 1) y - y = h (AddMonoidHomIterate h n y - y) + (h y - y) := by
      rw [addMonoidHomIterate_succ, map_sub]; abel
    rw [step, Finset.sum_range_succ, map_add]
    set D := AddMonoidHomIterate h n y - y
    set Ss := ∑ i ∈ Finset.range n, (AddMonoidHomIterate h i y - y)
    have hs : h Ss = Ss + (D - n • (h y - y)) := by rw [ih]; abel
    rw [hs, succ_nsmul]
    abel

end Chain

end PadicSections.G.Mv

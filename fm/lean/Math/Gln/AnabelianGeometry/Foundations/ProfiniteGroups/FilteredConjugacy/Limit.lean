import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.Defs

namespace PadicSections
namespace G

open Filter Topology

theorem conj_family_mul {A P : Type} [Group A] (a b : A) (r : P → A) :
    pshConj (a * b) r = pshConj a (pshConj b r) := by
  funext x; simp [pshConj, mul_assoc]

def conjugateApproxInvariant {A P : Type} [Group A] [TopologicalSpace A] (F : PshFilt A) (R : Set (P → A))
    (r r' : P → A) (n : ℕ) (g : A) : Prop :=
  g ∈ F.K 1 ∧ pshConj g r ∈ R ∧ ∀ x, r' x * (pshConj g r x)⁻¹ ∈ F.K (n + 1)

theorem conjugateApproxInvariant_zero_one {A P : Type} [Group A] [TopologicalSpace A] (F : PshFilt A)
    (R : Set (P → A)) (r r' : P → A) (hr : r ∈ R) (h1 : ∀ x, r' x * (r x)⁻¹ ∈ F.K 1) :
    conjugateApproxInvariant F R r r' 0 1 := by
  have e : pshConj (1 : A) r = r := by funext x; simp [pshConj]
  refine ⟨(F.K 1).one_mem, ?_, ?_⟩
  · rw [e]; exact hr
  · intro x; rw [e]; exact h1 x

theorem exists_conjugateApproxInvariant_succ {A P : Type} [Group A] [TopologicalSpace A] (F : PshFilt A)
    (R : Set (P → A)) (r r' : P → A) (hS : PshStable F R) (hT : PshStep F R r') (n : ℕ) (g : A)
    (hg : conjugateApproxInvariant F R r r' n g) :
    ∃ ka ∈ F.K (n + 1), conjugateApproxInvariant F R r r' (n + 1) (ka * g) := by
  obtain ⟨ka, hka, hag⟩ := hT (n + 1) (by omega) (pshConj g r) hg.2.1 hg.2.2
  have hka1 : ka ∈ F.K 1 := F.anti 1 (n + 1) (by omega) hka
  refine ⟨ka, hka, (F.K 1).mul_mem hka1 hg.1, ?_, ?_⟩
  · rw [conj_family_mul]; exact hS _ hg.2.1 ka hka1
  · intro x; rw [conj_family_mul]; exact hag x

noncomputable def conjugateApproxSeq {A P : Type} [Group A] [TopologicalSpace A] (F : PshFilt A)
    (R : Set (P → A)) (r r' : P → A) (hr : r ∈ R) (hS : PshStable F R) (hT : PshStep F R r')
    (h1 : ∀ x, r' x * (r x)⁻¹ ∈ F.K 1) : (n : ℕ) → {g : A // conjugateApproxInvariant F R r r' n g}
  | 0 => ⟨1, conjugateApproxInvariant_zero_one F R r r' hr h1⟩
  | n + 1 =>
    let s := conjugateApproxSeq F R r r' hr hS hT h1 n
    ⟨Classical.choose (exists_conjugateApproxInvariant_succ F R r r' hS hT n s.1 s.2) * s.1,
      (Classical.choose_spec (exists_conjugateApproxInvariant_succ F R r r' hS hT n s.1 s.2)).2⟩

theorem conjugateApproxSeq_succ {A P : Type} [Group A] [TopologicalSpace A] (F : PshFilt A)
    (R : Set (P → A)) (r r' : P → A) (hr : r ∈ R) (hS : PshStable F R) (hT : PshStep F R r')
    (h1 : ∀ x, r' x * (r x)⁻¹ ∈ F.K 1) (n : ℕ) :
    ∃ ka ∈ F.K (n + 1), (conjugateApproxSeq F R r r' hr hS hT h1 (n + 1)).1 =
      ka * (conjugateApproxSeq F R r r' hr hS hT h1 n).1 := by
  let s := conjugateApproxSeq F R r r' hr hS hT h1 n
  exact ⟨_, (Classical.choose_spec (exists_conjugateApproxInvariant_succ F R r r' hS hT n s.1 s.2)).1, rfl⟩

theorem pshLim_holds : FiltrationConjugatorLimit := by
  intro A P _ _ _ F hC R r r' hr hS hT h1
  let s := conjugateApproxSeq F R r r' hr hS hT h1
  let u : ℕ → A := fun n => (s (n + 1)).1 * (s n).1⁻¹
  have hu : ∀ n, u n ∈ F.K (n + 1) := by
    intro n
    obtain ⟨ka, hka, he⟩ := conjugateApproxSeq_succ F R r r' hr hS hT h1 n
    have : u n = ka := by
      show (s (n + 1)).1 * (s n).1⁻¹ = ka
      rw [he, mul_inv_cancel_right]
    rw [this]; exact hka
  have hprod : ∀ n, pshProd u n = (s n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show u n * pshProd u n = _
      rw [ih]; show (s (n + 1)).1 * (s n).1⁻¹ * (s n).1 = _
      rw [inv_mul_cancel_right]
  obtain ⟨k, hk, ht⟩ := hC u hu
  refine ⟨k, hk, fun x => ?_⟩
  let f : A → A := fun g => r' x * (g * r x * g⁻¹)⁻¹
  have hf : Continuous f := by fun_prop
  have hft : Tendsto (fun n => f (pshProd u n)) atTop (𝓝 (f k)) :=
    (hf.tendsto k).comp ht
  have hmem : ∀ j, f k ∈ F.K j := by
    intro j
    refine (F.closed j).mem_of_tendsto hft ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [hprod n]
    exact F.anti j (n + 1) (by omega) ((s n).2.2.2 x)
  have h := F.sep _ hmem
  exact (mul_inv_eq_one.mp h).symm

end G
end PadicSections

import WitnessedDifference.F2.DyadicSchedules
import Computation.PhiOneDichotomyFixtures

namespace WitnessedDifference.FibreRadius

open OmegaCodex.Computation.PhiOneDichotomyFixtures
open WitnessedDifference.FiniteHermitianization

/-- A positive feasible dual value rules out an exact rational repair. -/
theorem positive_obstructs {m n : Nat} {w c : Nat → Q} {B : Nat → Nat → Q}
    {y : Nat → Q} (hy : DualFeasible m n w B y) (hp : 0 < dualObj m y c) (x : Nat → Q) :
    ¬ ∀ i, i < m → c i = coboundary n B x i := by
  intro he
  have zero : l1Residual m n w c B x = 0 := by
    apply qSum_zero
    intro i hi
    rw [he i hi, Q.sub_self]
    simp [qAbs, Q.mul_zero]
  have h := phi1_weak_duality m n w c B y hy x
  rw [zero] at h
  generalize dualObj m y c = v at h hp
  induction v using Quotient.ind with
  | _ a =>
    change a.num * 1 ≤ 0 * a.den at h
    change 0 * a.den < a.num * 1 at hp
    omega

open Lean.Grind Std OrderedAdd LocalCalculus F2DyadicSchedules
open ConstructiveOrderedField (le_of_not_le)

private def lower (x y : Q) := if x ≤ y then x else y
private def higher (x y : Q) := if x ≤ y then y else x

private theorem lower_le (x y : Q) : lower x y ≤ x ∧ lower x y ≤ y := by
  unfold lower; split <;> rename_i h
  · exact ⟨Std.le_refl _,h⟩
  · exact ⟨le_of_not_le h,Std.le_refl _⟩

private theorem le_higher (x y : Q) : x ≤ higher x y ∧ y ≤ higher x y := by
  unfold higher; split <;> rename_i h
  · exact ⟨h,Std.le_refl _⟩
  · exact ⟨Std.le_refl _,le_of_not_le h⟩

private theorem extremes (a : Q) (xs : List Q) :
    let lo := xs.foldr lower a
    let hi := xs.foldr higher a
    lo ∈ a::xs ∧ hi ∈ a::xs ∧ ∀ t ∈ a::xs, lo ≤ t ∧ t ≤ hi := by
  induction xs with
  | nil => simp [Std.le_refl]
  | cons b bs ih =>
    dsimp only [List.foldr_cons] at *
    obtain ⟨hl,hh,hbounds⟩ := ih
    have inc {z : Q} (h : z ∈ a::bs) : z ∈ a::b::bs := by
      rcases List.mem_cons.mp h with rfl | hm
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    refine ⟨?_,?_,?_⟩
    · unfold lower; split
      · simp
      · exact inc hl
    · unfold higher; split
      · exact inc hh
      · simp
    · intro t ht
      have l := lower_le b (bs.foldr lower a)
      have u := le_higher b (bs.foldr higher a)
      by_cases eq : t=b
      · subst t; exact ⟨l.1,u.1⟩
      · have m : t ∈ a::bs := by simpa [eq] using ht
        exact ⟨le_trans l.2 (hbounds t m).1,le_trans (hbounds t m).2 u.2⟩

def radius : List Q → Q
  | [] => 0
  | a::xs => half (xs.foldr higher a - xs.foldr lower a)

def centre : List Q → Q
  | [] => 0
  | a::xs => midVal (xs.foldr lower a) (xs.foldr higher a)

def fits (xs : List Q) (z r : Q) : Prop :=
  ∀ t ∈ xs, z ≤ t+r ∧ t ≤ z+r

theorem centre_fits (xs : List Q) : fits xs (centre xs) (radius xs) := by
  intro t ht
  cases xs with
  | nil => contradiction
  | cons a xs =>
    have bounds := (extremes a xs).2.2 t ht
    simp only [centre,radius,midVal]
    constructor
    · exact add_le_left bounds.1 _
    · rw [Q.add_assoc,half_add, Q.add_comm, AddCommGroup.sub_add_cancel]
      exact bounds.2

theorem radius_lower {xs : List Q} {z r : Q} (hr : 0 ≤ r) (hf : fits xs z r) :
    radius xs ≤ r := by
  cases xs with
  | nil => exact hr
  | cons a xs =>
    have h1 := (hf _ (extremes a xs).1).1
    have h2 := (hf _ (extremes a xs).2.1).2
    have hi := le_trans h2 (add_le_left h1 r)
    have diff := add_le_left hi (-(xs.foldr lower a))
    have regroup (a : Q) : a+r+r+(-a)=r+r := by rat_ring
    rw [regroup] at diff
    have both := half_mono (show xs.foldr higher a - xs.foldr lower a ≤ r+r by simpa only [Q.sub_eq_add_neg] using diff)
    have hh : half (r+r) = r := by
      unfold half
      apply (Q.div_eq_iff (by decide : (1+1:Q) ≠ 0)).2
      rat_ring
    rwa [hh] at both

def largest : List Q → Q
  | [] => 0
  | a :: as => higher a (largest as)

private theorem largest_le {xs : List Q} {r : Q} (hr : 0 ≤ r)
    (h : ∀ a ∈ xs, a ≤ r) : largest xs ≤ r := by
  induction xs with
  | nil => exact hr
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih fun b m => h b (by simp [m])
    simp only [largest,higher]; split <;> assumption

private theorem le_largest {a : Q} {xs : List Q} (h : a ∈ xs) : a ≤ largest xs := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact (le_higher _ _).1
    · exact le_trans (ih ht) (le_higher _ _).2

/-- The least nonnegative uniform budget is the largest half-width. The
midpoint at each report attains it, including the zero-budget empty table. -/
theorem finite_fibre_minimax {Y : Type} (reports : List Y) (values : Y → List Q)
    (r : Q) (hr : 0 ≤ r) :
    (∃ g : Y → Q, ∀ y ∈ reports, fits (values y) (g y) r) ↔
      largest (reports.map (fun y => radius (values y))) ≤ r := by
  constructor
  · rintro ⟨g,hg⟩
    apply largest_le hr
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact radius_lower hr (hg y hy)
  · intro h
    refine ⟨fun y => centre (values y), ?_⟩
    intro y hy t ht
    have hw := le_trans (le_largest (List.mem_map.mpr ⟨y,hy,rfl⟩ :
      radius (values y) ∈ reports.map (fun a => radius (values a)))) h
    have hf := centre_fits (values y) t ht
    exact ⟨le_trans hf.1 (add_le_right _ hw), le_trans hf.2 (add_le_right _ hw)⟩

end WitnessedDifference.FibreRadius

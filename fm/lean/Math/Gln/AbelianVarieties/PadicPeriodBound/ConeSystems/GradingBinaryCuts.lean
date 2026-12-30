import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.SubobjectGradedPieces
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.Grading

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open Classical PeriodBoundGradedLattices.Gr
variable {A : Arith} {ι : Type} [Fintype ι]
theorem le_cuts (d : ι → ℕ) (c : ℕ) : ∀ (n : ℕ) (S : A.M.Sub ι) (x), x ∈ S.1 → (∀ a, d a < c → x a = 0) →
    (∀ a, d a / 2 ^ n ≠ c / 2 ^ n → x a = 0) → pv (d · = c) x ∈ (cuts (fun i a => d a / 2 ^ i % 2 = 0) n S).1
  | 0, S, x, h, _, z => by
    have : pv (d · = c) x = x := funext fun a => by
      unfold pv; split_ifs with e
      exacts [rfl, (z a (by simpa using e)).symm]
    rwa [this]
  | n + 1, S, x, h, l, z => by
    have z' : ∀ a, x a ≠ 0 → d a / 2 ^ n / 2 = c / 2 ^ n / 2 ∧ c / 2 ^ n ≤ d a / 2 ^ n := fun a e =>
      ⟨by simpa only [Nat.div_div_eq_div_mul, ← pow_succ] using (by_contra fun k => e (z a k) : d a / 2 ^ (n + 1) = _),
        Nat.div_le_div_right (not_lt.1 fun k => e (l a k))⟩
    by_cases o : c / 2 ^ n % 2 = 0
    · have := le_cuts d c n (cut (fun a => d a / 2 ^ n % 2 = 0) S) _ (Submodule.mem_sup_right ⟨x, h, act_prj _ _⟩)
        (fun a k => by simp [pv, l a k]) fun a k => by
          unfold pv; split_ifs with e
          exacts [by_contra fun q => k (by have := z' a q; omega), rfl]
      refine Set.mem_of_eq_of_mem (funext fun a => ?_) this
      by_cases e : d a = c <;> simp [pv, e, o]
    · have y : ∀ a, d a / 2 ^ n ≠ c / 2 ^ n → x a = 0 := fun a k => by_contra fun q => k (by have := z' a q; omega)
      refine le_cuts d c n _ x (Submodule.mem_sup_left ⟨h, (act_prj _ _).trans (funext fun a => ?_)⟩) l y
      unfold pv; split_ifs with e
      exacts [y a fun k => o (k ▸ e), rfl]
theorem cutGoal : CutGoal := by
  intro A ι _ d
  let r : ι → ℕ := fun a => (Finset.univ.filter fun x => d x < d a).card
  have o : ∀ a a', r a ≤ r a' ↔ d a ≤ d a' := fun a a' =>
    ⟨fun h => not_lt.1 fun l => h.not_gt (Finset.card_lt_card ⟨fun x hx => by simp at hx ⊢; omega, fun s => by
      simpa using s (show a' ∈ _ by simpa using l)⟩), fun l => Finset.card_le_card fun x hx => by simp at hx ⊢; omega⟩
  have b : ∀ a, r a < card ι := fun a => Finset.card_lt_card ⟨Finset.subset_univ _, fun s => by simpa using s (Finset.mem_univ a)⟩
  refine ⟨r, b, o, fun X _ S => ValLat.eq_of_le_of_val_le ?_ ((length_cuts _).trans (length_gradedSubobject fun _ _ _ => rfl).symm).le⟩
  rw [← grS_congr (d := fun p : ι × X => d p.1) (d' := fun p => r p.1) fun _ _ => o _ _]
  refine iSup_le fun a => (A.act.one _ _).le.trans fun y hy => ?_
  obtain ⟨x, hx, l, e⟩ := mem_gradedPiece.1 hy
  have z : ∀ a, r a / 2 ^ (Nat.log 2 (card ι) + 1) = 0 := fun a =>
    Nat.div_eq_of_lt ((b a).trans (Nat.lt_pow_succ_log_self one_lt_two _))
  refine Set.mem_of_eq_of_mem (funext fun p => ?_)
    (le_cuts (fun p : ι × X => r p.1) (r a.1) _ S x hx l fun p k => (k ((z _).trans (z _).symm)).elim)
  rw [e, pv]; congr

end PeriodBoundConeSystems

import Gln.ForMathlib.Entropy.Basic

open Function Real Finset
open Fintype (card)
open scoped BigOperators

namespace Discrete

variable {Γ α Θ : Type} {κ : Γ → α}

variable (κ) in
abbrev Table := {f : Γ → Γ // ∀ t, κ (f t) = κ t}

instance : Nonempty (Table κ) := ⟨id, fun _ => rfl⟩

namespace Table

def diagonal (R : Γ → Table κ) : Table κ := ⟨fun t => (R t).1 t, fun t => (R t).2 t⟩

theorem isBalanced_diagonal : IsBalanced (diagonal (κ := κ)) :=
  let e : Table κ ≃ ∀ t, {s // κ s = κ t} := Equiv.subtypePiEquivPi (p := fun t s => κ s = κ t)
  (IsBalanced.of_bijective e.symm.bijective).comp
    (.piMap fun t => (isBalanced_eval t).comp (.of_bijective e.bijective))

variable [Nonempty Γ]

local notation "ρ" e:max => invFun κ (κ e)

theorem apply_chosen (e : Γ) : κ (ρ e) = κ e := invFun_eq ⟨_, rfl⟩

variable [DecidableEq Γ]

variable (κ) in
noncomputable def lookUp : Γ × Table κ → Γ × Table κ := fun (e, f) =>
  (f.1 e, ⟨update (update f.1 e (f.1 (ρ e))) (ρ e) e, fun t => by
    simp only [update_apply]
    split_ifs <;> simp [*, f.2, apply_chosen]⟩)

theorem apply_lookUp (e f) : (lookUp κ (e, f)).2.1 (ρ e) = e := update_self ..

theorem bijective_lookUp [Finite Γ] : Bijective (lookUp κ) := by
  refine Finite.injective_iff_bijective.1 fun (e, f) (e', f') eq => ?_
  obtain ⟨entry : f.1 e = f'.1 e', tables⟩ := Prod.ext_iff.1 eq
  have fibre : κ e = κ e' := by rw [← f.2 e, entry, f'.2]
  obtain rfl : e = e' := by rw [← apply_lookUp e f, tables, fibre, apply_lookUp]
  have same (t) := congr($(tables).1 t)
  simp only [lookUp, update_apply] at same
  exact Prod.ext rfl (Subtype.ext (funext fun t => by grind only [same t, same e]))

theorem lookUp_congr {e} {f f' : Table κ} (others : ∀ t ≠ e, f.1 t = f'.1 t) :
    (lookUp κ (e, f)).map κ id = (lookUp κ (e, f')).map κ id := by
  have moved (t) (ne : t ≠ ρ e) : update f.1 e (f.1 (ρ e)) t = update f'.1 e (f'.1 (ρ e)) t := by
    obtain rfl | other := eq_or_ne t e
    · simpa using others _ ne.symm
    · simpa [other] using others t other
  simpa [lookUp, f.2, f'.2, update_eq_iff] using fun t ne => by simp [ne, moved t ne]

end Table

variable [Fintype Γ] {T : SampleSpace → Γ} (hT : Uniform T)
include hT

open Classical in
variable (κ) in
theorem Uniform.card_mul_entropy_add :
    card Γ * entropy (κ ∘ T) + log (card (Table κ)) = card Γ * log (card Γ) := by
  have := hT.nonempty
  have tables : card (Table κ) = ∏ t, #(univ.fibre κ t) := by
    rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun t s => κ s = κ t)), Fintype.card_pi]
    simp [Fintype.card_subtype, fibre]
  have ne_zero (t) : (#(univ.fibre κ t) : ℝ) ≠ 0 :=
    mod_cast (fibre_nonempty (mem_univ _)).card_ne_zero
  simp [hT.entropy_comp, surprisal_eq_log_sub (X := κ), tables, log_prod fun t _ => ne_zero t]

theorem Uniform.entropy_pair_add_le [Fintype Θ] {S : SampleSpace → Θ} {e u : Θ → Γ}
    (hS : Uniform S) (hu : IsBalanced u) (same : ∀ p, κ (e p) = κ (u p)) :
    entropy ((fun p => (e p, u p)) ∘ S) + entropy (κ ∘ T) ≤ 2 * log (card Γ) := by
  have uniform := hS.comp hu
  have common : entropy (κ ∘ u ∘ S) = entropy (κ ∘ T) := by
    rw [uniform.entropy_comp, hT.entropy_comp]
  have first : entropy (e ∘ S) ≤ log (card Γ) :=
    have := hS.nonempty
    (hS.entropy_comp e).trans_le (entropy_le_log_card univ_nonempty fun _ _ => mem_univ _)
  have submodular : entropy (pair (e ∘ S) (u ∘ S)) + entropy (κ ∘ u ∘ S) ≤
      entropy (e ∘ S) + entropy (u ∘ S) :=
    entropy_pair_add_entropy_le (hS.isLocal.comp e) uniform.isLocal
      (fun _ _ eq => by simpa [same] using congrArg κ eq) fun _ _ => congrArg κ
  rw [common, uniform.entropy_eq] at submodular
  exact submodular.trans (by linarith)

end Discrete

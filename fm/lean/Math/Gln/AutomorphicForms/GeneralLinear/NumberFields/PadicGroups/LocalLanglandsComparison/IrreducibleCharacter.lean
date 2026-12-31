import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CharacterLemmas

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open LocalLanglandsTheory (Qb)
open WeilDeligneTheory (Pt Par)
open GeneralLinearForms.Local (CompletionLanglandsSubgroup)
open GeneralLinearForms.LocalBijection
open GeneralLinearForms.Cuspidal (Eff)

namespace Single
variable {x : Pt} {p : Nat.Primes} {i : Qb →+* PadicAlgCl p} {θ θ' : CompletionLanglandsSubgroup (emb x i) → ℂ} {φ φ' : Par x}

theorem add (a : DualOf i θ φ) (b : DualOf i θ' φ') : DualOf i (θ + θ') (φ + φ') := fun g σ o => by
  rw [Pi.add_apply, a g σ o, b g σ o, character, character, character, ← Multiset.sum_add, ← Multiset.map_add]

theorem eff (T : St_term) (W : St_weil) (hi : Induces x i) (h : ∀ a ∈ φ, a.2 = 0) : ∃ θ, Eff θ ∧ DualOf i θ φ ∧ (θ = 0 → φ = 0) := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨0, Cuspidal.eff_zero, fun _ _ _ => rfl, fun _ => rfl⟩
  | cons a φ ih =>
    obtain ⟨θ, ⟨d, e⟩, u, -⟩ := ih fun b m => h b (Multiset.mem_cons_of_mem m)
    obtain ⟨a, s⟩ := a
    obtain rfl : s = 0 := h _ (Multiset.mem_cons_self ..)
    obtain ⟨θ', ⟨d', e'⟩, z, u'⟩ := (T W x).2 p i hi a
    refine ⟨θ' + θ, ⟨_, e'.add e⟩, add u' u, fun k => (z ?_).elim⟩
    have := (e'.add e).map_one
    rw [k] at this
    obtain rfl : d' = 0 := Nat.eq_zero_of_add_eq_zero_right (Nat.cast_eq_zero.1 this.symm)
    exact Cuspidal.eq_zero_of_isChar e'
end Single
open GeneralLinearForms.LocalLanglandsComparisonSteps.Single

theorem s_single : St_single := fun W T x p i hi θ φ ir b h => by
  have D : DualOf i θ φ := fun g σ o => by obtain ⟨_, c⟩ := ir.1; rw [c.map_inv, h g σ o, Complex.conj_conj]
  obtain ⟨-, e, ov, -⟩ := W x p i hi
  have U θ' (D' : DualOf i θ' φ) : θ = θ' := funext fun g => by
    have o := (ov (toWeil g⁻¹) _).2 rfl
    simpa using (D g⁻¹ _ o).trans (D' g⁻¹ _ o).symm
  refine ⟨D, ?_⟩
  induction φ using Multiset.induction_on with
  | empty => exact (Cuspidal.UnitaryCharacterTheory.ne_zero ir (U 0 fun _ _ _ => rfl)).elim
  | cons a φ =>
    obtain ⟨ψ, e, u, z⟩ := eff T W hi fun c m => b c (Multiset.mem_cons_of_mem m)
    obtain ⟨a, s⟩ := a
    obtain rfl : s = 0 := b _ (Multiset.mem_cons_self ..)
    obtain ⟨ψ', e', z', u'⟩ := (T W x).2 p i hi a
    obtain rfl := U _ (add u' u)
    obtain rfl := z (left_eq_add.1 ((((Cuspidal.UnitaryCharacterTheory.atom ir.1).1 ir).2 ψ' e' (by simpa using e)).resolve_left z'))
    exact ⟨a, rfl⟩

end GeneralLinearForms.LocalLanglandsComparisonSteps

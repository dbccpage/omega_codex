import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FiniteLevelExistence

noncomputable section

namespace PadicSections
namespace G

def constantDegreeResidue (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [CharP E p] (g : HE.GK E) (n : ℕ+) :
    ZMod n := Classical.choose (exists_frobenius_exponent_zmod p E g n)

theorem constantDegreeResidue_spec (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [CharP E p] (g : HE.GK E)
    (n : ℕ+) (c : HE.Cl E) (hc : c ^ (p ^ (n : ℕ)) = c) : g c = c ^ (p ^ (constantDegreeResidue p g n).val) :=
  Classical.choose_spec (exists_frobenius_exponent_zmod p E g n) c hc

theorem constantDegreeResidue_compat (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [CharP E p] (g : HE.GK E)
    (m n : ℕ+) (h : (m : ℕ) ∣ n) : ZMod.castHom h (ZMod m) (constantDegreeResidue p g n) = constantDegreeResidue p g m := by
  apply frobenius_exponent_zmod_unique p E m
  intro c hc
  have hn := constantDegreeResidue_spec p g n c (pow_pow_eq_self_of_dvd p c m n h hc)
  rw [← constantDegreeResidue_spec p g m c hc, hn, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  exact (pow_pow_eq_pow_pow_mod₂ p c m hc _).symm

def profiniteConstantDegree (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [CharP E p] (g : HE.GK E) : ProfiniteInteger :=
  ⟨fun n => constantDegreeResidue p g n, fun m n h => constantDegreeResidue_compat p g m n h⟩

theorem constantDegreeResidue_eq_zero_iff (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [CharP E p] (g : HE.GK E)
    (n : ℕ+) : constantDegreeResidue p g n = 0 ↔ ∀ c : HE.Cl E, c ^ (p ^ (n : ℕ)) = c → g c = c := by
  constructor
  · intro h0 c hc
    rw [constantDegreeResidue_spec p g n c hc, h0, ZMod.val_zero, pow_zero, pow_one]
  · intro hf
    apply frobenius_exponent_zmod_unique p E n
    intro c hc
    rw [← constantDegreeResidue_spec p g n c hc, hf c hc, ZMod.val_zero, pow_zero, pow_one]

theorem constantDegreeExists_holds : ConstantDegreeExists := by
  intro p _ E _ _
  refine ⟨profiniteConstantDegree p, fun g n c _ hc => constantDegreeResidue_spec p g n c hc, fun n => ⟨?_, ?_⟩⟩
  · intro g h
    show constantDegreeResidue p (g * h) n = constantDegreeResidue p g n + constantDegreeResidue p h n
    apply frobenius_exponent_zmod_unique p E n
    intro c hc
    rw [← constantDegreeResidue_spec p (g * h) n c hc, AlgEquiv.mul_apply, constantDegreeResidue_spec p h n c hc, map_pow,
      constantDegreeResidue_spec p g n c hc, ← pow_mul, ← pow_add, ZMod.val_add]
    exact pow_pow_eq_pow_pow_mod₂ p c n hc _
  · let S := frobeniusFixedRootSet p E n
    have hfin := (frobeniusFixedRootSet_finite_ncard_le p E n n.ne_zero).1
    let N : Subgroup (HE.GK E) :=
      { carrier := {g | ∀ s ∈ S, g s = s}
        one_mem' := fun s _ => rfl
        mul_mem' := fun {g h} hg hh s hs => by
          show g (h s) = s
          rw [hh s hs, hg s hs]
        inv_mem' := fun {g} hg s hs => by
          show g.symm s = s
          conv_lhs => rw [← hg s hs]
          exact g.symm_apply_apply s }
    haveI : Finite S := hfin.to_subtype
    haveI : FiniteDimensional E (IntermediateField.adjoin E S) :=
      IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
    have hO : IsOpen (N : Set (HE.GK E)) := by
      refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen
        (IntermediateField.adjoin E S))
      intro g hg s hs
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg s
        (IntermediateField.subset_adjoin E S hs)
    have he : {g : HE.GK E | (profiniteConstantDegree p g).1 n = 0} = (N : Set (HE.GK E)) := by
      ext g
      exact constantDegreeResidue_eq_zero_iff p g n
    rw [he]
    exact hO

end G
end PadicSections

end

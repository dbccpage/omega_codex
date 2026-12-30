import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.PeriodicityStatements

noncomputable section

namespace PadicSections
namespace G

open HE Polynomial

def AutPeriodicOverBase : Prop :=
  ∀ (K : Type) [Field K] (L : Subfield (Cl K)), (∀ a : K, algebraMap K (Cl K) a ∈ L) →
    ∀ g : L ≃+* L, (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → g z = z) →
    ∀ T : Set L, T.Finite → ∃ P : ℕ, 1 ≤ P ∧ ∀ t ∈ T, (⇑g)^[P] t = t

theorem exists_iterate_eq_self_of_fixes_base {K : Type} [Field K] (L : Subfield (Cl K))
    (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L) (g : L ≃+* L)
    (hg : ∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → g z = z) (t : L) :
    ∃ P : ℕ, 1 ≤ P ∧ (⇑g)^[P] t = t := by
  classical
  let φ : K →+* L := (algebraMap K (Cl K)).codRestrict L hK
  have hφ : L.subtype.comp φ = algebraMap K (Cl K) := by ext a; rfl
  have hgφ : (g : L →+* L).comp φ = φ := by
    ext a
    exact congrArg Subtype.val (hg (φ a) ⟨a, rfl⟩)
  set P := minpoly K (t : Cl K) with hPdef
  have hint : IsIntegral K (t : Cl K) := (Algebra.IsAlgebraic.isAlgebraic (R := K) (t : Cl K)).isIntegral
  have hP0 : P ≠ 0 := minpoly.ne_zero hint
  have hev : ∀ y : L, aeval (y : Cl K) P = ((P.eval₂ φ y : L) : Cl K) := by
    intro y
    rw [aeval_def]
    have := Polynomial.hom_eval₂ P φ L.subtype y
    rw [hφ] at this
    exact this.symm
  have hmap : ∀ y : L, aeval (y : Cl K) P = 0 → aeval ((g y : L) : Cl K) P = 0 := by
    intro y hy
    rw [hev] at hy ⊢
    have hy' : P.eval₂ φ y = 0 := Subtype.val_injective (by simpa using hy)
    have := Polynomial.hom_eval₂ P φ (g : L →+* L) y
    rw [hgφ] at this
    rw [show g y = (g : L →+* L) y from rfl, ← this, hy', map_zero]
    rfl
  let S : Set L := {y | aeval (y : Cl K) P = 0}
  have hS : S.Finite := by
    have hR := (P.rootSet (Cl K)).toFinite
    apply (hR.preimage Subtype.val_injective.injOn).subset
    intro y hy
    exact (Polynomial.mem_rootSet_of_ne hP0).mpr hy
  have hmem : ∀ n : ℕ, (⇑g)^[n] t ∈ S := by
    intro n
    induction n with
    | zero => exact minpoly.aeval K (t : Cl K)
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hmap _ ih
  have : Finite S := hS.to_subtype
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨(⇑g)^[n] t, hmem n⟩ : S))
  have heq' : (⇑g)^[m] t = (⇑g)^[n] t := congrArg Subtype.val heq
  have hinj : ∀ k : ℕ, Function.Injective (⇑g)^[k] := fun k => g.injective.iterate k
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · refine ⟨n - m, by omega, ?_⟩
    apply hinj m
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le, heq']
  · refine ⟨m - n, by omega, ?_⟩
    apply hinj n
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le, heq']

theorem autPeriodicOverBase_holds : AutPeriodicOverBase := by
  intro K _ L hK g hg T hT
  classical
  choose Pt hPt1 hPt using exists_iterate_eq_self_of_fixes_base L hK g hg
  refine ⟨∏ t ∈ hT.toFinset, Pt t, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun t _ => by
      have := hPt1 t; omega)
  · intro t ht
    have hd : Pt t ∣ ∏ t ∈ hT.toFinset, Pt t :=
      Finset.dvd_prod_of_mem _ (hT.mem_toFinset.mpr ht)
    obtain ⟨c, hc⟩ := hd
    rw [hc]
    exact Function.IsPeriodicPt.mul_const (hPt t) c

end G
end PadicSections

end

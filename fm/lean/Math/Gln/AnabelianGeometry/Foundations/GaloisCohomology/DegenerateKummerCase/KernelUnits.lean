import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.TwoValueLaw

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K)

def kummerKerUnitsAt (h1 : kummerKerFieldSubgroupHyp p l D) (m : ℕ) (g : HE.GK K)
    (hg : g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup) : Subgroup D.Omˣ where
  carrier := {w | (w : D.Om) ∈ D.Omm m ∧ HE.InKummerKernel p l D m w g}
  one_mem' := ⟨(D.Omm m).one_mem,
    (h1 m g hg).2.2.2 1 (D.Omm m).one_mem ⟨1, le_rfl, one_pow _⟩ one_ne_zero⟩
  mul_mem' := by
    rintro a b ⟨ha, hka⟩ ⟨hb, hkb⟩
    rw [Set.mem_ofPred_eq, Units.val_mul]
    exact ⟨(D.Omm m).mul_mem ha hb, (h1 m g hg).1 _ ha _ hb a.ne_zero b.ne_zero hka hkb⟩
  inv_mem' := by
    rintro a ⟨ha, hka⟩
    rw [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val]
    exact ⟨(D.Omm m).inv_mem ha, (h1 m g hg).2.1 _ ha a.ne_zero hka⟩

theorem exists_family_int_relation_kummerClassOfUnit [CharP D.Om p] (hp : p.Prime) (hOm : HE.OmAx l D) (h1 : kummerKerFieldSubgroupHyp p l D)
    (h2 : kummerKerGaloisSubgroupHyp p l D) (h3 : kummerKerLevelIndepHyp p l D)
    (hP0 : ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t) (hA4 : AlgebraicIndependentCardBound) :
    ∃ (r : ℕ) (x : Fin r → D.Omˣ), ∀ y : D.Omˣ, ∃ a : ℤ, a ≠ 0 ∧ ∃ c : Fin r → ℤ,
      a • kummerClassOfUnit p l D hOm h1 h3 y + ∑ i, c i • kummerClassOfUnit p l D hOm h1 h3 (x i) = 0 := by
  classical
  obtain ⟨B, hB⟩ := exists_bound_linearIndependent_kummerClassOfUnit p l D hp hOm h1 h2 h3 hP0 hA4
  let P : ℕ → Prop := fun r => ∃ x : Fin r → D.Omˣ,
    LinearIndependent ℤ (fun i => kummerClassOfUnit p l D hOm h1 h3 (x i))
  have hP0' : P 0 := ⟨Fin.elim0, linearIndependent_empty_type⟩
  obtain ⟨x, hx⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le B) hP0'
  refine ⟨_, x, fun y => ?_⟩
  by_contra H
  push Not at H
  have hcons : LinearIndependent ℤ (Fin.cons (kummerClassOfUnit p l D hOm h1 h3 y)
      (fun i => kummerClassOfUnit p l D hOm h1 h3 (x i))) := by
    refine LinearIndependent.finCons' (kummerClassOfUnit p l D hOm h1 h3 y)
      (fun i => kummerClassOfUnit p l D hOm h1 h3 (x i)) hx fun a z hzs hz => ?_
    by_contra ha
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hzs
    exact H a ha c (by rw [hc]; exact hz)
  have hP1 : P (Nat.findGreatest P B + 1) := by
    refine ⟨Fin.cons y x, ?_⟩
    have e : (fun i => kummerClassOfUnit p l D hOm h1 h3 ((Fin.cons y x : Fin _ → D.Omˣ) i)) =
        Fin.cons (kummerClassOfUnit p l D hOm h1 h3 y) (fun i => kummerClassOfUnit p l D hOm h1 h3 (x i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [e]; exact hcons
  obtain ⟨x', hx'⟩ := hP1
  have hle := hB _ x' hx'
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle ⟨x', hx'⟩

end G
end PadicSections

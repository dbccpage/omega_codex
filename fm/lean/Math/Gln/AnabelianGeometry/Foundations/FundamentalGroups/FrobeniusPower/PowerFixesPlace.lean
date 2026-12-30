import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusPower.AutomorphismRestriction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.PlacesBelow

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_pow_algebraMap_eq_algebraMap {k L : Type} [Field k] [Field L] [Algebra k L] (s : L ≃+* L)
    (hk : ∀ c : k, ∃ d : k, s (algebraMap k L d) = algebraMap k L c) (j : ℕ) (c : k) :
    ∃ d : k, (s ^ j) (algebraMap k L d) = algebraMap k L c := by
  induction j generalizing c with
  | zero => exact ⟨c, by simp⟩
  | succ j ih =>
    obtain ⟨d1, hd1⟩ := ih c
    obtain ⟨d, hd⟩ := hk d1
    exact ⟨d, by rw [pow_succ, RingAut.mul_apply, hd, hd1]⟩

theorem exists_pow_fixes_place_of_finite_orbit {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    (hL : IsFunField k L) (s : L ≃+* L)
    (hk : ∀ c : k, ∃ d : k, s (algebraMap k L d) = algebraMap k L c)
    (horb : ∀ y : L, {z | ∃ m : ℕ, (s ^ m) y = z}.Finite) (x : HPlace k L) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ y : L, (y ∈ x.1 ↔ (s ^ n) y ∈ x.1) := by
  have hne : ∃ y : L, y ∉ x.1 := by
    by_contra h
    push Not at h
    exact x.2.2 (eq_top_iff.2 fun y _ => h y)
  obtain ⟨y0, hy0⟩ := hne
  let V : ℕ → HPlace k L := fun j =>
    ⟨x.1.comap ((s ^ j).symm.toRingHom), fun c => by
      obtain ⟨d, hd⟩ := exists_pow_algebraMap_eq_algebraMap s hk j c
      rw [ValuationSubring.mem_comap]
      change (s ^ j).symm (algebraMap k L c) ∈ x.1
      rw [← hd, RingEquiv.symm_apply_apply]
      exact x.2.1 d, fun htop => by
      apply hy0
      have : (s ^ j) y0 ∈ x.1.comap ((s ^ j).symm.toRingHom) := by
        rw [htop]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      change (s ^ j).symm ((s ^ j) y0) ∈ x.1 at this
      rwa [RingEquiv.symm_apply_apply] at this⟩
  have hfin : (⋃ z ∈ {z | ∃ m : ℕ, (s ^ m) y0 = z}, {P : HPlace k L | z ∉ P.1}).Finite :=
    (horb y0).biUnion fun z _ => OOpMvB_fin_pole hL z
  have hmem : ∀ j, V j ∈ ⋃ z ∈ {z | ∃ m : ℕ, (s ^ m) y0 = z}, {P : HPlace k L | z ∉ P.1} := by
    intro j
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨(s ^ j) y0, ⟨j, rfl⟩, ?_⟩
    intro h
    apply hy0
    have h' := (ValuationSubring.mem_comap).1 h
    change (s ^ j).symm ((s ^ j) y0) ∈ x.1 at h'
    rwa [RingEquiv.symm_apply_apply] at h'
  obtain ⟨a, b, hab, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem hfin
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  refine ⟨c + 1, by omega, fun y => ?_⟩
  have hV := congrArg Subtype.val heq
  have h1 : (s ^ (a + c + 1)) y ∈ (V a).1 ↔ (s ^ (a + c + 1)) y ∈ (V (a + c + 1)).1 := by
    rw [hV]
  have e1 : (s ^ (a + c + 1)) y = (s ^ a) ((s ^ (c + 1)) y) := by
    rw [add_assoc, pow_add, RingAut.mul_apply]
  simp only [V, ValuationSubring.mem_comap] at h1
  change (s ^ a).symm ((s ^ (a + c + 1)) y) ∈ x.1 ↔
    (s ^ (a + c + 1)).symm ((s ^ (a + c + 1)) y) ∈ x.1 at h1
  rw [RingEquiv.symm_apply_apply, e1, RingEquiv.symm_apply_apply] at h1
  exact h1.symm

theorem frobenius_pow_fixes_place : frobeniusPowFixesPlace := by
  intro k L A _ _ _ _ _ l S Q ph hT hF x
  have : IsAlgClosed k := hT.1
  let e := algebraMap L (twT k L A l S)
  let s := restrictRingEquivToBase e ph hF.2.1 hF.2.2.1
  have hQ : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · exfalso
      have := hF.2.2.2.1 0
      rw [h, pow_zero, map_zero, map_zero, map_zero] at this
      exact zero_ne_one this
    · exact h
  have hk : ∀ c : k, ∃ d : k, s (algebraMap k L d) = algebraMap k L c := by
    intro c
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hQ
    refine ⟨d, e.injective ?_⟩
    rw [← restrictRingEquivToBase_spec e ph hF.2.1 hF.2.2.1, hF.2.2.2.1 d, ← hd, map_pow, map_pow]
  have horb : ∀ y : L, {z | ∃ m : ℕ, (s ^ m) y = z}.Finite := by
    intro y
    refine ((hF.2.2.2.2.1 y).preimage e.injective.injOn).subset fun z hz => ?_
    obtain ⟨m, hm⟩ := hz
    exact ⟨m, by rw [restrictRingEquivToBase_iter e ph hF.2.1 hF.2.2.1, hm]⟩
  obtain ⟨n, hn, hfix⟩ := exists_pow_fixes_place_of_finite_orbit hT.2.2.1 s hk horb x
  refine ⟨n, hn, fun y y' h => ?_⟩
  rw [restrictRingEquivToBase_pow e ph hF.2.1 hF.2.2.1] at h
  rw [← e.injective h]
  exact hfix y

end G
end PadicSections

end

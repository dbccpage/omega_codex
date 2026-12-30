import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ThreePointRigidity
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.RestrictAutomorphism

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}

theorem exists_apply_algebraMap_ratFunc_eq {Q : ℕ} (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (hT : ph (tM l a) = tM l a)
    (hP : ∀ c : k, ∃ c' : k, ph (cM l a c) = cM l a c') (x : RatFunc k) :
    ∃ y : RatFunc k, ph (algebraMap (RatFunc k) (MarkedLineTower l a) x) = algebraMap (RatFunc k) (MarkedLineTower l a) y := by
  let T : Subfield (RatFunc k) := (algebraMap (RatFunc k) (MarkedLineTower l a)).fieldRange.comap
    (ph.toRingHom.comp (algebraMap (RatFunc k) (MarkedLineTower l a)))
  have hT' : ∀ z, z ∈ T ↔ ∃ y, ph (algebraMap (RatFunc k) (MarkedLineTower l a) z) = algebraMap (RatFunc k) (MarkedLineTower l a) y := by
    intro z
    simp only [T, Subfield.mem_comap, RingHom.mem_fieldRange, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  refine (hT' x).1 (ThreePointRigidity.all_mem T (fun c => (hT' _).2 ?_) ((hT' _).2 ⟨RatFunc.X, hT⟩) x)
  obtain ⟨c', h⟩ := hP c
  exact ⟨algebraMap k (RatFunc k) c', h⟩

variable {p d : ℕ}

theorem exists_pow_pow_pow_eq_self (hper : ∀ c : k, ∃ N : ℕ, 0 < N ∧ c ^ (p ^ N) = c) (c : k) :
    ∃ N : ℕ, 0 < N ∧ ∀ j, c ^ ((p ^ N) ^ j) = c := by
  obtain ⟨N, hN, hc⟩ := hper c
  refine ⟨N, hN, fun j => ?_⟩
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, hc]

theorem exists_pow_prime_pow_eq_of_periodic (hd : 1 ≤ d) (hper : ∀ c : k, ∃ N : ℕ, 0 < N ∧ c ^ (p ^ N) = c) (c : k) :
    ∃ c' : k, c' ^ (p ^ d) = c := by
  obtain ⟨N, hN, hc⟩ := exists_pow_pow_pow_eq_self hper c
  refine ⟨c ^ (p ^ (N * d - d)), ?_⟩
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left d hN), mul_comm, pow_mul]
  have h2 : (p ^ d) ^ N = (p ^ N) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h2]
  exact hc d

def towerFrobeniusRestrict (hd : 1 ≤ d) (hper : ∀ c : k, ∃ N : ℕ, 0 < N ∧ c ^ (p ^ N) = c)
    (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (hT : FixesLineCoordinate l a ph) (hP : ActsAsPowOnConstants l a (p ^ d) ph) : RatFunc k ≃+* RatFunc k :=
  BaseRestrictionAutomorphism.resE ph (exists_apply_algebraMap_ratFunc_eq (Q := p ^ d) ph hT fun c => ⟨c ^ (p ^ d), hP c⟩)
    (exists_apply_algebraMap_ratFunc_eq (Q := p ^ d) ph.symm (by rw [RingEquiv.symm_apply_eq]; exact hT.symm) fun c => by
      obtain ⟨c', hc'⟩ := exists_pow_prime_pow_eq_of_periodic hd hper c
      refine ⟨c', ?_⟩
      rw [RingEquiv.symm_apply_eq, hP, hc'])

variable (hd : 1 ≤ d) (hper : ∀ c : k, ∃ N : ℕ, 0 < N ∧ c ^ (p ^ N) = c)
  (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (hT : FixesLineCoordinate l a ph) (hP : ActsAsPowOnConstants l a (p ^ d) ph)

theorem algebraMap_towerFrobeniusRestrict (x : RatFunc k) :
    algebraMap (RatFunc k) (MarkedLineTower l a) (towerFrobeniusRestrict hd hper ph hT hP x) =
      ph (algebraMap (RatFunc k) (MarkedLineTower l a) x) :=
  BaseRestrictionAutomorphism.resE_spec _ _ _ x

theorem towerFrobeniusRestrict_const (c : k) :
    towerFrobeniusRestrict hd hper ph hT hP (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) (c ^ (p ^ d)) := by
  apply (algebraMap (RatFunc k) (MarkedLineTower l a)).injective
  rw [algebraMap_towerFrobeniusRestrict]
  exact hP c

theorem towerFrobeniusRestrict_X : towerFrobeniusRestrict hd hper ph hT hP RatFunc.X = RatFunc.X := by
  apply (algebraMap (RatFunc k) (MarkedLineTower l a)).injective
  rw [algebraMap_towerFrobeniusRestrict]
  exact hT

theorem pow_apply_algebraMap_eq_iterate (m : ℕ) (x : RatFunc k) :
    (⇑ph)^[m] (algebraMap (RatFunc k) (MarkedLineTower l a) x) =
      algebraMap (RatFunc k) (MarkedLineTower l a) ((⇑(towerFrobeniusRestrict hd hper ph hT hP))^[m] x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, algebraMap_towerFrobeniusRestrict]

end HR
end G
end PadicSections

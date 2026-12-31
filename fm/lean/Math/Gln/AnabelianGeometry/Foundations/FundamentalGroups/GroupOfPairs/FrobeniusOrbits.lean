import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.FrobeniusOnLine
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.CuspsOfLine
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.CoefficientTransport

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B Function

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k} {p d : ℕ}

section It

variable (f : RatFunc k ≃+* RatFunc k)

theorem ratFunc_iterate_map_add (m : ℕ) (x y : RatFunc k) : f^[m] (x + y) = f^[m] x + f^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', ih, map_add]

theorem ratFunc_iterate_map_mul (m : ℕ) (x y : RatFunc k) : f^[m] (x * y) = f^[m] x * f^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', ih, map_mul]

theorem ratFunc_iterate_map_neg (m : ℕ) (x : RatFunc k) : f^[m] (-x) = -f^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', ih, map_neg]

theorem ratFunc_iterate_map_inv (m : ℕ) (x : RatFunc k) : f^[m] x⁻¹ = (f^[m] x)⁻¹ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', ih, map_inv₀]

theorem ratFunc_iterate_map_zero (m : ℕ) : f^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', ih, map_zero]

theorem iterate_map_one_ratFunc (m : ℕ) : f^[m] 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', ih, map_one]

def periodicPtsSubfield : Subfield (RatFunc k) where
  carrier := {x | ∃ N : ℕ, 0 < N ∧ IsPeriodicPt f N x}
  mul_mem' := by
    rintro x y ⟨N₁, h₁, hx⟩ ⟨N₂, h₂, hy⟩
    refine ⟨N₁ * N₂, Nat.mul_pos h₁ h₂, ?_⟩
    show f^[N₁ * N₂] (x * y) = x * y
    rw [ratFunc_iterate_map_mul, (hx.mul_const N₂).eq, (hy.const_mul N₁).eq]
  one_mem' := ⟨1, one_pos, iterate_map_one_ratFunc f 1⟩
  add_mem' := by
    rintro x y ⟨N₁, h₁, hx⟩ ⟨N₂, h₂, hy⟩
    refine ⟨N₁ * N₂, Nat.mul_pos h₁ h₂, ?_⟩
    show f^[N₁ * N₂] (x + y) = x + y
    rw [ratFunc_iterate_map_add, (hx.mul_const N₂).eq, (hy.const_mul N₁).eq]
  zero_mem' := ⟨1, one_pos, ratFunc_iterate_map_zero f 1⟩
  neg_mem' := by
    rintro x ⟨N, h, hx⟩
    refine ⟨N, h, ?_⟩
    show f^[N] (-x) = -x
    rw [ratFunc_iterate_map_neg, hx.eq]
  inv_mem' := by
    rintro x ⟨N, h, hx⟩
    refine ⟨N, h, ?_⟩
    show f^[N] x⁻¹ = x⁻¹
    rw [ratFunc_iterate_map_inv, hx.eq]

theorem finite_orbit_of_mem_periodicPtsSubfield (h : ∀ x, x ∈ periodicPtsSubfield f) (x : RatFunc k) : {y | ∃ m, f^[m] x = y}.Finite := by
  obtain ⟨N, hN, hx⟩ := h x
  refine (Set.finite_range fun j : Fin N => f^[j] x).subset ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨⟨m % N, Nat.mod_lt m hN⟩, hx.iterate_mod_apply m⟩

end It

section Psi

variable (hd : 1 ≤ d) (hper : ∀ c : k, ∃ N : ℕ, 0 < N ∧ c ^ (p ^ N) = c)
  (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (hT : FixesLineCoordinate l a ph) (hP : ActsAsPowOnConstants l a (p ^ d) ph)

theorem iterate_towerFrobeniusRestrict_algebraMap (m : ℕ) (c : k) :
    (⇑(towerFrobeniusRestrict hd hper ph hT hP))^[m] (algebraMap k (RatFunc k) c) =
      algebraMap k (RatFunc k) (c ^ ((p ^ d) ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply', ih, towerFrobeniusRestrict_const, ← pow_mul, ← pow_succ]

theorem mem_periodicPtsSubfield_towerFrobeniusRestrict (x : RatFunc k) : x ∈ periodicPtsSubfield (towerFrobeniusRestrict hd hper ph hT hP) := by
  refine ThreePointRigidity.all_mem _ (fun c => ?_)
    (show ∃ N : ℕ, 0 < N ∧ IsPeriodicPt _ N _ from ⟨1, one_pos, towerFrobeniusRestrict_X hd hper ph hT hP⟩) x
  obtain ⟨N, hN, hc⟩ := exists_pow_pow_pow_eq_self hper c
  show ∃ N : ℕ, 0 < N ∧ IsPeriodicPt _ N _
  refine ⟨N, hN, ?_⟩
  show (⇑(towerFrobeniusRestrict hd hper ph hT hP))^[N] (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) c
  rw [iterate_towerFrobeniusRestrict_algebraMap]
  have h2 : (p ^ d) ^ N = (p ^ N) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h2, hc d]

theorem ratFunc_valuation_comap_lt_one_iff (A : ValuationSubring (RatFunc k)) (f : RatFunc k ≃+* RatFunc k) (y : RatFunc k) :
    (A.comap f.toRingHom).valuation y < 1 ↔ A.valuation (f y) < 1 := by
  rw [RatFuncPlaceTransport.val_lt_iff, RatFuncPlaceTransport.val_lt_iff, ValuationSubring.mem_comap]
  simp [map_inv₀]

theorem ratFunc_one_lt_valuation_comap_iff (A : ValuationSubring (RatFunc k)) (f : RatFunc k ≃+* RatFunc k) (y : RatFunc k) :
    1 < (A.comap f.toRingHom).valuation y ↔ 1 < A.valuation (f y) := by
  rw [← not_le, ← not_le, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]
  rfl

theorem comap_towerFrobeniusRestrict_lineCuspPlace (ha : ∀ i, Option.map (fun x => x ^ (p ^ d)) (a i) = a i) (i : Fin n) :
    (lineCuspPlace a i).1.comap (towerFrobeniusRestrict hd hper ph hT hP).toRingHom = (lineCuspPlace a i).1 := by
  set ψ := towerFrobeniusRestrict hd hper ph hT hP with hψ
  let V' : HPlace k (RatFunc k) := ⟨(lineCuspPlace a i).1.comap ψ.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      show ψ _ ∈ _
      rw [hψ, towerFrobeniusRestrict_const]
      exact (lineCuspPlace a i).2.1 _, fun h => by
      apply (lineCuspPlace a i).2.2
      ext x
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hx : ψ.symm x ∈ (lineCuspPlace a i).1.comap ψ.toRingHom := by rw [h]; trivial
      rw [ValuationSubring.mem_comap] at hx
      simpa using hx⟩
  have hO : OverPt (a i) V' := by
    have h0 := overPt_lineCuspPlace a i
    have hai := ha i
    cases h : a i with
    | none =>
      rw [h] at h0
      show 1 < V'.1.valuation RatFunc.X
      rw [ratFunc_one_lt_valuation_comap_iff, hψ, towerFrobeniusRestrict_X]
      exact h0
    | some c =>
      rw [h] at h0 hai
      have hc : c ^ (p ^ d) = c := by simpa using hai
      show V'.1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1
      rw [ratFunc_valuation_comap_lt_one_iff, map_sub, hψ, towerFrobeniusRestrict_X, towerFrobeniusRestrict_const, hc]
      exact h0
  exact congrArg Subtype.val (eq_lineCuspPlace_of_overPt a hO)

theorem comap_towerFrobeniusRestrict_eq_iff (ha : ∀ i, Option.map (fun x => x ^ (p ^ d)) (a i) = a i) (i : Fin n)
    (A : ValuationSubring (RatFunc k)) :
    A.comap (towerFrobeniusRestrict hd hper ph hT hP).toRingHom = (lineCuspPlace a i).1 ↔ A = (lineCuspPlace a i).1 := by
  constructor
  · intro h
    have h2 := h.trans (comap_towerFrobeniusRestrict_lineCuspPlace hd hper ph hT hP ha i).symm
    ext x
    have := SetLike.ext_iff.1 h2 ((towerFrobeniusRestrict hd hper ph hT hP).symm x)
    simpa [ValuationSubring.mem_comap] using this
  · rintro rfl
    exact comap_towerFrobeniusRestrict_lineCuspPlace hd hper ph hT hP ha i

theorem comap_comap_towerFrobeniusRestrict (W : ValuationSubring (MarkedLineTower l a)) :
    (W.comap ph.toRingHom).comap (algebraMap (RatFunc k) (MarkedLineTower l a)) =
      (W.comap (algebraMap (RatFunc k) (MarkedLineTower l a))).comap (towerFrobeniusRestrict hd hper ph hT hP).toRingHom := by
  ext x
  simp only [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [algebraMap_towerFrobeniusRestrict]

end Psi

end HR
end G
end PadicSections

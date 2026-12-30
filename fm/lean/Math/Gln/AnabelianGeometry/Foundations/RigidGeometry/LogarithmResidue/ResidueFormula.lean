import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmResidue.MonomialPowers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section LtL_R1_Esec
variable {r : ℕ} {S K : Type} [NormedField S] [NormedCommRing K] [IsUltrametricDist K] [CompleteSpace K] (L : Lr r S K)
  (h1 : ‖(1:K)‖ ≤ 1) {l : ℕ} (hp : l.Prime) (hl : ∀ x : K, ‖(l : K) * x‖ = ‖x‖ / l) (hI : IsUnit (l : K))
include h1 hp hl hI

theorem hasSum_laurentCoeff_padicLog_point (j : Fin (r + 1)) (z : S) (hz : ‖z‖ < 1) (j' : Fin (r + 1)) (i : ℤ) :
    HasSum (fun k : ℕ => -(Ring.inverse ((k + 1 : ℕ) : S) * (if j' = j ∧ i = -((k : ℤ) + 1) then z ^ (k + 1) else 0)))
      (L.co (lo l (L.pt j z)) j' i) := by
  set w := L.of (Pi.single j (Pi.single (-1 : ℤ) z)) with hw
  have hpt : L.pt j z = 1 - w := rfl
  have hwn : ‖w‖ ≤ ‖z‖ := (L.nr w ‖z‖ (norm_nonneg _)).2 (fun j'' i' => by
    rw [hw, laurentCoeff_single_neg_one_apply]; split_ifs <;> simp)
  have hu : ‖L.pt j z - 1‖ < 1 := by
    rw [hpt, show (1 : K) - w - 1 = -w by ring, norm_neg]; exact lt_of_le_of_lt hwn hz
  have hs := hasSum_padicLogarithm_one_sub hp hl h1 hI (L.pt j z) hu
  have e : (1 : K) - L.pt j z = w := by rw [hpt, sub_sub_cancel]
  rw [e] at hs
  have hm := hs.map (LaurentCoeffAddHom₄ L j' i) (continuous_coeffEval L j' i)
  suffices H : HasSum (fun k : ℕ => -(Ring.inverse ((k + 1 : ℕ) : S) * (if j' = j ∧ i = -((k : ℤ) + 1) then z ^ (k + 1) else 0)))
      ((LaurentCoeffAddHom₄ L j' i) (lo l (L.pt j z))) from H
  convert hm using 1
  funext k
  show _ = L.co (-(Ring.inverse ((k + 1 : ℕ) : K) * w ^ (k + 1))) j' i
  rw [map_neg, Pi.neg_apply, Pi.neg_apply, ringInverse_natCast_succ_eq_const₂ L k (isUnit_natCast_and_norm_inverse_mul_le hp hl h1 hI (k + 1) (by omega)).1,
    laurentCoeff_const_mul, hw, laurentCoeff_single_neg_one_pow]

theorem laurentCoeff_padicLog_point_eq_zero (j : Fin (r + 1)) (z : S) (hz : ‖z‖ < 1) (j' : Fin (r + 1)) (i : ℤ) (h : j' ≠ j ∨ 0 ≤ i) :
    L.co (lo l (L.pt j z)) j' i = 0 := by
  refine (hasSum_laurentCoeff_padicLog_point L h1 hp hl hI j z hz j' i).unique ?_
  convert hasSum_zero using 1
  funext k
  rw [if_neg, mul_zero, neg_zero]
  rintro ⟨hj, hi⟩
  rcases h with h | h
  · exact h hj
  · omega

theorem laurentCoeff_padicLog_point_neg (j : Fin (r + 1)) (z : S) (hz : ‖z‖ < 1) (k : ℕ) :
    L.co (lo l (L.pt j z)) j (-((k : ℤ) + 1)) = -(Ring.inverse ((k + 1 : ℕ) : S) * z ^ (k + 1)) := by
  refine (hasSum_laurentCoeff_padicLog_point L h1 hp hl hI j z hz j _).unique ?_
  have h3 := hasSum_single (f := fun k' : ℕ => -(Ring.inverse ((k' + 1 : ℕ) : S) *
      (if j = j ∧ -((k : ℤ) + 1) = -((k' : ℤ) + 1) then z ^ (k' + 1) else 0))) k
    (fun k' hk' => by
      rw [if_neg, mul_zero, neg_zero]
      rintro ⟨_, h⟩
      exact hk' (by omega))
  simpa using h3

theorem residue_padicLog_point_mul (j : Fin (r + 1)) (z : S) (hz : ‖z‖ < 1) (η : K) :
    L.re (lo l (L.pt j z) * η) = -L.pi η j z := by
  have hmj := L.mu (lo l (L.pt j z)) η j (-1)
  set g : ℕ → ℤ := fun k => -((k : ℤ) + 1) with hgdef
  have hg : Function.Injective g := fun a b h => by simp [hgdef] at h; exact_mod_cast h
  have hr := (hg.hasSum_iff (f := fun i => L.co (lo l (L.pt j z)) j i * L.co η j (-1 - i)) (fun i hi => by
      have h0 : 0 ≤ i := by
        by_contra hc
        exact hi ⟨(-i - 1).toNat, by simp [hgdef]; omega⟩
      show L.co (lo l (L.pt j z)) j i * L.co η j (-1 - i) = 0
      rw [laurentCoeff_padicLog_point_eq_zero L h1 hp hl hI j z hz j i (Or.inr h0), zero_mul])).2 hmj
  have hr2 : HasSum (fun k : ℕ => Ring.inverse ((k + 1 : ℕ) : S) * L.co η j k * z ^ (k + 1))
      (-(L.co (lo l (L.pt j z) * η) j (-1))) := by
    have hfun : (fun k : ℕ => Ring.inverse ((k + 1 : ℕ) : S) * L.co η j k * z ^ (k + 1))
        = fun k => -(((fun i => L.co (lo l (L.pt j z)) j i * L.co η j (-1 - i)) ∘ g) k) := by
      funext k
      simp only [Function.comp, hgdef]
      rw [laurentCoeff_padicLog_point_neg L h1 hp hl hI j z hz k, show (-1 : ℤ) - -((k : ℤ) + 1) = k by ring]
      ring
    rw [hfun]; exact hr.neg
  have hpi : L.pi η j z = -(L.co (lo l (L.pt j z) * η) j (-1)) := hr2.tsum_eq
  have jumpPattern_of_ne : ∀ j' : Fin (r + 1), j' ≠ j → L.co (lo l (L.pt j z) * η) j' (-1) = 0 := by
    intro j' hj'
    refine (L.mu _ η j' (-1)).unique ?_
    convert hasSum_zero using 1
    funext i
    rw [laurentCoeff_padicLog_point_eq_zero L h1 hp hl hI j z hz j' i (Or.inl hj'), zero_mul]
  unfold Lr.re
  rw [Finset.sum_eq_single j (fun j' _ hj' => jumpPattern_of_ne j' hj') (fun h => absurd (Finset.mem_univ j) h), hpi, neg_neg]
end LtL_R1_Esec
end PadicSections.G.LocalCurveModels

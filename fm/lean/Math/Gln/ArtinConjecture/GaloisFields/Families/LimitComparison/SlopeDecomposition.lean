import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.CommutingIdempotents
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.LimitComplexComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base}

theorem norm_p : 0 < ‖((B.p : ℕ) : Ql B.p)‖ ∧ ‖((B.p : ℕ) : Ql B.p)‖ < 1 := by
  have h : ‖((B.p : ℕ) : Ql B.p)‖ = ‖((B.p : ℕ) : ℚ_[B.p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)) B.p]
    exact PadicAlgCl.norm_extends _ _
  rw [h]
  exact ⟨norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : (B.p : ℕ).Prime).ne_zero), Padic.norm_p_lt_one⟩

variable {A : Subring (Ql B.p)} {I : ℕ → Ideal A}

theorem cplt (_a1 : ∀ a : A, ‖(a : Ql B.p)‖ ≤ 1)
    (aI : ∀ (m : ℕ) (a : A), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) (aF : ∀ m, Finite (A ⧸ I m))
    (aC : ∀ s : ℕ → A, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) : Cplt I where
  sep a ha := by
    by_contra hne
    have hpos : 0 < ‖(a : Ql B.p)‖ := norm_pos_iff.2 (fun h => hne (Subtype.ext h))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos norm_p.2
    exact absurd ((aI n a).1 (ha n)) (not_le.2 hn)
  mono j a ha := (aI j a).2 (((aI (j + 1) a).1 ha).trans (pow_le_pow_of_le_one norm_p.1.le norm_p.2.le (Nat.le_succ j)))
  fin := aF
  compl := aC

set_option maxHeartbeats 800000 in
theorem parts (a1 : ∀ a : A, ‖(a : Ql B.p)‖ ≤ 1)
    (aI : ∀ (m : ℕ) (a : A), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    {c : ℕ → ℕ} {d : DifferentialFamily A c} {x e v : EndomorphismFamily A c} (hx : IsCM d d x) (he : IsCM d d e) (hv : IsCM d d v) (hee : e * e = e)
    (hxe : x * e = e * x) (hvx : v * x = e) (hlim : ∀ j, ∃ N, red I j e = red I j x ^ (N + 1)) (i : ℕ) :
    unitPart (B := B) (hh A.subtype hx i) = LinearMap.range (hh A.subtype he i) ∧
      nilPart (B := B) (hh A.subtype hx i) = LinearMap.range (hh A.subtype (cm_sub (cm_unit (d := d)) he) i) := by
  set T := hh A.subtype hx i with hT
  set P := hh A.subtype he i with hP
  have hc : ∀ z, P (T z) = T (P z) := fun z => LinearMap.congr_fun
    (show P * T = T * P by rw [hT, hP, ← baseChangedCohomologyMap_mul, ← baseChangedCohomologyMap_mul]; exact cohomologyMap_congr₄ (congrArg (mp _) hxe.symm) _ _ i) z
  have hPP : ∀ z, P (P z) = P z := fun z => LinearMap.congr_fun
    (show P * P = P by rw [hP, ← baseChangedCohomologyMap_mul]; exact cohomologyMap_congr₄ (congrArg (mp _) hee) _ _ i) z
  have hVT : ∀ z, hh A.subtype hv i (T z) = P z := fun z => LinearMap.congr_fun
    (show hh A.subtype hv i * T = P by rw [hT, hP, ← baseChangedCohomologyMap_mul]; exact cohomologyMap_congr₄ (congrArg (mp _) hvx) _ _ i) z
  have hle : ∀ {y : EndomorphismFamily A c} (hy : IsCM d d y) (w : Ql B.p) z, z ≠ 0 → hh A.subtype hy i z = w • z → ‖w‖ ≤ 1 :=
    fun hy w z hz h => eig_bd _ i one_pos (fun p q => a1 _) hz h
  have u1 : ∀ (w : Ql B.p) z, z ≠ 0 → T z = w • z → P z = z → ‖w‖ = 1 := by
    intro w z hz hTz hPz
    have h := hVT z
    rw [hTz, map_smul, hPz] at h
    have hw : w ≠ 0 := fun h0 => hz (by rw [← h, h0, zero_smul])
    have h2 := hle hv w⁻¹ z hz (by conv_rhs => rw [← h, smul_smul, inv_mul_cancel₀ hw, one_smul])
    rw [norm_inv] at h2
    exact le_antisymm (hle hx w z hz hTz) ((inv_le_one₀ (norm_pos_iff.2 hw)).1 h2)
  have u0 : ∀ (w : Ql B.p) z, z ≠ 0 → T z = w • z → P z = 0 → ‖w‖ < 1 := by
    intro w z hz hTz hPz
    obtain ⟨N, hN⟩ := hlim 1
    have hpow : ∀ n, (T ^ n) z = w ^ n • z := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hTz, smul_smul, ← pow_succ]
    have hb : ∀ p q, ‖(mp A.subtype (x ^ (N + 1) - e) i) p q‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ := fun p q => by
      have h1 : (x ^ (N + 1) - e) i p q ∈ I 1 :=
        Ideal.Quotient.eq.1 (congrFun (congrFun (congrFun ((mp_pow _ x (N + 1)).trans hN.symm) i) p) q)
      have h2 := (aI 1 _).1 h1
      rw [pow_one] at h2
      exact h2
    have h3 := eig_bd ((cm_sub (cm_pow hx (N + 1)) he).map A.subtype) i norm_p.1 hb (a := w ^ (N + 1)) hz (by
      show hh A.subtype (cm_sub (cm_pow hx (N + 1)) he) i z = _
      rw [baseChangedCohomologyMap_sub A.subtype (cm_pow hx (N + 1)) he, hh_cm_pow_eq_pow A.subtype hx, LinearMap.sub_apply, ← hT, ← hP, hpow, hPz, sub_zero]
      rfl)
    rw [norm_pow] at h3
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg w) (Nat.succ_ne_zero N)).1 (h3.trans_lt norm_p.2)
  refine ⟨part_eq hc hPP (fun w => ‖w‖ = 1) u1 fun w z hz h h0 => (u0 w z hz h h0).ne, ?_⟩
  rw [baseChangedCohomologyMap_sub A.subtype (cm_unit (d := d)) he, baseChangedCohomologyMap_one, ← hP]
  refine part_eq (e := 1 - P) (fun z => by simp [map_sub, hc]) (fun z => by simp [map_sub, hPP]) (fun w => ‖w‖ < 1)
    (fun w z hz h h0 => u0 w z hz h (by simpa using h0)) fun w z hz h h0 => ?_
  rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h0
  exact not_lt.2 (u1 w z hz h h0.symm).ge
end ArtinGaloisProofs.LimitComplexComparison

import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.ResidueReduction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Multiplication
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section DiscCenterPoles
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}

theorem polesAtDiscCenters_pow (h0 : L0) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) :
    ∀ N : ℕ, X.e (X.ta j ^ N) j = fun n => if n = (N : ℤ) then 1 else 0 := by
  intro N
  induction N with
  | zero =>
    have h1 := X.xp.1 1
    rw [map_one] at h1
    funext n
    rw [pow_zero, h1]
    simp
  | succ N ih =>
    funext n
    have hs := hasSum_expansion_mul h0 (ul_padicComplex l) X (X.ta j ^ N) (X.ta j) j n
    rw [← pow_succ, ih] at hs
    have hf : (fun i : ℤ => (if i = (N : ℤ) then (1 : ℂ_[l]) else 0) * X.e (X.ta j) j (n - i)) =
        fun i => if i = (N : ℤ) then X.e (X.ta j) j (n - N) else 0 := by
      funext i; split_ifs with h <;> simp [h]
    rw [hf] at hs
    rw [← (hasSum_ite_eq (N : ℤ) (X.e (X.ta j) j (n - N))).unique hs, (X.pl.2.2.2 j).2.2.2, Pi.single_apply]
    push_cast
    split_ifs <;> first | rfl | omega

theorem polesAtDiscCenters_shift (h0 : L0) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) (N : ℕ) (a : F) (n : ℤ) :
    X.e (X.ta j ^ N * a) j n = X.e a j (n - N) := by
  have hs := hasSum_expansion_mul h0 (ul_padicComplex l) X (X.ta j ^ N) a j n
  rw [polesAtDiscCenters_pow h0 X j N] at hs
  have hf : (fun i : ℤ => (if i = (N : ℤ) then (1 : ℂ_[l]) else 0) * X.e a j (n - i)) =
      fun i => if i = (N : ℤ) then X.e a j (n - N) else 0 := by
    funext i; split_ifs with h <;> simp [h]
  rw [hf] at hs
  exact ((hasSum_ite_eq (N : ℤ) (X.e a j (n - N))).unique hs).symm


theorem polesAtDiscCenters_main (h0 : L0) (X : DiscExpansionDatum M k τ r) (Q : Fin (r + 1) → Ω → HPlace Ω F) (hQ : IsDiscPlaceParametrization X Q)
    (a : F) (ha : IsRegularOffDiscs X a) (hfa : HasFinitePolarPart X a) :
    (∀ P : HPlace Ω F, (∀ j, P ≠ Q j 0) → a ∈ P.1) ∧ ∀ j, ∃ (c : ℤ → Ω) (N : ℕ), (∀ n, b.j (c n) = X.e a j n) ∧
      (∀ n < -(N : ℤ), c n = 0) ∧ ∀ m : ℕ, ∃ y ∈ (Q j 0).1,
        X.ta j ^ N * a - ∑ n ∈ Finset.range m, algebraMap Ω F (c ((n : ℤ) - N)) * X.ta j ^ n = X.ta j ^ m * y := by
  have hQ0 : ∀ j, ∀ P, P = Q j 0 ↔ M.PlaceReducesTo₂ P (X.w j) ∧ Val P (X.ta j) 0 := fun j => (hQ j 0 (by simp)).1
  have hOv : ∀ j, M.PlaceReducesTo₂ (Q j 0) (X.w j) := fun j => (((hQ0 j) (Q j 0)).mp rfl).1
  have hreg : ∀ j (x : F), (∀ n < (0 : ℤ), X.e x j n = 0) → ∀ P, M.PlaceReducesTo₂ P (X.w j) → x ∈ P.1 :=
    fun j x hx => ((X.xp.2 x).2.2 j).2.1.mpr hx
  obtain ⟨N, hN⟩ := hfa
  have hreg' : ∀ j P, M.PlaceReducesTo₂ P (X.w j) → X.ta j ^ N * a ∈ P.1 := fun j =>
    hreg j _ (fun n hn => by rw [polesAtDiscCenters_shift h0 X j N a n]; exact hN j _ (by omega))
  have hta : ∀ j P, M.PlaceReducesTo₂ P (X.w j) → X.ta j ∈ P.1 := fun j =>
    hreg j _ (fun n hn => by rw [(X.pl.2.2.2 j).2.2.2, Pi.single_apply, if_neg (by omega)])
  refine ⟨fun P hP => ?_, fun j => ?_⟩
  · by_contra hna
    obtain ⟨j, hj⟩ := ha P hna
    have hnv : ¬ Val P (X.ta j) 0 := fun hv => hP j ((hQ0 j P).mpr ⟨hj, hv⟩)
    have hv1 : P.1.valuation (X.ta j) = 1 := by
      have hle := (P.1.valuation_le_one_iff _).mpr (hta j P hj)
      have hnl : ¬ P.1.valuation (X.ta j) < 1 := by
        intro hlt; apply hnv
        show P.1.valuation (X.ta j - algebraMap Ω F 0) < 1
        rwa [map_zero, sub_zero]
      exact le_antisymm hle (not_lt.mp hnl)
    apply hna
    have hle := (P.1.valuation_le_one_iff _).mpr (hreg' j P hj)
    rw [map_mul, map_pow, hv1, one_pow, one_mul] at hle
    exact (P.1.valuation_le_one_iff _).mp hle
  · obtain ⟨c, hc, hex⟩ := X.se j (X.ta j ^ N * a) (hreg' j)
    refine ⟨fun i => if 0 ≤ i + N then c (i + N).toNat else 0, N, fun i => ?_, fun i hi => ?_, fun m => ?_⟩
    · dsimp only
      split_ifs with hi
      · rw [hc, polesAtDiscCenters_shift h0 X j N a]; congr 1; omega
      · rw [map_zero]; exact (hN j i (by omega)).symm
    · dsimp only; rw [if_neg (by omega)]
    · obtain ⟨a', ha', he⟩ := hex m
      refine ⟨a', ha' _ (hOv j), ?_⟩
      rw [← he]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only
      rw [if_pos (by omega), show ((n : ℤ) - N + N).toNat = n by omega]

end DiscCenterPoles

theorem polesAtDiscCenters_isAwayFromConstantTerms (h0 : L0) (h2 : M2) : PolesAtDiscCenters := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X Q hQ
  refine ⟨fun j j' hjj => ?_, fun a ha hfa => polesAtDiscCenters_main h0 X Q hQ a ha hfa⟩
  have hQ0 : ∀ j, ∀ P, P = Q j 0 ↔ M.PlaceReducesTo₂ P (X.w j) ∧ Val P (X.ta j) 0 := fun j => (hQ j 0 (by simp)).1
  have hOv : ∀ j, M.PlaceReducesTo₂ (Q j 0) (X.w j) := fun j => (((hQ0 j) (Q j 0)).mp rfl).1
  have he : Q j 0 = Q j' 0 := hjj
  have hP' : M.PlaceReducesTo₂ (Q j 0) (X.w j') := by rw [he]; exact hOv j'
  have hSm := (((h2 l Ω κ F b M).2.2 (X.w j)).2.1 (Q j 0) (X.w j') (hOv j)).mp hP'
  exact (X.pl.2.1 ((X.pl.2.2.2 j).1.1 (X.w j') hSm)).symm
end PadicSections.G.LocalCurveModels

import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.StableSubspaces

noncomputable section

open Matrix

namespace PadicSections
namespace G
namespace Hzk

section
variable {W : Type} [CommRing W] [IsDomain W] {n : ℕ}

def FractionVector (u : Fin n → W) : Fin n → FractionRing W :=
  fun i => algebraMap W (FractionRing W) (u i)

theorem map_mulVec_fractionVector (M : Matrix (Fin n) (Fin n) W) (u : Fin n → W) :
    (M.map (algebraMap W (FractionRing W))).mulVec (FractionVector u) = FractionVector (M.mulVec u) := by
  funext i; exact (RingHom.map_mulVec _ M u i).symm

theorem fractionVector_smul (a : W) (u : Fin n → W) :
    FractionVector (a • u) = algebraMap W (FractionRing W) a • FractionVector u := by
  funext i; simp [FractionVector]

theorem algebraMap_fractionRing_injective : Function.Injective (algebraMap W (FractionRing W)) :=
  IsFractionRing.injective W (FractionRing W)

theorem fractionVector_injective : Function.Injective (FractionVector (W := W) (n := n)) := by
  intro a b h
  funext i
  exact algebraMap_fractionRing_injective (congrFun h i)

theorem algebraMap_fractionRing_ne_zero (a : W) (ha : a ≠ 0) : algebraMap W (FractionRing W) a ≠ 0 := by
  intro h; exact ha (algebraMap_fractionRing_injective (by rw [h, map_zero]))

theorem exists_smul_eq_fractionVector (w : Fin n → FractionRing W) :
    ∃ d : W, d ≠ 0 ∧ ∃ u, algebraMap W (FractionRing W) d • w = FractionVector u := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors W) Finset.univ w
  choose u hu using fun i => hb i (Finset.mem_univ i)
  refine ⟨b, nonZeroDivisors.ne_zero b.2, u, ?_⟩
  funext i
  show _ = algebraMap W (FractionRing W) (u i)
  rw [hu i]
  simp [Algebra.smul_def]

theorem isCompl_ker_toLin_map_fractionRing (P : Matrix (Fin n) (Fin n) W) (c : W) (hc : c ≠ 0) (hP : P * P = c • P)
    (Z : Submodule (FractionRing W) (Fin n → FractionRing W))
    (H1 : ∀ u, ∃ e : W, e ≠ 0 ∧ FractionVector (e • P.mulVec u) ∈ Z)
    (H2 : ∀ u, FractionVector u ∈ Z → ∃ e : W, e ≠ 0 ∧ ∃ w, e • u = P.mulVec w) :
    IsCompl Z (LinearMap.ker (Matrix.toLin' (P.map (algebraMap W (FractionRing W))))) := by
  set PF := P.map (algebraMap W (FractionRing W)) with hPF
  have c1 : ∀ w, PF.mulVec w ∈ Z := by
    intro w
    obtain ⟨d, hd, u, hu⟩ := exists_smul_eq_fractionVector w
    obtain ⟨e, he, hZ⟩ := H1 u
    have h0 := mul_ne_zero (algebraMap_fractionRing_ne_zero e he) (algebraMap_fractionRing_ne_zero d hd)
    have : PF.mulVec w = (algebraMap W (FractionRing W) e * algebraMap W (FractionRing W) d)⁻¹ •
        FractionVector (e • P.mulVec u) := by
      calc PF.mulVec w = (algebraMap W (FractionRing W) e * algebraMap W (FractionRing W) d)⁻¹ •
            ((algebraMap W (FractionRing W) e * algebraMap W (FractionRing W) d) • PF.mulVec w) := by
            rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
        _ = _ := by
            congr 1
            rw [fractionVector_smul, ← map_mulVec_fractionVector, ← hu, Matrix.mulVec_smul, smul_smul]
    rw [this]; exact Z.smul_mem _ hZ
  have c2 : ∀ z ∈ Z, ∃ w, PF.mulVec w = z := by
    intro z hz
    obtain ⟨d, hd, u, hu⟩ := exists_smul_eq_fractionVector z
    have huZ : FractionVector u ∈ Z := by rw [← hu]; exact Z.smul_mem _ hz
    obtain ⟨e, he, w0, hw⟩ := H2 u huZ
    have h0 := mul_ne_zero (algebraMap_fractionRing_ne_zero e he) (algebraMap_fractionRing_ne_zero d hd)
    refine ⟨(algebraMap W (FractionRing W) e * algebraMap W (FractionRing W) d)⁻¹ • FractionVector w0, ?_⟩
    rw [Matrix.mulVec_smul, map_mulVec_fractionVector, ← hw, fractionVector_smul, ← hu, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ h0, one_smul]
  have c3 : PF * PF = algebraMap W (FractionRing W) c • PF := by
    rw [hPF, ← Matrix.map_mul, hP]
    ext i j
    simp [Matrix.map_apply, Matrix.smul_apply]
  constructor
  · rw [Submodule.disjoint_def]
    intro z hz hk
    obtain ⟨w, rfl⟩ := c2 z hz
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, c3, Matrix.smul_mulVec] at hk
    rcases smul_eq_zero.mp hk with h | h
    · exact absurd h (algebraMap_fractionRing_ne_zero c hc)
    · exact h
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    refine Submodule.mem_sup.mpr ⟨PF.mulVec ((algebraMap W (FractionRing W) c)⁻¹ • v), c1 _,
      v - PF.mulVec ((algebraMap W (FractionRing W) c)⁻¹ • v), ?_, by abel⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, c3,
      Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ (algebraMap_fractionRing_ne_zero c hc),
      one_smul, sub_self]

theorem mulVec_mem_ker_toLin_map_fractionRing (P Q : Matrix (Fin n) (Fin n) W) (h : Q * P = P * Q) :
    ∀ z ∈ LinearMap.ker (Matrix.toLin' (P.map (algebraMap W (FractionRing W)))),
      (Q.map (algebraMap W (FractionRing W))).mulVec z ∈
        LinearMap.ker (Matrix.toLin' (P.map (algebraMap W (FractionRing W)))) := by
  intro z hz
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hz ⊢
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← h, Matrix.map_mul, ← Matrix.mulVec_mulVec, hz,
    Matrix.mulVec_zero]

end

end Hzk
end G
end PadicSections

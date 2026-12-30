import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.Main
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Main
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.RiemannRochUpperBound

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_nat_isGenus (hF : IsFunField ka K) : ∃ g : ℕ, IsGenus ka K (g : ℤ) :=
  PadicSections.H.exists_genus_of_places_of_zero_bound PadicSections.H.placesDiscreteFiniteDegree_holds PadicSections.H.zeroCountLeDegreeOnZeros_holds ka K hF

theorem deg_nonpos_of_isDivOf (hF : IsFunField ka K) {f : K} (hf0 : f ≠ 0) {Df : HDiv ka K}
    (hD : IsDivOf ka K f Df) : Df.deg ≤ 0 := by
  classical
  obtain ⟨g, hg⟩ := exists_nat_isGenus hF
  have hfd : ∀ D : HDiv ka K, FiniteDimensional ka (LSp D) := fun D => (hg.1 D).1
  let P : HDiv ka K := Finsupp.mapRange (fun n => max (-n) 0) (by simp) Df
  have hPV : ∀ V, P V = max (-(Df V)) 0 := fun V => Finsupp.mapRange_apply
  have hP0 : 0 ≤ P := by rw [Finsupp.le_def]; intro V; rw [hPV]; simp
  have hZ0 : 0 ≤ Df + P := by
    rw [Finsupp.le_def]; intro V; rw [Finsupp.add_apply, hPV]; simp; omega
  have key : ∀ N : ℕ, (N : ℤ) * Df.deg ≤ g := by
    intro N
    have hmem : ∀ h : LSp (N • (Df + P)), InL (N • P) ((h : K) * f ^ N) := by
      intro h V s hs
      have h1 := DivisorDegreeElementary.inRiemannRoch_of_mem h.2 V s hs
      have hs0 : V.1.valuation s ≠ 0 := Voc_unif_ne_zero V hs
      rw [map_mul, map_pow, hD V s hs]
      calc V.1.valuation (h : K) * (V.1.valuation s ^ Df V) ^ N
          ≤ V.1.valuation s ^ (-((N • (Df + P)) V)) * (V.1.valuation s ^ Df V) ^ N :=
            mul_le_mul_of_nonneg_right h1 zero_le
        _ = V.1.valuation s ^ (-((N • P) V)) := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hs0]
            congr 1
            simp only [Finsupp.smul_apply, Finsupp.add_apply, nsmul_eq_mul]
            ring
    let φ : LSp (N • (Df + P)) →ₗ[ka] LSp (N • P) :=
      { toFun := fun h => ⟨(h : K) * f ^ N, Submodule.subset_span (hmem h)⟩
        map_add' := fun a b => by ext; simp [add_mul]
        map_smul' := fun c a => by ext; simp }
    have hinj : Function.Injective φ := by
      intro a b hab
      have := congrArg Subtype.val hab
      have e : (a : K) * f ^ N = (b : K) * f ^ N := this
      exact Subtype.ext (mul_right_cancel₀ (pow_ne_zero _ hf0) e)
    have := hfd (N • P)
    have h1 : Module.finrank ka (LSp (N • (Df + P))) ≤ Module.finrank ka (LSp (N • P)) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    have h2 := (hg.1 (N • (Df + P))).2
    have h3 := finrank_riemannRochSpace_le_deg_add_one₂ hF hfd (N • P) (nsmul_nonneg hP0 N)
    rw [divisor_deg_nsmul₃, divisor_deg_add₁₅] at h2
    rw [divisor_deg_nsmul₃] at h3
    have : (Module.finrank ka (LSp (N • (Df + P))) : ℤ) ≤ Module.finrank ka (LSp (N • P)) := by
      exact_mod_cast h1
    nlinarith
  by_contra hpos
  push_neg at hpos
  have := key (g + 1)
  push_cast at this
  nlinarith

end G
end PadicSections

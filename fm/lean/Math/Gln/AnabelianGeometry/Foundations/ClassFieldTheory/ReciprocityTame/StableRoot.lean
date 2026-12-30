import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.ValuationUnits
import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedField
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProRPartOfInertia
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

theorem frobeniusQuotientMemConstantExt_root {p : ℕ} (hp : p.Prime) {n : ℕ} (hn0 : 0 < n) (hpn : ¬ p ∣ n)
    {z : Cl K} (hz : z ^ n = 1) : z ∈ kSet (K := K) p := by
  have hco : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn
  refine ⟨n.totient, Nat.totient_pos.mpr hn0, ?_⟩
  have hm : p ^ n.totient ≡ 1 [MOD n] := Nat.ModEq.pow_totient hco
  rw [pow_eq_pow_mod_of_pow_eq_one₇ hz, hm, ← pow_eq_pow_mod_of_pow_eq_one₇ hz, pow_one]

theorem frobeniusQuotientMemConstantExt_stable {p : ℕ} (s : GK K) (z : Cl K) (hz : z ∈ constantExtensionSubfield p K) : s z ∈ constantExtensionSubfield p K := by
  have hle : constantExtensionSubfield p K ≤ (constantExtensionSubfield p K).comap (s : Cl K →+* Cl K) := by
    refine Subfield.closure_le.2 ?_
    rintro c (⟨a, rfl⟩ | hc)
    · show s (algebraMap K (Cl K) a) ∈ constantExtensionSubfield p K
      rw [s.commutes]; exact constantExtensionSubfield_K a
    · show s c ∈ constantExtensionSubfield p K
      refine constantExtensionSubfield_k p K ?_
      have hk : ClosureConstantField (K := K) p ≤ (ClosureConstantField (K := K) p).comap (s : Cl K →+* Cl K) := by
        refine Subfield.closure_le.2 fun d hd => ?_
        exact Subfield.subset_closure (galois_apply_of_mem_kSet₂ s hd)
      exact hk hc
  exact hle hz

theorem frobeniusQuotientMemConstantExt_holds : FrobeniusQuotientMemConstantExt := by
  intro p hp ka K _ _ _ _ _ hK et n hn0 hpn hn ph hph y hy0 hyn hyg
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  set q := Nat.card ka
  set β := ph y / y ^ q with hβ
  have hgeo : ∀ g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), g β = β := by
    intro g hg
    have hc : ph⁻¹ * g * ph ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K) := by
      intro z hz
      have h1 := hg (ph z) (frobeniusQuotientMemConstantExt_stable ph z hz)
      simp [AlgEquiv.mul_apply, h1]
    have he : (et (ph⁻¹ * g * ph) : Cl K) = et g := by
      rw [map_mul, map_mul, mul_comm (et ph⁻¹), mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    have h2 : g (ph y) = ph (et g : Cl K) * ph y := by
      have h3 := hyg _ hc
      rw [he] at h3
      have h4 : g (ph y) = ph ((ph⁻¹ * g * ph) y) := by simp [AlgEquiv.mul_apply]
      rw [h4, h3, map_mul]
    have hroot : (et g : Cl K) ∈ kSet (K := K) p := by
      refine frobeniusQuotientMemConstantExt_root hp hn0 hpn ?_
      rw [← Units.val_pow_eq_pow_val, hn, Units.val_one]
    have hne : (et g : Cl K) ≠ 0 := Units.ne_zero _
    rw [hβ, map_div₀, map_pow, h2, hyg g hg, hph _ hroot, mul_pow]
    field_simp
  have hβn : β ^ n ∈ constantExtensionSubfield p K := by
    rw [hβ, div_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul]
    exact Subfield.div_mem _ (frobeniusQuotientMemConstantExt_stable ph _ hyn) (Subfield.pow_mem _ hyn _)
  obtain ⟨hAC, hF⟩ := isFunField_constantExtension₂ hp hK
  have hctx : IsKummerFieldSetting p ka K (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) :=
    ⟨hp, hK, fun a => constantExtensionSubfield_K a, ⟨∅, Set.finite_empty, by simp [constantExtensionSubfield]⟩, hAC, hF⟩
  exact geomFixedRootMemField_holds p ka K (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) hctx n hn0 hpn β hgeo hβn

end FunctionFieldLFunctionRoots
end G
end PadicSections

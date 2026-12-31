import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerCharacters.Kernel
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerCharacters.Inertia
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def kummerCharacterEmbedded (n : ℕ) [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) {Q : Type} [CommGroup Q]
    (ι : rootsOfUnity n (HE.Cl K) →* Q) : Kˣ →* (HE.GK K →* Q) where
  toFun h := ι.comp (kummerMapHom n hζ h)
  map_one' := by rw [map_one, MonoidHom.comp_one]
  map_mul' a b := by
    ext g
    simp only [map_mul, MonoidHom.comp_apply, MonoidHom.mul_apply]

theorem kummerCharacterEmbedded_apply (n : ℕ) [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) {Q : Type}
    [CommGroup Q] (ι : rootsOfUnity n (HE.Cl K) →* Q) (h : Kˣ) (g : HE.GK K) :
    kummerCharacterEmbedded n hζ ι h g = ι (kummerCharacterRootsOfUnity n hζ h g) := rfl

theorem kummerCharacterEmbedded_ker {p : ℕ} (hp : p.Prime) [CharP K p] (n : ℕ) [NeZero n] (hpn : ¬ p ∣ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) {Q : Type} [CommGroup Q]
    (ι : rootsOfUnity n (HE.Cl K) →* Q) (hι : Function.Injective ι) (h : Kˣ)
    (h1 : kummerCharacterEmbedded n hζ ι h = 1) : h ∈ NthPowerSubgroup K n := by
  obtain ⟨b, hb⟩ := exists_pow_eq_of_kummerRatio_eq_one hp hpn h fun g => by
    have := DFunLike.congr_fun h1 g
    rw [kummerCharacterEmbedded_apply, MonoidHom.one_apply, ← map_one ι] at this
    have h2 := congrArg (fun u : rootsOfUnity n (HE.Cl K) => ((u : (HE.Cl K)ˣ) : HE.Cl K))
      (hι this)
    simpa [kummerCharacterRootsOfUnity_apply] using h2
  exact ⟨b, hb⟩

theorem kummerCharacterEmbedded_pow (n : ℕ) [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) {Q : Type}
    [CommGroup Q] (ι : rootsOfUnity n (HE.Cl K) →* Q) (h : Kˣ) (hh : h ∈ NthPowerSubgroup K n) :
    kummerCharacterEmbedded n hζ ι h = 1 := by
  obtain ⟨b, rfl⟩ := hh
  ext g
  rw [powMonoidHom_apply, map_pow, MonoidHom.pow_apply, kummerCharacterEmbedded_apply, MonoidHom.one_apply]
  rw [← map_pow]
  have : (kummerCharacterRootsOfUnity n hζ b g) ^ n = 1 := by
    apply Subtype.ext
    exact (mem_rootsOfUnity n _).1 (kummerCharacterRootsOfUnity n hζ b g).2
  rw [this, map_one]

theorem kummerCharacterEmbedded_mem [Finite ka] (l : ℕ) [Fact l.Prime] (n : ℕ) [NeZero n] {ζ0 : ka}
    (hζ0 : IsPrimitiveRoot ζ0 n)
    (ι : rootsOfUnity n (HE.Cl K) →* (PadicAlgCl l)ˣ)
    (hunif : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) (M : Finset (B.HPlace ka K))
    (h : Kˣ) (hh : h ∈ SelmerUnitSubgroup ka K M n) :
    kummerCharacterEmbedded n (hζ0.map_of_injective (algebraMap ka K).injective) ι h ∈ GaloisCharacterSet l M n := by
  set hζ := hζ0.map_of_injective (algebraMap ka K).injective
  refine ⟨isOpen_ker_comp_kummerCharacter hζ h ι, ?_, ?_⟩
  · intro w hw hM i hi
    haveI := Fintype.ofFinite ka
    let v : B.HPlace ka K := ⟨HE.below w, fun c => PlaceBelowFiniteField.mem_of_pow_eq_self (HE.below w) _
      (Fintype.card ka) (Fintype.one_lt_card) (by rw [← map_pow, FiniteField.pow_card]),
      PlaceBelowFiniteField.below_ne_top w hw⟩
    have hv : v ∉ M := fun hvM => hM v hvM rfl
    obtain ⟨D, hD, hDn⟩ := hh
    obtain ⟨k, hk⟩ := hDn v hv
    obtain ⟨t, ht⟩ := hunif v
    have hvt := B.Voc_unif_ne_zero v ht
    have ht0 : t ≠ 0 := fun h0 => hvt (by rw [h0, map_zero])
    have hval : v.1.valuation ((h : K) / (t ^ k) ^ n) = 1 := by
      rw [map_div₀, hD v t ht, map_pow, map_zpow₀, hk, ← zpow_natCast, ← zpow_mul, mul_comm,
        div_self (zpow_ne_zero _ hvt)]
    have hb : t ^ k ≠ 0 := zpow_ne_zero _ ht0
    have h1 : kummerRatio n h i = 1 := by
      refine kummerRatio_eq_one_of_inertAt hζ0 h w (t ^ k) hb ?_ ?_ i hi
      · show (h : K) / (t ^ k) ^ n ∈ HE.below w
        exact (v.1.valuation_le_one_iff _).1 (le_of_eq hval)
      · show (t ^ k) ^ n / (h : K) ∈ HE.below w
        have : (t ^ k) ^ n / (h : K) = ((h : K) / (t ^ k) ^ n)⁻¹ := (inv_div _ _).symm
        rw [this]
        exact (v.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hval, inv_one])
    rw [kummerCharacterEmbedded_apply]
    have : kummerCharacterRootsOfUnity n hζ h i = 1 := by
      apply Subtype.ext; ext
      rw [kummerCharacterRootsOfUnity_apply, h1]; rfl
    rw [this, map_one]
  · intro g
    rw [kummerCharacterEmbedded_apply, ← map_pow]
    have : (kummerCharacterRootsOfUnity n hζ h g) ^ n = 1 := by
      apply Subtype.ext
      exact (mem_rootsOfUnity n _).1 (kummerCharacterRootsOfUnity n hζ h g).2
    rw [this, map_one]

end FunctionFieldLFunctionRoots
end G
end PadicSections

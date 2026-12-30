import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace LocalizationPointLift

variable {k K : Type} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) [IsFractionRing A K]

abbrev Loc (m : Ideal A) [m.IsPrime] : Subalgebra A K :=
  Localization.subalgebra.ofField K m.primeCompl m.primeCompl_le_nonZeroDivisors

theorem mem_loc (m : Ideal A) [m.IsPrime] (x : K) :
    x ∈ Loc A m ↔ ∃ (a s : A) (_ : s ∈ m.primeCompl), x = algebraMap A K a * (algebraMap A K s)⁻¹ :=
  Iff.rfl

def vm [IsDedekindDomain A] (m : Ideal A) [m.IsMaximal] (hm : m ≠ ⊥) : ValuationSubring K where
  toSubring := (Loc A m).toSubring
  mem_or_inv_mem' x := by
    have : IsDiscreteValuationRing (Loc A m) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hm _
    rcases ValuationRing.isInteger_or_isInteger (Loc A m) x with ⟨a, ha⟩ | ⟨a, ha⟩
    · left; rw [← ha]; exact a.2
    · right; rw [← ha]; exact a.2

variable [IsDedekindDomain A] (m : Ideal A) [m.IsMaximal] (hm : m ≠ ⊥)

theorem mem_localisation_iff (x : K) : x ∈ vm A m hm ↔ ∃ (a s : A) (_ : s ∉ m), x = (a : K) * (s : K)⁻¹ :=
  Iff.rfl

theorem coe_mem_localisation (a : A) : (a : K) ∈ vm A m hm :=
  (mem_localisation_iff A m hm _).mpr ⟨a, 1, m.ne_top_iff_one.mp (Ideal.IsMaximal.ne_top inferInstance), by simp⟩

theorem inv_mem_localisation (s : A) (hs : s ∉ m) : (s : K)⁻¹ ∈ vm A m hm :=
  (mem_localisation_iff A m hm _).mpr ⟨1, s, hs, by simp⟩

theorem ne_zero_of_not_mem (s : A) (hs : s ∉ m) : (s : K) ≠ 0 := by
  intro h
  apply hs
  have : s = 0 := Subtype.ext h
  rw [this]; exact m.zero_mem


theorem ne_top : vm A m hm ≠ ⊤ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have ha0' : (a : K) ≠ 0 := fun h => ha0 (Subtype.ext h)
  intro htop
  have : (a : K)⁻¹ ∈ vm A m hm := htop ▸ ValuationSubring.mem_top _
  obtain ⟨b, s, hs, hb⟩ := (mem_localisation_iff A m hm _).mp this
  have hs0 := ne_zero_of_not_mem A m s hs
  have : (s : K) = (a : K) * b := by
    field_simp at hb
    rw [hb]
  have : s = a * b := Subtype.ext this
  exact hs (this ▸ m.mul_mem_right b ha)

theorem uniq (v : ValuationSubring K) (hA : ∀ a : A, (a : K) ∈ v)
    (hmv : ∀ a : A, a ∈ m ↔ v.valuation (a : K) < 1) : v = vm A m hm := by
  have hs1 : ∀ s : A, s ∉ m → v.valuation (s : K) = 1 := fun s hs =>
    le_antisymm (v.valuation_le_one ⟨s, hA s⟩) (not_lt.mp fun h => hs ((hmv s).mpr h))
  ext x
  constructor
  · intro hx
    by_contra hxm
    have hx0 : x ≠ 0 := fun h => hxm (h ▸ (vm A m hm).zero_mem)
    have hi : x⁻¹ ∈ vm A m hm := ((vm A m hm).mem_or_inv_mem x).resolve_left hxm
    obtain ⟨a, s, hs, hxa⟩ := (mem_localisation_iff A m hm _).mp hi
    have hs0 := ne_zero_of_not_mem A m s hs
    by_cases ham : a ∈ m
    · have h1 : v.valuation x⁻¹ < 1 := by
        rw [hxa, map_mul, map_inv₀, hs1 s hs, inv_one, mul_one]; exact (hmv a).mp ham
      have h2 : v.valuation x ≤ 1 := v.valuation_le_one ⟨x, hx⟩
      have h3 : v.valuation x * v.valuation x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      have h4 : v.valuation x * v.valuation x⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' h2) h1
      exact absurd h3 (ne_of_lt h4)
    · apply hxm
      have ha0 := ne_zero_of_not_mem A m a ham
      have : x = (s : K) * (a : K)⁻¹ := by
        rw [← inv_inv x, hxa, mul_inv, inv_inv, mul_comm]
      rw [this]
      exact (mem_localisation_iff A m hm _).mpr ⟨s, a, ham, rfl⟩
  · intro hx
    obtain ⟨a, s, hs, rfl⟩ := (mem_localisation_iff A m hm _).mp hx
    refine mul_mem (hA a) (v.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, hs1 s hs, inv_one]

theorem iota_ext {L : Type} [Field L] (v : ValuationSubring K) (hA : ∀ a : A, (a : K) ∈ v)
    (hrep : ∀ w ∈ v, ∃ a s : A, (s : K)⁻¹ ∈ v ∧ (s : K) ≠ 0 ∧ w = (a : K) * (s : K)⁻¹)
    (ι ι' : IsLocalRing.ResidueField v →+* L)
    (h : ∀ a : A, ι (IsLocalRing.residue v ⟨a, hA a⟩) = ι' (IsLocalRing.residue v ⟨a, hA a⟩)) :
    ι = ι' := by
  ext r
  obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨a, s, hsi, hs0, hw⟩ := hrep w.1 w.2
  have hsu : IsUnit (⟨s, hA s⟩ : v) :=
    IsUnit.of_mul_eq_one (⟨(s : K)⁻¹, hsi⟩ : v) (Subtype.ext (mul_inv_cancel₀ hs0))
  have hws : w * ⟨s, hA s⟩ = ⟨a, hA a⟩ := Subtype.ext (by
    show w.1 * s = a
    rw [hw, mul_assoc, inv_mul_cancel₀ hs0, mul_one])
  have hr : IsLocalRing.residue v w * IsLocalRing.residue v ⟨s, hA s⟩ =
      IsLocalRing.residue v ⟨a, hA a⟩ := by rw [← map_mul, hws]
  have hne : IsLocalRing.residue v ⟨s, hA s⟩ ≠ 0 :=
    (hsu.map (IsLocalRing.residue v)).ne_zero
  have e1 := congrArg ι hr
  have e2 := congrArg ι' hr
  rw [map_mul] at e1 e2
  rw [← h a] at e2
  have n1 : ι (IsLocalRing.residue v ⟨s, hA s⟩) ≠ 0 := (map_ne_zero ι).mpr hne
  have n2 : ι' (IsLocalRing.residue v ⟨s, hA s⟩) ≠ 0 := (map_ne_zero ι').mpr hne
  rw [eq_div_of_mul_eq n1 e1, eq_div_of_mul_eq n2 e2, h s]


theorem lift_ex {L : Type} [Field L] (φ : A →+* L) (hker : ∀ a, φ a = 0 ↔ a ∈ m) :
    ∃ ι : IsLocalRing.ResidueField (vm A m hm) →+* L,
      (∀ a : A, ι (IsLocalRing.residue _ ⟨a, coe_mem_localisation A m hm a⟩) = φ a) ∧
      ∀ r, ∃ a s : A, φ s ≠ 0 ∧ ι r = φ a / φ s := by
  have h1m : (1 : A) ∉ m := m.ne_top_iff_one.mp (Ideal.IsMaximal.ne_top inferInstance)
  have hg : ∀ s : m.primeCompl, IsUnit (φ s) := fun s =>
    isUnit_iff_ne_zero.mpr (fun h => s.2 ((hker s).mp h))
  let φS : Loc A m →+* L := IsLocalization.lift (M := m.primeCompl) hg
  have hφS : ∀ x : Loc A m, ∀ a s : A, s ∉ m → (x : K) = a * (s : K)⁻¹ → φS x * φ s = φ a := by
    intro x a s hs hx
    have h2 : x * algebraMap A (Loc A m) s = algebraMap A (Loc A m) a := Subtype.ext (by
      show (x : K) * (s : K) = a
      rw [hx, mul_assoc, inv_mul_cancel₀ (ne_zero_of_not_mem A m s hs), mul_one])
    have h3 := congrArg φS h2
    rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h3
  let e : vm A m hm →+* Loc A m :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let ψ := φS.comp e
  have hψ : ∀ x : vm A m hm, ∀ a s : A, s ∉ m → (x : K) = a * (s : K)⁻¹ → ψ x * φ s = φ a :=
    fun x => hφS (e x)
  have : IsLocalHom ψ := ⟨fun x hx => by
    obtain ⟨a, s, hs, hxa⟩ := (mem_localisation_iff A m hm _).mp x.2
    have h1 := hψ x a s hs hxa
    have ha : a ∉ m := fun ham => hx.ne_zero (by
      have h0 : φ a = 0 := (hker a).mpr ham
      rw [h0] at h1
      exact (mul_eq_zero.mp h1).resolve_right (fun h => hs ((hker s).mp h)))
    have ha0 := ne_zero_of_not_mem A m a ha
    have hs0 := ne_zero_of_not_mem A m s hs
    have hxi : (x : K)⁻¹ ∈ vm A m hm :=
      (mem_localisation_iff A m hm _).mpr ⟨s, a, ha, by rw [hxa, mul_inv, inv_inv, mul_comm]⟩
    have hx0 : (x : K) ≠ 0 := by rw [hxa]; exact mul_ne_zero ha0 (inv_ne_zero hs0)
    exact IsUnit.of_mul_eq_one (⟨_, hxi⟩ : vm A m hm) (Subtype.ext (mul_inv_cancel₀ hx0))⟩
  refine ⟨IsLocalRing.ResidueField.lift ψ, fun a => ?_, fun r => ?_⟩
  · rw [IsLocalRing.ResidueField.lift_residue_apply]
    have h4 := hψ ⟨a, coe_mem_localisation A m hm a⟩ a 1 h1m (by simp)
    rwa [map_one, mul_one] at h4
  · obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨a, s, hs, hw⟩ := (mem_localisation_iff A m hm _).mp w.2
    refine ⟨a, s, fun h => hs ((hker s).mp h), ?_⟩
    rw [IsLocalRing.ResidueField.lift_residue_apply]
    exact eq_div_of_mul_eq (fun h => hs ((hker s).mp h)) (hψ w a s hs hw)

end LocalizationPointLift
end G
end PadicSections

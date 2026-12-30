import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.FromTransfer

namespace PadicSections
namespace G

def TransferCharNonvanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : Subgroup (HE.RatFuncZModGaloisGroup p)), IsOpenNormalSubgroup N →
  ∀ W : ValuationSubring (HE.RatFuncZModClosure p), (∃ x : HE.RatFuncZModGaloisGroup p, x ≠ 1 ∧ HE.InertAt x W) →
    (∀ c : HE.RatFuncZModGaloisGroup p, HE.CKeeps c W → c ∈ N) →
    ∃ r₁ : ℕ, ∀ r : ℕ, ∀ hr : r.Prime, r₁ < r →
      ∃ be : HE.RatFuncZModGaloisGroup p → ZMod r, IsOpenKernelCharOn r N be ∧
        (∀ y ∈ N, IsProRElement r y → HE.CKeeps y W → ∀ a : ProfiniteInteger, HE.CDegIs p y a →
          a.1 ⟨r, hr.pos⟩ ≠ 0 → be y ≠ 0) ∧
        ∀ g : HE.RatFuncZModGaloisGroup p, g ∉ N → ∀ y ∈ N, IsProRElement r y → HE.CKeeps y (HE.act g W) → be y = 0

def KummerCharOnCyclotomicSubgroup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : Subgroup (HE.RatFuncZModGaloisGroup p)), IsOpenNormalSubgroup N →
  ∀ W : ValuationSubring (HE.RatFuncZModClosure p), (∃ x : HE.RatFuncZModGaloisGroup p, x ≠ 1 ∧ HE.InertAt x W) →
    (∀ c : HE.RatFuncZModGaloisGroup p, HE.CKeeps c W → c ∈ N) →
    ∃ r₁ : ℕ, ∀ r : ℕ, ∀ hr : r.Prime, r₁ < r →
      ∃ N₁ : Subgroup (HE.RatFuncZModGaloisGroup p), IsOpenNormalSubgroup N₁ ∧ N₁ ≤ N ∧ 0 < N₁.relIndex N ∧ N₁.relIndex N < r ∧
      ∃ (ch : HE.RatFuncZModGaloisGroup p → ZMod r) (φ₁ : ProfiniteInteger → ZMod r), IsOpenKernelCharOn r N₁ ch ∧
        (∀ a : ProfiniteInteger, a.1 ⟨r, hr.pos⟩ ≠ 0 → φ₁ a ≠ 0) ∧
        ∀ h y : HE.RatFuncZModGaloisGroup p, y ∈ N₁ → HE.CKeeps y (HE.act h W) →
          ((∀ n ∈ N₁, ∀ s : HE.RatFuncZModGaloisGroup p, HE.CKeeps s W → h ≠ n * s) → ch y = 0) ∧
          (h ∈ N₁ → ∀ a : ProfiniteInteger, HE.CDegIs p y a → ch y = φ₁ a)

theorem proRWitnessOverFields_of_w (hL : TransferCharNonvanishing) : ProRWitnessOverFields := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk e1 MD hCo hHo hDeg hM
  obtain ⟨-, ⟨hCC, h01, hdeg', hdeg, -⟩, -⟩ := hCo
  have : CompactSpace (HE.RatFuncZModGaloisGroup p) := h01.isProfinite₂.2.1
  have : IsTopologicalGroup ((D.Km m).fixingSubgroup) := h01.prof'.1
  have : CompactSpace ((D.Km m).fixingSubgroup) := h01.prof'.2.1
  have : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  intro N _ hNo
  have hNe : IsOpenNormalSubgroup N := ⟨hNo, inferInstance⟩
  obtain ⟨w, ⟨q, rfl⟩, hwN⟩ := (hM N hNe).nonempty
  obtain ⟨⟨s, ta, W⟩, hSy, hSv⟩ := q
  have hRestrictionMapsStabilizers : ∀ c, HE.CKeeps c W → c ∈ N :=
    fun c hc => hwN (Subgroup.subset_closure ⟨W, rfl, hc⟩)
  obtain ⟨x, hx1, hxI, -⟩ := id hSv
  obtain ⟨r₁, hr₁⟩ := hL p N hNe W ⟨x, hx1, hxI⟩ hRestrictionMapsStabilizers
  obtain ⟨ph, hph, n, hFr, hz⟩ := hHo.2.2.1 s ta W hSy hSv
  refine ⟨max r₁ (max n (Nat.card (HE.RatFuncZModGaloisGroup p ⧸ N))), ?_⟩
  intro r hr hrl
  have hr1 : r₁ < r := lt_of_le_of_lt (le_max_left _ _) hrl
  have hrn : n < r := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hrl
  have hrN : Nat.card (HE.RatFuncZModGaloisGroup p ⧸ N) < r :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hrl
  obtain ⟨be, hbe, hne, hzero⟩ := hr₁ r hr hr1
  let ph' : (D.Km m).fixingSubgroup := ⟨ph, hph⟩
  obtain ⟨z, hz0⟩ := h01.onto ph'
  have hzC : z ∈ HE.CorrespondenceFibre₂ (HE.PartnerPairLimitSetLevelZero p D e1 t m) ph := by
    have h' := hz0
    rw [hCC] at h'
    exact h'
  obtain ⟨c, hc⟩ := hz z hzC
  have hz1 : (ph', c * z * c⁻¹) ∈ MD.CC := h01.conj _ _ c hz0
  obtain ⟨y₀, hy₀⟩ := ProfiniteIntIdempotent.powEx ph' (ProfiniteIntIdempotent.eR hr)
  obtain ⟨x₀, hx₀⟩ := ProfiniteIntIdempotent.powEx (c * z * c⁻¹) (ProfiniteIntIdempotent.eR hr)
  have hyx : (y₀, x₀) ∈ MD.CC := h01.pow _ _ _ _ _ hz1 hy₀ hx₀
  have hxP : IsProRElement r x₀ := ProfiniteIntIdempotent.isProRElement_of_isProfinitePow_idempotent hr _ _ hx₀
  have hxK : HE.CKeeps x₀ W := KeptPlacesProfinitePow.keeps_of_isProfinitePow hc hx₀
  have hxN : x₀ ∈ N := ProRElementsKeptPlaces.mem_of_isProRElement_of_card_quotient_lt N hNo hr hrN x₀ hxP
  have hd1 : (MD.deg' ph').1 ⟨r, hr.pos⟩ = (n : ZMod r) := FrobeniusPeriodDegree.deg_frob p hFr (hdeg' ph') hr
  have hn0 : (n : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd hFr.1 hd
    omega
  have hd2 : (MD.deg' y₀).1 ⟨r, hr.pos⟩ = (MD.deg' ph').1 ⟨r, hr.pos⟩ :=
    DegreeUnderIdempotent.deg_idempotent_pow_eq h01.deg'_deg hr ph' y₀ hy₀ (by rw [hd1]; exact hn0)
  have hd3 : (MD.deg x₀).1 ⟨r, hr.pos⟩ ≠ 0 := by
    rw [h01.deg_eq _ _ hyx, hd2, hd1]; exact hn0
  refine ⟨y₀, x₀, be, ProfiniteIntIdempotent.isProRElement_of_isProfinitePow_idempotent hr _ _ hy₀, hyx, hbe, ?_, ?_⟩
  · exact hne x₀ hxN hxP hxK (MD.deg x₀) (hdeg x₀) hd3
  · intro ga hga
    exact hzero ga hga (ga * x₀ * ga⁻¹) (‹N.Normal›.conj_mem _ hxN ga) (ProRElementsKeptPlaces.isProRElement_conj₂ x₀ ga hxP)
      (ProRElementsKeptPlaces.keeps_conj hxK ga)

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.UnramifiedKummerTheory.RootValuation
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProPrimePart
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction

noncomputable section

namespace PadicSections
namespace G

theorem valuation_natCast_eq_one_of_char_not_dvd {p : ℕ} (hp : p.Prime) {A : Type} [Field A] [CharP A p]
    (W : ValuationSubring A) {M : ℕ} (hM : ¬ p ∣ M) : W.valuation (M : A) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : (M : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hM
  have h1 : ((M : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz
  have h2 : (M : A) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) A) h1
    simpa using this
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have h3 : W.valuation (M : A) ^ (p - 1) = 1 := by rw [← map_pow, h2, map_one]
  rcases lt_trichotomy (W.valuation (M : A)) 1 with h | h | h
  · exact absurd h3 (ne_of_lt (pow_lt_one₀ zero_le h hp1))
  · exact h
  · exact absurd h3 (ne_of_gt (one_lt_pow₀ h hp1))


open InertiaProPrimePart in
theorem exists_valuation_eq_pow_prime_pow {p : ℕ} (hp : p.Prime) {ka K' : Type} [Field ka] [Finite ka] [Field K']
    [Algebra ka K'] [CharP K' p] (hK : B.IsFunField ka K') (w : ValuationSubring (HE.Cl K'))
    (hw : w ≠ ⊤) {r n : ℕ} (hr : r.Prime) (hrp : r ≠ p) {b : K'} (hb : b ≠ 0)
    {β : HE.Cl K'} (hβ : β ^ (r ^ n) = algebraMap K' (HE.Cl K') b)
    (hfix : ∀ g : HE.GK K', HE.InertAt g w → g β = β) :
    ∃ x : K', x ≠ 0 ∧ w.valuation (algebraMap K' (HE.Cl K') b) =
      w.valuation (algebraMap K' (HE.Cl K') x) ^ (r ^ n) := by
  have : CharP ka p := (algebraMap ka K').charP (algebraMap ka K').injective p
  have hS : IsFiniteFunctionFieldSetting p ka K' (HE.Cl K') :=
    ⟨hp, inferInstance, inferInstance, hK, inferInstance⟩
  obtain ⟨τ, t, s, ζ, hτI, -, hτK⟩ := tameKummerElementOfPrime_holds p ka K' (HE.Cl K') r hr hS hrp w hw
  obtain ⟨ht0, hgen, hsN⟩ := hτK
  obtain ⟨hs, hζ, hτs⟩ := hsN n
  have hI : HE.InertAt (τ : HE.GK K') w := by
    unfold IsInertiaElement at hτI
    unfold HE.InertAt
    rw [← fixesValuationSubring_iff]
    exact hτI
  have hM0 : r ^ n ≠ 0 := pow_ne_zero _ hr.ne_zero
  have hrpd : ¬ p ∣ r ^ n := by
    intro h
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h)).symm
  exact exists_valuation_eq_pow_of_root_fixed w τ hI.2 hM0 (valuation_natCast_eq_one_of_char_not_dvd hp w hrpd) ht0 hs hζ hτs hgen hb hβ
    (hfix τ hI)


theorem exists_valuation_eq_pow_of_inertia_fixes {p : ℕ} (hp : p.Prime) {ka K' : Type} [Field ka] [Finite ka] [Field K']
    [Algebra ka K'] [CharP K' p] (hK : B.IsFunField ka K') (w : ValuationSubring (HE.Cl K'))
    (hw : w ≠ ⊤) {b : K'} (hb : b ≠ 0) (M : ℕ) : ¬ p ∣ M → ∀ γ : HE.Cl K',
    γ ^ M = algebraMap K' (HE.Cl K') b → (∀ g : HE.GK K', HE.InertAt g w → g γ = γ) →
    ∃ x : K', x ≠ 0 ∧ w.valuation (algebraMap K' (HE.Cl K') b) =
      w.valuation (algebraMap K' (HE.Cl K') x) ^ M := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | prime_pow r n hr hn =>
    intro hpd γ hγ hfix
    have hrp : r ≠ p := by
      rintro rfl
      exact hpd (dvd_pow_self r hn.ne')
    exact exists_valuation_eq_pow_prime_pow hp hK w hw hr hrp hb hγ hfix
  | zero => intro h; exact absurd (dvd_zero p) h
  | one => intro _ _ _ _; exact ⟨b, hb, by rw [pow_one]⟩
  | coprime a c _ _ hco iha ihc =>
    intro hpd γ hγ hfix
    have hpa : ¬ p ∣ a := fun h => hpd (dvd_mul_of_dvd_left h c)
    have hpc : ¬ p ∣ c := fun h => hpd (dvd_mul_of_dvd_right h a)
    obtain ⟨x1, hx1, e1⟩ := iha hpa (γ ^ c) (by rw [← pow_mul, mul_comm, hγ])
      (fun g hg => by rw [map_pow, hfix g hg])
    obtain ⟨x2, hx2, e2⟩ := ihc hpc (γ ^ a) (by rw [← pow_mul, hγ])
      (fun g hg => by rw [map_pow, hfix g hg])
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hco
    refine ⟨x2 ^ u * x1 ^ v, mul_ne_zero (zpow_ne_zero _ hx2) (zpow_ne_zero _ hx1), ?_⟩
    set B := w.valuation (algebraMap K' (HE.Cl K') b)
    have hB : B ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).mpr hb
    have hX1 : w.valuation (algebraMap K' (HE.Cl K') x1) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).mpr hx1
    have hX2 : w.valuation (algebraMap K' (HE.Cl K') x2) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).mpr hx2
    rw [map_mul, map_zpow₀, map_zpow₀, map_mul, map_zpow₀, map_zpow₀, mul_pow, ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    have k1 : w.valuation (algebraMap K' (HE.Cl K') x2) ^ (u * ((a * c : ℕ) : ℤ)) = B ^ (u * a) := by
      rw [e2, ← zpow_natCast, ← zpow_mul]; push_cast; ring_nf
    have k2 : w.valuation (algebraMap K' (HE.Cl K') x1) ^ (v * ((a * c : ℕ) : ℤ)) = B ^ (v * c) := by
      rw [e1, ← zpow_natCast, ← zpow_mul]; push_cast; ring_nf
    rw [k1, k2, ← zpow_add₀ hB, huv, zpow_one]


private theorem valuation_eq_one_iff_mem_and_inv {K : Type} [Field K] (A : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    A.valuation x = 1 ↔ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
  have h0 : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  constructor
  · intro h
    rw [h, inv_one]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp h2)

theorem exists_valuation_eq_pow_of_inertia_fixed {p : ℕ} (hp : p.Prime) {ka K' : Type} [Field ka] [Finite ka] [Field K']
    [Algebra ka K'] [CharP K' p] (hK : B.IsFunField ka K') {N : ℕ} (hN : ¬ p ∣ N)
    {b : K'} (hb : b ≠ 0) {β : HE.Cl K'} (hβ : β ^ N = algebraMap K' (HE.Cl K') b)
    (v : ValuationSubring K') (hv : v ≠ ⊤)
    (hfix : ∀ w : ValuationSubring (HE.Cl K'), w ≠ ⊤ → HE.below w = v →
      ∀ g : HE.GK K', HE.InertAt g w → g β = β) :
    ∃ t : K', t ≠ 0 ∧ v.valuation b = v.valuation t ^ N := by
  obtain ⟨w, hwv⟩ := exists_valuationSubring_comap_eq₁₃ (L := HE.Cl K') v
  have hw : w ≠ ⊤ := by
    rintro rfl
    apply hv
    rw [← hwv]
    ext x
    simp [ValuationSubring.mem_comap]
  have hbw : HE.below w = v := hwv
  obtain ⟨x, hx, e⟩ := exists_valuation_eq_pow_of_inertia_fixes hp hK w hw hb N hN β hβ (hfix w hw hbw)
  refine ⟨x, hx, ?_⟩
  have hxN : x ^ N ≠ 0 := pow_ne_zero _ hx
  set z := b / x ^ N with hz
  have hz0 : z ≠ 0 := div_ne_zero hb hxN
  have hwz : w.valuation (algebraMap K' (HE.Cl K') z) = 1 := by
    have hX : w.valuation (algebraMap K' (HE.Cl K') x) ^ N ≠ 0 := by
      apply pow_ne_zero; rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).mpr hx
    rw [hz, map_div₀, map_div₀, map_pow, map_pow, e, div_self hX]
  have hvz : v.valuation z = 1 := by
    rw [valuation_eq_one_iff_mem_and_inv _ hz0, ← hwv, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      map_inv₀]
    exact (valuation_eq_one_iff_mem_and_inv _ ((map_ne_zero _).mpr hz0)).mp hwz
  have : b = z * x ^ N := by rw [hz, div_mul_cancel₀ _ hxN]
  rw [this, map_mul, hvz, one_mul, map_pow]

end G
end PadicSections

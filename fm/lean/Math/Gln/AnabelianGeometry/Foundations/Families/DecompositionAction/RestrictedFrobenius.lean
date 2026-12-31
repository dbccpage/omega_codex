import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ResidueFieldImage
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.TowerInclusion

noncomputable section

namespace PadicSections
namespace G
namespace DecompositionFixesFiniteField

open B HR FamCut

theorem fix {K : Type} [Field K] {p d : ℕ} (u : ValuationSubring (HE.Cl K)) (hp : p.Prime)
    (hdeg : HE.DegIs p u d) (g : HE.GK K) (hg : HE.act g u = u) (c : HE.Cl K) (hx0 : c ^ (p ^ d) = c) :
    g c = c := by
  have hcard : Nat.card (IsLocalRing.ResidueField (u.comap (algebraMap K (HE.Cl K)))) = p ^ d := hdeg
  have : Finite (IsLocalRing.ResidueField (u.comap (algebraMap K (HE.Cl K)))) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have hq2 : 2 ≤ p ^ d := by
    have := Finite.one_lt_card (α := IsLocalRing.ResidueField (u.comap (algebraMap K (HE.Cl K))))
    omega
  have hmem : ∀ a : HE.Cl K, g a ∈ u ↔ a ∈ u := by
    intro a
    have h1 : g a ∈ HE.act g u ↔ g a ∈ u := by rw [hg]
    rw [← h1]
    unfold HE.act
    rw [ValuationSubring.mem_comap]
    simp
  have hxu : c ∈ u := mem_valuationSubring_of_pow_eq_self₂ u _ hq2 _ hx0
  let X : u := ⟨c, hxu⟩
  have hXq : X ^ (p ^ d) = X := Subtype.ext (by simpa [X] using hx0)
  let Y : u := ⟨g c, (hmem c).mpr hxu⟩
  have hYq : Y ^ (p ^ d) = Y := Subtype.ext (by
    show (g c) ^ (p ^ d) = g c
    rw [← map_pow, hx0])
  obtain ⟨k, hm⟩ := exists_congr_comap_of_pow_card_eq_self u (p ^ d) (by omega) hcard X hXq
  have hn := ValuationSubring.coe_mem_nonunits_iff.mpr hm
  rw [ValuationSubring.mem_nonunits_iff_or] at hn
  have hmY : Y - comapValuationInclusion₂ u k ∈ IsLocalRing.maximalIdeal u := by
    rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
    have e1 : ((Y - comapValuationInclusion₂ u k : u) : HE.Cl K) = g ((X - comapValuationInclusion₂ u k : u) : HE.Cl K) := by
      show g c - algebraMap K (HE.Cl K) k = g (c - algebraMap K (HE.Cl K) k)
      rw [map_sub, AlgEquiv.commutes]
    rw [e1]
    rcases hn with h | h
    · left; rw [h, map_zero]
    · right
      rw [← map_inv₀, hmem]
      exact h
  have hrY : IsLocalRing.residue u Y = IsLocalRing.residue u X := by
    rw [← sub_eq_zero, ← map_sub]
    have : Y - X = (Y - comapValuationInclusion₂ u k) - (X - comapValuationInclusion₂ u k) := by ring
    rw [this, map_sub, (IsLocalRing.residue_eq_zero_iff _).mpr hmY,
      (IsLocalRing.residue_eq_zero_iff _).mpr hm, sub_self]
  have := eq_of_pow_eq_self_of_residue_eq u _ (residueField_natCast_card_eq_zero u _ hcard) Y X hYq hXq hrY
  exact congrArg Subtype.val this

theorem close {C : Type} [Field C] {p n : ℕ} [hp : Fact p.Prime] [CharP C p] (u : ValuationSubring C)
    (hn : 1 ≤ n) {a b : C} (ha : a ^ (p ^ n) = a) (hb : b ^ (p ^ n) = b)
    (h : u.valuation (a - b) < 1) : a = b := by
  have hq : 2 ≤ p ^ n := Nat.one_lt_pow (by omega) hp.out.one_lt
  have hz : (a - b) ^ (p ^ n) = a - b := by rw [sub_pow_char_pow, ha, hb]
  by_contra hne
  have hz0 : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hzi : (a - b)⁻¹ ^ (p ^ n) = (a - b)⁻¹ := by rw [inv_pow, hz]
  have h1 : u.valuation (a - b)⁻¹ ≤ 1 := (u.valuation_le_one_iff _).mpr (mem_valuationSubring_of_pow_eq_self₂ u _ hq _ hzi)
  have h2 : u.valuation (a - b) * u.valuation (a - b)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
  have h3 : u.valuation (a - b) * u.valuation (a - b)⁻¹ ≤ u.valuation (a - b) * 1 :=
    mul_le_mul' (le_refl _) h1
  rw [h2, mul_one] at h3
  exact absurd (lt_of_le_of_lt h3 h) (lt_irrefl 1)

theorem restr {L T : Type} [Field L] [Field T] [Algebra L T] (ph : T ≃+* T)
    (h2 : ∀ x : L, ∃ y : L, ph (algebraMap L T x) = algebraMap L T y)
    (h3 : ∀ x : L, ∃ y : L, ph.symm (algebraMap L T x) = algebraMap L T y) :
    ∃ φ : L ≃+* L, ∀ x, ph (algebraMap L T x) = algebraMap L T (φ x) := by
  choose f hf using h2
  choose g hg using h3
  have hi := (algebraMap L T).injective
  have hl : Function.LeftInverse g f := fun x => hi (by rw [← hg, ← hf, RingEquiv.symm_apply_apply])
  have hr : Function.RightInverse g f := fun y => hi (by rw [← hf, ← hg, RingEquiv.apply_symm_apply])
  have hm : ∀ x y : L, f (x * y) = f x * f y := fun x y => hi (by rw [← hf, map_mul, map_mul, map_mul, hf, hf])
  have ha : ∀ x y : L, f (x + y) = f x + f y := fun x y => hi (by rw [← hf, map_add, map_add, map_add, hf, hf])
  exact ⟨RingEquiv.mk (Equiv.mk f g hl hr) hm ha, hf⟩

theorem iterate_algebraMap_eq_algebraMap_iterate {L T : Type} [Field L] [Field T] [Algebra L T] (ph : T ≃+* T) (φ : L ≃+* L)
    (hφ : ∀ x, ph (algebraMap L T x) = algebraMap L T (φ x)) (m : ℕ) (x : L) :
    (⇑ph)^[m] (algebraMap L T x) = algebraMap L T ((⇑φ)^[m] x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, hφ, Function.iterate_succ_apply']

theorem exists_iterate_eq_self_of_finite_orbit₄ {L T : Type} [Field L] [Field T] [Algebra L T] (ph : T ≃+* T) (φ : L ≃+* L)
    (hφ : ∀ x, ph (algebraMap L T x) = algebraMap L T (φ x))
    (hfin : ∀ x : L, {y | ∃ m : ℕ, (⇑ph)^[m] (algebraMap L T x) = y}.Finite) :
    ∀ x : L, ∃ N, 1 ≤ N ∧ (⇑φ)^[N] x = x := by
  intro x
  have hm : ∀ m : ℕ, (⇑ph)^[m] (algebraMap L T x) ∈ {y | ∃ m : ℕ, (⇑ph)^[m] (algebraMap L T x) = y} :=
    fun m => ⟨m, rfl⟩
  obtain ⟨a, b, hab, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hm (hfin x)
  refine ⟨b - a, by omega, (algebraMap L T).injective ?_⟩
  rw [← iterate_algebraMap_eq_algebraMap_iterate ph φ hφ]
  apply ph.injective.iterate a
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le, he]

theorem keep {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {n l : ℕ}
    (S : Fin n → HPlace k L) (ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S))
    (hK : KeepsS l S ph) (φ : L ≃+* L) (hφ : ∀ x, ph (algebraMap L _ x) = algebraMap L _ (φ x))
    (i : Fin n) (x : L) : φ x ∈ (S i).1 ↔ x ∈ (S i).1 := by
  obtain ⟨W, hW⟩ := PlacesAboveRestriction.exists_over (F := L) (F' := twT k L A l (Set.range S)) (S i).1
  have h1 : twOverSet k L {S i} _ W := ⟨S i, rfl, hW⟩
  obtain ⟨V, hV, hV2⟩ := (hK i W).1 h1
  rw [Set.mem_singleton_iff] at hV
  subst hV
  have e1 : x ∈ ((W.comap ph.toRingHom).comap (algebraMap L _)) ↔ x ∈ (S i).1 := by rw [hV2]
  have e2 : φ x ∈ W.comap (algebraMap L _) ↔ φ x ∈ (S i).1 := by rw [hW]
  rw [← e1, ← e2]
  show algebraMap L _ (φ x) ∈ W ↔ ph (algebraMap L _ x) ∈ W
  rw [hφ]

end DecompositionFixesFiniteField
end G
end PadicSections

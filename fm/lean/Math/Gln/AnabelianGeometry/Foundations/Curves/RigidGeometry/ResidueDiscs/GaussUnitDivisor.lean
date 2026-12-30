import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RigidGeometry.ResidueDiscs.Uniformizer

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem goodRed_red_pow₂ (G : V.GoodRed E O F Fb) {a : F} (ha : a ∈ G.A) (k : ℕ) :
    G.red (a ^ k) = G.red a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, goodRed_red_one₃]
  | succ k ih => rw [pow_succ, pow_succ, goodRed_red_mul₆ G (pow_mem ha k) ha, ih]

theorem goodRed_red_prod_pow {ι : Type} (G : V.GoodRed E O F Fb) (s : Finset ι) (a : ι → F)
    (ha : ∀ i ∈ s, a i ∈ G.A) (k : ι → ℕ) :
    (∏ i ∈ s, a i ^ k i) ∈ G.A ∧ G.red (∏ i ∈ s, a i ^ k i) = ∏ i ∈ s, G.red (a i) ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [goodRed_red_one₃, G.A.one_mem]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hj' := ha j (Finset.mem_insert_self j s)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    refine ⟨G.A.mul_mem _ _ (pow_mem hj' _) ih'.1, ?_⟩
    rw [goodRed_red_mul₆ G (pow_mem hj' _) ih'.1, goodRed_red_pow₂ G hj', ih'.2]

theorem valuation_prod_pow_eq_one {ι : Type} (A : ValuationSubring F) (s : Finset ι) (a : ι → F)
    (ha : ∀ i ∈ s, A.valuation (a i) = 1) (k : ι → ℕ) : A.valuation (∏ i ∈ s, a i ^ k i) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun i hi => by rw [map_pow, ha i hi, one_pow]

open Classical in
def DiscFactorProduct (G : V.GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb) (t : F)
    (τ : HPlace E F → E) (D0 : HDiv E F) (n : ℤ → ℕ) : F :=
  ∏ P ∈ D0.support.filter (fun P => G.RedAt P W), (t - algebraMap E F (τ P)) ^ n (D0 P)

section Disc

variable (hZ : ResidueDiscUnitZeros) (hR : V.ClosedRk1 E O) (G : V.GoodRed E O F Fb)
  (hND : G.NoDefect) (hRP : G.DegreeOnePlaceReductionUnique) (hall : ∀ V : HPlace E F, V.deg = 1)
  (W : HPlace (IsLocalRing.ResidueField O) Fb) (t : F) (ex : G.discRing2 W →+* PowerSeries O)
  (hex : G.IsDiscExp2 W t ex) (htu : IsUnif W (G.red t)) (τ : HPlace E F → E)
  (hτ : ∀ P, G.RedAt P W → P.1.valuation (t - algebraMap E F (τ P)) < 1)

include hZ hR hND hRP hall hex htu hτ in
open Classical in
theorem place_valuation_discFactorProduct (D0 : HDiv E F) (n : ℤ → ℕ) (hn0 : n 0 = 0) (V : HPlace E F)
    (hV : G.RedAt V W) :
    V.1.valuation (DiscFactorProduct G W t τ D0 n) =
      V.1.valuation (t - algebraMap E F (τ V)) ^ n (D0 V) := by
  unfold DiscFactorProduct
  rw [map_prod, Finset.prod_eq_single V]
  · rw [map_pow]
  · intro P hP hPV
    have hPW := (Finset.mem_filter.1 hP).2
    obtain ⟨-, -, -, -, -, -, hu⟩ := exists_isUnif_sub_const_on_residueDisc hZ hR G hND hRP hall W t ex hex htu P hPW (τ P) (hτ P hPW)
    rw [map_pow, hu V hV (Ne.symm hPV), one_pow]
  · intro hVs
    have hD : D0 V = 0 := by
      by_contra h
      exact hVs (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, hV⟩)
    rw [map_pow, hD, hn0, pow_zero]

include hZ hR hND hRP hall hex htu hτ in
open Classical in
theorem red_discFactorProduct (D0 : HDiv E F) (n : ℤ → ℕ) :
    DiscFactorProduct G W t τ D0 n ∈ G.A ∧ G.A.valuation (DiscFactorProduct G W t τ D0 n) = 1 ∧
      G.red (DiscFactorProduct G W t τ D0 n) =
        G.red t ^ (∑ P ∈ D0.support.filter (fun P => G.RedAt P W), n (D0 P)) := by
  have hU := fun P (hP : P ∈ D0.support.filter (fun P => G.RedAt P W)) =>
    exists_isUnif_sub_const_on_residueDisc hZ hR G hND hRP hall W t ex hex htu P (Finset.mem_filter.1 hP).2 (τ P)
      (hτ P (Finset.mem_filter.1 hP).2)
  have hP := goodRed_red_prod_pow G (D0.support.filter (fun P => G.RedAt P W))
    (fun P => t - algebraMap E F (τ P)) (fun P hP => (hU P hP).2.2.1) (fun P => n (D0 P))
  refine ⟨hP.1, valuation_prod_pow_eq_one G.A _ _ (fun P hP => (hU P hP).2.2.2.1) _, ?_⟩
  unfold DiscFactorProduct
  rw [hP.2, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun P hP => by rw [(hU P hP).2.2.2.2.1]

def DiscDivisorRemoved (D0 : HDiv E F) (g0 : F) : F :=
  g0 * DiscFactorProduct G W t τ D0 (fun z => (-z).toNat) * (DiscFactorProduct G W t τ D0 Int.toNat)⁻¹

theorem valuation_eq_one_of_mem_of_inv_mem₂₄ (A : ValuationSubring Fb) {x : Fb} (hx0 : x ≠ 0) (h1 : x ∈ A)
    (h2 : x⁻¹ ∈ A) : A.valuation x = 1 := by
  refine le_antisymm ((A.valuation_le_one_iff _).2 h1) ?_
  have h2' := (A.valuation_le_one_iff _).2 h2
  have hmul : A.valuation x * A.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  calc (1 : A.ValueGroup) = A.valuation x * A.valuation x⁻¹ := hmul.symm
    _ ≤ A.valuation x := mul_le_of_le_one_right' h2'

include hZ hR hND hRP hall hex htu hτ in
theorem discDivisorRemoved_unit_red_eq (D0 : HDiv E F) (g0 : F) (hg0 : g0 ∈ G.A) (hg0v : G.A.valuation g0 = 1)
    (hD0 : IsDivOf E F g0 D0) (hW1 : G.red g0 ∈ W.1) (hW2 : (G.red g0)⁻¹ ∈ W.1) :
    DiscDivisorRemoved G W t τ D0 g0 ∈ G.discRing2 W ∧ (DiscDivisorRemoved G W t τ D0 g0)⁻¹ ∈ G.discRing2 W ∧
      G.red (DiscDivisorRemoved G W t τ D0 g0) = G.red g0 := by
  classical
  obtain ⟨hnA, hnv, hnr⟩ := red_discFactorProduct hZ hR G hND hRP hall W t ex hex htu τ hτ D0 (fun z => (-z).toNat)
  obtain ⟨hpA, hpv, hpr⟩ := red_discFactorProduct hZ hR G hND hRP hall W t ex hex htu τ hτ D0 Int.toNat
  set hn := DiscFactorProduct G W t τ D0 (fun z => (-z).toNat) with hhn
  set hp := DiscFactorProduct G W t τ D0 Int.toNat with hhp
  have hg : DiscDivisorRemoved G W t τ D0 g0 = g0 * hn * hp⁻¹ := rfl
  have hp0 : hp ≠ 0 := by intro h; rw [h, map_zero] at hpv; exact zero_ne_one hpv
  have hpiA : hp⁻¹ ∈ G.A := by rw [← G.A.valuation_le_one_iff, map_inv₀, hpv, inv_one]
  have hgA : g0 * hn * hp⁻¹ ∈ G.A := G.A.mul_mem _ _ (G.A.mul_mem _ _ hg0 hnA) hpiA
  have hgv : G.A.valuation (g0 * hn * hp⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv₀, hg0v, hnv, hpv]; simp
  have hgiA : (g0 * hn * hp⁻¹)⁻¹ ∈ G.A := by rw [← G.A.valuation_le_one_iff, map_inv₀, hgv, inv_one]
  have hgiv : G.A.valuation (g0 * hn * hp⁻¹)⁻¹ = 1 := by rw [map_inv₀, hgv, inv_one]
  have hVv : ∀ V : HPlace E F, G.RedAt V W → V.1.valuation (g0 * hn * hp⁻¹) = 1 := by
    intro V hV
    obtain ⟨-, -, -, -, -, hunif, -⟩ :=
      exists_isUnif_sub_const_on_residueDisc hZ hR G hND hRP hall W t ex hex htu V hV (τ V) (hτ V hV)
    have hx0 := Voc_unif_ne_zero V hunif
    rw [map_mul, map_mul, map_inv₀, hD0 V _ hunif,
      place_valuation_discFactorProduct hZ hR G hND hRP hall W t ex hex htu τ hτ D0 _ (by simp) V hV,
      place_valuation_discFactorProduct hZ hR G hND hRP hall W t ex hex htu τ hτ D0 _ (by simp) V hV,
      ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hx0, ← zpow_add₀ hx0]
    have : D0 V + ((-D0 V).toNat : ℤ) + -((D0 V).toNat : ℤ) = 0 := by omega
    rw [this, zpow_zero]
  have hreg : ∀ V : HPlace E F, G.RedAt V W → g0 * hn * hp⁻¹ ∈ V.1 := fun V hV =>
    (V.1.valuation_le_one_iff _).1 (hVv V hV).le
  have hregi : ∀ V : HPlace E F, G.RedAt V W → (g0 * hn * hp⁻¹)⁻¹ ∈ V.1 := fun V hV =>
    (V.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hVv V hV, inv_one])
  obtain ⟨hrW, -, -⟩ := hZ E O F Fb hR G hND hRP W _ hgA hgv hreg
  obtain ⟨hriW, -, -⟩ := hZ E O F Fb hR G hND hRP W _ hgiA hgiv hregi
  have hD1 : g0 * hn * hp⁻¹ ∈ G.discRing2 W := ⟨hgA, hrW, hreg⟩
  have hD2 : (g0 * hn * hp⁻¹)⁻¹ ∈ G.discRing2 W := ⟨hgiA, hriW, hregi⟩
  refine ⟨hg ▸ hD1, hg ▸ hD2, ?_⟩
  rw [hg]
  have ht0 : G.red t ≠ 0 := by
    intro h; apply Voc_unif_ne_zero W htu; rw [h, map_zero]
  have hrp0 : G.red hp ≠ 0 := by rw [hpr]; exact pow_ne_zero _ ht0
  have hred : G.red (g0 * hn * hp⁻¹) = G.red g0 * G.red hn * (G.red hp)⁻¹ := by
    rw [goodRed_red_mul₆ G (G.A.mul_mem _ _ hg0 hnA) hpiA, goodRed_red_mul₆ G hg0 hnA,
      goodRed_red_inv G hpA hrp0]
  have hg0r : G.red g0 ≠ 0 := by
    intro h; rw [V.Defs_red_mem G hg0] at h
    have := (G.res_eq_zero ⟨g0, hg0⟩).1 h
    rw [hg0v] at this; exact lt_irrefl _ this
  have hgr : G.red (g0 * hn * hp⁻¹) ≠ 0 := by
    intro h; rw [V.Defs_red_mem G hgA] at h
    have := (G.res_eq_zero ⟨_, hgA⟩).1 h
    rw [hgv] at this; exact lt_irrefl _ this
  have hWg : W.1.valuation (G.red (g0 * hn * hp⁻¹)) = 1 := valuation_eq_one_of_mem_of_inv_mem₂₄ W.1 hgr hrW
    (by rw [← goodRed_red_inv G hgA hgr]; exact hriW)
  have hWg0 : W.1.valuation (G.red g0) = 1 := valuation_eq_one_of_mem_of_inv_mem₂₄ W.1 hg0r hW1 hW2
  have hy0 := Voc_unif_ne_zero W htu
  rw [hred, map_mul, map_mul, map_inv₀, hWg0, hnr, hpr, map_pow, map_pow, one_mul,
    ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hy0] at hWg
  have hE : ((∑ P ∈ D0.support.filter (fun P => G.RedAt P W), (fun z : ℤ => (-z).toNat) (D0 P) : ℕ) : ℤ) =
      ((∑ P ∈ D0.support.filter (fun P => G.RedAt P W), Int.toNat (D0 P) : ℕ) : ℤ) := by
    set a : ℕ := ∑ P ∈ D0.support.filter (fun P => G.RedAt P W), (fun z : ℤ => (-z).toNat) (D0 P)
    set b : ℕ := ∑ P ∈ D0.support.filter (fun P => G.RedAt P W), Int.toNat (D0 P)
    have h1 := (RDiscZeroB_le W htu (m := (a : ℤ) + -(b : ℤ)) (n := 0)).1 (by rw [hWg, zpow_zero])
    have h2 := (RDiscZeroB_le W htu (m := 0) (n := (a : ℤ) + -(b : ℤ))).1 (by rw [hWg, zpow_zero])
    omega
  have hE' := Nat.cast_injective hE
  rw [hred, hnr, hpr, hE', mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0), mul_one]

end Disc

end K
end PadicSections

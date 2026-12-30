import Gln.AnabelianGeometry.Foundations.Statements.Tripod.SmallImage
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteFields.CloseRoot
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteFields.RootCount

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusDegreeAndResidue

open AffineCurveCorrespondences

variable {K : Type} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

theorem charP_closure : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p

theorem fix_const (Y : Cv K) (a : ℕ) (hY : Y.IsAdmissibleCurve p a) {g : HE.GK K} (hg : g ∈ Y.G) {c : HE.Cl K}
    (hc : c ^ p ^ a = c) : g c = c := by
  have hcF : c ∈ Y.F := (hY.2.2.2.1 c ⟨a, hY.2.2.1, hc⟩).2 hc
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg c hcF

theorem frob_const {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (hfr : HE.Fr p g w n)
    {c : HE.Cl K} {k : ℕ} (hk : 1 ≤ k) (hc : c ^ p ^ k = c) : g c = c ^ p ^ n := by
  haveI := charP_closure (K := K) p
  have hcw : c ∈ w := (w.valuation_le_one_iff c).1 (CloseRootValuation.val_le p w hk hc)
  have h1 := hfr.2.2 c hcw
  have hg1 : (g c) ^ p ^ k = g c := by rw [← map_pow, hc]
  have hg2 : (c ^ p ^ n) ^ p ^ k = c ^ p ^ n := by rw [← pow_mul, mul_comm, pow_mul, hc]
  exact CloseRootValuation.eq_of_close p w hk hk hg1 hg2 h1

theorem deg_dvd (Y : Cv K) (a : ℕ) (hY : Y.IsAdmissibleCurve p a) {g : HE.GK K} (hg : g ∈ Y.G)
    {w : ValuationSubring (HE.Cl K)} {n : ℕ} (hfr : HE.Fr p g w n) : a ∣ n := by
  classical
  haveI := charP_closure (K := K) p
  have ha : 1 ≤ a := hY.2.2.1
  have hsub : ∀ c : HE.Cl K, c ^ p ^ a = c → c ^ p ^ n = c := by
    intro c hc
    rw [← frob_const p hfr ha hc, fix_const p Y a hY hg hc]
  set F := RootCount.T (Ω := HE.Cl K) p a
  have : Finite F := (RootCount.T_finite p a ha).to_subtype
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ a := by rw [← Nat.card_eq_fintype_card]; exact RootCount.T_card p a ha
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf ζ = p ^ a - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, Fintype.card_units,
      hcardF]
  have hpow : ζ ^ (p ^ n - 1) = 1 := by
    have hz : ((ζ : F) : HE.Cl K) ^ p ^ n = ((ζ : F) : HE.Cl K) := hsub _ (ζ : F).2
    have hz2 : ζ ^ p ^ n = ζ := by
      ext; exact hz
    have h2 : 2 ≤ p ^ n := RootCount.two_le p n hfr.1
    have : ζ ^ (p ^ n - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hz2, one_mul]
    exact mul_right_cancel this
  have hdvd : p ^ a - 1 ∣ p ^ n - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hpow
  have hg := Nat.pow_sub_one_gcd_pow_sub_one p a n
  rw [Nat.gcd_eq_left hdvd] at hg
  have h2a := RootCount.two_le p a ha
  have hpos : 1 ≤ p ^ Nat.gcd a n := Nat.one_le_pow _ _ hp.out.pos
  have heq : p ^ a = p ^ Nat.gcd a n := by omega
  have := Nat.pow_right_injective hp.out.two_le heq
  exact Nat.gcd_eq_left_iff_dvd.1 this.symm

theorem residue (Y : Cv K) (a : ℕ) (hY : Y.IsAdmissibleCurve p a) {y : HE.Cl K} (hy : IsNonconstantExceptionalUnit p Y y)
    {w : ValuationSubring (HE.Cl K)} (hw : Gd Y.F Y.S w) {g : HE.GK K} (hg : g ∈ Y.G) {n : ℕ}
    (hfr : HE.Fr p g w n) :
    ∃ y0 : HE.Cl K, y0 ^ p ^ n = y0 ∧ w.valuation (y - y0) < 1 ∧ y0 ≠ 0 := by
  haveI := charP_closure (K := K) p
  have hv := hy.2.2 w hw
  have hyw : y ∈ w := (w.valuation_le_one_iff y).1 (le_of_eq hv.1)
  have hgy : g y = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg y hy.1
  have h1 := hfr.2.2 y hyw
  rw [hgy, Valuation.map_sub_swap] at h1
  obtain ⟨c, hc, hcl⟩ := CloseRootValuation.close_root p w hyw hfr.1 h1
  refine ⟨c, hc, hcl, ?_⟩
  rintro rfl
  rw [sub_zero, hv.1] at hcl
  exact lt_irrefl _ hcl

end FrobeniusDegreeAndResidue
end G
end PadicSections

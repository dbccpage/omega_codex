import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.RiemannInequality
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.BasicProperties

noncomputable section

namespace PadicSections
namespace V

open B

def PoleDegreeConstExtLe : Prop :=
  ∀ (K FK E' FE' : Type) [Field K] [CharZero K] [Field FK] [Field E'] [Field FE'] [Algebra K FK]
    [Algebra E' FE'] (ι : K →+* E') (j : FK →+* FE'), IsFunField K FK → IsFunField E' FE' →
    IsConstExtAlong K FK E' FE' ι j → ∀ x : FK, Transcendental K x →
    ∀ (B : HDiv K FK) (B' : HDiv E' FE'), TowGenUp_IsPole x B → TowGenUp_IsPole (j x) B' →
      B'.deg ≤ B.deg

def DivisorPolePart₃ {k F : Type} [Field k] [Field F] [Algebra k F] (D : HDiv k F) : HDiv k F :=
  Finsupp.mapRange (fun n : ℤ => max 0 (-n)) (by simp) D

theorem TowGenUpP_pole_of {k F : Type} [Field k] [Field F] [Algebra k F] {x : F} {D : HDiv k F}
    (hD : IsDivOf k F x D) : TowGenUp_IsPole x (DivisorPolePart₃ D) := by
  intro V t ht
  have hv := hD V t ht
  have hpp : (DivisorPolePart₃ D) V = max 0 (-(D V)) := Finsupp.mapRange_apply (hf := by simp)
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  rcases le_or_gt 0 (D V) with h | h
  · left
    refine ⟨by rw [hpp]; omega, ?_⟩
    rw [← V.1.valuation_le_one_iff, hv]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    rw [hn, zpow_natCast]
    exact pow_le_one₀ zero_le ht.1.le
  · right
    refine ⟨by rw [hpp]; omega, ?_⟩
    rw [hv, hpp]
    congr 1
    omega

theorem TowGenUpP_comap_const {K FK E' FE' : Type} [Field K] [Field FK] [Field E'] [Field FE']
    [Algebra K FK] [Algebra E' FE'] {ι : K →+* E'} {j : FK →+* FE'}
    (hBC : IsConstExtAlong K FK E' FE' ι j) (V' : HPlace E' FE') (c : K) :
    algebraMap K FK c ∈ V'.1.comap j := by
  rw [ValuationSubring.mem_comap, hBC.1]; exact V'.2.1 (ι c)

theorem TowGenUpP_map {K FK E' FE' : Type} [Field K] [Field FK] [Field E'] [Field FE']
    [Algebra K FK] [Algebra E' FE'] {ι : K →+* E'} {j : FK →+* FE'}
    (hBC : IsConstExtAlong K FK E' FE' ι j)
    (hU : ∀ V : HPlace K FK, ∃ t : FK, IsUnif V t) {x : FK} (hx0 : x ≠ 0)
    {B : HDiv K FK} {B' : HDiv E' FE'} (hB : TowGenUp_IsPole x B)
    (hB' : TowGenUp_IsPole (j x) B') (m : ℕ) (f : FK) (hf : InL (m • B) f) :
    InL (m • B') (j f) := by
  intro V' t' ht'
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  have hjx0 : j x ≠ 0 := (map_ne_zero j).2 hx0
  rcases hB' V' t' ht' with ⟨h0, hjx⟩ | ⟨hpos, hv⟩
  · rw [h0, mul_zero, neg_zero, zpow_zero, V'.1.valuation_le_one_iff]
    by_cases htop : V'.1.comap j = ⊤
    · have : f ∈ V'.1.comap j := htop ▸ ValuationSubring.mem_top f
      exact this
    · let V : HPlace K FK := ⟨V'.1.comap j, TowGenUpP_comap_const hBC V', htop⟩
      obtain ⟨t, ht⟩ := hU V
      have hxV : x ∈ V.1 := hjx
      rcases hB V t ht with ⟨hb0, -⟩ | ⟨hbp, hbv⟩
      · have := hf V t ht
        rw [Finsupp.smul_apply, hb0, smul_zero, neg_zero, zpow_zero, V.1.valuation_le_one_iff] at this
        exact this
      · exfalso
        have h1 := (V.1.valuation_le_one_iff x).2 hxV
        rw [hbv] at h1
        have h2 : V.1.valuation t ^ (-(B V)) ≠ 0 := zpow_ne_zero _ (Voc_unif_ne_zero V ht)
        have h3 : 1 < V.1.valuation t ^ (-(B V)) := by
          rw [zpow_neg, one_lt_inv₀ (zero_lt_iff.2 (zpow_ne_zero _ (Voc_unif_ne_zero V ht)))]
          exact zpow_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1 hbp
        exact absurd h1 (not_le.2 h3)
  · have hjxV : j x ∉ V'.1 := by
      rw [← V'.1.valuation_le_one_iff, hv, not_le, zpow_neg,
        one_lt_inv₀ (zero_lt_iff.2 (zpow_ne_zero _ (Voc_unif_ne_zero V' ht')))]
      exact zpow_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V' ht')) ht'.1 hpos
    have htop : V'.1.comap j ≠ ⊤ := by
      intro h
      exact hjxV (show x ∈ V'.1.comap j from h ▸ ValuationSubring.mem_top x)
    let V : HPlace K FK := ⟨V'.1.comap j, TowGenUpP_comap_const hBC V', htop⟩
    obtain ⟨t, ht⟩ := hU V
    have hxV : x ∉ V.1 := hjxV
    rcases hB V t ht with ⟨-, hxV'⟩ | ⟨-, hbv⟩
    · exact absurd hxV' hxV
    · have h1 := hf V t ht
      rw [Finsupp.smul_apply, nsmul_eq_mul, show -((m : ℤ) * B V) = (-(B V)) * (m : ℤ) by ring,
        zpow_mul, ← hbv, zpow_natCast] at h1
      have hxm : V.1.valuation (x ^ m) ≠ 0 := by
        rw [map_pow]; exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hx0)
      have h2 : f / x ^ m ∈ V.1 := by
        rw [← V.1.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hxm), map_pow]
        exact h1
      have h3 : j (f / x ^ m) ∈ V'.1 := h2
      rw [map_div₀, map_pow, ← V'.1.valuation_le_one_iff, map_div₀, map_pow,
        div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hjx0))), hv,
        ← zpow_natCast, ← zpow_mul] at h3
      rw [show -((m : ℤ) * B' V') = (-(B' V')) * (m : ℤ) by ring]
      exact h3

theorem TowGenUpP_pole (hD : FunctionDivisorExists) (hDeg : PoleDegreeConstExtLe) : PoleDivisorConstExt := by
  intro K FK E' FE' _ _ _ _ _ _ _ ι j hF hFE hBC x hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  have hjx0 : j x ≠ 0 := (map_ne_zero j).2 hx0
  obtain ⟨D, hDx⟩ := hD K FK hF x hx0
  obtain ⟨D', hDx'⟩ := hD E' FE' hFE (j x) hjx0
  have hB := TowGenUpP_pole_of hDx
  have hB' := TowGenUpP_pole_of hDx'
  exact ⟨_, _, hB', hDeg K FK E' FE' ι j hF hFE hBC x hx _ _ hB hB',
    TowGenUpP_map hBC (Sec4RUnifB_unif.{0} K FK hF) hx0 hB hB'⟩

end V
end PadicSections

end

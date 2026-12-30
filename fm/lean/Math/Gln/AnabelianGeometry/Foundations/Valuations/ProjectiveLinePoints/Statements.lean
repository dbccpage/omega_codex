import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.ResidueConstant

noncomputable section

namespace PadicSections
namespace G

def TwoPointCoordinateFunction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V1 V2 : ValuationSubring (HE.kz (F := ZMod p) p)), V1 ≠ ⊤ → V2 ≠ ⊤ →
    V1 ≠ V2 → ∃ h : HE.kz (F := ZMod p) p,
      (h : HE.Cl (RatFunc (ZMod p))) ∉ HE.kSet (K := RatFunc (ZMod p)) p ∧
      (∀ V : ValuationSubring (HE.kz (F := ZMod p) p), V ≠ V1 → V ≠ V2 → V.valuation h = 1) ∧
      ∀ V V' : ValuationSubring (HE.kz (F := ZMod p) p), V ≠ V1 → V ≠ V2 → V' ≠ V1 → V' ≠ V2 →
        ∀ c : HE.kz (F := ZMod p) p, (c : HE.Cl (RatFunc (ZMod p))) ∈ HE.kSet (K := RatFunc (ZMod p)) p →
          V.valuation (h - c) < 1 → V'.valuation (h - c) < 1 → V = V'

def TwoHitsOverDistinctPoints : Prop :=
  InertialPairOfNontrivialImage →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a →
    ∃ (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
      (s' : ValuationSubring (HE.Cl K')) (W' : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
      IsInertialPair p th l s W ∧ IsInertialPair p th l s' W' ∧
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom ≠ W'.comap (HE.kz (F := ZMod p) p).val.toRingHom

def FiniteFieldPrimePartCount : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ c0 c1 : HE.Cl (RatFunc (ZMod p)), c0 ∈ HE.kSet (K := RatFunc (ZMod p)) p →
    c1 ∈ HE.kSet (K := RatFunc (ZMod p)) p → c0 ≠ 0 → c1 ≠ 0 → c0 ≠ c1 →
    ∃ α ∈ HE.kSet (K := RatFunc (ZMod p)) p, ¬ HE.COneLPart l α c0 ∧
      ¬ HE.COneLPart l (c0 - α) (c1 - α)

private theorem valuation_eq_one_iff_mem_and_inv_mem₁₅ {K : Type} [Field K] (A : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    A.valuation x = 1 ↔ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
  have h0 : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  constructor
  · intro h
    rw [h, inv_one]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp h2)

private theorem valuation_map_eq_one_of_comap₃ {K L : Type} [Field K] [Field L] (f : K →+* L) (W : ValuationSubring L)
    {x : K} (hx : x ≠ 0) (h : (W.comap f).valuation x = 1) : W.valuation (f x) = 1 := by
  rw [valuation_eq_one_iff_mem_and_inv_mem₁₅ _ hx, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀] at h
  exact (valuation_eq_one_iff_mem_and_inv_mem₁₅ _ ((map_ne_zero f).mpr hx)).mpr h

private theorem comap_valuation_lt_one_of_lt_one {K L : Type} [Field K] [Field L] (f : K →+* L) (W : ValuationSubring L)
    {x : K} (h : W.valuation (f x) < 1) : (W.comap f).valuation x < 1 := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_lt_one
  have hle : (W.comap f).valuation x ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
      ← ValuationSubring.valuation_le_one_iff]
    exact h.le
  refine lt_of_le_of_ne hle fun he => ?_
  rw [valuation_map_eq_one_of_comap₃ f W hx he] at h
  exact lt_irrefl _ h

private theorem valuation_top_eq_one {K : Type} [Field K] {x : K} (hx : x ≠ 0) :
    (⊤ : ValuationSubring K).valuation x = 1 :=
  (valuation_eq_one_iff_mem_and_inv_mem₁₅ _ hx).mpr ⟨trivial, trivial⟩

private theorem ne_top_of_inertAt_of_ne_one {C : Type} [Field C] (g : HE.GK C) (hg : g ≠ 1)
    (W : ValuationSubring (HE.Cl C)) (hI : HE.InertAt g W) : W ≠ ⊤ := by
  rintro rfl
  apply hg
  ext a
  by_contra hne
  have hne' : g a ≠ a := hne
  have h1 := valuation_top_eq_one (K := HE.Cl C) (sub_ne_zero.mpr hne')
  have h2 := hI.2 a trivial
  rw [h1] at h2
  exact lt_irrefl _ h2

private theorem closure_constant_mem_valuationSubring (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (A : ValuationSubring (HE.Cl K))
    {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) : x ∈ A := by
  obtain ⟨n, hn, h⟩ := hx
  have h2 : 2 ≤ p ^ n := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  rw [← A.valuation_le_one_iff]
  by_contra hlt
  push Not at hlt
  have h1 : A.valuation x ^ 1 < A.valuation x ^ (p ^ n) := pow_lt_pow_right₀ hlt (by omega)
  rw [pow_one, ← map_pow, h] at h1
  exact lt_irrefl _ h1

private theorem pow_pow_eq_self_of_fixed {R : Type} [Monoid R] {x : R} {q : ℕ} (h : x ^ q = x) :
    ∀ k : ℕ, x ^ (q ^ k) = x
  | 0 => by rw [pow_zero, pow_one]
  | k + 1 => by rw [pow_succ, pow_mul, pow_pow_eq_self_of_fixed h k, h]

private theorem sub_mem_kSet (p : ℕ) [Fact p.Prime] {x y : HE.Cl (RatFunc (ZMod p))}
    (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p) (hy : y ∈ HE.kSet (K := RatFunc (ZMod p)) p) :
    x - y ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  have ex : x ^ (p ^ (n * m)) = x := by rw [pow_mul]; exact pow_pow_eq_self_of_fixed hxn m
  have ey : y ^ (p ^ (n * m)) = y := by rw [mul_comm, pow_mul]; exact pow_pow_eq_self_of_fixed hym n
  rw [sub_pow_char_pow, ex, ey]

private theorem twoPointCoordinate_fix (p : ℕ) [Fact p.Prime] (σ : HE.GK (RatFunc (ZMod p)))
    (hc : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, σ c = c) : ∀ x ∈ HE.kz (F := ZMod p) p, σ x = x := by
  have hle : HE.kz (F := ZMod p) p ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    have hys : σ ∈ MulAction.stabilizer (HE.GK (RatFunc (ZMod p))) y := hc y hy
    exact (Subgroup.zpowers_le.mpr hys) hf
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ _).mp (hle hx) σ (Subgroup.mem_zpowers σ)

theorem at_most_one_unhit_point_of (hC : TwoPointCoordinateFunction) (hT : TwoHitsOverDistinctPoints) (hN : FiniteFieldPrimePartCount)
    (hVal : UnitValuesAtInertialPairs) (h1a : InertialPairOfNontrivialImage) : RatFuncUnpairedPointSubsingleton := by
  intro p l _ hl hpl F K' _ _ _ _ _ hK th a hin V1 hV1 V2 hV2
  by_contra hne
  obtain ⟨h, hhk, hh1, hh2⟩ := hC p V1 V2 hV1.1 hV2.1 hne
  obtain ⟨s0, W0, s1, W1, hW0, hW1, hWne⟩ := hT h1a p l hl hpl F K' hK th a hin
  have h0k : (0 : HE.Cl (RatFunc (ZMod p))) ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    ⟨1, le_rfl, by rw [pow_one]; exact zero_pow (Fact.out : p.Prime).ne_zero⟩
  have hh0 : (h : HE.Cl (RatFunc (ZMod p))) ≠ 0 := fun e => hhk (e ▸ h0k)
  have hh0' : h ≠ 0 := fun e => hh0 (by rw [e]; rfl)
  have hmiss : ∀ s W, IsInertialPair p th l s W →
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom ≠ V1 ∧
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom ≠ V2 := fun s W hW =>
    ⟨fun e => hV1.2 ⟨s, W, hW, e⟩, fun e => hV2.2 ⟨s, W, hW, e⟩⟩
  have hunit : ∀ s W, IsInertialPair p th l s W → W.valuation (h : HE.Cl (RatFunc (ZMod p))) = 1 := by
    intro s W hW
    exact valuation_map_eq_one_of_comap₃ (HE.kz (F := ZMod p) p).val.toRingHom W hh0'
      (hh1 _ (hmiss s W hW).1 (hmiss s W hW).2)
  have hWtop : ∀ s W, IsInertialPair p th l s W → W ≠ ⊤ := by
    rintro s W ⟨ta, ph, n, -, -, -, hta, hI, -⟩
    exact ne_top_of_inertAt_of_ne_one (th ta) hta W hI
  have hfixc : ∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) →
      ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g c = c := fun g hg => (hin.ker g).mpr hg
  have hfix : ∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) →
      th g (h : HE.Cl (RatFunc (ZMod p))) = h := fun g hg =>
    twoPointCoordinate_fix p (th g) (hfixc g hg) h h.2
  have hValh := (hVal p l hl hpl F K' hK th a hin _ hh0 hfix hunit).2
  obtain ⟨c0, hc0k, hc0⟩ := unit_residue_eq_constant_holds p W0 (hWtop s0 W0 hW0) _ (hunit s0 W0 hW0)
  obtain ⟨c1, hc1k, hc1⟩ := unit_residue_eq_constant_holds p W1 (hWtop s1 W1 hW1) _ (hunit s1 W1 hW1)
  have hkz : ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, c ∈ HE.kz (F := ZMod p) p := fun c hc =>
    IntermediateField.subset_adjoin _ _ hc
  have hne01 : c0 ≠ c1 := by
    rintro rfl
    apply hWne
    refine hh2 _ _ (hmiss s0 W0 hW0).1 (hmiss s0 W0 hW0).2 (hmiss s1 W1 hW1).1 (hmiss s1 W1 hW1).2
      ⟨c0, hkz c0 hc0k⟩ hc0k ?_ ?_
    · exact comap_valuation_lt_one_of_lt_one (HE.kz (F := ZMod p) p).val.toRingHom W0 hc0
    · exact comap_valuation_lt_one_of_lt_one (HE.kz (F := ZMod p) p).val.toRingHom W1 hc1
  have hcz : ∀ s W c, IsInertialPair p th l s W → W.valuation ((h : HE.Cl (RatFunc (ZMod p))) - c) < 1 →
      c ≠ 0 := by
    rintro s W c hW hlt rfl
    rw [sub_zero, hunit s W hW] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨α, hαk, hα1, hα2⟩ := hN p l hl hpl c0 c1 hc0k hc1k (hcz s0 W0 c0 hW0 hc0)
    (hcz s1 W1 c1 hW1 hc1) hne01
  have hunitα : ∀ s W, IsInertialPair p th l s W →
      W.valuation ((h : HE.Cl (RatFunc (ZMod p))) - α) = 1 := by
    intro s W hW
    have hmem : (h : HE.Cl (RatFunc (ZMod p))) - α ∈ W :=
      W.toSubring.sub_mem ((W.valuation_le_one_iff _).mp (hunit s W hW).le) (closure_constant_mem_valuationSubring p W hαk)
    refine le_antisymm ((W.valuation_le_one_iff _).mpr hmem) (not_lt.mp fun hlt => hα1 ?_)
    exact hValh s W s0 W0 α c0 hW hW0 hαk hc0k hlt hc0
  have hα0 : (h : HE.Cl (RatFunc (ZMod p))) - α ≠ 0 := fun e => hhk (sub_eq_zero.mp e ▸ hαk)
  have hfixα : ∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) →
      th g ((h : HE.Cl (RatFunc (ZMod p))) - α) = (h : HE.Cl (RatFunc (ZMod p))) - α := fun g hg => by
    rw [map_sub, hfix g hg, hfixc g hg α hαk]
  have hValα := (hVal p l hl hpl F K' hK th a hin _ hα0 hfixα hunitα).2
  apply hα2
  refine hValα s0 W0 s1 W1 (c0 - α) (c1 - α) hW0 hW1 (sub_mem_kSet p hc0k hαk)
    (sub_mem_kSet p hc1k hαk) ?_ ?_
  · rw [sub_sub_sub_cancel_right]; exact hc0
  · rw [sub_sub_sub_cancel_right]; exact hc1

end G
end PadicSections

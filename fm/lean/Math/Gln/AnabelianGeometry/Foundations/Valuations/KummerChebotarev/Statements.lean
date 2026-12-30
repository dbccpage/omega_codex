import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts

noncomputable section

namespace PadicSections
namespace G

def PicardTwoPointDivisorFunction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L₁ : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))),
    HE.kz p ≤ L₁ → 0 < (HE.kz p).relfinrank L₁ →
    ∀ w w' : ValuationSubring L₁, w ≠ ⊤ → w' ≠ ⊤ → w ≠ w' →
    ∃ h : L₁, h ≠ 0 ∧ (h : HE.Cl (RatFunc (ZMod p))) ∉ HE.kSet (K := RatFunc (ZMod p)) p ∧
      ∀ V : ValuationSubring L₁, V ≠ ⊤ → V ≠ w → V ≠ w' → V.valuation h = 1

def UnitCongruentToConstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), W ≠ ⊤ →
    ∀ x : HE.Cl (RatFunc (ZMod p)), W.valuation x = 1 →
    ∃ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, W.valuation (x - c) < 1

def KummerChebotarevInfinitePoints : Prop :=
  WeakChebotarevFunctionField → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (L₁ : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))),
    HE.kz p ≤ L₁ → 0 < (HE.kz p).relfinrank L₁ → (∀ x ∈ L₁, IsSeparable (RatFunc (ZMod p)) x) →
    ∀ h : L₁, h ≠ 0 → (h : HE.Cl (RatFunc (ZMod p))) ∉ HE.kSet (K := RatFunc (ZMod p)) p →
    ∀ c₀ ∈ HE.kSet (K := RatFunc (ZMod p)) p, c₀ ≠ 0 →
    {V : ValuationSubring (HE.kz (F := ZMod p) p) | V ≠ ⊤ ∧
      ∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
        W.comap (HE.kz (F := ZMod p) p).val.toRingHom = V →
        ¬ (W.valuation (h : HE.Cl (RatFunc (ZMod p))) = 1 ∧
          ∃ c ∈ HE.kSet (K := RatFunc (ZMod p)) p,
            W.valuation ((h : HE.Cl (RatFunc (ZMod p))) - c) < 1 ∧ HE.COneLPart l c c₀)}.Infinite

private theorem valuation_eq_one_iff_mem_inv_mem₆ {K : Type} [Field K] (A : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    A.valuation x = 1 ↔ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
  have h0 : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  constructor
  · intro h
    rw [h, inv_one]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp h2)

private theorem valuation_eq_one_of_comap_valuation_eq_one {K L : Type} [Field K] [Field L] (f : K →+* L) (W : ValuationSubring L)
    {x : K} (hx : x ≠ 0) (h : (W.comap f).valuation x = 1) : W.valuation (f x) = 1 := by
  rw [valuation_eq_one_iff_mem_inv_mem₆ _ hx, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀] at h
  exact (valuation_eq_one_iff_mem_inv_mem₆ _ ((map_ne_zero f).mpr hx)).mpr h

private theorem top_valuation_eq_one_of_ne_zero {K : Type} [Field K] {x : K} (hx : x ≠ 0) :
    (⊤ : ValuationSubring K).valuation x = 1 :=
  (valuation_eq_one_iff_mem_inv_mem₆ _ hx).mpr ⟨trivial, trivial⟩

private theorem ne_top_of_nontrivial_inertAt {C : Type} [Field C] (g : HE.GK C) (hg : g ≠ 1)
    (W : ValuationSubring (HE.Cl C)) (hI : HE.InertAt g W) : W ≠ ⊤ := by
  rintro rfl
  apply hg
  ext a
  by_contra hne
  have hne' : g a ≠ a := hne
  have h1 := top_valuation_eq_one_of_ne_zero (K := HE.Cl C) (sub_ne_zero.mpr hne')
  have h2 := hI.2 a trivial
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem unpairedPointSubsingleton_of_kummerChebotarev (hVal : UnitValuesAtInertialPairs) (h2 : RatFuncUnpairedPointSubsingleton) (hP : PicardTwoPointDivisorFunction) (hK : KummerChebotarevInfinitePoints)
    (hR : UnitCongruentToConstant) : UnpairedPointSubsingleton := by
  intro hC p l _ hl hpl F K' _ _ _ _ _ hK' th a hin L₁ hL
  have hM := h2 p l hl hpl F K' hK' th a hin
  intro V1 hV1 V2 hV2
  by_contra hne
  obtain ⟨h, hh0, hhk, hhu⟩ := hP p L₁ hL.1 hL.2.1 V1 V2 hV1.1 hV2.1 hne
  have hh0' : (h : HE.Cl (RatFunc (ZMod p))) ≠ 0 := by exact_mod_cast hh0
  have hunit : ∀ s W, IsInertialPair p th l s W → W.valuation (h : HE.Cl (RatFunc (ZMod p))) = 1 := by
    intro s W hW
    have hVh : (W.comap L₁.val.toRingHom).valuation h = 1 := by
      by_cases hVt : W.comap L₁.val.toRingHom = ⊤
      · rw [hVt]; exact top_valuation_eq_one_of_ne_zero hh0
      · exact hhu _ hVt (fun e => hV1.2 ⟨s, W, hW, e⟩) (fun e => hV2.2 ⟨s, W, hW, e⟩)
    exact valuation_eq_one_of_comap_valuation_eq_one L₁.val.toRingHom W hh0 hVh
  have hWtop : ∀ s W, IsInertialPair p th l s W → W ≠ ⊤ := by
    rintro s W ⟨ta, ph, n, -, -, -, hta, hI, -⟩
    exact ne_top_of_nontrivial_inertAt (th ta) hta W hI
  have hhit : ∀ S : Set (ValuationSubring (HE.kz (F := ZMod p) p)), S.Infinite → (∀ V ∈ S, V ≠ ⊤) →
      ∃ V ∈ S, ∃ s W, IsInertialPair p th l s W ∧ W.comap (HE.kz (F := ZMod p) p).val.toRingHom = V := by
    intro S hS hSt
    obtain ⟨x, hx, y, hy, hxy⟩ := hS.nontrivial
    by_contra hno
    have hno' : ∀ V ∈ S, ¬ ∃ s W, IsInertialPair p th l s W ∧
        W.comap (HE.kz (F := ZMod p) p).val.toRingHom = V := fun V hV h' => hno ⟨V, hV, h'⟩
    exact hxy (hM ⟨hSt x hx, hno' x hx⟩ ⟨hSt y hy, hno' y hy⟩)
  have h1k : (1 : HE.Cl (RatFunc (ZMod p))) ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    ⟨1, le_rfl, one_pow _⟩
  obtain ⟨V0, hV0, s0, W0, hW0, -⟩ := hhit _ (hK hC p l hl hpl L₁ hL.1 hL.2.1 hL.2.2.1 h hh0 hhk 1 h1k
    one_ne_zero) (fun V hV => hV.1)
  obtain ⟨c0, hc0k, hc0⟩ := hR p W0 (hWtop s0 W0 hW0) _ (hunit s0 W0 hW0)
  have hc00 : c0 ≠ 0 := by
    rintro rfl
    rw [sub_zero, hunit s0 W0 hW0] at hc0
    exact lt_irrefl _ hc0
  obtain ⟨V, hV, s, W, hW, hWV⟩ := hhit _ (hK hC p l hl hpl L₁ hL.1 hL.2.1 hL.2.2.1 h hh0 hhk c0 hc0k
    hc00) (fun V hV => hV.1)
  obtain ⟨c, hck, hc⟩ := hR p W (hWtop s W hW) _ (hunit s W hW)
  have hfix : ∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) →
      th g (h : HE.Cl (RatFunc (ZMod p))) = h := fun g hg => hL.2.2.2 g hg h h.2
  have hval := (hVal p l hl hpl F K' hK' th a hin _ hh0' hfix hunit).2 s W s0 W0 c c0 hW hW0 hck hc0k
    hc hc0
  exact hV.2 W hWV ⟨hunit s W hW, c, hck, hc, hval⟩

end G
end PadicSections

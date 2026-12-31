import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.ResidueMap

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData

def RationalPointsOffExceptionalFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ (y : K) (Fs : Finset X.k) (th : K), IsMonogenicModelData X.k y Fs th → ∀ Q : ℕ, 2 ≤ Q →
    (Pts (K := K) X.k (NonUnitPlacesOfTranslates X.k y Fs) Q).Finite

def ExceptionalPlacesFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ (y : K) (Fs : Finset X.k) (th : K), IsMonogenicModelData X.k y Fs th → (NonUnitPlacesOfTranslates X.k y Fs).Finite

theorem e_iota {K : Type} [Field K] {k : Type} [Field k] [Algebra k K] [Finite k]
    (v : ValuationSubring K) (hv : ∀ a : k, algebraMap k K a ∈ v)
    (hc : Nat.card (IsLocalRing.ResidueField v) = Nat.card k) (a : k) :
    ResidueFieldEquivConst v hv hc (ConstToResidueField v hv a) = a :=
  (RingEquiv.ofBijective _ (constToResidueField_bijective v hv hc)).symm_apply_apply a

theorem pointSplit_of_finiteness (hPF : RationalPointsOffExceptionalFinite) (hSF : ExceptionalPlacesFinite) : PtSplit := by
  intro p _ K _ X hX om y Fs th hMD hS hres
  classical
  have hX0 := hX
  obtain ⟨hfk, -, -, -, -, -, -, -, hh, -⟩ := hX
  have : Finite X.k := hfk
  have hk : ∀ v ∈ NonUnitPlacesOfTranslates X.k y Fs, ∀ a : X.k, algebraMap X.k K a ∈ v := fun v hv => hv.1.2
  have hunit : ∀ v ∈ NonUnitPlacesOfTranslates X.k y Fs \ X.S, ∀ i, v.valuation (X.h i) = 1 :=
    fun v hv i => (hh i).2 v hv.1.1 hv.2
  let a : ValuationSubring K → Idx X.J X.t → X.k := fun v i =>
    if h : v ∈ NonUnitPlacesOfTranslates X.k y Fs then ResidueFieldEquivConst v (hk v h) (hres v h) (resid v (X.h i)) else 1
  refine ⟨a, ?_, ?_⟩
  · intro v hv i
    simp only [a, dif_pos hv.1]
    exact (map_ne_zero _).mpr (mem_and_resid_ne_zero_of_valuation_eq_one v _ (hunit v hv i)).2
  · intro n hn x
    have hq2 : 2 ≤ qq X := Finite.one_lt_card
    have hQ : 2 ≤ qq X ^ n := le_trans hq2 (Nat.le_self_pow (by omega) _)
    simp only [sm, pow_one]
    rw [Nat.div_self (by omega)]
    simp only [pow_one]
    let B := {z ∈ Pts (K := K) X.k X.S (qq X ^ n) | z.1 ∈ NonUnitPlacesOfTranslates X.k y Fs}
    have hunion : Pts (K := K) X.k X.S (qq X ^ n) = Pts (K := K) X.k (NonUnitPlacesOfTranslates X.k y Fs) (qq X ^ n) ∪ B := by
      ext z
      simp only [Pts, Set.mem_union, Set.mem_ofPred_eq, B]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hz : z.1 ∈ NonUnitPlacesOfTranslates X.k y Fs
        · exact Or.inr ⟨⟨h1, h2, h3, h4⟩, hz⟩
        · exact Or.inl ⟨h1, hz, h3, h4⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h, -⟩)
        · exact ⟨h1, fun hs => h2 (hS hs), h3, h4⟩
        · exact h
    have hdisj : Disjoint (Pts (K := K) X.k (NonUnitPlacesOfTranslates X.k y Fs) (qq X ^ n)) B :=
      Set.disjoint_left.2 fun z h1 h2 => h1.2.1 h2.2
    have hbij : Set.BijOn (fun z : (Σ v : ValuationSubring K,
        IsLocalRing.ResidueField v →+* AlgebraicClosure X.k) => z.1) B (NonUnitPlacesOfTranslates X.k y Fs \ X.S) := by
      refine ⟨fun z hz => ⟨hz.2, hz.1.2.1⟩, ?_, ?_⟩
      · rintro ⟨v, φ⟩ h1 ⟨v', φ'⟩ h2 (he : v = v')
        subst he
        refine Sigma.ext rfl (heq_of_eq (RingHom.ext fun r => ?_))
        rw [eq_algebraMap_residueFieldEquivConst v (hk v h1.2) (hres v h1.2) φ h1.1.2.2.1 r,
          eq_algebraMap_residueFieldEquivConst v (hk v h1.2) (hres v h1.2) φ' h2.1.2.2.1 r]
      · intro v hv
        refine ⟨⟨v, (algebraMap X.k (AlgebraicClosure X.k)).comp
          (ResidueFieldEquivConst v (hk v hv.1) (hres v hv.1)).toRingHom⟩, ⟨⟨hv.1.1, hv.2, ?_, ?_⟩, hv.1⟩, rfl⟩
        · intro c
          simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
            RingHom.coe_coe]
          rw [resid_algebraMap v (hk v hv.1), e_iota]
        · intro r
          let : Fintype X.k := Fintype.ofFinite _
          simp only [RingHom.coe_comp, Function.comp_apply]
          have hqc : qq X = Fintype.card X.k := Nat.card_eq_fintype_card
          rw [← map_pow, hqc, FiniteField.pow_card_pow]
    have hBfin : B.Finite :=
      Set.Finite.of_finite_image (((hSF p K X hX0 y Fs th hMD).sdiff).subset
        hbij.mapsTo.image_subset) hbij.injOn
    rw [hunion, finsum_mem_union hdisj (hPF p K X hX0 y Fs th hMD _ hQ) hBfin]
    congr 1
    apply finsum_mem_eq_of_bijOn _ hbij
    intro z hz
    congr 1
    rw [eq_algebraMap_residueFieldEquivConst z.1 (hk _ hz.2) (hres _ hz.2) z.2 hz.1.2.2.1,
      resid_prod z.1 X.h (fun i => (mem_and_resid_ne_zero_of_valuation_eq_one _ _ (hunit z.1 ⟨hz.2, hz.1.2.1⟩ i)).1) x,
      map_prod]
    simp only [map_prod, map_pow, a, dif_pos hz.2]

end Hzk
end G
end PadicSections

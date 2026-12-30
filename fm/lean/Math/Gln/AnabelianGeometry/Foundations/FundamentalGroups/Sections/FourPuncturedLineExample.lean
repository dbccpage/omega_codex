import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Sections.HyperbolicCurves
import Gln.AnabelianGeometry.Foundations.Statements.Sections.PointsGiveSections
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.ClosureEmbedding
import Gln.AnabelianGeometry.Foundations.Curves.CubicCover.GaloisAction
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.CoefficientTransport
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlacesOverPoints
import Gln.AnabelianGeometry.Foundations.Curves.SmallPoints.Existence
import Gln.AnabelianGeometry.Foundations.Curves.SmallPoints.Uniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace SecGcInstI0

open B HR SecGH RationalSubfieldSection HR.RatFuncPlaceTransport

def ExistsFourPuncturedDatum : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A)
    (S : Fin 4 → HPlace (HE.Cl K) L) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)))
    (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K))),
    SecGHyps l S p 0 ka mA s S₀ PL ∧
      ∃ W : towerPlace (HE.Cl K) L A l (Set.range S), IsNoncuspidalTowerPlace l S W ∧ ∀ g₁, FixesTowerPlace (s g₁) W

def FourPuncturedUniqueFixedHyp : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A)
    (S : Fin 4 → HPlace (HE.Cl K) L) (mA : HE.GK K → L ≃+* L)
    (s : HE.GK K → (twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)))
    (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K))),
    SecGHyps l S p 0 ka mA s S₀ PL ∧
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* HE.GK K) (c : Fin 4 → π.ker)
      (sec : HE.GK K →* E) (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker),
      SecAHyps p l 4 0 ka π c sec S₀ PL S al mA s

theorem i0SecA_of (hE : SectionGivesMarkedDatum) (h : ExistsFourPuncturedDatum) : FourPuncturedUniqueFixedHyp := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK
  obtain ⟨L, A, _, _, _, _, S, mA, s, S₀, PL, hH, -⟩ := h p l hp hl hpl ka K hK
  exact ⟨L, A, inferInstance, inferInstance, inferInstance, inferInstance, S, mA, s, S₀, PL, hH,
    hE p l 4 0 ka K L A S mA s S₀ PL hH⟩

namespace P

open B HR SecGH RationalSubfieldSection HR.RatFuncPlaceTransport

variable {K : Type} [Field K]

def coefficientGaloisAction (g : HE.GK K) : Lr K ≃+* Lr K := tT g.toRingEquiv

theorem mAc_mul (g₁ g₂ : HE.GK K) (x : Lr K) : coefficientGaloisAction (g₁ * g₂) x = coefficientGaloisAction g₁ (coefficientGaloisAction g₂ x) :=
  ExG1CurveD.tT_mul g₁ g₂ x

open Classical in
theorem mAc_open (x : Lr K) : IsOpen {g : HE.GK K | coefficientGaloisAction g x = x} := by
  let U : Set (HE.GK K) := ⋂ c ∈ x.num.coeffs ∪ x.denom.coeffs,
    (MulAction.stabilizer (HE.GK K) c : Set (HE.GK K))
  have hU : IsOpen U :=
    isOpen_biInter_finset fun c _ => stabilizer_isOpen_of_isIntegral c
  have hU1 : (1 : HE.GK K) ∈ U := by
    simp only [U, Set.mem_iInter]
    intro c _
    exact one_smul _ c
  have hUf : ∀ h ∈ U, coefficientGaloisAction h x = x := by
    intro h hh
    apply ExG1CurveD.tT_fix
    · intro c hc
      exact Set.mem_iInter₂.1 hh c (Finset.mem_union_left _ hc)
    · intro c hc
      exact Set.mem_iInter₂.1 hh c (Finset.mem_union_right _ hc)
  rw [isOpen_iff_mem_nhds]
  intro g0 hg0
  refine Filter.mem_of_superset
    (IsOpen.mem_nhds (isOpenMap_mul_left g0 U hU) ⟨1, hU1, mul_one g0⟩) ?_
  rintro _ ⟨h, hh, rfl⟩
  show coefficientGaloisAction (g0 * h) x = x
  rw [mAc_mul, hUf h hh]
  exact hg0

theorem comap_place_eq_of_fixed_point (g : HE.GK K) (a : Option (HE.Cl K)) (ha : a.map g.toRingEquiv = a)
    (V : HPlace (HE.Cl K) (Lr K)) (hV : OverPt a V) :
    V.1.comap (coefficientGaloisAction g).symm.toRingHom = V.1 := by
  have h1 := tPl_over g.toRingEquiv hV
  rw [ha] at h1
  exact congrArg Subtype.val (place_over_point_unique _ _ _ _ h1 hV)


theorem charP_cl (p : ℕ) (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] : CharP (HE.Cl K) p :=
  charP_of_injective_ringHom (f := (algebraMap K (HE.Cl K)).comp (algebraMap ka K))
    ((algebraMap K (HE.Cl K)).comp (algebraMap ka K)).injective p

theorem exists_algebraMap_not_mem_kF (p : ℕ) (hp : p.Prime) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (hK : B.IsFunField ka K) : ∃ x : K, algebraMap K (HE.Cl K) x ∉ kF (K := K) p := by
  obtain ⟨x, hxT, -⟩ := hK.2.1
  refine ⟨x, fun h => hxT ?_⟩
  obtain ⟨n, hn, hx⟩ := FrobeniusFixedConstants.mem_kF hp (charP_cl p ka) h
  have hx' : x ^ (p ^ n) = x := by
    apply (algebraMap K (HE.Cl K)).injective
    rw [map_pow]; exact hx
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X,
    FiniteField.X_pow_card_pow_sub_X_ne_zero ka (by omega) hp.one_lt, ?_⟩
  simp [hx']

theorem i0_of (hE : SecGExPt.FixedPointGivesSectionDense) (hC : FourCuspGenusZeroCurve) (hN : FourPointedLineNoModel) :
    ExistsFourPuncturedDatum := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK
  obtain ⟨x, hla⟩ := exists_algebraMap_not_mem_kF p hp ka hK
  set la : HE.Cl K := algebraMap K (HE.Cl K) x with hlaDef
  have hfix : ∀ g : HE.GK K, g la = la := fun g => g.commutes x
  have h0 : la ≠ 0 := fun h => hla (h ▸ (kF (K := K) p).zero_mem)
  have h1 : la ≠ 1 := fun h => hla (h ▸ (kF (K := K) p).one_mem)
  have hm1 : la ≠ -1 := fun h => hla (h ▸ (kF (K := K) p).neg_mem (kF (K := K) p).one_mem)
  have hq0 : la ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have hq1 : la ^ 2 ≠ 1 := fun h => by
    rw [sq] at h
    rcases mul_self_eq_one_iff.1 h with h' | h'
    · exact h1 h'
    · exact hm1 h'
  have hql : la ^ 2 ≠ la := fun h => by
    have : la * (la - 1) = 0 := by rw [mul_sub, mul_one, ← sq, h, sub_self]
    rcases mul_eq_zero.1 this with h' | h'
    · exact h0 h'
    · exact h1 (sub_eq_zero.1 h')
  obtain ⟨S, hS, hCur⟩ := hC p ka K hp hK la h0 h1
  have hAct : CurveWithGaloisAction.IsCompatibleGaloisAction S (coefficientGaloisAction (K := K)) := by
    refine ⟨mAc_mul, fun g c => tT_C _ c, mAc_open, fun g i => ?_⟩
    refine comap_place_eq_of_fixed_point g _ ?_ (S i) (hS i)
    fin_cases i <;> simp [a4, hfix]
  obtain ⟨y, hy⟩ := exists_place_over_point (HE.Cl K) (some (la ^ 2))
  have hyS : y ∉ Set.range S := by
    rintro ⟨i, rfl⟩
    have := RationalPlacesOverPoints.over_inj hy (hS i)
    fin_cases i <;> simp [a4] at this
    all_goals first
      | exact h0 this
      | exact absurd this hq0
      | exact absurd this hq1
      | exact absurd this hql
      | (rcases this with h | h <;> simp_all)
  have hyfix : ∀ g₁ : HE.GK K, y.1.comap (coefficientGaloisAction g₁).symm.toRingHom = y.1 := fun g =>
    comap_place_eq_of_fixed_point g _ (by simp [hfix]) y hy
  obtain ⟨W, hW⟩ := exists_towerPlace_comap_eq (k := HE.Cl K) (L := Lr K) (A := RationalFunctionFieldClosure K) (l := l) (Set.range S) y
  obtain ⟨s, S₀, hsa, hfin, hunr, hden, hpt, hWf⟩ :=
    hE p l 4 0 hp hl hpl ka K hK (Lr K) (RationalFunctionFieldClosure K) S hCur coefficientGaloisAction hAct y hyS hyfix W hW
  have hOff : IsNoncuspidalTowerPlace l S W := by
    rintro ⟨V, hV, hVW⟩
    exact hyS (by
      have : V = y := Subtype.ext (hVW.symm.trans hW)
      exact this ▸ hV)
  exact ⟨Lr K, RationalFunctionFieldClosure K, inferInstance, inferInstance, inferInstance, inferInstance, S, coefficientGaloisAction, s, S₀,
    SecGExPt.PlacesOffSet S₀,
    ⟨hp, hl, hpl, hK, hCur, hN p ka K hp hK la hla S hS, hAct, hsa, hfin, hunr, fun u hu => hu.2, hden, hpt⟩,
    W, hOff, hWf⟩

end P

end SecGcInstI0
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PowerSubfields
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.ChainCompositum

noncomputable section

open Classical Polynomial

namespace PadicSections.G.InfiniteUnionOfPoints

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.RationalPointsOfForm PadicSections.G.FrobeniusPowerFamilies

theorem inf_union {P : Type} (𝓔 : Set (P →₀ ℤ)) (h : 𝓔.Infinite) (g : ℕ)
    (hE : ∀ E ∈ 𝓔, 0 ≤ E ∧ ∀ V, E V ≤ (g : ℤ)) : (⋃ E ∈ 𝓔, (E.support : Set P)).Infinite := by
  intro hS
  apply h
  rw [← Set.finite_coe_iff]
  let T := hS.toFinset
  have hpos : ∀ E ∈ 𝓔, ∀ x, 0 ≤ E x := fun E hE' x => by
    simpa using (Finsupp.le_def.1 (hE E hE').1 x)
  refine Finite.of_injective (fun E : 𝓔 => fun x : T =>
    (⟨(E.1 x).toNat, by have := (hE E.1 E.2).2 x; omega⟩ : Fin (g + 1))) ?_
  intro E E' hEE
  apply Subtype.ext
  ext x
  by_cases hx : x ∈ T
  · have h1 := congrFun hEE ⟨x, hx⟩
    simp only [Fin.mk.injEq] at h1
    have h0 := hpos E.1 E.2 x
    have h0' := hpos E'.1 E'.2 x
    omega
  · have hn : ∀ E₁ : 𝓔, E₁.1 x = 0 := by
      intro E₁
      by_contra hne
      exact hx (hS.mem_toFinset.2 (Set.mem_biUnion E₁.2 (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hne))))
    rw [hn E, hn E']

theorem formPoint_of_rationalPoint {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) (C : Cv k Ω) (L : Subfield k)
    (i j : ℕ) (h : i ≤ j) (F₁ : Subfield C.F) (v V : C.CurvePlace₂)
    (hP : (Cv.dn (Lpw p j L) C F₁ v).IsRationalPointOver (PowerSubfieldExtension p L i j h) V) :
    FPt C (Subfield.closure ((F₁ : Set C.F) ∪ (iF C (Lpw p i L) : Set C.F))) (Lpw p i L) V := by
  have himg : (algebraMap Ω C.F '' ((PowerSubfieldExtension (Ω := Ω) p L i j h : IntermediateField (Lpw p j L) Ω) : Set Ω)) =
      (iF C (Lpw p i L) : Set C.F) := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, IsScalarTower.algebraMap_apply k Ω C.F a⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨algebraMap k Ω a, ⟨a, ha, rfl⟩, (IsScalarTower.algebraMap_apply k Ω C.F a).symm⟩
  have hFL : (Cv.dn (Lpw p j L) C F₁ v).FunctionSubfieldOver (PowerSubfieldExtension p L i j h) =
      Subfield.closure ((F₁ : Set C.F) ∪ (iF C (Lpw p i L) : Set C.F)) := by
    show Subfield.closure ((F₁ : Set C.F) ∪ algebraMap Ω C.F '' ((PowerSubfieldExtension (Ω := Ω) p L i j h : IntermediateField (Lpw p j L) Ω) : Set Ω)) = _
    rw [himg]
  obtain ⟨h1, h2⟩ := hP
  refine ⟨?_, ?_⟩
  · rw [← hFL]
    exact h1
  · intro f hf hfV
    rw [← hFL] at hf
    obtain ⟨a, ha, hlt⟩ := h2 f hf hfV
    obtain ⟨a', ha', rfl⟩ := ha
    refine ⟨a', ha', ?_⟩
    rw [IsScalarTower.algebraMap_apply k Ω C.F a']
    exact hlt

theorem um_powerSubfield {p : ℕ} (hp : p.Prime) {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (hU : IsUniversalDomain p k k Ω)
    (L : Subfield k) (hL : SL p L) (j : ℕ) : IsUniversalDomain p (Lpw p j L) k Ω := by
  have : Fact p.Prime := ⟨hp⟩
  have hk : CharP k p := hU.1
  refine ⟨(RingHom.charP_iff (Lpw p j L).subtype (Lpw p j L).subtype_injective p).2 hk, ?_, hU.2.2.1, hU.2.2.2⟩
  refine ⟨hU.2.1.isAlgClosed, ⟨fun c => ?_⟩⟩
  obtain ⟨e, he⟩ := hL.2 c
  have hmem : c ^ p ^ (e + j) ∈ Lpw p j L := by
    rw [pow_add, pow_mul]
    exact Subfield.subset_closure ⟨_, he, rfl⟩
  refine ⟨X ^ p ^ (e + j) - Polynomial.C ⟨_, hmem⟩, X_pow_sub_C_ne_zero (pow_pos hp.pos _) _, ?_⟩
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  rw [sub_eq_zero]
  rfl

theorem core_of (hDn : CurveFormAuxiliaryA) (hFam : Fam) (hLoc : Loc) : PadicSections.G.SubfieldChainPoints.Core := by
  intro p k Ω _ _ _ hp hU C hC hg L hL hA F hF hFm
  have hk : CharP k p := hU.1
  have : IsSepClosed L := hL.1
  obtain ⟨s, 𝓔, h𝓔, hE1, hE2⟩ := hFam p k Ω hp hU C hC hg L hL hA F hF hFm
  obtain ⟨c', hc'⟩ := hLoc p k Ω hp hU C hC hg L hL hA F hF hFm
  refine ⟨c' + s, ⋃ E ∈ 𝓔, (E.support : Set C.CurvePlace₂),
    inf_union 𝓔 h𝓔 C.g (fun E hE => ⟨(hE1 E hE).1, (hE1 E hE).2.1⟩), ?_⟩
  intro V hV
  obtain ⟨E, hE, hVE⟩ := Set.mem_iUnion₂.1 hV
  refine ⟨(hE1 E hE).2.2 V hVE, fun i => ?_⟩
  have hsep : IsSepClosed (Lpw p (i + c' + s) L) := PadicSections.G.FrobeniusPowerSepClosed.isSepClosed_powerSubfield hp L (i + c' + s)
  have hFm' : IsFormOver₂ C (algebraMap (Lpw p (i + c' + s) L) k).fieldRange (F (i + c' + s)) := by
    have : (algebraMap (Lpw p (i + c' + s) L) k).fieldRange = Lpw p (i + c' + s) L :=
      Subfield.fieldRange_subtype _
    rw [this]
    exact hFm _
  obtain ⟨v, hv⟩ := hDn p (Lpw p (i + c' + s) L) k Ω hp (um_powerSubfield hp hU L hL _) hU hsep C hC (F (i + c' + s)) hFm'
  have hGl := hE2 E hE (i + c') v hv
  have hP := hc' i (i + c' + s) (Nat.le_add_right _ _) v E hv (hE1 E hE).1 (hE1 E hE).2.1 hGl V hVE
  have h3 := formPoint_of_rationalPoint p C L i (i + c' + s) _ (F (i + c' + s)) v V hP
  have he : i + (c' + s) = i + c' + s := by omega
  rw [he]
  exact h3

theorem pts_of (hDn : CurveFormAuxiliaryA) (hFam : Fam) (hLoc : Loc) : Pts :=
  PadicSections.G.SubfieldChainPoints.pts_of PadicSections.G.ChainCompositum.ch (core_of hDn hFam hLoc)

end PadicSections.G.InfiniteUnionOfPoints

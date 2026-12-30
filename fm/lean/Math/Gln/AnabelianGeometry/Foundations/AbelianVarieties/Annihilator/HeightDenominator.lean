import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.TranscendenceDegree
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.FieldTheory.Subfields.AlgebraicMonotone
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum

noncomputable section

open Classical

namespace PadicSections.G.HeightDenominator

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians PadicSections.G.AlgebraicClosureMembership

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem isAlgebraic_intermediateField_of_subalgebra {L L' : Type} [Field L] [Field L'] [Algebra L Ω] [Algebra L' Ω] {R : Subalgebra L Ω}
    {F₁ : IntermediateField L' Ω} (h : ∀ x ∈ R, x ∈ F₁) {a : Ω} (ha : IsAlgebraic R a) : IsAlgebraic F₁ a := by
  let f : R →+* F₁ :=
    { toFun := fun x => ⟨x, h x x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra R F₁ := f.toAlgebra
  haveI : IsScalarTower R F₁ Ω := .of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap R F₁) := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun w : F₁ => (w : Ω)) hxy
    exact this
  exact ha.extendScalars hinj

theorem trdeg_K' {p : ℕ} (hU : IsUniversalDomain p K k Ω) (J : Set Ω) (hJ : J.Finite) :
    Algebra.trdeg K ((IntermediateField.adjoin (k0 K k Ω) J).restrictScalars K) < Cardinal.aleph0 := by
  rw [IntermediateField.restrictScalars_adjoin_eq_sup]
  refine lt_of_le_of_lt (PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le _ _) (Cardinal.add_lt_aleph0 ?_ ?_)
  · exact (PadicSections.G.SectionZeroSetInvariance.cl_k0 hU).2
  · exact lt_of_le_of_lt (PadicSections.G.TranscendenceDegreeSupBound.trdeg_adjoin_le J) (Cardinal.lt_aleph0_iff_set_finite.mpr hJ)

theorem exists_quadratic_height_common_denominator (hBc : JacobianBaseChange₂) (hHt : PadicSections.G.ZarhinThetaJacobians.HeightStatement) {p h : ℕ} {T : ThetaVarietyData K Ω} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (hT : T.IsThetaVariety p k h) (B : Set Ω) (hBf : B.Finite) (hBind : AlgebraicIndepOn (k0 K k Ω) id B) {b : Ω}
    (hb : b ∈ B) (G : Finset Ω) (hBG : B ⊆ G)
    (hG : ∀ g ∈ G, IsAlgebraic (Algebra.adjoin (k0 K k Ω) B) g) :
    ∃ (q : T.M → ℚ) (D : ℕ), 0 < D ∧ ∀ y y' : T.M,
      T.fl y ≤ k0 K k Ω ⊔ IntermediateField.adjoin K (G : Set Ω) →
      T.fl y' ≤ k0 K k Ω ⊔ IntermediateField.adjoin K (G : Set Ω) →
      0 ≤ q y ∧ (q y = 0 → ∀ a ∈ T.fl y, IsAlgebraic (Algebra.adjoin (k0 K k Ω) (B \ {b})) a) ∧
      (y - y' ∈ T.Λ → q y = q y') ∧ q (y + y') + q (y - y') = 2 * q y + 2 * q y' ∧
      ∃ z : ℤ, q y * D = z := by
  set L := k0 K k Ω with hLdef
  set J := B \ {b} with hJdef
  set K' : IntermediateField K Ω := (IntermediateField.adjoin L J).restrictScalars K with hK'def
  have htrK : Algebra.trdeg K K' < Cardinal.aleph0 := trdeg_K' hU J (hBf.subset Set.diff_subset)
  obtain ⟨hyp227, hU'⟩ := hBc p K k Ω hp hU h T hT K' htrK
  set kb := algebraicClosure K' Ω with hkbdef
  haveI : IsAlgClosed Ω := hU.2.2.1
  haveI : IsAlgClosed kb := IsAlgClosure.isAlgClosed K'
  have hLK' : ∀ x ∈ L, x ∈ K' := fun x hx => (IntermediateField.mem_restrictScalars K).mpr
    (by have := IntermediateField.algebraMap_mem (IntermediateField.adjoin L J) (⟨x, hx⟩ : L)
        rwa [IntermediateField.algebraMap_apply] at this)
  have hJK' : ∀ x ∈ J, x ∈ K' := fun x hx => (IntermediateField.mem_restrictScalars K).mpr
    (IntermediateField.subset_adjoin _ _ hx)
  have hK'kb : ∀ x ∈ K', x ∈ kb := fun x hx => by
    have := IntermediateField.algebraMap_mem kb (⟨x, hx⟩ : K')
    rwa [IntermediateField.algebraMap_apply] at this
  have hK'alg : ∀ a : Ω, IsAlgebraic K' a → IsAlgebraic (Algebra.adjoin L J) a := fun a ha =>
    alg_ring J (PadicSections.G.TranscendenceDegreeOfSums.alg_up (fun x hx => (IntermediateField.mem_restrictScalars K).mp hx) ha)
  have hbJ : b ∉ (AlgebraicIndependent.matroid L Ω).closure J :=
    Matroid.Indep.notMem_closure_diff_of_mem hBind hb
  rw [AlgebraicIndependent.matroid_closure_eq] at hbJ
  have htrans : Transcendental kb b := fun halg => hbJ (hK'alg b (halg.restrictScalars (R := K')))
  set Q := IntermediateField.adjoin kb {b} with hQdef
  have hkbQ : ∀ x ∈ kb, x ∈ Q := fun x hx => by
    have := IntermediateField.algebraMap_mem Q (⟨x, hx⟩ : kb)
    rwa [IntermediateField.algebraMap_apply] at this
  have hbQ : b ∈ Q := IntermediateField.mem_adjoin_simple_self kb b
  have hBQ : ∀ x ∈ Algebra.adjoin L B, x ∈ Q := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      by_cases hxb : x = b
      · rw [hxb]; exact hbQ
      · exact hkbQ x (hK'kb x (hJK' x ⟨hx, hxb⟩))
    | algebraMap r => exact hkbQ _ (hK'kb _ (hLK' _ r.2))
    | add x y _ _ hx hy => exact Q.add_mem hx hy
    | mul x y _ _ hx hy => exact Q.mul_mem hx hy
  set Y := algebraicClosure Q Ω with hYdef
  have hQY : ∀ x ∈ Q, x ∈ Y := fun x hx => by
    have := IntermediateField.algebraMap_mem Y (⟨x, hx⟩ : Q)
    rwa [IntermediateField.algebraMap_apply] at this
  set YK : IntermediateField K Ω := Y.toSubfield.toIntermediateField (fun r => by
    have h1 : algebraMap K Ω r ∈ L := IntermediateField.algebraMap_mem L r
    exact hQY _ (hkbQ _ (hK'kb _ (hLK' _ h1)))) with hYK
  set M := L ⊔ IntermediateField.adjoin K (G : Set Ω) with hMdef
  have hMY : M ≤ YK := by
    refine sup_le (fun x hx => hQY _ (hkbQ _ (hK'kb _ (hLK' _ hx)))) ?_
    rw [IntermediateField.adjoin_le_iff]
    intro g hg
    show g ∈ Y
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_intermediateField_of_subalgebra hBQ (hG g hg)
  have hMalg : ∀ a ∈ M, IsAlgebraic Q a := fun a ha => mem_algebraicClosure_iff.mp (hMY ha)
  set E := IntermediateField.adjoin kb ((G : Set Ω) ∪ {b}) with hEdef
  have hbE : b ∈ E := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hkbE : ∀ x ∈ kb, x ∈ E := fun x hx => by
    have := IntermediateField.algebraMap_mem E (⟨x, hx⟩ : kb)
    rwa [IntermediateField.algebraMap_apply] at this
  set EK : IntermediateField K Ω := E.toSubfield.toIntermediateField (fun r => by
    have h1 : algebraMap K Ω r ∈ L := IntermediateField.algebraMap_mem L r
    exact hkbE _ (hK'kb _ (hLK' _ h1))) with hEK
  have hME : M ≤ EK := by
    refine sup_le (fun x hx => hkbE _ (hK'kb _ (hLK' _ hx))) ?_
    rw [IntermediateField.adjoin_le_iff]
    intro g hg
    show g ∈ E
    exact IntermediateField.subset_adjoin _ _ (Or.inl hg)
  have hGbfin : ((G : Set Ω) ∪ {b}).Finite := (Finset.finite_toSet G).union (Set.finite_singleton b)
  have halgE : ∀ e ∈ E, IsAlgebraic Q e := by
    have hle : E ≤ (algebraicClosure Q Ω).restrictScalars kb := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · show x ∈ algebraicClosure Q Ω
        rw [mem_algebraicClosure_iff]
        exact hMalg x (le_sup_right (a := L) (IntermediateField.subset_adjoin K _ hx))
      · rw [Set.mem_singleton_iff.mp hx]
        show b ∈ algebraicClosure Q Ω
        rw [mem_algebraicClosure_iff]
        exact isAlgebraic_algebraMap (⟨b, hbQ⟩ : Q)
    exact fun e he => mem_algebraicClosure_iff.mp (hle he)
  have hEfun : PadicSections.B.IsFunField kb E :=
    PadicSections.G.SubfieldIsFunctionField.isFunField_sub E (IntermediateField.fg_adjoin_of_finite hGbfin) b hbE htrans halgE
      (fun a _ ha => alg_closed_mem ha)
  have hQE : Q ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hbE
  have hDpos : 0 < IntermediateField.relfinrank Q E := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hQE,
      IntermediateField.extendScalars_adjoin (show Q ≤ IntermediateField.adjoin kb ((G : Set Ω) ∪ {b}) from hQE)]
    haveI : Finite ↥((G : Set Ω) ∪ {b}) := hGbfin.to_subtype
    haveI : FiniteDimensional Q (IntermediateField.adjoin Q ((G : Set Ω) ∪ {b})) :=
      IntermediateField.finiteDimensional_adjoin (fun x hx => (halgE x
        (IntermediateField.subset_adjoin _ _ hx)).isIntegral)
    exact Module.finrank_pos
  set T' := Bcd T K' with hT'def
  refine ⟨fun y => ht kb T' b y, IntermediateField.relfinrank Q E, hDpos, ?_⟩
  intro y y' hy hy'
  have hOv : ∀ z : T.M, T.fl z ≤ M → IsAlgebraicOverSimpleExtension kb T' b z := by
    intro z hz a ha
    let YK' : IntermediateField K' Ω := Y.toSubfield.toIntermediateField (fun r => hQY _ (hkbQ _ (hK'kb _ r.2)))
    have hle : IntermediateField.adjoin K' (T.fl z : Set Ω) ≤ YK' := by
      rw [IntermediateField.adjoin_le_iff]; intro x hx; show x ∈ Y; exact hMY (hz hx)
    exact mem_algebraicClosure_iff.mp (hle ha)
  have hflE : ∀ z : T.M, T.fl z ≤ M → ∀ a ∈ T'.fl z, a ∈ E := by
    intro z hz a ha
    let EK' : IntermediateField K' Ω := E.toSubfield.toIntermediateField (fun r => hkbE _ (hK'kb _ r.2))
    have hle : IntermediateField.adjoin K' (T.fl z : Set Ω) ≤ EK' := by
      rw [IntermediateField.adjoin_le_iff]; intro x hx; show x ∈ E; exact hME (hz hx)
    exact hle ha
  obtain ⟨-, hnn, hz0, hinv, hpar, hint⟩ :=
    hHt p K' kb Ω hp hU' h T' hyp227 b htrans y y' (hOv y hy) (hOv y' hy')
  refine ⟨hnn, ?_, hinv, hpar, ?_⟩
  · intro h0 a ha
    have h1 := hz0 h0 (IntermediateField.subset_adjoin K' _ ha)
    obtain ⟨c, hc⟩ := h1
    have h2 : a ∈ kb := by rw [← hc]; exact c.2
    exact hK'alg a (mem_algebraicClosure_iff.mp h2)
  · obtain ⟨z, hz⟩ := hint E hEfun hbE (hflE y hy)
    exact ⟨z, hz⟩

end PadicSections.G.HeightDenominator

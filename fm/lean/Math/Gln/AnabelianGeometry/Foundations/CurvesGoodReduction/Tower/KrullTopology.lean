import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.SectionsActionCocycle

noncomputable section

open Topology Filter

namespace PadicSections
namespace V

def KrullTopologyCompact : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [Algebra K M], Algebra.IsAlgebraic K M →
    CompactSpace (M ≃ₐ[K] M)

def TowTop_StabAt (L FL F E : Type) [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E] (p : ℕ) : Prop :=
  ∀ (V : B.HPlace L FL) (W : ValuationSubring (TowerField₂ L F E p)), V.deg = 1 → TowOver p V W →
    ∀ σ : TowGrp L F E p, (∀ a, σ a ∈ W ↔ a ∈ W) → σ = 1

def TowerActsFreelyOnPlaces : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → TowTop_StabAt L FL F E p

section Krull
variable {K M : Type} [Field K] [Field M] [Algebra K M]

theorem TowTop_nhds (halg : Algebra.IsAlgebraic K M) (U : Set (M ≃ₐ[K] M)) :
    U ∈ 𝓝 (1 : M ≃ₐ[K] M) ↔ ∃ A : Finset M, {σ : M ≃ₐ[K] M | ∀ a ∈ A, σ a = a} ⊆ U := by
  classical
  rw [krullTopology_mem_nhds_one_iff]
  constructor
  · rintro ⟨E', hfin, hE'⟩
    let b := Module.finBasis K E'
    refine ⟨Finset.univ.image (fun i => (b i : M)), fun σ hσ => hE' ?_⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    have key : σ.toLinearMap.comp E'.val.toLinearMap = E'.val.toLinearMap := by
      refine b.ext fun i => ?_
      exact hσ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    intro x hx
    exact LinearMap.congr_fun key ⟨x, hx⟩
  · rintro ⟨A, hA⟩
    refine ⟨IntermediateField.adjoin K (A : Set M), ?_, fun σ hσ => hA fun a ha => ?_⟩
    · exact IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
    · rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ
      exact hσ a (IntermediateField.subset_adjoin K _ ha)

theorem TowTop_fiberOpen (halg : Algebra.IsAlgebraic K M) (a b : M) :
    IsOpen {σ : M ≃ₐ[K] M | σ a = b} := by
  rw [isOpen_iff_mem_nhds]
  intro σ₀ h0
  rw [← map_mul_left_nhds_one σ₀, Filter.mem_map, TowTop_nhds halg]
  refine ⟨{a}, fun τ hτ => ?_⟩
  show σ₀ (τ a) = b
  rw [hτ a (Finset.mem_singleton_self a)]
  exact h0

theorem TowTop_lc (halg : Algebra.IsAlgebraic K M) (a : M) :
    IsLocallyConstant (fun σ : M ≃ₐ[K] M => σ a) :=
  IsLocallyConstant.iff_isOpen_fiber.2 fun b => TowTop_fiberOpen halg a b

theorem TowTop_lcClosed {X Y : Type} [TopologicalSpace X] {f : X → Y} (hf : IsLocallyConstant f)
    (S : Set Y) : IsClosed (f ⁻¹' S) := by
  rw [← isOpen_compl_iff, ← Set.preimage_compl]
  exact hf _

end Krull

section Tow
variable {L FL F E : Type} [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E] {p : ℕ}

abbrev TowTop_alg : Algebra FL (TowerField₂ L F E p) :=
  ((algebraMap F (TowerField₂ L F E p)).comp (algebraMap FL F)).toAlgebra

attribute [local instance 10] TowTop_alg

def TowTop_inc : TowGrp L F E p →* (TowerField₂ L F E p ≃ₐ[FL] TowerField₂ L F E p) where
  toFun σ := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun x => σ.commutes (algebraMap FL F x))
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

theorem towerField_isAlgebraic (hH : TowHyp L FL F E) : Algebra.IsAlgebraic F (TowerField₂ L F E p) := by
  have := hH.alg
  exact ⟨fun x => IntermediateField.isAlgebraic_iff.2 (Algebra.IsAlgebraic.isAlgebraic (x : E))⟩

theorem tower_isAlgebraic_functionField (hH : TowHyp L FL F E) : Algebra.IsAlgebraic FL F := by
  let _ : Algebra L F := ((algebraMap FL F).comp (algebraMap L FL)).toAlgebra
  have : IsScalarTower L FL F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L (AlgebraicClosure L) F :=
    IsScalarTower.of_algebraMap_eq fun c => hH.agree c
  let S : Subfield F := (algebraicClosure FL F).toSubfield
  let K' : IntermediateField (AlgebraicClosure L) F := S.toIntermediateField fun c =>
    mem_algebraicClosure_iff.2
      (IsAlgebraic.tower_top (L := FL) (Algebra.IsAlgebraic.isAlgebraic (R := L) c).algebraMap)
  have hle : IntermediateField.adjoin (AlgebraicClosure L) (Set.range (algebraMap FL F)) ≤ K' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap b)
  rw [hH.gen] at hle
  exact ⟨fun x => mem_algebraicClosure_iff.1 (hle (IntermediateField.mem_top (x := x)))⟩

theorem towerField_isAlgebraic_baseField (hH : TowHyp L FL F E) : Algebra.IsAlgebraic FL (TowerField₂ L F E p) := by
  have := tower_isAlgebraic_functionField hH
  have := towerField_isAlgebraic (p := p) hH
  have : IsScalarTower FL F (TowerField₂ L F E p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.trans FL F (TowerField₂ L F E p)

theorem TowTop_inc_isInducing (hH : TowHyp L FL F E) :
    IsInducing (TowTop_inc (L := L) (FL := FL) (F := F) (E := E) (p := p)) := by
  rw [IsTopologicalGroup.isInducing_iff_nhds_one]
  ext U
  rw [Filter.mem_comap, TowTop_nhds (towerField_isAlgebraic hH)]
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨_, (TowTop_nhds (towerField_isAlgebraic_baseField hH) _).2 ⟨A, subset_rfl⟩, fun σ hσ => hA hσ⟩
  · rintro ⟨T, hT, hTU⟩
    obtain ⟨A, hA⟩ := (TowTop_nhds (towerField_isAlgebraic_baseField hH) T).1 hT
    exact ⟨A, fun σ hσ => hTU (hA hσ)⟩

theorem TowTop_fixF (hH : TowHyp L FL F E) (ρ : TowerField₂ L F E p ≃+* TowerField₂ L F E p)
    (h1 : ∀ c, ρ (ConstantInTowerField (F := F) (E := E) p c) = ConstantInTowerField p c)
    (h2 : ∀ a : FL, ρ (TowIn p a) = TowIn p a) (a : F) :
    ρ (algebraMap F (TowerField₂ L F E p) a) = algebraMap F (TowerField₂ L F E p) a := by
  let K : Subfield F := (ρ.toRingHom.comp (algebraMap F (TowerField₂ L F E p))).eqLocusField
    (algebraMap F (TowerField₂ L F E p))
  let K' : IntermediateField (AlgebraicClosure L) F := K.toIntermediateField fun c => h1 c
  have hle : IntermediateField.adjoin (AlgebraicClosure L) (Set.range (algebraMap FL F)) ≤ K' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    exact h2 b
  rw [hH.gen] at hle
  exact hle (IntermediateField.mem_top (x := a))

def TowTop_sec (s : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p))
    (hs : ∀ γ (a : FL), s γ (TowIn p a) = TowIn p a) (γ : B.AbsGaloisGroup L) :
    TowerField₂ L F E p ≃ₐ[FL] TowerField₂ L F E p :=
  AlgEquiv.ofRingEquiv (f := s γ) (hs γ)

theorem TowTop_graph (hH : TowHyp L FL F E) (hS : TowTop_StabAt L FL F E p) {V : B.HPlace L FL}
    {W : ValuationSubring (TowerField₂ L F E p)} {s : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)}
    (hV : V.deg = 1) (hW : TowOver p V W) (hs : TowIsSec (FL := FL) p s W) (γ : B.AbsGaloisGroup L)
    (σ : TowerField₂ L F E p ≃ₐ[FL] TowerField₂ L F E p)
    (h1 : ∀ c, σ (ConstantInTowerField (F := F) (E := E) p c) = ConstantInTowerField p (γ c)) (h2 : ∀ a, σ a ∈ W ↔ a ∈ W) :
    σ = TowTop_sec s (fun γ a => (hs γ).1.2 a) γ := by
  set t := TowTop_sec s (fun γ a => (hs γ).1.2 a) γ with ht
  have ht1 : ∀ c, t.symm (ConstantInTowerField (F := F) (E := E) p c) = ConstantInTowerField p (γ.symm c) := by
    intro c
    rw [AlgEquiv.symm_apply_eq]
    have := (hs γ).1.1 (γ.symm c)
    show _ = s γ _
    rw [this]
    exact congrArg (ConstantInTowerField p) (γ.apply_symm_apply c).symm
  let ρ : TowerField₂ L F E p ≃+* TowerField₂ L F E p := (t.symm.trans σ).toRingEquiv
  have hρ1 : ∀ c, ρ (ConstantInTowerField (F := F) (E := E) p c) = ConstantInTowerField p c := by
    intro c
    show σ (t.symm _) = _
    rw [ht1, h1, γ.apply_symm_apply]
  have hρ2 : ∀ a : FL, ρ (TowIn p a) = TowIn p a := fun a => (t.symm.trans σ).commutes a
  let ρ' : TowGrp L F E p := AlgEquiv.ofRingEquiv (f := ρ) (TowTop_fixF hH ρ hρ1 hρ2)
  have hW' : ∀ a, ρ' a ∈ W ↔ a ∈ W := by
    intro a
    show σ (t.symm a) ∈ W ↔ a ∈ W
    rw [h2]
    have := (hs γ).2 (t.symm a)
    rw [show s γ (t.symm a) = a from t.apply_symm_apply a] at this
    exact this.symm
  have h1' : ρ' = 1 := hS V W hV hW ρ' hW'
  refine AlgEquiv.ext fun a => ?_
  have := DFunLike.congr_fun h1' (t a)
  change σ (t.symm (t a)) = t a at this
  rwa [t.symm_apply_apply] at this

theorem TowTop_cont (hH : TowHyp L FL F E) (hS : TowTop_StabAt L FL F E p) (hC : KrullTopologyCompact)
    {V : B.HPlace L FL} {W : ValuationSubring (TowerField₂ L F E p)}
    {s : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)}
    (hV : V.deg = 1) (hW : TowOver p V W) (hs : TowIsSec (FL := FL) p s W) :
    Continuous (TowTop_sec s (fun γ a => (hs γ).1.2 a)) := by
  set t := TowTop_sec s (fun γ a => (hs γ).1.2 a) with ht
  have hM := towerField_isAlgebraic_baseField (p := p) hH
  have hA : Algebra.IsAlgebraic L (AlgebraicClosure L) := inferInstance
  have := hC FL (TowerField₂ L F E p) hM
  let G : Set (B.AbsGaloisGroup L × (TowerField₂ L F E p ≃ₐ[FL] TowerField₂ L F E p)) :=
    (⋂ c, {q | q.2 (ConstantInTowerField (F := F) (E := E) p c) = ConstantInTowerField p (q.1 c)}) ∩ ⋂ a, {q | q.2 a ∈ W ↔ a ∈ W}
  have hG : IsClosed G := by
    refine IsClosed.inter (isClosed_iInter fun c => ?_) (isClosed_iInter fun a => ?_)
    · have hlc : IsLocallyConstant (fun q : B.AbsGaloisGroup L × (TowerField₂ L F E p ≃ₐ[FL] TowerField₂ L F E p) =>
          (q.2 (ConstantInTowerField (F := F) (E := E) p c), ConstantInTowerField (F := F) (E := E) p (q.1 c))) :=
        ((TowTop_lc hM _).comp_continuous continuous_snd).prodMk
          (((TowTop_lc hA c).comp_continuous continuous_fst).comp (ConstantInTowerField p))
      exact TowTop_lcClosed hlc {z | z.1 = z.2}
    · exact TowTop_lcClosed ((TowTop_lc hM a).comp_continuous continuous_snd) {y | y ∈ W ↔ a ∈ W}
  have hgr : ∀ q, q ∈ G ↔ q.2 = t q.1 := by
    rintro ⟨γ, σ⟩
    constructor
    · rintro ⟨h1, h2⟩
      rw [Set.mem_iInter] at h1 h2
      exact TowTop_graph hH hS hV hW hs γ σ (fun c => h1 c) (fun a => h2 a)
    · rintro (h : σ = t γ)
      subst h
      refine ⟨Set.mem_iInter.2 fun c => (hs γ).1.1 c, Set.mem_iInter.2 fun a => (hs γ).2 a⟩
  refine continuous_iff_isClosed.2 fun C hC' => ?_
  have : t ⁻¹' C = Prod.fst '' (G ∩ Set.univ ×ˢ C) := by
    ext γ
    constructor
    · intro h
      exact ⟨(γ, t γ), ⟨(hgr _).2 rfl, Set.mem_univ _, h⟩, rfl⟩
    · rintro ⟨⟨γ', σ⟩, ⟨hq, -, hσ⟩, rfl⟩
      have h' : σ = t γ' := (hgr _).1 hq
      show t γ' ∈ C
      rw [← h']
      exact hσ
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ (hG.inter (isClosed_univ.prod hC'))

end Tow

attribute [local instance 10] TowTop_alg

theorem TowTop_top (hS : TowerActsFreelyOnPlaces) (hC : KrullTopologyCompact) : TowerKrullTopology := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hH p hp V₀ W₀ s₀ pt W s α c h
  obtain ⟨hV₀, hW₀, hs₀, hpt, hα, hc⟩ := h
  have hS' := hS L FL F E hH p hp
  have := hC F (TowerField₂ L F E p) (towerField_isAlgebraic hH)
  refine ⟨TowerField₂ L F E p ≃ₐ[FL] TowerField₂ L F E p, inferInstance, inferInstance, inferInstance, TowTop_inc,
    TowTop_sec s₀ (fun γ a => (hs₀ γ).1.2 a),
    fun i => TowTop_sec (s i) (fun γ a => ((hpt i).2.2 γ).1.2 a),
    TowTop_inc_isInducing hH, inferInstance, TowTop_cont hH hS' hC hV₀ hW₀ hs₀,
    fun i => TowTop_cont hH hS' hC (hpt i).1 (hpt i).2.1 (hpt i).2.2, fun γ f => ?_, fun i γ => ?_⟩
  · refine AlgEquiv.ext fun a => ?_
    exact hα γ f a
  · refine AlgEquiv.ext fun a => ?_
    exact hc i γ a

end V
end PadicSections

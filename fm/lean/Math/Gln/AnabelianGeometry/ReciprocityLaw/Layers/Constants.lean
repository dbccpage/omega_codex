import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.FiniteCusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
namespace Layers.Constants
open IntermediateField

variable {k : Type} [Field k] (C : FieldCurve k) (k' : Type) [Field k'] [Algebra k' C.Ω]

def compositum : IntermediateField k' C.Ω := adjoin k' C.F

def toCompositum : C.F →+* compositum C k' :=
  (algebraMap C.F C.Ω).codRestrict (compositum C k') fun x => subset_adjoin _ _ x.2

instance isAlgebraic_compositum : Algebra.IsAlgebraic (compositum C k') C.Ω :=
  Algebra.IsAlgebraic.ringHom_of_comp_eq (toCompositum C k') (RingHom.id C.Ω)
    (RingHom.injective _) Function.surjective_id rfl

theorem apply_eq_of_mem_compositum (s : C.Ω ≃ₐ[C.F] C.Ω)
    (hs : ∀ c, s (algebraMap k' C.Ω c) = algebraMap k' C.Ω c) {x : C.Ω}
    (hx : x ∈ compositum C k') : s x = x := by
  refine RingHom.eqOn_field_closure (f := (s : C.Ω →+* C.Ω)) (g := .id _) ?_ hx
  rintro y (⟨c, rfl⟩ | hy)
  exacts [hs c, s.commutes ⟨y, hy⟩]

variable [Algebra k k'] [IsScalarTower k k' C.Ω]

theorem fg_compositum : (compositum C k').FG := by
  obtain ⟨S, hS⟩ := C.fg
  exact ⟨S, by rw [compositum, ← hS, adjoin_adjoin_right]⟩

variable [Algebra.IsAlgebraic k k']

theorem isAlgebraic_algebraMap (c : k') : IsAlgebraic k (algebraMap k' C.Ω c) :=
  (Algebra.IsAlgebraic.isAlgebraic c).algebraMap

theorem trdeg_compositum : Algebra.trdeg k' (compositum C k') = 1 := by
  have h₁ := trdeg_add_eq k C.F (A := C.Ω)
  have h₂ := trdeg_add_eq k k' (A := C.Ω)
  have h₃ := trdeg_add_eq k' (compositum C k') (A := C.Ω)
  rw [trdeg_eq_zero (R := C.F), add_zero] at h₁
  rw [trdeg_eq_zero (A := k'), zero_add] at h₂
  rw [trdeg_eq_zero (R := compositum C k'), add_zero] at h₃
  rw [h₃, h₂, ← h₁, C.trdeg]

variable [CharZero k]

theorem algebraicClosure_compositum : algebraicClosure k' (compositum C k') = ⊥ := by
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  let κ := algebraicClosure k' C.Ω
  have : IsAlgClosure k κ := ⟨IsAlgClosure.isAlgClosed k', .trans k k' κ⟩
  refine eq_bot_iff.2 fun x hx => ?_
  let y : κ := ⟨x, (map_mem_algebraicClosure_iff (compositum C k').val).2 hx⟩
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k') y).2 fun σ => by
    obtain ⟨s, hs⟩ := C.exists_lift (κ.val.restrictScalars k) (σ.restrictScalars k)
    exact Subtype.ext <| (hs y).trans <| apply_eq_of_mem_compositum C k' s
      (fun c => (hs (algebraMap k' κ c)).symm.trans (congrArg κ.val (σ.commutes c))) x.2
  exact ⟨c, Subtype.ext (congrArg κ.val hc)⟩

theorem finite_over (v : ValuationSubring C.F) :
    ((·.comap (algebraMap (compositum C k') C.Ω)) ''
      {V ∈ C.places | V.comap (algebraMap C.F C.Ω) = v}).Finite := by
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  have := essFiniteType_iff.2 (fg_compositum C k')
  by_cases! h : ∀ t, t ∈ v
  · refine Set.finite_empty.subset ?_
    rintro _ ⟨V, ⟨hV, rfl⟩, rfl⟩
    exact hV.1 <| eq_top_iff.2 fun x _ =>
      Schemes.Cusps.mem_of_isIntegral (A := C.F) (v := V) h (Algebra.IsIntegral.isIntegral x)
  obtain ⟨t, ht⟩ := h
  refine (Schemes.Cusps.finite_poles (trdeg_compositum C k').le (toCompositum C k' t)).subset ?_
  rintro _ ⟨V, ⟨hV, rfl⟩, rfl⟩
  exact ⟨fun c => hV.2 _ (isAlgebraic_algebraMap C k' c), ht⟩

abbrev baseChange : FieldCurve k' where
  Ω := C.Ω
  F := compositum C k'
  fg := fg_compositum C k'
  trdeg := trdeg_compositum C k'
  constants := algebraicClosure_compositum C k'
  algebraic := inferInstance
  cusps := _
  finite := C.finite.biUnion fun v _ => finite_over C k' v

theorem places_baseChange : (baseChange C k').places = C.places :=
  Set.ext fun _ => and_congr_right' <| forall_congr' fun _ =>
    imp_congr_left (Algebra.IsAlgebraic.isAlgebraic_iff k k').symm

theorem mem_cusps_baseChange {V : ValuationSubring C.Ω} (hV : V ∈ C.places) :
    V.comap (algebraMap (baseChange C k').F C.Ω) ∈ (baseChange C k').cusps ↔
      V.comap (algebraMap C.F C.Ω) ∈ C.cusps := by
  refine ⟨fun h => ?_, fun h => Set.mem_biUnion h ⟨V, ⟨hV, rfl⟩, rfl⟩⟩
  obtain ⟨_, hv, W, ⟨-, rfl⟩, hW⟩ := Set.mem_iUnion₂.1 h
  have : W.comap (algebraMap C.F C.Ω) = V.comap (algebraMap C.F C.Ω) :=
    congrArg (·.comap (toCompositum C k')) hW
  rwa [← this]

def restrict : (C.Ω ≃ₐ[(baseChange C k').F] C.Ω) →* (C.Ω ≃ₐ[C.F] C.Ω) where
  toFun s := .ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes (toCompositum C k' x)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restrict_injective : Function.Injective (restrict C k') :=
  fun _ _ h => AlgEquiv.ext (AlgEquiv.congr_fun h :)

theorem continuous_restrict : Continuous (restrict C k') := by
  refine continuous_of_continuousAt_one _ fun U hU => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, _, hE⟩ := hU
  let b := Module.finBasis C.F E
  refine Filter.mem_of_superset (f := nhds 1) (Filter.iInter_mem.2 fun i =>
    (stabilizer_isOpen_of_isIntegral (K := compositum C k') (b i : C.Ω)).mem_nhds (one_mem _))
    fun s hs => hE fun x => ?_
  exact LinearMap.congr_fun (b.ext (f₁ := (restrict C k' s).toLinearMap ∘ₗ E.val.toLinearMap)
    (f₂ := E.val.toLinearMap) (Set.mem_iInter.1 hs)) x

theorem geometric_le_range : C.geometric ≤ (restrict C k').range := fun s hs =>
  ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => apply_eq_of_mem_compositum C k' s
    (fun c => hs ⟨_, isAlgebraic_algebraMap C k' c⟩) x.2, rfl⟩

theorem geometric_baseChange : (baseChange C k').geometric = C.geometric.comap (restrict C k') := by
  ext s
  rw [Subgroup.mem_comap, C.mem_geometric, (baseChange C k').mem_geometric]
  exact forall_congr' fun _ => imp_congr_left (Algebra.IsAlgebraic.isAlgebraic_iff k k').symm

theorem image_inertia {V : ValuationSubring C.Ω} (hV : V ∈ C.places) :
    restrict C k' '' (baseChange C k').inertia V = C.inertia V :=
  Set.image_preimage_eq_of_subset (f := restrict C k') (s := C.inertia V)
    fun _ hs => geometric_le_range C k' (C.inertia_subset_geometric hV hs)

theorem map_kernel : (baseChange C k').kernel.map (restrict C k') = C.kernel := by
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  have := (baseChange C k').isGalois
  have hc := continuous_restrict C k'
  refine SetLike.coe_injective <|
    (hc.isClosedMap.closure_image_eq_of_continuous hc _).symm.trans (congrArg closure ?_)
  rw [← Subgroup.coe_map, MonoidHom.map_closure, places_baseChange]
  refine congrArg SetLike.coe (congrArg Subgroup.closure (Set.Subset.antisymm ?_ ?_))
  · rintro _ ⟨s, ⟨V, hV, h, hs⟩, rfl⟩
    exact ⟨V, hV, (mem_cusps_baseChange C k' hV).not.1 h, hs⟩
  · rintro _ ⟨V, hV, h, hs⟩
    obtain ⟨s, hs, rfl⟩ := (image_inertia C k' hV).ge hs
    exact ⟨s, ⟨V, hV, (mem_cusps_baseChange C k' hV).not.2 h, hs⟩, rfl⟩

end Layers.Constants

namespace Extension
open Layers.Constants

variable {K k : Type} [Field K] [NumberField K] [Field k] [Algebra K k] {X : Extension K}

theorem Model.nonempty_of_isAlgebraic (M : X.Model k) (k' : Type) [Field k'] [Algebra K k']
    [Algebra k k'] [IsScalarTower K k k'] [Algebra.IsAlgebraic k k'] : Nonempty (X.Model k') := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  let ι : k' →ₐ[k] M.C.Ω := IsAlgClosed.lift
  let _ : Algebra k' M.C.Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower k k' M.C.Ω := .of_algHom ι
  refine ⟨{
    C := Layers.Constants.baseChange M.C k'
    θ := M.θ
    θ_algebraMap := fun x => ?_
    f := M.f.comp (Layers.Constants.restrict M.C k')
    continuous := M.continuous.comp (continuous_restrict M.C k')
    proj_apply := fun _ => M.proj_apply _
    ker := ?_
    map := ?_
    cuspGroups := ?_ }⟩
  · rw [M.θ_algebraMap, IsScalarTower.algebraMap_apply K k k']
    exact (ι.commutes _).symm
  · rw [geometric_baseChange, ← MonoidHom.comap_ker, ← Subgroup.comap_inf, M.ker,
      ← map_kernel M.C k', Subgroup.comap_map_eq_self_of_injective (restrict_injective M.C k')]
  · rw [geometric_baseChange, ← Subgroup.map_map,
      Subgroup.map_comap_eq_self (geometric_le_range M.C k'), M.map]
  · rw [M.cuspGroups, places_baseChange]
    refine Set.ext fun I => exists_congr fun V => and_congr_right fun hV =>
      and_congr (mem_cusps_baseChange M.C k' hV).symm ?_
    rw [MonoidHom.coe_comp, Set.image_comp, image_inertia M.C k' hV]

end Extension
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

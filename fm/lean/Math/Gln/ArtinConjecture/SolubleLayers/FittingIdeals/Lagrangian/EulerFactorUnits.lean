import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.RingMaps
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaHypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.TwistAtCharacter
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main

namespace ArtinSoluble.R.LagrangianExchange
open Iwasawa

variable {p d : ℕ} [Fact p.Prime] (X : SliceRing p d) {G H : Type} [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H] (φ : G →ₜ* H) {y : PrimeSpectrum (Iwasawa X.Λbar H)}

theorem push_mem {x} (h : x ≤ X.inflate φ y) {a} (ha : a ∈ x.asIdeal) : push X.Λbar φ a ∈ y.asIdeal :=
  Ideal.mem_comap.1 ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 h ha)

theorem isUnit_inflate [X.Principal] [IsFiniteZpModule p G] {a : Iwasawa X.Λ G}
    (h : push X.Λbar φ (mapCoeff _ (Ideal.Quotient.mk X.𝔓) a) ∉ y.asIdeal) :
    IsUnit (algebraMap _ (X.O (X.inflate φ y)) a) :=
  Reduction.isUnit_algebraMap _ _ fun ha => h (push_mem X φ le_rfl ha)

end ArtinSoluble.R.LagrangianExchange

namespace ArtinSoluble.R.Slice
open Iwasawa Charts Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} {t : Bool} {L : D.Layer}
  {Q : Finset D.Probe} {y : D.Pt X.toSliceRing} [X.Principal]

omit [X.Principal] in
theorem R_subset_level_or (X : Slice D) (L : D.Layer) : D.R ⊆ X.level L ∨ L.Clean X.n :=
  or_iff_not_imp_right.2 fun h => by rw [level, if_neg h]; exact Set.subset_union_right

theorem Laws.isUnit_euler_twistO (hX : X.Laws) (t : Bool) (hL : L.Safe) {S : Set (Place p)} (hS : pPlaces p ⊆ S)
    {w : Place p} (hw : w ∉ X.level L) (hh : D.Harmless y w) {φ : 𝔾 p} (hφ : w.IsFrob L.U φ) :
    IsUnit (X.twistO L.le_K hS y ((X.layerMeasureSystem t L).euler S w φ)) := 
  (X.reduction D.Γ).isUnit_algebraMap y
    (hX.eulerL_notMem t hL hS hh (fun h => (X.R_subset_level_or L).resolve_left fun k => hw (k h)) hφ)

theorem Laws.layerSystem_through_level (hX : X.Laws) (t : Bool) (h : X.SafeAt L Q y) :
    (X.layerMeasureSystem t L).Through (X.level L) (fun z : L.Places Q => L.marked z.1 z.2)
      (X.twistO L.le_K (X.subset_level L) y) := by
  refine hX.throughL_torus t h.safe ?_ (fun w hw => D.isGoodModulus_basePlaces.good w (X.level_subset L hw))
    (X.R_subset_level_or L) subset_rfl _ h.inU h.splits h.simple _ fun a ha => Reduction.isUnit_algebraMap _ _ ?_
  · unfold level; split_ifs
    exacts [isLevel_pPlaces _, D.isGoodModulus_basePlaces.toIsLevel]
  · have : D.TorusToGamma subset_rfl = .id _ := by
      ext g; obtain ⟨g, rfl⟩ := toTor_surjective g; rfl
    rwa [this, push_id] at ha

theorem Graphs.layerSystem_through_universal_level (C : X.Graphs) (t : Bool) (h : X.SafeAt L Q y) :
    (X.layerMeasureSystem t L).Through C.S₀ (fun z : L.Places Q => L.marked z.1 z.2)
      (X.twistO L.le_K subset_rfl (X.inflate C.toΓ y)) := 
  C.laws.throughL_torus t h.safe C.large.toIsLevel C.large.good (.inl C.large.R_subset) C.large.pPlaces_subset _
    h.inU h.splits h.simple _ fun _ => LagrangianExchange.isUnit_inflate _ _

theorem Graphs.through_K (C : X.Graphs) (t b : Bool) (h : X.SafeAt ⊤ Q y) :
    (X.sys t b).Through C.S₀ (fun q : Q => q.1.toMarked) (X.twistO le_rfl subset_rfl (X.inflate C.toΓ y)) := by
  refine C.laws.through t b C.large.toIsModulus h.inU h.splits h.simple (fun q _ => q.notMem C.large.toIsGoodModulus)
    (fun r hr => LagrangianExchange.isUnit_inflate _ _ (a := push X.Λ (D.toTorus le_rfl subset_rfl) r) ?_) fun q _ => ?_
  · have : C.toΓ.comp (D.toTorus le_rfl subset_rfl) = D.toTorus le_rfl C.large.pPlaces_subset := by
      ext g; obtain ⟨g, rfl⟩ := toCl_surjective _ _ g; simp
    rwa [push_mapCoeff, push_push, this, ← barAt_apply]
  · have : D.toTorus le_rfl subset_rfl (cl D.K C.S₀ q.φ) = 1 := (D.toTorus_cl _ _ q.φK.2).trans
      (q.toT_eq_one_of_mem_decomposition (q.notMem C.large.toIsGoodModulus) q.isDeep.isFrob.mem_D)
    simp [this]

end ArtinSoluble.R.Slice

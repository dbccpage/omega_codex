import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.DyadicDefs
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Constants
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceCompletion
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
open Filter Topology IntermediateField
open Forms.Rigidity (IsFunctionField genus RiemannExistence)
open scoped Pointwise

section groups
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_of_eventually_fixed {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (φ : G →* Gal(Ω/F)) (h : ∀ x, ∀ᶠ g in 𝓝 1, φ g x = x) : Continuous φ := by
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨L, _, hL⟩ := hs
  let b := Module.finBasis F L
  exact (eventually_all.2 fun i => h (b i)).mono fun g hg => hL <| LinearMap.congr_fun <|
    b.ext (f₁ := (φ g).toLinearMap ∘ₗ L.val.toLinearMap) (f₂ := L.val.toLinearMap) hg

variable [CompactSpace G]

theorem isOpenMap_of_isOpen_range [Group H] [TopologicalSpace H] [T2Space H] {φ : G →* H}
    (hφ : Continuous φ) (h : IsOpen (φ.range : Set H)) : IsOpenMap φ :=
  have hc : Continuous φ.rangeRestrict := hφ.subtype_mk _
  h.isOpenMap_subtype_val.comp (MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    hc.isClosedMap.isQuotientMap hc φ.rangeRestrict_surjective).isOpenMap

theorem commute_of_genus_le_one [T2Space G] [TotallyDisconnectedSpace G] {g : ℕ} {a b : Fin g → G}
    (h : IsSurfacePresentation a b ![]) (hg : g ≤ 1) (x y : G) : Commute x y := by
  have all (x : G) (ha : ∀ i, Commute x (a i)) (hb : ∀ i, Commute x (b i)) (y) : Commute x y :=
    (Subgroup.centralizer {x}).topologicalClosure_minimal le_rfl (Set.isClosed_centralizer _)
      ((Layers.Cusps.topologicalClosure_eq_top h (fun i _ e => e ▸ ha i) (fun i _ e => e ▸ hb i)
        nofun).ge (Subgroup.mem_top y)) x rfl
  interval_cases g
  · exact all x nofun nofun y
  have : Commute (a 0) (b 0) := commutatorElement_eq_one_iff_commute.1 (by
    simpa [surfaceWord, commutatorElement_def] using h.1)
  exact all x (Fin.forall_fin_one.2 (all _ (by simp) (by simpa) x).symm)
    (Fin.forall_fin_one.2 (all _ (by simpa using this.symm) (by simp) x).symm) y

end groups

theorem valuation_sub_lt_one {k F Ω : Type} [Field k] [IsAlgClosed k] [Field F] [Field Ω] [Algebra k F]
    [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [IsFunctionField k F] [Algebra.IsAlgebraic F Ω]
    {w : Forms.Rigidity.Place k Ω} {γ : Gal(Ω/F)} (h : γ • w.ring = w.ring) {x : Ω} (hx : x ∈ w.ring) :
    w.ring.valuation (γ x - x) < 1 := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) x)
  have := IsScalarTower.to₁₃₄ k F F⟮x⟯ Ω
  have := Forms.Rigidity.IsFunctionField.of_finite k F F⟮x⟯
  obtain ⟨c, hc, -⟩ := (w.under F⟮x⟯).existsUnique_value (f := AdjoinSimple.gen F x) hx
  have lt : w.ring.valuation (x - algebraMap k Ω c) < 1 := by
    refine (Layers.Places.valuation_lt_one_iff _ _).2 (or_iff_not_imp_left.2 fun h0 m => ?_)
    have h0' : AdjoinSimple.gen F x - algebraMap k _ c ≠ 0 := fun e => h0 (congrArg Subtype.val e)
    exact ((Valuation.val_lt_one_iff _ h0').1 hc).not_ge ((w.under F⟮x⟯).valuation_le_one_iff.2 m)
  have := (Layers.Places.valuation_smul_lt_one_iff γ w.ring (γ (x - algebraMap k Ω c))).2
    (by rwa [γ.symm_apply_apply])
  rw [h, map_sub, show γ (algebraMap k Ω c) = _ from (γ.restrictScalars k).commutes c] at this
  simpa using w.ring.valuation.map_sub_lt this lt

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (X : Extension K)

structure GeometricCover where
  (F Ω : Type)
  [field : Field F] [fieldΩ : Field Ω] [algebra : Algebra (PadicAlgCl p) F]
  [algebraΩ : Algebra (PadicAlgCl p) Ω] [extension : Algebra F Ω]
  [tower : IsScalarTower (PadicAlgCl p) F Ω] [functionField : IsFunctionField (PadicAlgCl p) F]
  [closure : IsAlgClosure F Ω]
  ρ : Gal(Ω/F) →* X.Δ
  continuous : Continuous ρ
  isOpen : IsOpen (ρ.range : Set X.Δ)
  ker_le : ∀ H : Subgroup Gal(Ω/F), IsClosed (H : Set Gal(Ω/F)) →
    (∀ γ ∈ inertia p F Ω, ρ γ = 1 → γ ∈ H) → ρ.ker ≤ H
  cuspidal : ∀ γ ∈ inertia p F Ω, ρ γ = 1 ∨ (ρ γ : X.E) ∈ X.cuspidal
  lifts : ∀ s : Finset Ω, ∀ U ∈ 𝓝 (1 : X.E), ∀ᶠ σ : Gal(PadicAlgCl p/ℚ_[p]) in 𝓝 1, ∃ ε : Ω ≃+* Ω,
    (∀ c, ε (algebraMap _ Ω c) = algebraMap _ Ω (σ c)) ∧ (∀ y ∈ s, ε y = y) ∧ ∃ e ∈ U,
      ∀ γ γ' : Gal(Ω/F), (∀ x, ε (γ x) = γ' (ε x)) → ρ γ' = MulAut.conjNormal e (ρ γ)

namespace GeometricCover
attribute [instance] field fieldΩ algebra algebraΩ extension tower functionField closure
variable {p X}

instance instCharZeroF (N : GeometricCover p X) : CharZero N.F := Algebra.charZero_of_charZero (PadicAlgCl p) _

open Layers.Constants in
theorem exists_of_model {k : Type} [Field k] [Algebra K k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (M : X.Model k) : ∃ N : GeometricCover p X, N.ρ.range = ⊤ := by
  have := Algebra.charZero_of_charZero ℚ_[p] k
  obtain ⟨t⟩ : Nonempty (k →ₐ[ℚ_[p]] PadicAlgCl p) := ⟨IsAlgClosed.lift⟩
  let := t.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] k (PadicAlgCl p) := .of_algHom t
  have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, .tower_top (K := ℚ_[p]) k⟩
  obtain ⟨θ⟩ : Nonempty (PadicAlgCl p →ₐ[k] M.C.Ω) := ⟨IsAlgClosed.lift⟩
  let := θ.toRingHom.toAlgebra
  have : IsScalarTower k (PadicAlgCl p) M.C.Ω := .of_algHom θ
  have const {x} (hx : IsAlgebraic k x) : ∃ y, θ y = x :=
    hx.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) θ
  let F := compositum M.C (PadicAlgCl p)
  have : IsFunctionField (PadicAlgCl p) F := (Forms.Rigidity.isFunctionField_iff _ _).2
    ⟨essFiniteType_iff.2 (fg_compositum ..), trdeg_compositum ..⟩
  have : IsAlgClosure F M.C.Ω := ⟨inferInstance, isAlgebraic_compositum ..⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) F).injective
  let r : Gal(M.C.Ω/F) →* Gal(M.C.Ω/M.C.F) := Layers.Constants.restrict M.C (PadicAlgCl p)
  have hr : Continuous r := continuous_restrict ..
  have onto : M.C.geometric ≤ r.range := geometric_le_range M.C (PadicAlgCl p)
  have geom (γ) : r γ ∈ M.C.geometric := (M.C.mem_geometric _).2 fun x hx =>
    let ⟨y, e⟩ := const hx; e ▸ (γ.restrictScalars (PadicAlgCl p)).commutes y
  let ρ : Gal(M.C.Ω/F) →* X.Δ := (M.f.comp r).codRestrict _ fun γ => M.map.le ⟨_, geom γ, rfl⟩
  have top : ρ.range = ⊤ := MonoidHom.range_eq_top.2 fun x => by
    obtain ⟨_, hs, e⟩ := M.map.ge x.2
    obtain ⟨γ, rfl⟩ := onto hs
    exact ⟨γ, Subtype.ext e⟩
  have kills {V γ} (hV : V ∈ M.C.places) (hc : V.comap (algebraMap M.C.F _) ∉ M.C.cusps)
      (h : r γ ∈ M.C.inertia V) : ρ γ = 1 := Subtype.ext
    (M.ker.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨V, hV, hc, h⟩))).1
  refine ⟨⟨F, M.C.Ω, ρ, (M.continuous.comp hr).subtype_mk _, top ▸ isOpen_univ,
    fun H hH h γ hγ => ?_, fun γ hγ => ?_, fun s U hU => ?_⟩, top⟩
  · refine (Subgroup.mem_map_iff_mem (f := r) (restrict_injective M.C (PadicAlgCl p))).1 <|
      Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
        (hH.isCompact.image hr).isClosed (M.ker.le ⟨congrArg Subtype.val hγ, geom γ⟩)
    rintro _ ⟨V, hV, hc, hs⟩
    obtain ⟨δ, rfl⟩ := onto (M.C.inertia_subset_geometric hV hs)
    exact ⟨δ, h δ ⟨⟨V, hV.1, fun c => hV.2 _ (Layers.Constants.isAlgebraic_algebraMap ..)⟩,
      M.C.smul_eq_of_mem_inertia hs⟩ (kills hV hc hs), rfl⟩
  · obtain ⟨w, hw⟩ := hγ
    have hV : w.ring ∈ M.C.places :=
      ⟨w.ne_top, fun x hx => let ⟨y, e⟩ := const hx; e ▸ w.algebraMap_mem y⟩
    have mem {γ : Gal(M.C.Ω/F)} (h : γ • w.ring = w.ring) : r γ ∈ M.C.inertia w.ring :=
      fun _ => valuation_sub_lt_one h
    refine or_iff_not_imp_left.2 fun h => ⟨((MulAction.stabilizer _ w.ring).map r).map M.f,
      M.cuspGroups.ge ⟨_, hV, by_contra fun hc => h (kills hV hc (mem hw)), congrArg (M.f '' ·) ?_⟩,
      _, ⟨γ, hw, rfl⟩, rfl⟩
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun _ h => mem h) fun _ hs => ?_
    obtain ⟨δ, rfl⟩ := onto (M.C.inertia_subset_geometric hV hs)
    exact ⟨δ, M.C.smul_eq_of_mem_inertia hs, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π : Gal(M.C.Ω/M.C.F) →* Gal(PadicAlgCl p/ℚ_[p]), ∀ s c, θ (π s c) = s (θ c) :=
    ⟨(AlgEquiv.restrictScalarsHom ℚ_[p]).comp
      ((AlgEquiv.restrictNormalHom (PadicAlgCl p)).comp (AlgEquiv.restrictScalarsHom k)),
      fun s => (s.restrictScalars k).restrictNormal_commutes _⟩
  have fixed (y) := (Layers.Places.isLocallyConstant_apply (F := M.C.F) (Ω := M.C.Ω) y).eventually_eq 1
  have : IsOpenMap π := by
    refine isOpenMap_of_isOpen_range (continuous_of_eventually_fixed _ fun c =>
      (fixed (θ c)).mono fun s h => θ.injective ((hπ s c).trans h))
      (Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_)
    have : FiniteDimensional ℚ_[p] t.fieldRange := t.toLinearMap.finiteDimensional_range
    refine (krullTopology_mem_nhds_one_iff ..).2 ⟨_, this, fun σ hσ => ?_⟩
    exact (M.C.exists_lift θ (.ofRingEquiv (f := σ.toRingEquiv) fun y => hσ ⟨_, y, rfl⟩)).imp
      fun s h => AlgEquiv.ext fun c => θ.injective ((hπ s c).trans (h c).symm)
  refine Eventually.filter_mono (map_one π ▸ this.nhds_le 1) (eventually_map.2 ?_)
  filter_upwards [(eventually_all_finset s).2 fun y _ => fixed y,
    (M.continuous.tendsto' 1 1 (map_one _)).eventually_mem hU] with ε hs hU
  refine ⟨ε.toRingEquiv, fun c => (hπ ε c).symm, hs, _, hU, fun γ γ' h => Subtype.ext ?_⟩
  have : r γ' * ε = ε * r γ := AlgEquiv.ext fun x => (h x).symm
  have : M.f (r γ') * M.f ε = M.f ε * M.f (r γ) := by rw [← map_mul, this, map_mul]
  exact eq_mul_inv_of_mul_eq this

theorem exists_of_hasModelNear [NumberField K] {v : Place K} (h : X.HasModelNear v) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : GeometricCover p X), N.ρ.range = ⊤ := by
  obtain ⟨k, _, _, _, _, _, ⟨M⟩⟩ := h
  obtain ⟨p, _, ι, hι⟩ := Weights.Embedding.exists_of_place v
  obtain ⟨j, -⟩ := Weights.CurvePlace.exists_completion_equiv v ι hι
  let := (((algebraMap _ k).comp j.symm.toRingHom).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : FiniteDimensional ℚ_[p] k := ((RingHom.finite_algebraMap.2 ‹_›).comp j.symm.finite).comp
    (RingHom.finite_algebraMap.2 (Weights.CurvePlace.finiteDimensional_adjoin_range ι))
  exact ⟨p, inferInstance, exists_of_model M⟩

theorem exists_restriction (N : GeometricCover p X) {O : Subgroup X.Δ} (hO : IsOpen (O : Set X.Δ))
    (le : O ≤ N.ρ.range) : ∃ N' : GeometricCover p X, N'.ρ.range = O ∧
      O.relIndex N.ρ.range * (genus (PadicAlgCl p) N.F - 1 : ℤ) < genus (PadicAlgCl p) N'.F := by
  obtain ⟨L, _, _, _, _, _, _, _, _, _, rank, mem⟩ :=
    exists_level (PadicAlgCl p) (O.comap N.ρ) (hO.preimage N.continuous)
  have := Algebra.charZero_of_charZero (PadicAlgCl p) L
  let r : Gal(N.Ω/L) →* Gal(N.Ω/N.F) := AlgEquiv.restrictScalarsHom N.F
  have hr : Continuous r := continuous_of_eventually_fixed _ fun y =>
    (Layers.Places.isLocallyConstant_apply (F := L) y).eventually_eq 1
  have range : (N.ρ.comp r).range = O := by
    rw [MonoidHom.range_comp, ← show O.comap N.ρ = r.range from Subgroup.ext mem,
      Subgroup.map_comap_eq_self le]
  refine ⟨⟨L, N.Ω, N.ρ.comp r, N.continuous.comp hr, range ▸ hO, fun H hH h γ hγ => ?_,
    fun γ => N.cuspidal (r γ), fun s U hU => (N.lifts s U hU).mono fun _ ⟨ε, a, b, e, he, h⟩ =>
      ⟨ε, a, b, e, he, fun γ γ' => h (r γ) (r γ')⟩⟩, range, ?_⟩
  · refine (Subgroup.mem_map_iff_mem (f := r) (AlgEquiv.restrictScalars_injective N.F)).1 <|
      N.ker_le _ (hH.isCompact.image hr).isClosed (fun δ hδ e => ?_) hγ
    obtain ⟨δ, rfl⟩ := (mem δ).1 (by simp [e])
    exact ⟨δ, h δ hδ e, rfl⟩
  obtain ⟨R, hR, e⟩ := Forms.Rigidity.riemannHurwitz (PadicAlgCl p) N.F L
  have : 0 ≤ R.degree := Finset.sum_nonneg fun w _ => by
    have := w.ramificationIndex_pos (IsScalarTower.toAlgHom (PadicAlgCl p) N.F L)
    simp only [hR]
    omega
  rw [rank, Subgroup.index_comap] at e
  change _ < (genus (PadicAlgCl p) L : ℤ)
  linarith

theorem two_le_genus [RiemannExistence] (N : GeometricCover p X) {Y : X.Level} {X' : Extension Y.L}
    (fill : Y.Filling X') (h : X'.IsClosedSurface) (range : N.ρ.range = Y.R.toSubgroup.subgroupOf X.Δ) :
    2 ≤ genus (PadicAlgCl p) N.F := by
  obtain ⟨G, π, a, b, -, hG, ker⟩ := RiemannExistence.exists_presentation (PadicAlgCl p) N.F N.Ω
  let ψ : Gal(N.Ω/N.F) →* Y.R := (X.Δ.subtype.comp N.ρ).codRestrict _ fun γ => range.le ⟨γ, rfl⟩
  have le : π.toMonoidHom.ker ≤ (fill.map.comp ψ).ker := by
    refine ker.trans_le (Subgroup.topologicalClosure_minimal _ (iSup_le fun w γ hγ => ?_)
      (isClosed_singleton.preimage
        (fill.continuous.comp ((continuous_subtype_val.comp N.continuous).subtype_mk _))))
    obtain e | e := N.cuspidal γ ⟨w, hγ⟩
    · simp [show ψ γ = 1 from Subtype.ext (congrArg X.Δ.subtype e)]
    · exact fill.ker.ge (subset_closure (Subgroup.subset_closure e))
  have onto (x : X'.Δ) : ∃ γ, fill.map (ψ γ) = x := by
    obtain ⟨r, e⟩ := fill.surjective x
    obtain ⟨γ, hγ⟩ := range.ge (x := ⟨r, (Y.mem_ker_proj r).1 ((fill.proj_map r).symm.trans (e ▸ x.2))⟩) r.2
    have := congrArg X.Δ.subtype hγ
    exact ⟨γ, by rwa [show ψ γ = r from Subtype.ext this]⟩
  by_contra! hg
  have comm (x y : X'.Δ) : x * y = y * x := by
    obtain ⟨γ, hγ⟩ := onto x
    obtain ⟨δ, hδ⟩ := onto y
    have := (MonoidHom.eq_iff _).2 <| le <| (π.toMonoidHom.eq_iff (x := γ * δ) (y := δ * γ)).1 <| by
      simpa only [map_mul] using (commute_of_genus_le_one hG (by omega) _ _).eq
    exact Subtype.ext (by simpa [hγ, hδ] using this)
  obtain ⟨g, hg, a, b, c, h, -⟩ := h
  obtain ⟨f, ⟨-, ha, -⟩, -⟩ := h.2 (Equiv.Perm (Fin 3))
    (fun i => if i.1 = 0 then Equiv.swap 0 1 else Equiv.swap 1 2) 1 1 (by simp [surfaceWord])
  have := congrArg f (comm (a ⟨0, by omega⟩) (a ⟨1, hg⟩))
  simp only [map_mul, show ∀ i, f (a i) = _ from congrFun ha, one_ne_zero, ↓reduceIte] at this
  exact absurd this (by decide)

end GeometricCover
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic

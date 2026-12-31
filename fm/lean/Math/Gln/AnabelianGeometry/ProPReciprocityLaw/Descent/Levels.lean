import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Steps
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Unramified
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Profinite

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology Forms.Rigidity
open scoped Pointwise

namespace Descent.Levels

theorem eventually_globalGalois {k : Type} [Field k] {q : (k ≃+* k) → Prop} :
    (∀ᶠ σ in globalGalois k, q σ) ↔ ∃ s : Finset k, ∀ σ : k ≃+* k, (∀ c ∈ s, σ c = c) → q σ := by
  rw [globalGalois, (hasBasis_iInf_principal_finite _).eventually_iff]
  exact ⟨fun ⟨s, hs, h⟩ => ⟨hs.toFinset, by simpa using h⟩,
    fun ⟨s, h⟩ => ⟨s, s.finite_toSet, by simpa using h⟩⟩

variable {G : Type} [Group G]

theorem mem_iff_apply_mem {V : Subgroup G} {α : G → G} (h : ∀ γ, γ⁻¹ * α γ ∈ V) (γ : G) :
    γ ∈ V ↔ α γ ∈ V := by
  simpa using (mul_mem_cancel_right (y := γ) (h γ)).symm

theorem coe_restrictAut {V : Subgroup G} {α : MulAut G} (h : ∀ γ, γ ∈ V ↔ α γ ∈ V) (γ : V) :
    (restrictAut V α γ : G) = α γ := by
  rw [restrictAut, dite_eq_left h]
  rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem compactSpace_openSubgroup (V : OpenSubgroup G) : CompactSpace V.toSubgroup :=
  isCompact_iff_compactSpace.1 V.isClosed.isCompact

theorem isProPGroup_subgroup [TotallyDisconnectedSpace G] {p : ℕ} (hG : IsProPGroup p G)
    (V : Subgroup G) : IsProPGroup p V := fun M => QuotientGroup.forall_mk.2 fun γ => by
  obtain ⟨U, hU, e⟩ := isOpen_induced_iff.1 M.isOpen
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU (e.ge M.one_mem)
  exact (hG N γ.1).imp fun n hn => (QuotientGroup.eq_one_iff (γ ^ p ^ n)).2 <|
    e.le (hN ((QuotientGroup.eq_one_iff (γ.1 ^ p ^ n)).1 hn))

variable (F : Type) {E : Type} [Field F] [Field E] [Algebra F E] [MulSemiringAction G E]
  [IsGaloisGroup G F E] (h : ∀ y : E, IsOpen (MulAction.stabilizer G y : Set G))
include h

theorem finite_orbit (y : E) : (MulAction.orbit G y).Finite :=
  have := Subgroup.quotient_finite_of_isOpen _ (h y)
  Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G y).symm

theorem isGalois : IsGalois F E := by
  suffices ∀ y : E, IsSeparable F y ∧ ((minpoly F y).map (algebraMap F E)).Splits from
    isGalois_iff.2 ⟨⟨fun y => (this y).1⟩, normal_iff.2 fun y => ⟨(this y).1.isIntegral, (this y).2⟩⟩
  intro y
  have := (finite_orbit h y).fintype
  let f : Polynomial E := ∏ z : MulAction.orbit G y, (.X - .C z.1)
  have hf (γ : G) : γ • f = f := Finset.smul_prod'.trans <|
    Fintype.prod_equiv (MulAction.toPerm γ) _ _ fun z => by simp [smul_sub]
  have hm : f.Monic := Polynomial.monic_prod_X_sub_C _ _
  obtain ⟨f₀, h₀⟩ := (Polynomial.mem_lifts f).1 <| (Polynomial.lifts_iff_coeff_lifts f).2 fun n =>
    Algebra.IsInvariant.isInvariant (A := F) (G := G) _ fun γ => by rw [← Polynomial.coeff_smul, hf]
  have dvd : (minpoly F y).map (algebraMap F E) ∣ f := h₀ ▸ Polynomial.map_dvd _ (minpoly.dvd _ _ <| by
    rw [← Polynomial.eval_map_algebraMap, h₀, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨y, MulAction.mem_orbit_self y⟩) (by simp))
  exact ⟨(Polynomial.separable_map _).1 <|
    .of_dvd (Polynomial.separable_prod_X_sub_C_iff.2 Subtype.val_injective) dvd,
    .of_dvd (g := f) (.prod fun _ _ => .X_sub_C _) hm.ne_zero dvd⟩

theorem fixingSubgroup_fixedPoints {U : Subgroup G} (hU : IsClosed (U : Set G)) :
    (FixedPoints.intermediateField U : IntermediateField F E).fixingSubgroup =
      U.map (MulSemiringAction.toAlgAut G F E) := by
  have := isGalois F h
  have h := continuous_of_isOpen_stabilizer (MulSemiringAction.toAlgAut G F E) h
  refine .trans ?_ (InfiniteGalois.fixingSubgroup_fixedField ⟨U.map _, h.isClosedMap _ hU⟩)
  congr 1
  ext y
  simp

theorem toAlgAut_bijective : Function.Bijective (MulSemiringAction.toAlgAut G F E) := by
  have := IsGaloisGroup.faithful (G := G) (B := E) F
  refine ⟨MulSemiringAction.toAlgEquiv_injective F E, ?_⟩
  rw [← MonoidHom.range_eq_top, MonoidHom.range_eq_map, ← fixingSubgroup_fixedPoints F h isClosed_univ,
    IsGaloisGroup.fixedPoints_top, IntermediateField.fixingSubgroup_bot]

def galoisEquiv : G ≃ₜ* Gal(E/F) :=
  let ψ := MulEquiv.ofBijective _ (toAlgAut_bijective F h)
  have hψ : Continuous ψ.toEquiv := continuous_of_isOpen_stabilizer ψ.toMonoidHom h
  ⟨ψ, hψ, have := isGalois F h; hψ.continuous_symm_of_equiv_compact_to_t2⟩

@[simp] theorem galoisEquiv_apply (γ : G) (y : E) : galoisEquiv F h γ y = γ • y := rfl

@[simp] theorem galoisEquiv_symm_smul (σ : Gal(E/F)) (y : E) : (galoisEquiv F h).symm σ • y = σ y :=
  DFunLike.congr_fun ((galoisEquiv F h).apply_symm_apply σ) y

end Descent.Levels

open Descent

variable {p : ℕ} {k k' P P' : Type} [Field k] [Field k'] [Group P] [TopologicalSpace P] [Group P']
  [TopologicalSpace P']

namespace UniversalCover
variable (X : UniversalCover p k P) (Y : UniversalCover p k' P')

abbrev F : IntermediateField k X.E := X.level ⊤

theorem mem_level {U : Subgroup P} {y : X.E} : y ∈ X.level U ↔ ∀ γ ∈ U, γ • y = y := by
  simp [level]

theorem mem_level_top {y : X.E} : y ∈ X.level ⊤ ↔ ∀ γ : P, γ • y = y := by simp [mem_level]

theorem level_antitone : Antitone X.level := fun _ _ h _ hy =>
  X.mem_level.2 fun γ hγ => X.mem_level.1 hy γ (h hγ)

theorem smul_mem_level {N : Subgroup P} [hN : N.Normal] (γ : P) {y : X.E} (hy : y ∈ X.level N) :
    γ • y ∈ X.level N := X.mem_level.2 fun δ hδ => by
  simpa [mul_smul, inv_smul_eq_iff] using X.mem_level.1 hy _ (hN.conj_mem' δ hδ γ)

theorem fg_level_top : (X.level ⊤).FG := by
  convert X.fg using 1
  ext y
  simp [mem_level]

instance charZero [CharZero k] : CharZero X.E := Algebra.charZero_of_charZero k X.E

instance nonempty_place : Nonempty (Place k X.E) :=
  have ⟨_, h⟩ := (trdeg_ne_zero_iff.1 (X.trdeg ▸ one_ne_zero)).transcendental
  (Place.exists_notMem h).nonempty

instance faithfulSMul : FaithfulSMul P X.E := faithfulSMul_iff.2 fun γ h =>
  have ⟨w⟩ := X.nonempty_place
  X.unramified w.ring w.ne_top w.algebraMap_mem γ (by simp [smul_valuationSubring_eq_iff, h])

instance isGaloisGroup : IsGaloisGroup P X.F X.E where
  faithful := inferInstance
  commutes := ⟨fun γ c y => by simp [Algebra.smul_def, X.mem_level_top.1 c.2]⟩
  isInvariant := ⟨fun y h => ⟨⟨y, X.mem_level_top.2 h⟩, rfl⟩⟩

instance isGaloisGroup_level (U : Subgroup P) : IsGaloisGroup U (X.level U) X.E where
  faithful := inferInstance
  commutes := ⟨fun γ c y => by simp [Algebra.smul_def, show γ • c.1 = c from c.2 γ]⟩
  isInvariant := ⟨fun y h => ⟨⟨y, h⟩, rfl⟩⟩

def cover (U : Subgroup P) : IntermediateField X.F X.E := FixedPoints.intermediateField U

theorem mem_cover {U : Subgroup P} {y : X.E} : y ∈ X.cover U ↔ ∀ γ ∈ U, γ • y = y := X.mem_level

def levelEquiv (U : Subgroup P) : X.level U ≃ₐ[k] X.cover U := .refl

@[simp] theorem coe_levelEquiv (U : Subgroup P) (y : X.level U) : (X.levelEquiv U y : X.E) = y := rfl

variable [IsTopologicalGroup P] [CompactSpace P] [IsTopologicalGroup P'] [CompactSpace P']

theorem finite_orbit (y : X.E) : (MulAction.orbit P y).Finite := Levels.finite_orbit X.isOpen y

instance isGalois (U : Subgroup P) : IsGalois (X.level U) X.E :=
  have := Levels.isGalois X.F X.isOpen
  IsGalois.tower_top_of_isGalois X.F (X.cover U) X.E

abbrev galoisEquiv : P ≃ₜ* Gal(X.E/X.F) := Levels.galoisEquiv X.F X.isOpen

theorem fixingSubgroup_cover {U : Subgroup P} (hU : IsClosed (U : Set P)) :
    (X.cover U).fixingSubgroup = U.map (MulSemiringAction.toAlgAut P X.F X.E) :=
  Levels.fixingSubgroup_fixedPoints X.F X.isOpen hU

theorem mem_of_smul_eq {U : Subgroup P} (hU : IsClosed (U : Set P)) {γ : P}
    (h : ∀ y ∈ X.level U, γ • y = y) : γ ∈ U :=
  (Subgroup.mem_map_iff_mem (Levels.toAlgAut_bijective X.F X.isOpen).1).1 <|
    (X.fixingSubgroup_cover hU).le fun y => h y y.2

theorem level_fixingSubgroup {L : IntermediateField k X.E} (hL : X.F ≤ L) :
    X.level (fixingSubgroup P (L : Set X.E)) = L := by
  refine le_antisymm (fun y hy => ?_) fun y hy γ => γ.2 ⟨y, hy⟩
  refine (InfiniteGalois.fixedField_fixingSubgroup (.extendScalars hL)).le fun ⟨σ, hσ⟩ => ?_
  obtain ⟨γ, rfl⟩ := X.galoisEquiv.surjective σ
  exact hy ⟨γ, hσ⟩

theorem exists_smul_eq (ε : X.E ≃+* X.E) (h : ∀ y ∈ X.F, ε y = y) : ∃ γ : P, ∀ y, γ • y = ε y :=
  (X.galoisEquiv.surjective (.ofRingEquiv (f := ε) fun y => h y y.2)).imp fun _ => AlgEquiv.congr_fun

theorem exists_smul_eq_algHom {L : IntermediateField X.F X.E} (φ : L →ₐ[X.F] X.E) :
    ∃ γ : P, ∀ y : L, γ • y.1 = φ y := by
  obtain ⟨γ, h⟩ := X.galoisEquiv.surjective
    (.ofBijective _ (Algebra.IsAlgebraic.algHom_bijective (φ.liftNormal X.E)))
  exact ⟨γ, fun y => (AlgEquiv.congr_fun h y.1).trans (φ.liftNormal_commutes X.E y)⟩

theorem finrank_cover (V : OpenSubgroup P) : Module.finrank X.F (X.cover V.toSubgroup) = V.index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, X.fixingSubgroup_cover V.isClosed,
    Subgroup.index_map_of_bijective (Levels.toAlgAut_bijective X.F X.isOpen)]

instance finiteDimensional_cover (V : OpenSubgroup P) : FiniteDimensional X.F (X.cover V.toSubgroup) :=
  .of_finrank_pos <| X.finrank_cover V ▸ Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

instance isGalois_cover (N : OpenNormalSubgroup P) : IsGalois X.F (X.cover N.toSubgroup) := by
  rw [← InfiniteGalois.normal_iff_isGalois, X.fixingSubgroup_cover N.isClosed]
  exact N.isNormal'.map _ (Levels.toAlgAut_bijective X.F X.isOpen).2

def deck (N : OpenNormalSubgroup P) : P →* Gal(X.cover N.toSubgroup/X.F) :=
  (AlgEquiv.restrictNormalHom _).comp (MulSemiringAction.toAlgAut P X.F X.E)

@[simp] theorem coe_deck (N : OpenNormalSubgroup P) (γ : P) (y : X.cover N.toSubgroup) :
    (X.deck N γ y : X.E) = γ • y.1 := AlgEquiv.restrictNormalHom_apply _ _ y

theorem deck_surjective (N : OpenNormalSubgroup P) : Function.Surjective (X.deck N) :=
  (AlgEquiv.restrictNormalHom_surjective X.E).comp X.galoisEquiv.surjective

theorem ker_deck (N : OpenNormalSubgroup P) : (X.deck N).ker = N.toSubgroup := by
  rw [deck, ← MonoidHom.comap_ker, IntermediateField.restrictNormalHom_ker,
    X.fixingSubgroup_cover N.isClosed,
    Subgroup.comap_map_eq_self_of_injective (Levels.toAlgAut_bijective X.F X.isOpen).1]

instance isFunctionField : IsFunctionField k X.F := by
  refine (isFunctionField_iff k X.F).2 ⟨IntermediateField.essFiniteType_iff.2 X.fg_level_top, ?_⟩
  rw [← X.trdeg, ← trdeg_add_eq k X.F (A := X.E), trdeg_eq_zero (R := X.F), add_zero]

instance isFunctionField_cover (V : OpenSubgroup P) : IsFunctionField k (X.cover V.toSubgroup) :=
  .of_finite k X.F _

instance isFunctionField_level (V : OpenSubgroup P) : IsFunctionField k (X.level V.toSubgroup) :=
  X.isFunctionField_cover V

theorem fg_level (V : OpenSubgroup P) : (X.level V.toSubgroup).FG :=
  IntermediateField.essFiniteType_iff.1 ((isFunctionField_iff k _).1 inferInstance).1

theorem exists_subset_level [TotallyDisconnectedSpace P] (s : Finset X.E) :
    ∃ N : OpenNormalSubgroup P, ∀ y ∈ s, y ∈ X.level N.toSubgroup := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_biInter_finset (s := s) fun y _ => X.isOpen y) (by simp)
  exact ⟨N, fun y hy => X.mem_level.2 fun γ hγ => Set.mem_iInter₂.1 (hN hγ) y hy⟩

theorem exists_mem_level [TotallyDisconnectedSpace P] (y : X.E) :
    ∃ N : OpenNormalSubgroup P, y ∈ X.level N.toSubgroup := by simpa using X.exists_subset_level {y}

theorem exists_stabilizer_eq (V : OpenSubgroup P) : ∃ y : X.E, ∀ γ : P, γ • y = y ↔ γ ∈ V := by
  let b := Field.powerBasisOfFiniteOfSeparable X.F (X.cover V.toSubgroup)
  refine ⟨b.gen, fun γ => ⟨fun h => X.mem_of_smul_eq V.isClosed fun y hy => ?_, X.mem_cover.1 b.gen.2 γ⟩⟩
  exact DFunLike.congr_fun (b.algHom_ext (g := IntermediateField.val _)
    (f := (MulSemiringAction.toAlgHom X.F X.E γ).comp (IntermediateField.val _)) h) ⟨y, hy⟩

omit [CompactSpace P] in
theorem continuous_of_equivariant (ε : X.E ≃+* Y.E) (α : P →* P')
    (h : ∀ γ y, ε (γ • y) = α γ • ε y) : Continuous α :=
  Y.galoisEquiv.toHomeomorph.comp_continuous_iff.1 <|
    continuous_of_isOpen_stabilizer ((MulSemiringAction.toAlgAut P' Y.F Y.E).comp α) <|
      ε.surjective.forall.2 fun y => by
        convert X.isOpen y using 1
        ext γ
        simp [← h]

theorem exists_equivariant (ε : X.E ≃+* Y.E) (h : ∀ y, ε y ∈ Y.F ↔ y ∈ X.F) :
    ∃ α : P ≃ₜ* P', ∀ (γ : P) y, ε (γ • y) = α γ • ε y := by
  choose a ha using fun γ : P => Y.exists_smul_eq
    (ε.symm.trans ((MulSemiringAction.toRingEquiv P X.E γ).trans ε))
    (ε.surjective.forall.2 fun y hy => by simp [X.mem_level_top.1 ((h y).1 hy)])
  choose b hb using fun γ : P' => X.exists_smul_eq
    (ε.trans ((MulSemiringAction.toRingEquiv P' Y.E γ).trans ε.symm))
    fun y hy => by simp [Y.mem_level_top.1 ((h y).2 hy)]
  let α : P ≃* P' :=
    { toFun := a
      invFun := b
      left_inv γ := eq_of_smul_eq_smul fun y : X.E => by simp [ha, hb]
      right_inv γ := eq_of_smul_eq_smul fun y : Y.E => by simp [ha, hb]
      map_mul' γ δ := eq_of_smul_eq_smul fun y : Y.E => by simp [ha, mul_smul] }
  have hα (γ y) : ε (γ • y) = a γ • ε y := by simp [ha]
  have hβ (γ y) : ε.symm (γ • y) = b γ • ε.symm y := by simp [hb]
  exact ⟨⟨α, X.continuous_of_equivariant Y ε α.toMonoidHom hα,
    Y.continuous_of_equivariant X ε.symm α.symm.toMonoidHom hβ⟩, hα⟩

theorem isUnramifiedCover (F : Type) [Field F] [Algebra F X.E] [IsGaloisGroup P F X.E] :
    IsUnramifiedCover k F X.E :=
  killsInertia_of_mulEquiv (Levels.galoisEquiv F X.isOpen).toMulEquiv (fun _ _ => rfl) fun w γ h => by
    simp [X.unramified w.ring w.ne_top w.algebraMap_mem γ h]

theorem ramificationIndex_cover [IsAlgClosed k] (V : OpenSubgroup P)
    (w : Place k (X.cover V.toSubgroup)) : w.ramificationIndex (IsScalarTower.toAlgHom k X.F _) = 1 :=
  (X.isUnramifiedCover X.F).ramificationIndex_eq_one _ w

theorem ramificationIndex_level [IsAlgClosed k] {U V : OpenSubgroup P}
    (h : X.level U.toSubgroup ≤ X.level V.toSubgroup) (w : Place k (X.level V.toSubgroup)) :
    w.ramificationIndex (IntermediateField.inclusion h) = 1 := by
  let i (U : Subgroup P) : X.F →ₐ[k] X.level U := IntermediateField.inclusion (X.level_antitone le_top)
  obtain ⟨t, ht⟩ := (w.comap (i _)).exists_ord_eq_one
  have := (w.ord_map (IntermediateField.inclusion h) (i _ t)).symm.trans (w.ord_map (i _) t)
  rw [ht, show w.ramificationIndex (i _) = 1 from X.ramificationIndex_cover V w] at this
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) this

theorem exists_smul_place_eq (V : OpenSubgroup P) {w w' : Place k X.E}
    (h : ∀ y ∈ X.level V.toSubgroup, y ∈ w.ring ↔ y ∈ w'.ring) : ∃ γ ∈ V, γ • w.ring = w'.ring := by
  obtain ⟨σ, hσ⟩ := Place.exists_algEquiv_smul_eq (F := X.level V.toSubgroup) fun y => h y y.2
  obtain ⟨γ, hγ⟩ := X.exists_smul_eq σ.toRingEquiv fun y hy => σ.commutes ⟨y, X.level_antitone le_top hy⟩
  exact ⟨γ, X.mem_of_smul_eq V.isClosed fun y hy => (hγ y).trans (σ.commutes ⟨y, hy⟩),
    by simpa [smul_valuationSubring_eq_iff, hγ] using hσ⟩

def restrict (V : OpenSubgroup P) : UniversalCover p k V.toSubgroup where
  E := X.E
  isOpen y := (X.isOpen y).preimage continuous_subtype_val
  trdeg := X.trdeg
  fg := X.fg_level V
  unramified W hW hc γ h := Subtype.ext (X.unramified W hW hc γ h)
  exists_root := X.exists_root

def restrictEquiv (V : OpenSubgroup P) : (X.restrict V).E ≃ₐ[k] X.E := .refl

@[simp] theorem restrictEquiv_smul (V : OpenSubgroup P) (γ : V.toSubgroup) (y : (X.restrict V).E) :
    X.restrictEquiv V (γ • y) = γ.1 • X.restrictEquiv V y := rfl

theorem level_restrict (V : OpenSubgroup P) (U : Subgroup V.toSubgroup) :
    (X.restrict V).level U = X.level (U.map V.toSubgroup.subtype) :=
  SetLike.ext fun _ => (mem_level _).trans <| .symm <| X.mem_level.trans Set.forall_mem_image

theorem level_restrict_top (V : OpenSubgroup P) : (X.restrict V).level ⊤ = X.level V.toSubgroup :=
  SetLike.ext fun _ => mem_level_top _

end UniversalCover

namespace Curve
variable (X : Curve p k P) {σ τ : k ≃+* k}

theorem mem_galois : σ ∈ X.galois ↔ ∀ c ∈ X.constants, σ c = c := mem_fixingSubgroup_iff _

theorem eventually_mem_galois : ∀ᶠ σ in globalGalois k, σ ∈ X.galois :=
  Levels.eventually_globalGalois.2 ⟨_, fun _ => X.mem_galois.2⟩

theorem aut_mul (hσ : σ ∈ X.galois) (hτ : τ ∈ X.galois) : X.aut (σ * τ) = X.aut σ * X.aut τ :=
  MulEquiv.ext fun γ => eq_of_smul_eq_smul (α := X.E) <| (X.lift (σ * τ)).surjective.forall.2 fun y => by
    rw [← X.lift_smul, X.lift_mul σ hσ τ hτ]
    simp [X.lift_smul]

@[simps!] def liftHom : X.galois →* X.E ≃+* X.E := .mk' (X.lift ·) fun σ τ => X.lift_mul σ σ.2 τ τ.2

@[simps!] def autHom : X.galois →* MulAut P := .mk' (X.aut ·) fun σ τ => X.aut_mul σ.2 τ.2

@[simp] theorem lift_one : X.lift 1 = 1 := X.liftHom.map_one

@[simp] theorem aut_one : X.aut 1 = 1 := X.autHom.map_one

theorem lift_inv (hσ : σ ∈ X.galois) : X.lift σ⁻¹ = (X.lift σ)⁻¹ := X.liftHom.map_inv ⟨σ, hσ⟩

theorem aut_inv (hσ : σ ∈ X.galois) : X.aut σ⁻¹ = (X.aut σ)⁻¹ := X.autHom.map_inv ⟨σ, hσ⟩

variable [IsTopologicalGroup P] [CompactSpace P] (V : OpenSubgroup P)

theorem eventually_inv_mul_aut_mem : ∀ᶠ σ in globalGalois k, ∀ γ, γ⁻¹ * X.aut σ γ ∈ V := by
  obtain ⟨y, hy⟩ := X.exists_stabilizer_eq V
  filter_upwards [(X.finite_orbit y).eventually_all.2 fun z _ => X.eventually_lift_eq z] with σ h γ
  rw [← hy, mul_smul, inv_smul_eq_iff, ← h (γ • y) (by simp), X.lift_smul, h y (by simp)]

theorem eventually_mem_iff_aut_mem :
    ∀ᶠ σ in globalGalois k, ∀ γ, γ ∈ V.toSubgroup ↔ X.aut σ γ ∈ V.toSubgroup :=
  (X.eventually_inv_mul_aut_mem V).mono fun _ => Levels.mem_iff_apply_mem

theorem exists_constants : ∃ s : Finset k, ∀ σ ∈ fixingSubgroup (k ≃+* k) (s : Set k),
    σ ∈ X.galois ∧ ∀ γ, γ ∈ V.toSubgroup ↔ X.aut σ γ ∈ V.toSubgroup :=
  (Levels.eventually_globalGalois.1 (X.eventually_mem_galois.and (X.eventually_mem_iff_aut_mem V))).imp
    fun _ h σ hσ => h σ fun c hc => hσ ⟨c, hc⟩

open Classical in
def restrictLift (σ : k ≃+* k) : X.E ≃+* X.E :=
  if ∀ γ, γ ∈ V.toSubgroup ↔ X.aut σ γ ∈ V.toSubgroup then X.lift σ else 1

def restrict : Curve p k V.toSubgroup :=
  have spec := (X.exists_constants V).choose_spec
  have eq (σ hσ) : X.restrictLift V σ = X.lift σ := ite_eq_left (spec σ hσ).2
  { toUniversalCover := X.toUniversalCover.restrict V
    constants := (X.exists_constants V).choose
    point := X.point
    point_ne_top := X.point_ne_top
    algebraMap_mem_point := X.algebraMap_mem_point
    lift := X.restrictLift V
    aut := restrictAut V.toSubgroup ∘ X.aut
    continuous_aut σ := by
      rw [Function.comp_apply, restrictAut]
      split
      exacts [((X.continuous_aut σ).comp continuous_subtype_val).subtype_mk _, continuous_id]
    lift_smul := fun σ γ (y : X.E) => by
      change X.restrictLift V σ (γ.1 • y) = (restrictAut _ (X.aut σ) γ).1 • X.restrictLift V σ y
      rw [restrictLift, restrictAut]
      split
      exacts [X.lift_smul σ γ y, rfl]
    lift_mem_point := fun σ (y : X.E) => by
      change X.restrictLift V σ y ∈ X.point ↔ _
      rw [restrictLift]
      split
      exacts [X.lift_mem_point σ y, .rfl]
    lift_algebraMap σ hσ c := (RingEquiv.congr_fun (eq σ hσ) _).trans (X.lift_algebraMap σ (spec σ hσ).1 c)
    lift_mul σ hσ τ hτ := by
      change X.restrictLift V (σ * τ) = X.restrictLift V σ * X.restrictLift V τ
      rw [eq σ hσ, eq τ hτ, eq _ (mul_mem hσ hτ), X.lift_mul σ (spec σ hσ).1 τ (spec τ hτ).1]
    eventually_lift_eq := fun y : X.E => by
      filter_upwards [X.eventually_lift_eq y, X.eventually_mem_iff_aut_mem V] with σ hy h
      exact (RingEquiv.congr_fun (show X.restrictLift V σ = _ from ite_eq_left h) y).trans hy }

theorem restrict_toUniversalCover : (X.restrict V).toUniversalCover = X.toUniversalCover.restrict V := rfl

@[simp] theorem restrict_aut : (X.restrict V).aut = restrictAut V.toSubgroup ∘ X.aut := rfl

theorem restrict_galois_le : (X.restrict V).galois ≤ X.galois := fun σ h =>
  ((X.exists_constants V).choose_spec σ h).1

variable {V}

theorem mem_iff_aut_mem (h : σ ∈ (X.restrict V).galois) (γ : P) :
    γ ∈ V.toSubgroup ↔ X.aut σ γ ∈ V.toSubgroup := ((X.exists_constants V).choose_spec σ h).2 γ

theorem restrict_lift (h : σ ∈ (X.restrict V).galois) : (X.restrict V).lift σ = X.lift σ :=
  show X.restrictLift V σ = _ from ite_eq_left (X.mem_iff_aut_mem h)

theorem coe_restrict_aut (h : σ ∈ (X.restrict V).galois) (γ : V.toSubgroup) :
    ((X.restrict V).aut σ γ : P) = X.aut σ γ := Levels.coe_restrictAut (X.mem_iff_aut_mem h) γ

end Curve
end MainClauses.AnabelianReciprocity.ProP

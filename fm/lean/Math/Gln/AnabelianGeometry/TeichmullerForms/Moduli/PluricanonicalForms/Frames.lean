import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Points.UnionOfGoodReductions
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.PluricanonicalForms.ConstantReduction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
open Rigidity Points

variable {g k : ℕ} {P : ProfiniteGrp.{0}}

section ratio
variable {C C' : Curve g} {q q' q'' : C.Frame} {d d' : Qbar}

def FrameRatio (q q' : C.Frame) (d : Qbar) : Prop := ∃ m : Matrix _ _ Qbar, m.det = d ∧
  ∀ i, differential (.id Qbar) 2 (q'.u i) q'.x = ∑ j, m i j • differential _ 2 (q.u j) q.x

theorem exists_frameRatio (q q' : C.Frame) : ∃ d, FrameRatio q q' d :=
  let ⟨m, _, h⟩ := q.exists_matrix q'; ⟨_, m, rfl, h⟩

namespace FrameRatio
variable (h : FrameRatio q q' d)
include h

theorem unique (h' : FrameRatio q q' d') : d = d' := by
  obtain ⟨m, rfl, h⟩ := h
  obtain ⟨m', rfl, h'⟩ := h'
  exact congrArg _ (Matrix.ext fun i => q.independent.eq_coords_of_eq ((h i).symm.trans (h' i)))

theorem ne_zero : d ≠ 0 := let ⟨m, h0, h'⟩ := q.exists_matrix q'; (h.unique ⟨m, rfl, h'⟩).trans_ne h0

theorem trans (h' : FrameRatio q' q'' d') : FrameRatio q q'' (d * d') := by
  obtain ⟨m, rfl, h⟩ := h
  obtain ⟨m', rfl, h'⟩ := h'
  refine ⟨m' * m, by rw [Matrix.det_mul, mul_comm], fun i => ?_⟩
  simp only [h', h, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

theorem map (e : C.F ≃ₐ[Qbar] C'.F) : FrameRatio (q.map e.toRingEquiv) (q'.map e.toRingEquiv) d :=
  h.imp fun m h => ⟨h.1, fun i => by
    have he (c : Qbar) : e.toRingEquiv (algebraMap _ _ c) = algebraMap _ _ (RingEquiv.refl _ c) := e.commutes c
    simpa only [map_sum, LinearMap.map_smulₛₗ, Transport.map_differential] using! congrArg (Transport.map he) (h.2 i)⟩

end FrameRatio

theorem FrameRatio.apply_eq {X : MarkedCurve g P} {q q' : X.Frame} (h : FrameRatio q q' d) {φ : Rule g P}
    (hφ : HasWeight k φ) : φ X q = d ^ k * φ X q' := let ⟨m, e, h⟩ := h; e ▸ hφ X q q' m h

variable {L F F₀ : Type} [Field L] [IsAlgClosed L] [CharZero L] [Algebra Qbar L] [Field F] [Algebra L F]
  [IsFunctionField L F] [Field F₀] [Algebra Qbar F₀] [IsFunctionField Qbar F₀] {w : Transfer.Point L}
  {r : ConstantReduction w F F₀} {κ : C.F →ₐ[Qbar] F₀} {x x' : F} {u u' : Fin (3 * g - 3) → F}

variable (r κ x u q) in
def ConstantReduction.MapsFrame : Prop := r.Maps x (κ q.x) ∧ ∀ i, r.Maps (u i) (κ (q.u i))

theorem ConstantReduction.MapsFrame.maps (h : r.MapsFrame q κ x u) (hg : 2 ≤ g) (h' : r.MapsFrame q' κ x' u') (i) :
    r.Maps (u' i * derivative L x x' ^ 2) (κ (q'.u i * derivative Qbar q.x q'.x ^ 2)) := by
  rw [map_mul, map_pow, map_derivative]
  exact (h'.2 i).mul ((h'.1.derivative h.1 (mt (isAlgebraic_algHom_iff κ κ.injective).1 (q.transcendental hg))).pow 2)

theorem ConstantReduction.MapsFrame.frameRatio (h : r.MapsFrame q κ x u) (hg : 2 ≤ g) (h' : r.MapsFrame q' κ x' u')
    {J : Matrix _ _ L} (hJ : ∀ i, u' i * derivative L x x' ^ 2 = ∑ j, J i j • u j) : FrameRatio q q' (w J.det) := by
  have hm (i) := hJ i ▸ h.maps hg h' i
  have hw (i j) : J i j ∈ w.ring := mem_of_sum_mem h.2
    (q.linearIndependent.map' κ.toLinearMap (LinearMap.ker_eq_bot.2 κ.injective)) (hm i).mem j
  let J' : Matrix _ _ w.subalgebra := .of fun i j => ⟨J i j, hw i j⟩
  refine ⟨J.map w, ((w.eval _ le_rfl).map_det J').symm.trans (congrArg w (w.subalgebra.val.map_det J')),
    fun i => (q.differential_eq_sum_iff hg _ _ _).2 (κ.injective ((hm i).unique ?_))⟩
  simpa using r.maps_sum fun j (_ : j ∈ Finset.univ) => (h.2 j).smul (hw i j)

end ratio

theorem exists_algEquiv_restrict {F E F' E' : Type} [Field F] [Field E] [Field F'] [Field E'] [Algebra Qbar F]
    [Algebra Qbar E] [Algebra Qbar F'] [Algebra Qbar E'] (φ : F →ₐ[Qbar] E) (ψ : F' →ₐ[Qbar] E') (ε : E ≃ₐ[Qbar] E')
    (h : ∀ y, y ∈ φ.range ↔ ε y ∈ ψ.range) : ∃ e : F ≃ₐ[Qbar] F', ∀ f, ψ (e f) = ε (φ f) := by
  have : (ε.toAlgHom.comp φ).range = ψ.range := SetLike.ext <| ε.surjective.forall.2 fun y => by rw [← h]; simp
  exact ⟨(AlgEquiv.ofInjectiveField _).trans ((Subalgebra.equivOfEq _ _ this).trans (AlgEquiv.ofInjectiveField ψ).symm),
    fun f => congrArg Subtype.val ((AlgEquiv.ofInjectiveField ψ).apply_symm_apply _)⟩

variable (N : OpenNormalSubgroup P) {N' : OpenNormalSubgroup P} (X Y : MarkedCurve g P)

def toLevel : X.F →ₐ[Qbar] (X.toProCurve.level N).F := (exists_algHom_level X N).choose

theorem inclusion_toLevel (f : X.F) : X.toProCurve.inclusion N (toLevel N X f) = algebraMap X.F X.E f :=
  (exists_algHom_level X N).choose_spec.1 f

theorem mem_range_toLevel (y) : y ∈ (toLevel N X).range ↔ ∀ γ : Deck N, γ • y = y :=
  (exists_algHom_level X N).choose_spec.2 y

def KeepsLevel (e : X.F ≃ₐ[Qbar] Y.F) : Prop := ∃ ε : (X.toProCurve.level N).F ≃ₐ[Qbar] (Y.toProCurve.level N).F,
  (∀ (γ : Deck N) f, ε (γ • f) = γ • ε f) ∧ ∀ f, toLevel N Y (e f) = ε (toLevel N X f)

variable {N X Y} {e : X.F ≃ₐ[Qbar] Y.F}

theorem KeepsLevel.mapsTo (h : KeepsLevel N X Y e) : (X.toProCurve.level N).MapsTo (.id _) (Y.toProCurve.level N) :=
  GaloisCurve.mapsTo_id_iff.2 (h.imp fun _ => And.left)

theorem KeepsLevel.mono (h : KeepsLevel N' X Y e) (hN : N' ≤ N) : KeepsLevel N X Y e := by
  obtain ⟨ε, hε, he⟩ := h
  choose φ h₁ h₂ h₃ using fun X : MarkedCurve g P => X.toProCurve.exists_transition hN
  have h₄ (X f) : φ X (toLevel N X f) = toLevel N' X f := (X.toProCurve.inclusion N').injective <|
    (h₁ X _).trans ((inclusion_toLevel _ _ _).trans (inclusion_toLevel _ _ _).symm)
  obtain ⟨ε', h⟩ := exists_algEquiv_restrict (φ X) (φ Y) ε fun y => by simp only [h₃, ← hε, ε.injective.eq_iff]
  have hi : Function.Injective (φ Y) := (φ Y).injective
  refine ⟨ε', (surjective_mk N).forall.2 fun γ f => hi ?_, fun f => hi (by rw [h, h₄, h₄, he])⟩
  rw [show Deck.mk N γ = Deck.map hN (Deck.mk N' γ) from rfl, h, h₂, h₂, h, hε]

variable (g N) in
def IsRigid : Prop := ∀ (X : MarkedCurve g P) e, KeepsLevel N X X e → e = .refl

theorem IsRigid.mono (h : IsRigid g N) (hN : N' ≤ N) : IsRigid g N' := fun X e he => h X e (he.mono hN)

theorem exists_isRigid [RiemannExistence] {p : ℕ} [Fact p.Prime] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) :
    ∃ N : OpenNormalSubgroup P, IsRigid g N := by
  obtain ⟨f, hf, hs⟩ := hP.exists_homology 2
  obtain ⟨N, π, hπ⟩ : ∃ (N : OpenNormalSubgroup P) (π : Deck N →* Multiplicative (Fin (2 * g) → ZMod (p ^ 2))),
      Function.Surjective π :=
    ⟨⟨⟨f.ker, hf.isOpen_fiber 1⟩, f.normal_ker⟩, QuotientGroup.kerLift f, hs.forall.2 fun γ => ⟨Deck.mk _ γ, rfl⟩⟩
  refine ⟨N, fun X e ⟨ε, hε, he⟩ => AlgEquiv.ext fun y => (toLevel N X).injective ((he y).trans ?_)⟩
  let := (toLevel N X).toAlgebra
  have := IsScalarTower.of_algHom (toLevel N X)
  have : IsGaloisGroup (Deck N) X.F (X.toProCurve.level N).F :=
    ⟨faithfulSMul_iff.2 fun γ h => (X.toProCurve.level N).free (Classical.arbitrary _) γ
      (smul_valuationSubring_eq_iff.2 fun x => by rw [h]),
    ⟨fun γ a b => (smul_mul' γ _ b).trans (congrArg (· * _) ((mem_range_toLevel N X _).1 ⟨a, rfl⟩ γ))⟩,
    ⟨fun y => (mem_range_toLevel N X y).2⟩⟩
  have := apply_algebraMap_of_commute (F := X.F) (p := p) (hg.trans X.genus_eq.ge) (X.toProCurve.level N).free
  rw [X.genus_eq] at this
  exact this π hπ ε hε y

end Rules

namespace Slice
open Rules Points
variable {g : ℕ} {P : ProfiniteGrp.{0}} {N : OpenNormalSubgroup P} (S : Slice Qbar g (Deck N))

def HasMarkedFibre (t : S.A →ₐ[Qbar] Qbar) (X : MarkedCurve g P) (q : X.Frame) : Prop :=
  t S.boundary ≠ 0 ∧ ∃ j : (X.toProCurve.level N).Presentation (S.fibre t), j.expand (toLevel N X q.x) = Series.coord ∧
    ∀ i, j.expand (toLevel N X (q.u i)) = Series.map (t : S.A →+* Qbar) (S.frame i)

def IsRegularRule (φ : Rule g P) : Prop :=
  ∃ (a : S.A) (n : ℕ), ∀ t X q, S.HasMarkedFibre t X q → φ X q * t S.boundary ^ n = t a

theorem _root_.MainClauses.AnabelianReciprocity.Forms.Moduli.Rules.frame_mem_quadratic (i) : S.frame i ∈ S.cover.quadratic :=
  S.span_frame.le (Submodule.subset_span ⟨i, rfl⟩)

theorem _root_.MainClauses.AnabelianReciprocity.Forms.Moduli.Rules.injective_expand {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {C : GaloisCurve K g (Deck N)} {W : Cover (Deck N) S.n K} (j : C.Presentation W) : Function.Injective j.expand :=
  .of_comp (f := Series.sheet (1, ⟨0, S.chart.isStable.pos⟩)) ((Series.sheet _).comp j.expand.toRingHom).injective

namespace HasMarkedFibre
variable {S} {t : S.A →ₐ[Qbar] Qbar} {X Y : MarkedCurve g P} {q : X.Frame} (h : S.HasMarkedFibre t X q)
include h

theorem exists_keepsLevel {q'} (h' : S.HasMarkedFibre t Y q') : ∃ e, KeepsLevel N X Y e ∧ q.map e.toRingEquiv = q' := by
  obtain ⟨-, j, hx, hu⟩ := h
  obtain ⟨-, j', hx', hu'⟩ := h'
  obtain ⟨ε, hε, hj⟩ := j.exists_algEquiv j' S.chart.isStable.pos
  obtain ⟨e, he⟩ := exists_algEquiv_restrict (toLevel N X) (toLevel N Y) ε fun y => by
    simp only [mem_range_toLevel, ← hε, ε.injective.eq_iff]
  have hi := (injective_expand S j').comp (toLevel N Y).injective
  exact ⟨e, ⟨ε, hε, he⟩, Curve.Frame.ext (hi (by simp [he, hj, hx, hx'])) (funext fun i => hi (by simp [he, hj, hu, hu']))⟩

theorem unique (hN : IsRigid g N) {q'} (h' : S.HasMarkedFibre t X q') : q = q' := by
  obtain ⟨e, he, rfl⟩ := h.exists_keepsLevel h'
  rw [hN X e he]; rfl

theorem map {e} (he : KeepsLevel N X Y e) : S.HasMarkedFibre t Y (q.map e.toRingEquiv) := by
  obtain ⟨ht, j, hx, hu⟩ := h
  obtain ⟨ε, hε, he⟩ := he
  refine ⟨ht, ⟨j.expand.comp ε.symm.toAlgHom, fun γ => ε.surjective.forall.2 fun f => by simp [← hε, j.expand_smul], ?_⟩,
    by simp [he, hx], by simp [he, hu]⟩
  exact j.range_eq ▸ SetLike.coe_injective (ε.symm.surjective.range_comp j.expand)

end HasMarkedFibre
end Slice

namespace GenericCurve
open Rules Points
variable {g : ℕ} {P : ProfiniteGrp.{0}} {N : OpenNormalSubgroup P} {𝒳 : GenericCurve g P} {M : 𝒳.LocalModel N}
  {w : Transfer.Point 𝒳.K} {t : M.A →ₐ[Qbar] Qbar} {X : MarkedCurve g P} {r : 𝒳.Specialization w X} {q : X.Frame}

theorem Specialization.HasFrame.hasMarkedFibre (h : r.HasFrame M q) (hg : 2 ≤ g) (ht : M.HasCentre w t) :
    M.HasMarkedFibre t X q := by
  obtain ⟨h0, j, hj⟩ := r.exists_presentation hg ht
  have {s y} (hs : s ∈ M.cover.fractions) (h : r.Reduces M s (algebraMap _ _ y)) :
      j.expand (toLevel N X y) = Series.map (t : M.A →+* Qbar) s := by
    obtain ⟨f, hf⟩ := j.range_eq.ge (M.cover.mapsTo_fractions _ hs)
    obtain ⟨a, _, ha, e⟩ := hj s hs f hf
    obtain ⟨b, _, hb, e'⟩ := h
    obtain rfl := injective_expand M.toSlice _ (ha.trans hb.symm)
    rw [(X.toProCurve.inclusion N).injective ((inclusion_toLevel N X y).trans (e'.symm.trans e))]
    exact hf
  exact ⟨h0, j, by simpa using this (coord_mem_fractions _) h.1,
    fun i => this (quadratic_le_fractions _ (frame_mem_quadratic _ i)) (h.2 i)⟩

theorem LocalModel.HasCentre.exists_hasMarkedFibre (ht : M.HasCentre w t) (hg : 2 ≤ g) (h0 : t M.boundary ≠ 0) :
    ∃ (X : MarkedCurve g P) (r : 𝒳.Specialization w X) (q : X.Frame), r.HasFrame M q ∧ M.HasMarkedFibre t X q :=
  let ⟨X, ⟨r⟩⟩ := (LocalModel.exists_specialization_iff hg ht).2 h0
  let ⟨q, hq, _⟩ := r.exists_frame hg ht
  ⟨X, r, q, hq, hq.hasMarkedFibre hg ht⟩

end GenericCurve
end MainClauses.AnabelianReciprocity.Forms.Moduli

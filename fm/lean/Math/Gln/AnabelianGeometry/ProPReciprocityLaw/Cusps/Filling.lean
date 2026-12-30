import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Profinite
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Groups
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Genus
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.ModelCover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open Filter Topology MulAction Forms.Rigidity Descent
open AnabelianReciprocityLaw (Extension)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {K k : Type} [Field K] [Field k] {X : Extension K} {N : OpenNormalSubgroup X.E}

theorem cuspidalPart_le {H : Subgroup X.E} (hH : IsClosed (H : Set X.E)) (h : ∀ x ∈ X.cuspidal, x ∈ N → x ∈ H) :
    cuspidalPart N ≤ H :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun x hx => h x hx.1 hx.2) hH

theorem mem_cuspidalPart {x : X.E} (h : x ∈ X.cuspidal) (hN : x ∈ N) : x ∈ cuspidalPart N :=
  subset_closure (Subgroup.subset_closure ⟨h, hN⟩)

theorem cuspidalPart_le_self : cuspidalPart N ≤ N.toSubgroup := cuspidalPart_le N.isClosed fun _ _ => id

theorem cuspidalPart_mono : Monotone (cuspidalPart (X := X)) := fun _ _ le =>
  cuspidalPart_le isClosed_closure fun _ h hN => mem_cuspidalPart h (le hN)

omit [Fact p.Prime] in
theorem normal_cuspidalPart (hX : IsProHyperbolic p X) (N : OpenNormalSubgroup X.E) : (cuspidalPart N).Normal :=
  ⟨fun _ hx e => cuspidalPart_le (H := (cuspidalPart N).comap (MulAut.conj e).toMonoidHom)
    (isClosed_closure.preimage (IsTopologicalGroup.continuous_conj e))
    (fun x h hN => mem_cuspidalPart (hX.conj_mem e x h) (N.isNormal'.conj_mem x hN e)) hx⟩

variable (N) in
structure Filling where
  orbifold : Extension K
  π : X.E →* orbifold.E
  continuous_π : Continuous π
  surjective_π : Function.Surjective π
  proj_π : ∀ e, orbifold.proj (π e) = X.proj e
  ker_π : π.ker = cuspidalPart N
  P : ProfiniteGrp.{0}
  marking : Marking orbifold P
  q : (geometricPart N).toSubgroup →* P
  surjective_q : Function.Surjective q
  marking_q : ∀ x, (marking.hom (q x)).1 = π x.1.1
  conj : X.E →* MulAut P
  marking_conj : ∀ e γ, (marking.hom (conj e γ)).1 = π e * marking.hom γ * (π e)⁻¹

theorem nonempty_filling (hX : IsProHyperbolic p X) (N : OpenNormalSubgroup X.E) : Nonempty (Filling N) := by
  obtain ⟨O, π, continuous, onto, proj, ker, isOpen⟩ : ∃ (O : Extension K) (π : X.E →* O.E), Continuous π ∧
      Function.Surjective π ∧ (∀ e, O.proj (π e) = X.proj e) ∧ π.ker = cuspidalPart N ∧ IsOpenMap π := by
    have := normal_cuspidalPart hX N
    have := QuotientGroup.instIsTopologicalGroup (cuspidalPart N)
    have closed : IsClosed (cuspidalPart N : Set X.E) := isClosed_closure
    have : TotallyDisconnectedSpace (X.E ⧸ cuspidalPart N) :=
      Forms.HyperbolicCurveLGroup.totallyDisconnected_quotient (cuspidalPart N) closed
    have le : cuspidalPart N ≤ X.Δ :=
      cuspidalPart_le (isClosed_singleton.preimage X.continuous) fun _ h _ => hX.cuspidal_subset h
    let O : Extension K :=
      { E := X.E ⧸ cuspidalPart N
        proj := QuotientGroup.lift _ X.proj le
        continuous := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 X.continuous
        surjective := QuotientGroup.lift_surjective_of_surjective _ _ X.surjective _
        cuspGroups := ∅ }
    exact ⟨O, QuotientGroup.mk' _, continuous_quot_mk, QuotientGroup.mk_surjective, fun _ => rfl,
      QuotientGroup.ker_mk' _, QuotientGroup.isOpenMap_coe⟩
  let M : OpenNormalSubgroup O.E := ⟨⟨N.toSubgroup.map π, isOpen _ N.isOpen⟩, N.isNormal'.map π onto⟩
  let V := (geometricPart M).toSubgroup
  have : CompactSpace V := Levels.compactSpace_openSubgroup _
  have conj (e : X.E) (γ : V) : (restrictAut V (MulAut.conjNormal (π e)) γ).1.1 = π e * γ.1.1 * (π e)⁻¹ :=
    congrArg Subtype.val <| coe_restrictAut (V := V) (α := MulAut.conjNormal (π e)) (fun x =>
      show x.1 ∈ M.toSubgroup ↔ π e * x * (π e)⁻¹ ∈ M.toSubgroup by
        rw [M.isNormal'.mem_comm_iff, inv_mul_cancel_left]) γ
  let q : (geometricPart N).toSubgroup →* V :=
    .mk' (fun x => ⟨⟨π x.1.1, (proj _).trans x.1.2⟩, x.1.1, x.2, rfl⟩) fun _ _ => Subtype.ext (Subtype.ext (map_mul π _ _))
  let c : X.E →* MulAut V := .mk' (fun e => restrictAut V (MulAut.conjNormal (π e))) fun e f => by
    ext γ
    rw [MulAut.mul_apply, conj, conj, conj, map_mul]
    group
  refine ⟨O, π, continuous, onto, proj, ker, .of V, (Marking.id O).restrict V (geometricPart M).isOpen, q, ?_,
    fun _ => rfl, c, conj⟩
  rintro ⟨δ, e, he, h⟩
  exact ⟨⟨⟨e, (proj e).symm.trans ((congrArg O.proj h).trans δ.2)⟩, he⟩, Subtype.ext (Subtype.ext h)⟩

namespace Filling
variable (A : Filling N)

theorem continuous_q : Continuous A.q := A.marking.isEmbedding.continuous_iff.2 <|
  (A.continuous_π.comp (continuous_subtype_val.comp continuous_subtype_val)).congr fun x => (A.marking_q x).symm

theorem continuous_conj (e : X.E) : Continuous (A.conj e) := A.marking.isEmbedding.continuous_iff.2 <|
  ((IsTopologicalGroup.continuous_conj _).comp A.marking.isEmbedding.continuous).congr fun γ => (A.marking_conj e γ).symm

theorem q_eq_one {x} : A.q x = 1 ↔ x.1.1 ∈ cuspidalPart N := by
  rw [← A.marking.isEmbedding.injective.eq_iff, ← A.ker_π]
  simp [A.marking_q]

theorem conj_q (e : X.E) (x) :
    A.conj e (A.q x) = A.q ⟨MulAut.conjNormal e x.1, N.isNormal'.conj_mem _ x.2 e⟩ :=
  A.marking.isEmbedding.injective <| Eq.trans (by simp [A.marking_conj, A.marking_q]) (A.marking_q _).symm

end Filling

namespace PuncturedCover
variable (Y : PuncturedCover p X k)
omit [Fact p.Prime]

abbrev filled (N : OpenNormalSubgroup X.E) : IntermediateField k Y.E := Y.level ((cuspidalPart N).subgroupOf X.Δ)

theorem level_le_filled : Y.level (geometricPart N).toSubgroup ≤ Y.filled N :=
  Y.level_antitone fun _ h => cuspidalPart_le_self h

theorem filled_antitone : Antitone Y.filled := fun _ _ le => Y.level_antitone fun _ h => cuspidalPart_mono le h

theorem eventually_mem_filled (y : Y.E) : ∀ᶠ N in atBot, y ∈ Y.filled N :=
  (Y.eventually_mem_level y).mono fun _ h => Y.level_le_filled h

theorem mem_filled_of_inertia {y : Y.E}
    (h : ∀ (w : Place k Y.E) (γ : X.Δ), γ • w.ring = w.ring → γ.1 ∈ cuspidalPart N → γ • y = y) : y ∈ Y.filled N := by
  have le : cuspidalPart N ≤ (stabilizer X.Δ y).map X.Δ.subtype := by
    refine cuspidalPart_le ((Subgroup.isClosed_of_isOpen _ (Y.isOpen y)).isCompact.image continuous_subtype_val).isClosed
      fun x hx hN => ?_
    obtain ⟨γ, w, hw, rfl⟩ := Y.exists_place_of_mem_cuspidal hx
    exact ⟨γ, h w γ hw (mem_cuspidalPart hx hN), rfl⟩
  exact Y.mem_level.2 fun γ hγ => (Subgroup.mem_map_iff_mem X.Δ.subtype_injective).1 (le hγ)

theorem smul_root [IsAlgClosed k] {w : Place k Y.E} {γ : X.Δ} (hγ : γ • w.ring = w.ring) {n : ℕ} (hn : 0 < n) {r u : Y.E}
    (h : γ • r ^ n = r ^ n) (hu : γ • u = u) (hv : w.ring.valuation r = w.ring.valuation u) : γ • r = r := by
  obtain rfl | h0 := eq_or_ne r 0
  · simp
  have hk : IsAlgebraic k (γ • r / r) := .of_pow hn <| by
    rw [div_pow, ← smul_pow', h, div_self (pow_ne_zero n h0)]
    exact isAlgebraic_one
  have h₁ : w.ring.valuation (r / u) = 1 := by rw [map_div₀, ← hv, div_self (by simpa)]
  have h₂ := Y.valuation_sub_lt_one hγ (w.ring.mem_of_valuation_le_one _ h₁.le)
  rw [smul_div₀', hu, ← div_mul_div_cancel₀ (a := γ • r) h0, ← sub_one_mul, map_mul, h₁, mul_one,
    AnabelianReciprocityLaw.Layers.Places.valuation_lt_one_iff, sub_eq_zero, div_eq_one_iff_eq h0] at h₂
  exact h₂.resolve_right (not_not.2 (AnabelianReciprocityLaw.Layers.Places.mem_of_isAlgebraic w.algebraMap_mem (hk.sub isAlgebraic_one).inv))

end PuncturedCover

namespace Filling
variable (A : Filling N) {Y : PuncturedCover p X k} {E : Type} [Field E] [Algebra k E] [MulSemiringAction A.P E]

structure IsCover (φ : E →ₐ[k] Y.E) : Prop where
  range : φ.fieldRange = Y.filled N
  map_smul : ∀ x z, φ (A.q x • z) = x.1 • φ z

namespace IsCover
variable {A} {φ : E →ₐ[k] Y.E} (h : A.IsCover φ)
include h

section
omit [Fact p.Prime]

theorem mem (z : E) : φ z ∈ Y.filled N := h.range.le ⟨z, rfl⟩

theorem exists_eq {y : Y.E} (hy : y ∈ Y.filled N) : ∃ z, φ z = y := h.range.ge hy

theorem smul_eq_iff {x} {z : E} : A.q x • z = z ↔ x.1 • φ z = φ z :=
  φ.injective.eq_iff.symm.trans (h.map_smul x z).congr_left

theorem nonempty_equiv_level {L : IntermediateField k E} (hL : ∀ z, z ∈ L ↔ ∀ γ : A.P, γ • z = z) :
    Nonempty (L ≃ₐ[k] Y.level (geometricPart N).toSubgroup) := by
  have : L = (Y.level (geometricPart N).toSubgroup).comap φ := SetLike.ext fun z =>
    (hL z).trans (A.surjective_q.forall.trans (forall_congr' fun _ => h.smul_eq_iff))
  exact ⟨(L.equivMap φ).trans (IntermediateField.equivOfEq <| this ▸
    IntermediateField.map_comap_eq_self (h.range ▸ Y.level_le_filled))⟩

theorem unramified (V : ValuationSubring E) (top : V ≠ ⊤) (hk : ∀ c, algebraMap k E c ∈ V) (γ : A.P) (hγ : γ • V = V) :
    γ = 1 := by
  obtain ⟨x, rfl⟩ := A.surjective_q γ
  obtain ⟨w, hw⟩ := Place.exists_over φ ⟨V, top, hk⟩
  obtain ⟨δ, hδ, e⟩ := Y.exists_smul_eq (U := (cuspidalPart N).subgroupOf X.Δ) (V := w.ring) (W := x.1⁻¹ • w.ring)
    (isClosed_closure.preimage continuous_subtype_val) fun y hy => by
      obtain ⟨z, rfl⟩ := h.exists_eq hy
      rw [ValuationSubring.mem_inv_pointwise_smul_iff, ← h.map_smul, hw, hw]
      exact smul_valuationSubring_eq_iff.1 hγ z
  rw [eq_inv_smul_iff, ← mul_smul] at e
  refine A.q_eq_one.2 ((Subgroup.mul_mem_cancel_right (y := x.1) _ hδ).1 ?_)
  by_cases one : x.1 * δ = 1
  · exact one ▸ one_mem _
  · exact mem_cuspidalPart (Y.mem_cuspidal e one) (N.mul_mem x.2 (cuspidalPart_le_self hδ))

end

theorem exists_root [IsAlgClosed k] (f : E) (hf : ∀ V : ValuationSubring E, V ≠ ⊤ → (∀ c, algebraMap k E c ∈ V) →
    ∃ u, V.valuation f = V.valuation u ^ p) : ∃ u, f = u ^ p := by
  have key (w : Place k Y.E) : ∃ u, w.ring.valuation (φ f) = w.ring.valuation (φ u) ^ p := by
    obtain ⟨u, hu⟩ := hf (w.ring.comap φ.toRingHom) (fun top => Models.comap_ne_top (F := Y.filled N) w.ne_top <|
      top_unique fun y _ => (h.exists_eq y.2).elim fun z hz =>
        show y.1 ∈ w.ring from hz ▸ top.ge (ValuationSubring.mem_top z)) (by simp [w.algebraMap_mem])
    rw [← map_pow, (Universal.isEquiv_comap _ w.ring φ.toRingHom (ValuationSubring.valuation_le_one_iff _)).eq_iff] at hu
    exact ⟨u, by simpa using hu⟩
  obtain ⟨r, hr⟩ := Y.exists_root (φ f) fun w _ => (key w).elim fun _ hu => ⟨_, hu⟩
  obtain ⟨u, rfl⟩ := h.exists_eq (y := r) <| Y.mem_filled_of_inertia fun w γ hw hγ => by
    obtain ⟨u, hu⟩ := key w
    rw [hr, map_pow, pow_left_inj₀ zero_le zero_le (NeZero.ne p)] at hu
    exact Y.smul_root hw (NeZero.pos p) (hr ▸ Y.mem_level.1 (h.mem f) γ hγ) (Y.mem_level.1 (h.mem u) γ hγ) hu
  exact ⟨u, φ.injective (hr.trans (map_pow φ u p).symm)⟩

end IsCover

attribute [local instance] Levels.compactSpace_openSubgroup

variable (Y) in
theorem exists_cover [IsAlgClosed k] : ∃ (Z : UniversalCover p k A.P) (φ : Z.E →ₐ[k] Y.E), A.IsCover φ := by
  obtain ⟨E, _, _, _, φ, h, trdeg⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : MulSemiringAction A.P E)
      (φ : E →ₐ[k] Y.E), A.IsCover φ ∧ Algebra.trdeg k E = 1 := by
    have : (cuspidalPart N).Normal := A.ker_π ▸ A.π.normal_ker
    have : IsInvariantSubfield X.Δ (Y.filled N).toSubfield := ⟨fun δ _ => (Y.isSymmetry_deck δ).mem_level _⟩
    let r : (geometricPart N).toSubgroup →* RingAut (Y.filled N) :=
      (MulSemiringAction.toRingAut X.Δ (Y.filled N).toSubfield).comp (Subgroup.subtype _)
    obtain ⟨ρ, hρ⟩ : ∃ ρ : A.P →* RingAut (Y.filled N), ∀ x, ρ (A.q x) = r x :=
      ⟨A.q.liftOfSurjective A.surjective_q ⟨r, fun x hx => RingEquiv.ext fun y =>
        Subtype.ext (Y.mem_level.1 y.2 x.1 (A.q_eq_one.1 hx))⟩, fun _ => MonoidHom.liftOfRightInverse_comp_apply ..⟩
    let a := MulSemiringAction.compHom (Y.filled N) ρ
    exact ⟨Y.filled N, inferInstance, inferInstance, a, (Y.filled N).val,
      ⟨(Y.filled N).fieldRange_val, fun x z => congrArg Subtype.val (RingEquiv.congr_fun (hρ x) z)⟩, Y.trdeg_level _⟩
  have : SMulCommClass A.P k E := ⟨A.surjective_q.forall.2 fun x c z => φ.injective <| show φ _ = φ _ by
    rw [h.map_smul, map_smul, map_smul, h.map_smul, smul_comm]⟩
  refine ⟨⟨E, fun z => ?_, trdeg, ?_, h.unramified, h.exists_root⟩, φ, h⟩
  · rw [← (A.continuous_q.isClosedMap.isQuotientMap A.continuous_q A.surjective_q).isOpen_preimage]
    convert (Y.isOpen (φ z)).preimage (continuous_subtype_val (p := (· ∈ (geometricPart N).toSubgroup))) using 1
    exact Set.ext fun _ => h.smul_eq_iff
  · obtain ⟨e⟩ := h.nonempty_equiv_level (L := FixedPoints.intermediateField A.P) fun _ => .rfl
    exact IntermediateField.essFiniteType_iff.1 <| (Algebra.EssFiniteType.iff_of_algEquiv e).2
      ((isFunctionField_iff k _).1 inferInstance).1

end Filling

attribute [local instance] Levels.compactSpace_openSubgroup in
theorem PuncturedCover.eventually_exists_filling [RiemannExistence] [IsAlgClosed k] [CharZero k] (Y : PuncturedCover p X k)
    (hX : IsProHyperbolic p X) :
    ∀ᶠ N : OpenNormalSubgroup X.E in atBot, ∃ (A : Filling N) (g : ℕ), 2 ≤ g ∧ IsProSurfaceGroup p g A.P := by
  filter_upwards [hX.eventually_two_le] with N hN
  obtain ⟨A⟩ := nonempty_filling hX N
  obtain ⟨Z, -⟩ := A.exists_cover Y
  have surface := Z.isProSurfaceGroup <| (Levels.isProPGroup_subgroup hX.isProPGroup _).of_surjective
    (⟨A.q, A.continuous_q⟩ : _ →ₜ* _) A.surjective_q
  exact ⟨A, _, hN _ _ A.q A.continuous_q A.surjective_q (fun _ => A.q_eq_one.1) surface, surface⟩

end MainClauses.AnabelianReciprocity.ProP.Cusps

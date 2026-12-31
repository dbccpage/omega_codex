import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Points.Fibres
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Twist

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Points
open Transfer Rigidity Function
open scoped Pointwise

variable {g : ℕ} {P : ProfiniteGrp.{0}} {N N' : OpenNormalSubgroup P}

variable (P) in
def baseLevel : OpenNormalSubgroup P := ⟨⊤, inferInstanceAs (⊤ : Subgroup P).Normal⟩

instance instSubsingletonDeckBaseLevel : Subsingleton (Deck (baseLevel P)) := QuotientGroup.subsingleton_quotient_top

variable (N) in
theorem surjective_mk : Surjective (Deck.mk N) := QuotientGroup.mk_surjective

theorem mk_eq_one {γ : P} : Deck.mk N γ = 1 ↔ γ ∈ N := QuotientGroup.eq_one_iff γ

section levels
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (X : ProCurve K g P)

theorem finite_orbit (y : X.E) : (MulAction.orbit P y).Finite :=
  have := Subgroup.quotient_finite_of_isOpen _ (X.isOpen y)
  Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer P y).symm

theorem exists_isQuotient_level (h : N' ≤ N) : ∃ ι, (X.level N).IsQuotient (Deck.map h) (X.level N') ι ∧
    ∀ f, X.inclusion N' (ι f) = X.inclusion N f :=
  (X.exists_transition h).imp fun _ hι =>
    ⟨⟨(surjective_mk N).forall.2 fun γ => ⟨Deck.mk N' γ, rfl⟩, hι.2.1, fun f => (hι.2.2 f).2⟩, hι.1⟩

theorem exists_common_level (x y : X.E) : ∃ N a b, X.inclusion N a = x ∧ X.inclusion N b = y := by
  obtain ⟨N, a, rfl⟩ := X.exists_inclusion_eq x
  obtain ⟨N', b, rfl⟩ := X.exists_inclusion_eq y
  obtain ⟨_, h, -⟩ := X.exists_transition (inf_le_left : N ⊓ N' ≤ _)
  obtain ⟨_, h', -⟩ := X.exists_transition (inf_le_right : N ⊓ N' ≤ _)
  exact ⟨_, _, _, h a, h' b⟩

end levels

theorem exists_algHom_level (X : MarkedCurve g P) (N : OpenNormalSubgroup P) :
    ∃ φ : X.F →ₐ[Qbar] (X.toProCurve.level N).F, (∀ f, X.toProCurve.inclusion N (φ f) = algebraMap X.F X.E f) ∧
      ∀ y, (∃ f, φ f = y) ↔ ∀ γ : Deck N, γ • y = y := by
  have hi : Injective (X.toProCurve.inclusion N) := RingHom.injective _
  obtain ⟨φ, hφ⟩ : ∃ φ : X.F →ₐ[Qbar] (X.toProCurve.level N).F,
      ∀ f, X.toProCurve.inclusion N (φ f) = algebraMap X.F X.E f :=
    ⟨(AlgEquiv.ofInjective _ hi).symm.toAlgHom.comp ((IsScalarTower.toAlgHom Qbar X.F X.E).codRestrict _ fun f =>
      (X.toProCurve.mem_range_inclusion N).2 fun γ _ => smul_algebraMap γ f),
      fun _ => congrArg Subtype.val ((AlgEquiv.ofInjective _ hi).apply_symm_apply _)⟩
  refine ⟨φ, hφ, fun y => ?_⟩
  simp only [← hi.eq_iff, hφ, (surjective_mk N).forall, X.toProCurve.inclusion_smul N]
  exact X.exists_algebraMap_eq_iff

theorem exists_markedCurve_of_levels {E : Type} [Field E] [Algebra Qbar E] [MulSemiringAction P E]
    (C : ∀ N : OpenNormalSubgroup P, GaloisCurve Qbar g (Deck N)) (ι : ∀ N, (C N).F →ₐ[Qbar] E)
    (h₁ : ∀ N γ f, ι N (Deck.mk N γ • f) = γ • ι N f) (h₂ : ∀ N y, (∀ γ ∈ N, γ • y = y) → ∃ f, ι N f = y)
    (h₃ : ∀ y, ∃ N f, ι N f = y) : ∃ (X : MarkedCurve g P) (ε : E ≃+* X.E),
      (∀ c, ε (algebraMap Qbar _ c) = algebraMap Qbar _ c) ∧ ∀ (γ : P) y, ε (γ • y) = γ • ε y := by
  have hN (N f γ) (hγ : γ ∈ N) : γ • ι N f = ι N f := by rw [← h₁, mk_eq_one.2 hγ, one_smul]
  have : SMulCommClass P Qbar E := ⟨fun γ c y => by
    obtain ⟨N, f, rfl⟩ := h₃ y
    rw [← map_smul, ← h₁, ← h₁, smul_comm, map_smul]⟩
  obtain ⟨e, he⟩ := Twist.exists_ringEquiv_of_range (ι (baseLevel P)).toRingHom
    (algebraMap (FixedPoints.intermediateField P : IntermediateField Qbar E) E) (RingHom.injective _)
    (RingHom.injective _) fun y => ⟨fun ⟨f, h⟩ => ⟨⟨_, fun γ => hN _ f γ trivial⟩, h⟩,
      fun ⟨f, h⟩ => h₂ _ y fun γ _ => h ▸ f.2 γ⟩
  obtain ⟨_, hg⟩ := Twist.exists_genus_eq e fun c => Subtype.ext ((he _).trans ((ι _).commutes c))
  refine ProCurve.exists_markedCurve ⟨E, fun y => ?_, fun v γ hγ => ?_,
    hg.trans (by simpa only [Nat.card_unique, Nat.cast_one, one_mul, sub_left_inj, Nat.cast_inj] using
      (C (baseLevel P)).genus_eq)⟩
  · obtain ⟨N, f, rfl⟩ := h₃ y
    exact Subgroup.isOpen_mono (H₁ := N.toSubgroup) (hN N f) N.isOpen
  obtain ⟨y, hy⟩ : ∃ y, y ∉ v.ring := not_forall.1 fun h => v.ne_top (top_unique fun y _ => h y)
  obtain ⟨N, f, rfl⟩ := h₃ y
  refine eq_of_forall_mk_eq fun N' => mk_eq_one.2 ((inf_le_right : N ⊓ N' ≤ _) (mk_eq_one.1 ?_))
  obtain ⟨f', hf⟩ := h₂ (N ⊓ N') (ι N f) fun γ hγ => hN N f γ hγ.1
  refine (C _).free ⟨v.ring.comap (ι _).toRingHom, fun h => hy (hf ▸ h.ge (ValuationSubring.mem_top f')),
    fun c => by simpa using v.algebraMap_mem c⟩ _ (smul_valuationSubring_eq_iff.2 fun x => ?_)
  simpa [h₁] using smul_valuationSubring_eq_iff.1 hγ (ι _ x)

theorem exists_equivariant_residueField {E : Type} [Field E] [MulSemiringAction P E] (V : ValuationSubring E)
    (h : ∀ γ : P, ∀ f ∈ V, γ • f ∈ V) : ∃ (E₀ : Type) (_ : Field E₀) (_ : MulSemiringAction P E₀) (ρ : V →+* E₀),
      Surjective ρ ∧ ∀ (γ : P) (f : V), ∃ h : γ • f.1 ∈ V, ρ ⟨_, h⟩ = γ • ρ f :=
  have : IsInvariantSubring P V.toSubring := ⟨fun γ => h γ _⟩
  let _ : MulSemiringAction P V := IsInvariantSubring.toMulSemiringAction P V.toSubring
  ⟨_, _, inferInstance, IsLocalRing.residue V, IsLocalRing.residue_surjective, fun γ f => ⟨h γ _ f.2, rfl⟩⟩

theorem exists_valuationSubring (hg : 2 ≤ g) {T : Trait Qbar} (X : ProCurve T.K g P)
    {C : ∀ N : OpenNormalSubgroup P, GaloisCurve Qbar g (Deck N)} (r : ∀ N, (X.level N).Reduction T (C N)) :
    ∃ V : ValuationSubring X.E, ∀ N f, X.inclusion N f ∈ V ↔ f ∈ (r N).ring := by
  have hle {N N'} (h : N' ≤ N) (f) : ∃ f', X.inclusion N' f' = X.inclusion N f ∧
      (f ∈ (r N).ring ↔ f' ∈ (r N').ring) := by
    obtain ⟨ι, h, hι⟩ := exists_isQuotient_level X h
    obtain ⟨_, r', hr⟩ := exists_reduction_quotient h (r N')
    exact ⟨ι f, hι f, r'.ring_eq hg (r N) ▸ hr f⟩
  obtain ⟨S, hS⟩ : ∃ S : Set X.E, ∀ N f, X.inclusion N f ∈ S ↔ f ∈ (r N).ring := by
    refine ⟨{y | ∃ N f, X.inclusion N f = y ∧ f ∈ (r N).ring}, fun N f => ⟨?_, fun h => ⟨N, f, rfl, h⟩⟩⟩
    rintro ⟨N', f', h, hf⟩
    obtain ⟨a, ha, ha'⟩ := hle (inf_le_left : N ⊓ N' ≤ _) f
    obtain ⟨b, hb, hb'⟩ := hle (inf_le_right : N ⊓ N' ≤ _) f'
    obtain rfl : b = a := (X.inclusion _).injective (hb.trans (h.trans ha.symm))
    exact ha'.2 (hb'.1 hf)
  refine ⟨{
    carrier := S
    one_mem' := by simpa using hS (baseLevel P) 1
    zero_mem' := by simpa using hS (baseLevel P) 0
    mul_mem' {x y} := by
      obtain ⟨N, a, b, rfl, rfl⟩ := exists_common_level X x y
      simpa only [← map_mul, hS] using mul_mem
    add_mem' {x y} := by
      obtain ⟨N, a, b, rfl, rfl⟩ := exists_common_level X x y
      simpa only [← map_add, hS] using add_mem
    neg_mem' {x} := by
      obtain ⟨N, a, rfl⟩ := X.exists_inclusion_eq x
      simpa only [← map_neg, hS] using neg_mem
    mem_or_inv_mem' x := by
      obtain ⟨N, a, rfl⟩ := X.exists_inclusion_eq x
      simpa only [← map_inv₀, hS] using (r N).ring.mem_or_inv_mem a }, hS⟩

theorem exists_markedCurve_of_reduction (hg : 2 ≤ g) {T : Trait Qbar} (X : ProCurve T.K g P) {C₀}
    (r₀ : (X.level N).Reduction T C₀) : ∃ (Y : MarkedCurve g P) (V : ValuationSubring X.E) (ρ : V →+* Y.E),
      Surjective ρ ∧ (∀ a, ∃ h, ρ ⟨algebraMap T.K _ (algebraMap T.O _ a), h⟩ = algebraMap Qbar _ (T.special a)) ∧
      ∀ (γ : P) (f : V), ∃ h : γ • f.1 ∈ V, ρ ⟨_, h⟩ = γ • ρ f := by
  have h (N') : ∃ C, Nonempty ((X.level N').Reduction T C) := by
    obtain ⟨_, h, -⟩ := exists_isQuotient_level X (inf_le_left : N ⊓ N' ≤ _)
    obtain ⟨_, h', -⟩ := exists_isQuotient_level X (inf_le_right : N ⊓ N' ≤ _)
    obtain ⟨_, ⟨r⟩⟩ := exists_reduction_cover h hg r₀
    exact (exists_reduction_quotient h' r).imp fun _ h => h.nonempty
  choose C r using h
  replace r N := (r N).some
  obtain ⟨V, hV⟩ := exists_valuationSubring hg X r
  obtain ⟨E, _, _, ρ, hρ, hP⟩ := exists_equivariant_residueField (P := P) V fun γ y hy => by
    obtain ⟨N, f, rfl⟩ := X.exists_inclusion_eq y
    rw [← X.inclusion_smul, hV]
    exact ((r N).reduce_smul _ ⟨f, (hV N f).1 hy⟩).1
  have h (N) : ∃ ι : (C N).F →+* E, ∀ (f : (r N).ring) (y : V), X.inclusion N f = y → ι ((r N).reduce f) = ρ y := by
    let φ := (X.inclusion N).toRingHom.restrict (r N).ring V fun f => (hV N f).2
    refine ⟨(r N).reduce.liftOfSurjective (r N).surjective ⟨ρ.comp φ, fun f hf => (reduce_eq_zero_iff hρ).2 ?_⟩,
      fun f y h => (RingHom.liftOfSurjective_comp_apply ..).trans (congrArg ρ (Subtype.ext h))⟩
    change X.inclusion N f = 0 ∨ (X.inclusion N f)⁻¹ ∉ V
    rwa [map_eq_zero, ← map_inv₀, hV, ← reduce_eq_zero_iff (r N).surjective]
  choose ι hι using h
  have hc (N a) : ∃ h, ρ ⟨algebraMap T.K _ (algebraMap T.O _ a), h⟩ = ι N (algebraMap Qbar _ (T.special a)) := by
    obtain ⟨h, h'⟩ := (r N).reduce_const a
    rw [← h']
    exact ⟨(X.inclusion N).commutes _ ▸ (hV N _).2 h, (hι N _ _ ((X.inclusion N).commutes _)).symm⟩
  let _ := ((ι N).comp (algebraMap Qbar _)).toAlgebra
  have := Algebra.charZero_of_charZero Qbar E
  have hr {N f} {y : V} (h : X.inclusion N f = y) : ∃ x, ι N x = ρ y := ⟨_, hι N ⟨f, (hV N f).1 (h ▸ y.2)⟩ y h⟩
  obtain ⟨Y, ε, h₁, h₂⟩ := exists_markedCurve_of_levels C
    (fun N' => ⟨ι N', fun c => by
      have := (hc N' (algebraMap Qbar _ c)).2.symm.trans (hc N _).2
      rwa [T.special.commutes] at this⟩)
    (fun N γ => (r N).surjective.forall.2 fun f => by
      change ι N _ = γ • ι N _
      rw [← ((r N).reduce_smul _ f).2, hι N f ⟨_, (hV N f).2 f.2⟩ rfl, ← (hP γ _).2]
      exact hι N _ _ (X.inclusion_smul N γ f))
    (fun N y hy => by
      obtain ⟨f, rfl, hf⟩ := exists_fixed_lift hρ hP (finite_orbit X) N.toSubgroup hy
      exact ((X.mem_range_inclusion N).2 hf).elim fun _ h => hr h)
    (hρ.forall.2 fun y => (X.exists_inclusion_eq y).imp fun _ ⟨_, h⟩ => hr h)
  exact ⟨Y, V, (ε : E →+* Y.E).comp ρ, ε.surjective.comp hρ, fun a => (hc N a).imp fun _ h => (congrArg ε h).trans (h₁ _),
    fun γ f => (hP γ f).imp fun _ h => (congrArg ε h).trans (h₂ γ _)⟩

end Points

namespace GenericCurve
open Transfer Points

variable {g : ℕ} {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N : OpenNormalSubgroup P} {w : Point 𝒳.K}
  {X Y : MarkedCurve g P}

theorem Specialization.exists_reduction (r : 𝒳.Specialization w X) (N : OpenNormalSubgroup P) :
    ∃ r' : (𝒳.curve.level N).Reduction w.trait (X.toProCurve.level N),
      (∀ f, f ∈ r'.ring ↔ 𝒳.curve.inclusion N f ∈ r.ring) ∧
      ∀ f : r'.ring, ∃ h, r.reduce ⟨𝒳.curve.inclusion N f, h⟩ = X.toProCurve.inclusion N (r'.reduce f) :=
  exists_reduction_of_fixed (T := w.trait) r.surjective r.reduce_smul (finite_orbit _)
    (fun a => (r.reduce_const a a.2).imp fun _ h => h.trans (congrArg _ (w.special_rationalPlace a).symm))
    (surjective_mk N) _ (𝒳.curve.inclusion_smul N)
    (fun _ h => (𝒳.curve.mem_range_inclusion N).2 fun γ hγ => h γ (mk_eq_one.2 hγ)) _
    (X.toProCurve.inclusion_smul N) fun _ h => (X.toProCurve.mem_range_inclusion N).2 fun γ hγ => h γ (mk_eq_one.2 hγ)

variable (hg : 2 ≤ g)
include hg

theorem exists_specialization_of_reduction {C₀} (r : (𝒳.curve.level N).Reduction w.trait C₀) :
    ∃ X, Nonempty (𝒳.Specialization w X) :=
  let ⟨X, V, ρ, hρ, h₁, h₂⟩ := exists_markedCurve_of_reduction (T := w.trait) hg 𝒳.curve r
  ⟨X, ⟨V, ρ, hρ, fun a ha => (h₁ ⟨a, ha⟩).imp fun _ h => h.trans (congrArg _ (w.special_rationalPlace _)), h₂⟩⟩

theorem Specialization.ring_eq (r : 𝒳.Specialization w X) (r' : 𝒳.Specialization w Y) : r.ring = r'.ring := by
  ext y
  obtain ⟨N, f, rfl⟩ := 𝒳.curve.exists_inclusion_eq y
  obtain ⟨a, ha, -⟩ := r.exists_reduction N
  obtain ⟨b, hb, -⟩ := r'.exists_reduction N
  rw [← ha, ← hb, a.ring_eq hg b]

theorem Specialization.exists_presentation (r : 𝒳.Specialization w X) {M : 𝒳.LocalModel N} {t}
    (ht : M.HasCentre w t) : t M.boundary ≠ 0 ∧ ∃ j : (X.toProCurve.level N).Presentation (M.fibre t),
      ∀ s ∈ M.cover.fractions, ∀ f, j.expand f = Series.map (t : M.A →+* Qbar) s →
        r.Reduces M s (X.toProCurve.inclusion N f) := by
  obtain ⟨r', -, hr⟩ := r.exists_reduction N
  obtain ⟨h, j, hj⟩ := exists_presentation_special hg ht M.presentation r'
  have := (Series.sheet (G := Deck N) (A := Qbar) (1, ⟨0, M.chart.isStable.pos⟩)).domain_nontrivial
  refine ⟨h, j, fun s hs y hy => ?_⟩
  obtain ⟨f, h₁, h₂⟩ := hj s hs
  exact ⟨f, _, h₁, (hr f).2.trans (congrArg _ (j.expand.injective (h₂.trans hy.symm)))⟩

theorem LocalModel.exists_specialization_iff {M : 𝒳.LocalModel N} {t} (ht : M.HasCentre w t) :
    (∃ X, Nonempty (𝒳.Specialization w X)) ↔ t M.boundary ≠ 0 := by
  refine ⟨fun ⟨_, ⟨r⟩⟩ => (r.exists_presentation hg ht).1, fun h => ?_⟩
  obtain ⟨C, ⟨j⟩⟩ := (isSmooth_fibre h).exists_galoisCurve
  exact (nonempty_reduction ht (isSmooth_fibre h) M.presentation j).elim (exists_specialization_of_reduction hg)

theorem Specialization.exists_fibre (r : 𝒳.Specialization w X) {M : 𝒳.LocalModel N} {t} (ht : M.HasCentre w t) :
    ∃ j : (M.fibre t).fractions →ₐ[Qbar] X.E, Function.Injective j ∧
      (∀ (γ : P) f, j (Deck.mk N γ • f) = γ • j f) ∧ (∀ y, y ∈ j.range ↔ ∀ γ ∈ N, γ • y = y) ∧
      ∀ s ∈ M.cover.fractions, ∀ f, f.1 = Series.map (t : M.A →+* Qbar) s → r.Reduces M s (j f) := by
  obtain ⟨-, j, hj⟩ := r.exists_presentation hg ht
  have := (Series.sheet (G := Deck N) (A := Qbar) (1, ⟨0, M.chart.isStable.pos⟩)).domain_nontrivial
  have hi : Function.Injective j.expand := j.expand.injective
  obtain ⟨e, he⟩ : ∃ e : (M.fibre t).fractions ≃ₐ[Qbar] (X.toProCurve.level N).F, ∀ f, j.expand (e f) = f := by
    rw [← j.range_eq]
    exact ⟨(AlgEquiv.ofInjective _ hi).symm, fun f => congrArg Subtype.val ((AlgEquiv.ofInjective _ hi).apply_symm_apply f)⟩
  refine ⟨(X.toProCurve.inclusion N).comp e.toAlgHom, (X.toProCurve.inclusion N).injective.comp e.injective,
    fun γ f => ?_, fun y => .trans ?_ (X.toProCurve.mem_range_inclusion N), fun s hs f hf => hj s hs _ ((he f).trans hf)⟩
  · refine .trans (congrArg (X.toProCurve.inclusion N) (hi ((he _).trans ?_))) (X.toProCurve.inclusion_smul N γ (e f))
    rw [j.expand_smul, he]
    rfl
  · exact (e.surjective.exists (p := fun f => X.toProCurve.inclusion N f = y)).symm

theorem Specialization.exists_frame (r : 𝒳.Specialization w X) {M : 𝒳.LocalModel N} {t} (ht : M.HasCentre w t) :
    ∃ q : X.Frame, r.HasFrame M q ∧ M.toSlice.HasFrame t q := by
  obtain ⟨h, j, hj⟩ := r.exists_presentation hg ht
  obtain ⟨φ, h₁, h₂⟩ := exists_algHom_level X N
  obtain ⟨q, hq, hx, hu⟩ := exists_hasFrame hg h j φ h₂
  refine ⟨q, ⟨?_, fun i => ?_⟩, hq⟩ <;> rw [← h₁]
  · exact hj _ (coord_mem_fractions _) _ (hx.trans (Series.map_coord _).symm)
  · exact hj _ (quadratic_le_fractions _ (M.span_frame.le (Submodule.subset_span ⟨i, rfl⟩))) _ (hu i)

end MainClauses.AnabelianReciprocity.Forms.Moduli.GenericCurve

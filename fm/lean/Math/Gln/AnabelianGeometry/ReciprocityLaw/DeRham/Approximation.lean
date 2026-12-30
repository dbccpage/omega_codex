import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ApproximationConstants
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ApproximationCurves
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ApproximationHomology
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ApproximationRiemann
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GeometricStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Filter IntermediateField Reduction

namespace Specialisation

section line
variable {k : Type} [Field k] (C : FieldCurve k) (κ : Type) [Field κ] [Algebra k κ] [IsAlgClosure k κ]
  [Algebra κ C.Ω] [IsScalarTower k κ C.Ω]

theorem forall_isAlgebraic_iff {P : C.Ω → Prop} :
    (∀ x, IsAlgebraic k x → P x) ↔ ∀ c, P (algebraMap κ C.Ω c) := by
  change (∀ x ∈ {x : C.Ω | IsAlgebraic k x}, P x) ↔ _
  rw [← Homology.range_eq_setOf_isAlgebraic (IsScalarTower.toAlgHom k κ C.Ω)]
  exact Set.forall_mem_range

variable [Algebra (RatFunc κ) C.Ω] [IsScalarTower κ (RatFunc κ) C.Ω]

theorem exists_algEquiv_of_geometric (hx : coordinate κ C.Ω ∈ C.F) {s : C.Ω ≃ₐ[C.F] C.Ω}
    (hs : s ∈ C.geometric) : ∃ u : C.Ω ≃ₐ[RatFunc κ] C.Ω, ⇑u = s :=
  ⟨.ofRingEquiv (f := s.toRingEquiv) (agree_on_ratFunc (s : C.Ω →+* C.Ω) (.id _)
    ((forall_isAlgebraic_iff C κ).1 ((C.mem_geometric s).1 hs)) (s.commutes ⟨_, hx⟩)), rfl⟩

theorem exists_geometric_of_fixes {J : Set C.Ω} (hJ : adjoin k J = C.F) (u : C.Ω ≃ₐ[RatFunc κ] C.Ω)
    (hu : ∀ y ∈ J, u y = y) : ∃ s ∈ C.geometric, ⇑s = u := by
  refine ⟨.ofRingEquiv (f := u.toRingEquiv) fun y => ?_,
    (C.mem_geometric _).2 ((forall_isAlgebraic_iff C κ).2 (u.restrictScalars κ).commutes), rfl⟩
  refine RingHom.eqOn_field_closure (f := (u : C.Ω →+* C.Ω)) (g := .id _) ?_ (hJ.ge y.2)
  exact .union (Set.forall_mem_range.2 ((u.restrictScalars κ).restrictScalars k).commutes) hu

omit [IsScalarTower κ (RatFunc κ) C.Ω] in
theorem isInertial_iff {u : C.Ω ≃ₐ[RatFunc κ] C.Ω} {s : C.Ω ≃ₐ[C.F] C.Ω} (h : ⇑u = s) :
    IsInertial u ↔ ∃ V ∈ C.places, s ∈ C.inertia V := by
  rw [IsInertial, h]
  refine ⟨fun ⟨V, hV, hs⟩ => ?_, fun ⟨V, hV, hs⟩ => ⟨V, (forall_isAlgebraic_iff C κ).1 hV.2, hs⟩⟩
  obtain rfl | hne := eq_or_ne V ⊤
  · obtain ⟨V, hV, -⟩ := C.exists_place_notMem Set.finite_empty
    refine ⟨V, hV, fun y _ => ?_⟩
    rw [((ValuationSubring.mem_nonunits_iff_or _).1 (hs y trivial)).resolve_right (· trivial)]
    simp
  · exact ⟨V, ⟨hne, (forall_isAlgebraic_iff C κ).2 hV⟩, hs⟩

end line

variable {k κ κ' : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [Field κ']
  [CharZero κ'] [IsAlgClosure ℚ κ'] (C : FieldCurve k) {p N : ℕ} [Fact p.Prime]

theorem exists_matching_curve (θ : κ →ₐ[k] C.Ω) (b : Module.Basis (Fin N) ℚ_[p] (cohomology C p))
    (e : κ' →+* κ) (ψ : κ →+* Ultrapower κ')
    (hψ : ∀ a, ∀ᶠ n in hyperfilter ℕ, ∀ g : κ ≃ₐ[k] κ, g (e (term (ψ a) n)) = e (term (ψ (g a)) n))
    (Y₀ : Finset C.Ω) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (C' : FieldCurve L) (Y : Finset C.Ω)
      (φ : C.Ω → C'.Ω) (r : ℕ) (θ' : AlgebraicClosure L →ₐ[L] C'.Ω) (e' : AlgebraicClosure L →+* κ),
      Y₀ ⊆ Y ∧ Matches C C' Y φ ∧ HasRank C' p r ∧ r ≤ N ∧ ∀ g : κ ≃ₐ[k] κ,
        ∃ (s : C.Ω ≃ₐ[C.F] C.Ω) (t : C'.Ω ≃ₐ[C'.F] C'.Ω) (σ : GaloisGroup L),
          (∀ c, θ (g c) = s (θ c)) ∧ (∀ c, θ' (σ c) = t (θ' c)) ∧ (∀ c, e' (σ c) = g (e' c)) ∧
          ∀ y ∈ Y, t (φ y) = φ (s y) := by
  classical
  algebraize [θ.toRingHom]
  have : CharZero κ := charZero_of_injective_ringHom e.injective
  have := IsAlgClosure.isAlgClosed k (K := κ)
  have := IsAlgClosure.isAlgClosed ℚ (K := κ')
  obtain ⟨Ω', _, _, _, _, _, _⟩ : ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra κ' Ω')
      (_ : Algebra (RatFunc κ') Ω'), IsScalarTower κ' (RatFunc κ') Ω' ∧
      IsAlgClosure (RatFunc κ') Ω' ∧ IsAlgClosed Ω' := ⟨AlgebraicClosure (RatFunc κ'), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨_, J, _, _, hx, hJ⟩ := exists_coordinate C κ
  have hJF {y} (hy : y ∈ J) : y ∈ C.F := hJ.le (subset_adjoin k _ hy)
  obtain ⟨ι, h⟩ := exists_extends C.Ω Ω' ψ
  obtain ⟨Y, hY, stable⟩ := exists_stable_finset C.F (Y₀ ∪ J)
  obtain ⟨hY₀, hJY⟩ := Finset.union_subset_iff.1 hY
  obtain ⟨Z, hYZ, hZ⟩ := exists_stable_finset (RatFunc κ) Y
  choose σ hσ using fun g : κ ≃ₐ[k] κ => exists_algEquiv_of_agree ℚ e ((g : κ →+* κ).comp e) (by simp)
  have semilinear := h.eventually_semilinear
    (I := {i : (κ ≃ₐ[k] κ) × (C.Ω ≃ₐ[C.F] C.Ω) // ∀ c, θ (i.1 c) = i.2 (θ c)}) (fun i => i.1.2)
    (fun i => i.1.1) (fun i => (σ i.1.1).toRingEquiv) (fun i => i.1.2.commutes ⟨_, hJF hx⟩) (fun i => i.2)
    (fun c => (hψ c).mono fun n hn i => e.injective ((hσ _ _).symm.trans (hn _))) Y
  obtain ⟨n, forth, back, inertia, hgenus, inj, hxn⟩ := (semilinear.and <|
    (h.eventually_monodromy Y).and <| (h.eventually_inertia Y).and <| (h.eventually_genus_le J).and <|
    (eventually_injOn ι Z).and (eq_germ_iff.1 h.map_coordinate)).exists
  let φ (y) := term (ι y) n
  have hx' : coordinate κ' Ω' ∈ J.image φ := Finset.mem_image.2 ⟨_, hx, hxn⟩
  obtain ⟨L, _, _, _, _, F, _, _, hJ', hF, trdeg, constants, algebraic⟩ :=
    exists_numberField κ' (J.image φ) hx'
  let C' : FieldCurve L :=
    { Ω := Ω', F, fg := ⟨_, hJ'⟩, trdeg, constants, algebraic, cusps := ∅, finite := Set.finite_empty }
  have hJF' {y} (hy : y ∈ J.image φ) : y ∈ F := hJ'.le (subset_adjoin L _ hy)
  have lift (g : κ ≃ₐ[k] κ) (s : C.Ω ≃ₐ[C.F] C.Ω) (hs : ∀ c, θ (g c) = s (θ c)) : ∃ t : Ω' ≃ₐ[F] Ω',
      (∀ c, t (algebraMap κ' Ω' c) = algebraMap κ' Ω' (σ g c)) ∧ ∀ y ∈ Y, t (φ y) = φ (s y) := by
    obtain ⟨t, hc, ht⟩ := forth ⟨(g, s), hs⟩
    refine ⟨.ofRingEquiv (f := t) fun z =>
      RingHom.eqOn_field_closure (f := (t : Ω' →+* Ω')) (g := .id _) (fun z hz => ?_) (hF.le z.2), hc, ht⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact (ht y (hJY hy)).trans (congrArg φ (s.commutes ⟨y, hJF hy⟩))
  have descend (t : Ω' ≃ₐ[F] Ω') (u : C.Ω ≃ₐ[RatFunc κ] C.Ω) (hu : ∀ y ∈ Y, t (φ y) = φ (u y)) :
      ∃ s ∈ C.geometric, ⇑s = u := exists_geometric_of_fixes C κ hJ u fun y hy =>
    inj (hZ u y (hYZ (hJY hy))) (hYZ (hJY hy))
      ((hu y (hJY hy)).symm.trans (t.commutes ⟨_, hJF' (Finset.mem_image_of_mem φ hy)⟩))
  have j : AlgebraicClosure L →ₐ[L] κ' := IsAlgClosed.lift
  let θ' := (IsScalarTower.toAlgHom L κ' Ω').comp j
  refine ⟨L, inferInstance, inferInstance, C', Y, φ, _, θ', e.comp j, hY₀,
    ⟨stable, inj.mono hYZ, fun s hs => ?_, fun t ht => ?_, fun V' hV' t ht => ?_⟩,
    hasRank_genus C' p κ' _ hx' hJ',
    (Nat.mul_le_mul_left 2 hgenus).trans ((hasRank_genus C p κ J hx hJ).le b), fun g => ?_⟩
  · obtain ⟨t, hc, ht⟩ := lift 1 s fun c =>
      ((forall_isAlgebraic_iff C κ).1 ((C.mem_geometric s).1 hs) c).symm
    exact ⟨t, (C'.mem_geometric t).2 <| (forall_isAlgebraic_iff C' κ').2 fun c =>
      (hc c).trans (congrArg _ (e.injective (hσ 1 c).symm)), ht⟩
  · obtain ⟨v, hv⟩ := exists_algEquiv_of_geometric C' κ' (hJF' hx') ht
    obtain ⟨u, hu⟩ := back v
    rw [hv] at hu
    obtain ⟨s, hs, hsu⟩ := descend t u hu
    exact ⟨s, hs, hsu ▸ hu⟩
  · obtain ⟨v, hv⟩ := exists_algEquiv_of_geometric C' κ' (hJF' hx') (C'.inertia_subset_geometric hV' ht)
    obtain ⟨u, hi, hu⟩ := inertia ⟨v, (isInertial_iff C' κ' hv).2 ⟨V', hV', ht⟩⟩
    rw [hv] at hu
    obtain ⟨s, -, hsu⟩ := descend t u hu
    obtain ⟨V, hV, hs⟩ := (isInertial_iff C κ hsu.symm).1 hi
    exact ⟨V, hV, s, hs, hsu ▸ hu⟩
  · obtain ⟨s, hs⟩ := C.exists_lift θ g
    obtain ⟨t, hc, ht⟩ := lift g s hs
    obtain ⟨τ, hτ⟩ := exists_algEquiv_of_agree L θ'.toRingHom
      ((t.restrictScalars L).toAlgHom.comp θ').toRingHom fun c =>
        (AlgHom.commutes _ c).trans (θ'.commutes c).symm
    exact ⟨s, t, τ, hs, fun c => (hτ c).symm, fun c =>
      (congrArg e ((algebraMap κ' Ω').injective ((hτ c).symm.trans (hc (j c))))).trans (hσ g _).symm, ht⟩

end Specialisation
open Specialisation

theorem approximation : Approximation := by
  rintro p N _ τ - ⟨k, C, θ, b, _, hτ⟩
  refine ⟨_, isRep_of_actsBy θ b hτ, fun ε hε => ?_⟩
  have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have e := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨ψ, hψ⟩ := exists_equivariant_embedding e
  obtain ⟨Y₀, close⟩ := exists_finset_close b hε
  obtain ⟨L, _, _, C', Y, φ, r, θ', e', hY, hφ, hr, hrN, h⟩ := exists_matching_curve C θ b e ψ
    (fun a => (hψ a).mono fun _ hn g => hn (g.restrictScalars ℚ_[p])) Y₀
  obtain ⟨b', hb'⟩ := close L C' Y φ r hY hφ hr hrN
  obtain ⟨ρ, hρ⟩ := exists_representation θ' b'
  refine ⟨L, inferInstance, inferInstance, ρ, e', ⟨C', θ', θ'.commutes, b', hρ⟩, fun g hg => ?_⟩
  obtain ⟨s, t, σ, hs, ht, hσ, hst⟩ := h (k.fixingSubgroupEquiv ⟨g, hg⟩)
  exact ⟨σ, hσ, hb' s t _ _ (hτ s g hs) (hρ t σ ht) hst⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham

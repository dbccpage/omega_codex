import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.CurveStructure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.QuadraticTwistReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.HyperellipticGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Generation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.MarkedLine
variable {p : ℕ} [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]
omit [T2Space G] in
theorem em_up {I : Type} (x : I → Q) (ξ : I → G) (h : ∀ N : OpenNormalSubgroup G, ∃! t : Q →* G ⧸ N.toSubgroup, IsLocallyConstant t ∧ t ∘ x = QuotientGroup.mk' _ ∘ ξ) :
    ∃! s : Q →* G, Continuous s ∧ s ∘ x = ξ := by
  choose t ht hu using h
  obtain ⟨F, hF, hFt⟩ := exists_continuous_lift_of_compatible_quotients (fun N => t N) (fun N => (ht N).1) fun N N' hle q g hg => by
    let ψ : G ⧸ N.toSubgroup →* G ⧸ N'.toSubgroup := QuotientGroup.map _ _ (.id G) hle
    rw [← hu N' (ψ.comp (t N)) ⟨(ht N).1.comp ψ, funext fun i => congrArg ψ (congrFun (ht N).2 i)⟩]
    exact congrArg ψ hg
  refine ⟨.mk' F fun a b => eq_of_forall_openNormalSubgroup_mk_eq fun N => by rw [QuotientGroup.mk_mul, hFt, hFt, hFt, map_mul],
    ⟨hF, funext fun i => eq_of_forall_openNormalSubgroup_mk_eq fun N => (hFt N _).trans (congrFun (ht N).2 i)⟩, fun s ⟨hs, hx⟩ => MonoidHom.ext fun q => eq_of_forall_openNormalSubgroup_mk_eq fun N => ?_⟩
  refine .trans ?_ (hFt N q).symm
  rw [← hu N ((QuotientGroup.mk' _).comp s) ⟨(isLocallyConstant_mk_openNormalSubgroup N).comp_continuous hs, hx ▸ rfl⟩]
  rfl
variable (hG : ∀ U : OpenSubgroup G, ∃ e, U.toSubgroup.index = p ^ e)
include hG
omit [T2Space G] in
theorem existsUnique_hom_of_isProPSurfaceGroup {g : ℕ} {a b : Fin g → Q} (h : IsProPSurfaceGroup p a b) (α β : Fin g → G) (r : ProPGrothendieck.rel α β = 1) :
    ∃! s : Q →* G, Continuous s ∧ s ∘ Sum.elim a b = Sum.elim α β := em_up _ _ fun N => by
  have := (finite_and_isPGroup_quotient_openNormal hG N).1
  have e : ProPGrothendieck.rel (QuotientGroup.mk' N.toSubgroup ∘ α) (QuotientGroup.mk' N.toSubgroup ∘ β) = 1 := by
    have := congrArg (QuotientGroup.mk' N.toSubgroup) r
    rwa [ProPGrothendieck.rel, map_list_prod, List.map_ofFn] at this
  simpa only [Sum.comp_elim, Sum.elim_eq_iff] using h.2.2 _ (finite_and_isPGroup_quotient_openNormal hG N).2 _ _ e
omit [T2Space G] in
theorem em_fr {n : ℕ} {a : Fin n → (⊤ : Subgroup Q)} (h : FreeSys p ⊤ n a) (α : Fin n → G) :
    ∃! s : Q →* G, Continuous s ∧ s ∘ (fun i => (a i).1) = α := em_up _ _ fun N => by
  have := (finite_and_isPGroup_quotient_openNormal hG N).1
  obtain ⟨t, ⟨t1, t2⟩, ht⟩ := h _ (finite_and_isPGroup_quotient_openNormal hG N).2 (QuotientGroup.mk' N.toSubgroup ∘ α)
  refine ⟨t.comp ((MonoidHom.id Q).codRestrict ⊤ fun _ => trivial), ⟨t1.comp_continuous (continuous_id.subtype_mk fun _ => trivial), funext t2⟩,
    fun u ⟨u1, u2⟩ => ?_⟩
  rw [← ht (u.comp (⊤ : Subgroup Q).subtype) ⟨u1.comp_continuous continuous_subtype_val, congrFun u2⟩]
  rfl
omit hG
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem em_ex (X : ClosedCurveField p) (hp : p ≠ 2) {g : ℕ} (hg : 2 ≤ g) : ∃ (Y : ClosedProPSurfaceGroup p) (_ : NodalCurveWithGroup p Y.Q Y.g), Y.g = g := by
  obtain ⟨Ω, _, _, _, -, M, -, -, -, cv, hG⟩ := curveWithInvolutionExists_holds (PadicAlgCl p) g
  have : IsAlgClosed (algebraicClosure (PadicAlgCl p) Ω) := IsAlgClosure.isAlgClosed (PadicAlgCl p)
  have : CharZero (algebraicClosure (PadicAlgCl p) Ω) := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  obtain ⟨Y, h, e, h1⟩ := exists_su_surjective_ker_eq_nu M p hp hg ⟨(IsAlgClosed.lift (R := PadicAlgCl p)).toRingHom⟩ cv hG
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := .of_algebraMap_eq fun _ => rfl
  have := cv.2.2.2.1
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), cv.2.1, trdeg_eq_zero (R := M), add_zero]
  obtain ⟨S, -⟩ := curveRestriction_T0 p Y { Ω := Ω, dim := hd, ζ := X.ζ, ep := X.ep } M h ⟨cv, h1⟩
  exact ⟨Y, S, e⟩
theorem em_pre {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω]
    (hι : Nonempty (k →+* Qb p)) (hM : ∃ g, IsFunctionFieldOfGenus k M g) {S : Finset (Place k M)} {π : (Ω ≃ₐ[M] Ω) →* G} (h : CurveSurfaceGroup.Grp p S π) :
    ∃ (g n : ℕ) (a b : Fin g → G) (x : Fin n → G), CurveSurfaceGroup.Pre p a b x := by
  obtain ⟨_, _, _, _, -⟩ := hM
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  exact ⟨_, _, pk p k M Ω G π S hι h⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem em_holds : RetractOfSurfaceGroup := by
  intro p _ X hp M C Q _ _ _ _ k G ⟨u, v, ab⟩
  have := G.1.2.2.2.1
  obtain ⟨_, _, hP⟩ := compact_totallyDisconnected_proP_of_qt M (C := C) ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M C p⟩
  have hQ := exists_index_openSubgroup_eq_pow_of_proP Fact.out hP
  have : CharZero (algebraicClosure (Qb p) X.Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) X.Ω) := IsAlgClosure.isAlgClosed (Qb p)
  obtain ⟨gn, hA, -, -, ψ, S, hψ, -, -, -, hN⟩ := geometricGroup_comparison p (Qb p) X.Ω M C G.1
  obtain ⟨g, n, a, b, x, h⟩ := em_pre (π := k.comp ψ.toMonoidHom) (S := S) ⟨(IsAlgClosed.lift : _ →ₐ[Qb p] Qb p).toRingHom⟩ gn
    ⟨G.2.1.comp hψ, G.2.2.1.comp ψ.surjective, fun γ => by rw [← hN, ← G.2.2.2]; rfl⟩
  rcases n with _ | n
  · have hg : 2 ≤ g := by
      by_contra l
      exact ab (comm_of_genus_le_one_of_punctures_trivial hP h (by omega) (fun c => c.elim0) u v)
    have s := isProPSurfaceGroup_of_presentation_no_punctures hg h
    obtain ⟨Y, T, rfl⟩ := em_ex X hp hg
    obtain ⟨ι, ⟨i1, i2⟩, -⟩ := existsUnique_hom_of_isProPSurfaceGroup Y.pro s Y.a Y.b Y.sf.2.1
    obtain ⟨ρ, ⟨r1, r2⟩, -⟩ := existsUnique_hom_of_isProPSurfaceGroup hQ Y.sf a b s.2.1
    exact ⟨Y, T, ι, ρ, i1, r1, DFunLike.congr_fun ((existsUnique_hom_of_isProPSurfaceGroup hQ s a b s.2.1).unique (y₁ := ρ.comp ι) (y₂ := .id Q)
      ⟨r1.comp i1, (congrArg (ρ ∘ ·) i2).trans r2⟩ ⟨continuous_id, rfl⟩)⟩
  · obtain ⟨m, e, f⟩ : ∃ m e, FreeSys p (⊤ : Subgroup Q) m e := ⟨_, _, CurveSurfaceGroup.as_free h⟩
    obtain ⟨Y, T, y⟩ := em_ex X hp (Nat.le_add_left 2 m)
    have l : m ≤ Y.g := by omega
    obtain ⟨ι, ⟨i1, i2⟩, -⟩ := em_fr Y.pro f (Y.a ∘ Fin.castLE l)
    obtain ⟨ρ, ⟨r1, r2⟩, -⟩ := existsUnique_hom_of_isProPSurfaceGroup hQ Y.sf (fun i => if c : i.1 < m then (e ⟨i, c⟩).1 else 1) 1 (by simp [ProPGrothendieck.rel])
    refine ⟨Y, T, ι, ρ, i1, r1, DFunLike.congr_fun ((em_fr hQ f _).unique (y₁ := ρ.comp ι) (y₂ := .id Q)
      ⟨r1.comp i1, (congrArg (ρ ∘ ·) i2).trans (funext fun i => ?_)⟩ ⟨continuous_id, rfl⟩)⟩
    exact (congrFun r2 (.inl (Fin.castLE l i))).trans (dif_pos i.2)
end ProPGrothendieck.HyperbolicCurves

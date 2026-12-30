import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

variable {X Y X' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']

theorem exists_homeomorph_points_of_isVar {O : Subalgebra ℂ C(X, ℂ)} (h : IsVar O) :
    ∃ e : X ≃ₜ NonPolarizableAndCovers.Pts O, ∀ x (f : O), (e x).hom f = f.1 x := by
  let ev : X → NonPolarizableAndCovers.Pts O := fun x =>
    ((ContinuousMap.evalAlgHom ℂ ℂ x).comp O.val : O →ₐ[ℂ] ℂ)
  have hi : Topology.IsEmbedding (fun (φ : NonPolarizableAndCovers.Pts O) (a : O) => φ.hom a) :=
    ⟨⟨rfl⟩, fun φ ψ hh => AlgHom.ext fun a => congrFun hh a⟩
  have he : Topology.IsEmbedding ev := hi.of_comp_iff.1 h.emb
  have hs : Function.Surjective ev := fun φ => by
    obtain ⟨x, hx⟩ := h.pts φ
    exact ⟨x, AlgHom.ext fun f => (hx f).symm⟩
  exact ⟨he.toHomeomorphOfSurjective hs, fun _ _ => rfl⟩

theorem mem_integralFunctions_iff_mem_intFun {O : Subalgebra ℂ C(X, ℂ)} (p : C(Y, X)) (p0 : C(Y, NonPolarizableAndCovers.Pts O))
    (hp : ∀ y (f : O), (p0 y).hom f = f.1 (p y)) (f : C(Y, ℂ)) :
    f ∈ IntegralFunctions O p ↔ f ∈ NonPolarizableAndCovers.IntFun p0 := by
  have key : ∀ (n : ℕ) (c : Fin n → O) (y : Y),
      (eval₂ (NonPolarizableAndCovers.pull p0) f (Polynomial.X ^ n + ∑ i, C (c i) * Polynomial.X ^ (i : ℕ))) y =
        f y ^ n + ∑ i, (c i).1 (p y) * f y ^ (i : ℕ) := by
    intro n c y
    simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow,
      ContinuousMap.add_apply, ContinuousMap.pow_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.mul_apply, ← hp]
    rfl
  constructor
  · rintro ⟨n, c, hc, h⟩
    refine ⟨Polynomial.X ^ n + ∑ i, C (⟨c i, hc i⟩ : O) * Polynomial.X ^ (i : ℕ),
      monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    ext y
    rw [key]
    exact h y
  · rintro ⟨q, hq, h⟩
    refine ⟨q.natDegree, fun i => (q.coeff i).1, fun i => (q.coeff i).2, fun y => ?_⟩
    rw [← key q.natDegree (fun i => q.coeff i) y,
      Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * Polynomial.X ^ i), ← hq.as_sum, h]
    rfl

theorem exists_ringHom_of_carriesFunctionsAlong {τ : ℂ ≃+* ℂ} {t : X ≃ X'} {O : Subalgebra ℂ C(X, ℂ)}
    {O' : Subalgebra ℂ C(X', ℂ)} (h : CarriesFunctionsAlong τ t (O : Set C(X, ℂ)) (O' : Set C(X', ℂ))) :
    ∃ θ : O' →+* O, Function.Bijective θ ∧ ∀ (f : O') x, f.1 (t x) = τ ((θ f).1 x) := by
  choose m hm hm' using h.2
  let θ0 : O' → O := fun f => ⟨m f.1 f.2, hm f.1 f.2⟩
  have h0 : ∀ (f : O') x, (θ0 f).1 x = τ.symm (f.1 (t x)) := fun f x => by
    rw [hm' f.1 f.2 x, RingEquiv.symm_apply_apply]
  let θ : O' →+* O :=
    { toFun := θ0
      map_one' := by ext x; rw [h0]; simp
      map_mul' := fun a b => by ext x; simp [h0]
      map_zero' := by ext x; rw [h0]; simp
      map_add' := fun a b => by ext x; simp [h0] }
  refine ⟨θ, ⟨fun a b hab => ?_, fun f => ?_⟩, fun f x => hm' f.1 f.2 x⟩
  · ext x
    obtain ⟨x, rfl⟩ := t.surjective x
    have : (θ0 a).1 x = (θ0 b).1 x := congrArg (fun g : O => g.1 x) hab
    rw [h0, h0] at this
    exact τ.symm.injective this
  · obtain ⟨f', hf', hf⟩ := h.1 f.1 f.2
    refine ⟨⟨f', hf'⟩, ?_⟩
    ext x
    change (θ0 _).1 x = _
    rw [h0, hf, RingEquiv.symm_apply_apply]

theorem exists_algebra_points_of_cover (H : NonPolarizableAndCovers.RiemannExistenceTheorem) {O : Subalgebra ℂ C(X, ℂ)} (h : IsVar O) (B : Type)
    [CommRing B] (g : O →+* B) (he : g.Etale) (hf : g.Finite) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (p : C(Z, X))
      (e : Z ≃ {φ : B →+* ℂ // ∀ c, φ (g (algebraMap ℂ O c)) = c}), IsFiniteCovering p ∧
      (∀ z (f : O), f.1 (p z) = (e z).1 (g f)) ∧ (∀ b, Continuous fun z => (e z).1 b) ∧
      ∀ f : C(Z, ℂ), f ∈ IntegralFunctions O p ↔ ∃ b, ∀ z, f z = (e z).1 b := by
  let : Algebra O B := g.toAlgebra
  let : Algebra ℂ B := (g.comp (algebraMap ℂ O)).toAlgebra
  have : IsScalarTower ℂ O B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := h.sm
  obtain ⟨ev, hev⟩ := exists_homeomorph_points_of_isVar h
  obtain ⟨h1, h2⟩ := H.2.1 O B he.toAlgebra hf
  obtain ⟨-, h3⟩ := H.2.2 O B he.toAlgebra hf
  let p : C(NonPolarizableAndCovers.Pts B, X) := ⟨ev.symm ∘ NonPolarizableAndCovers.Pts.res, ev.symm.continuous.comp NonPolarizableAndCovers.Pts.continuous_res⟩
  have hp : ∀ z (f : O), (NonPolarizableAndCovers.Pts.res z : NonPolarizableAndCovers.Pts O).hom f = f.1 (p z) := fun z f => by
    rw [← hev]; simp [p]
  refine ⟨NonPolarizableAndCovers.Pts B, inferInstance, p,
    { toFun := fun φ => ⟨φ.hom.toRingHom, fun c => φ.hom.commutes c⟩
      invFun := fun φ => (⟨φ.1, φ.2⟩ : B →ₐ[ℂ] ℂ)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, ⟨h1.homeomorph_comp ev.symm, fun x => ?_⟩,
    fun z f => (hp z f).symm, fun b => NonPolarizableAndCovers.Pts.continuous_eval b, fun f => ?_⟩
  · refine (Set.finite_coe_iff.1 (h2 (ev x))).subset fun z hz => ?_
    have hz : ev.symm (NonPolarizableAndCovers.Pts.res z) = x := hz
    simp [← hz]
  · rw [mem_integralFunctions_iff_mem_intFun p ⟨NonPolarizableAndCovers.Pts.res, NonPolarizableAndCovers.Pts.continuous_res⟩ hp, h3]
    exact exists_congr fun b => ⟨fun hb z => by rw [← hb]; rfl, fun hb => by ext z; exact (hb z).symm⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

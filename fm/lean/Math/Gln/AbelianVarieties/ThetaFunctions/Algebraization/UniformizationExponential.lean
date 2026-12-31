import Gln.AbelianVarieties.ThetaFunctions.Algebraization.UniformizationDefs
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.LawPart02
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.PolynomialLemmas
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.Coordinates
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.PolynomialContinuity
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Lattice
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.StructureMorphism
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.FixedField

namespace ThetaAlgebraization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial Five ThetaGeometricPoints
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : Qb →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : Fld} {A : AbVar K} {B : AbVar F} {c : Coord A.X ι} {c' : Coord B.X κ}
  {u : E →+ AdditiveValuedPoints A (e.comp (algebraMap K Qb))} {u' : E' →+ AdditiveValuedPoints B (e.comp (algebraMap F Qb))}
set_option linter.unusedSectionVars false
namespace UniformizationExponential

open Filter Topology

theorem at_ne {σ : K →+* ℂ} {P : AdditiveValuedPoints A σ} {x : ι → ℂ} (h : c.IsCoordinateVector P.mor x) : x ≠ 0 := by
  obtain ⟨j, -, h, -⟩ := h
  rintro rfl
  exact h.ne_zero rfl

theorem at_iff {σ : K →+* ℂ} {P Q : AdditiveValuedPoints A σ} {x y : ι → ℂ} (h : c.IsCoordinateVector P.mor x) (k : c.IsCoordinateVector Q.mor y) :
    P = Q ↔ ∃ a : ℂ, x = a • y := by
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => ?_⟩
  · obtain ⟨a, ha⟩ := (Coord.IsCoordinateVector.smul c k).1 (e ▸ h)
    exact ⟨a, ha⟩
  · have a0 : a ≠ 0 := fun z => at_ne h (by rw [e, z, zero_smul])
    exact AdditiveValuedPoints.ext (congrArg (·.left) (Coord.IsCoordinateVector.ext c (P := P.hom) (Q := Q.hom) h
      ((Coord.IsCoordinateVector.smul c k).2 ⟨Units.mk0 a a0, e⟩)))

theorem factor {R : Type} [CommRing R] {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) : ∃ Z : Γ(Y, U) →+* R,
      (∀ s, Z s = ev P U s) ∧ P = specMap Z ≫ hU.fromSpec := by
  refine ⟨(P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom, fun s => by
    rw [ev, dif_pos h]; rfl, ?_⟩
  change P = Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _
  rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp]
  simp

theorem hol (h : Tor e Λ f) (k : IsUniformization₂ e A c Λ f u) : ExponentialDifferentials.Hol u := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
  have d : ∀ i, DifferentiableAt ℂ (fun z => f z i) 0 := differentiableAt_pi.1 (h.diff 0)
  have n : ∀ᶠ z in 𝓝 0, f z j ≠ 0 := (d j).continuousAt.eventually_ne hj
  have m : ∀ z, f z j ≠ 0 → ⊤ ≤ (u z).mor ⁻¹ᵁ c.U j := fun z hz =>
    (Coord.IsCoordinateVector.chart c (k.co z) j).1.2 hz.isUnit
  choose Z z1 z2 using fun z hz => factor (c.aff j) (m z hz)
  let Z' : E → Γ(A.X.left, c.U j) →+* ℂ := fun z => if hz : f z j ≠ 0 then Z z hz else Z 0 hj
  have e1 : ∀ᶠ z in 𝓝 0, (∀ s, Z' z s = ev (u z).mor (c.U j) s) ∧
      (u z).mor = specMap (Z' z) ≫ (c.aff j).fromSpec := n.mono fun z hz => by
    simp only [Z', dif_pos hz]
    exact ⟨z1 z hz, z2 z hz⟩
  have e2 : ∀ s, DifferentiableAt ℂ (fun z => Z' z s) 0 := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun z => eval₂ (e.comp (algebraMap K Qb))
      (fun i => f z i / f z j) p) ?_ ((n.and e1).mono fun z hz => ?_)
    · clear hp
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [eval₂_add] using hp.fun_add hq
      | mul_X p i hp =>
        simpa only [eval₂_mul, eval₂_X] using hp.fun_mul (ExponentialDifferentials.differentiableAt_div_at_zero (d i) (d j) hj)
    · refine (hz.2.1 s).trans ((hp ℂ _ (u z).hom (m z hz.1)).trans ?_)
      congr 1
      funext i
      rw [(Coord.IsCoordinateVector.chart c (k.co z) j).2 hz.1.isUnit i, mul_div_cancel_left₀ _ hz.1]
      rfl
  refine ⟨u.map_zero, fun W s hs => ?_⟩
  obtain ⟨k1, k2⟩ := ExponentialDifferentials.hol_loc (c.aff j).fromSpec e2 (e1.self_of_nhds.2 ▸ hs) s
  exact ⟨(k1.and e1).mono fun x hx => hx.2.2 ▸ hx.1,
    k2.congr_of_eventuallyEq (e1.mono fun x hx => congrArg (ev · W s) hx.2)⟩

theorem cnt {X : Type} [Countable X] (g : ℂ → X) : ∃ s t, s ≠ t ∧ g s = g t := by
  by_contra! h
  exact not_injective_uncountable_countable (fun x : ℝ => g x) fun s t e =>
    by_contra fun n => h s t (fun k => n (Complex.ofReal_injective k)) e

theorem onto {G : Type} [AddCommGroup G] {v : E' →+ G} (hv : Countable v.ker) {M : E →L[ℂ] E'}
    (h : ∀ y, ∃ z, v (M z) = v y) : Function.Surjective M := fun y => by
  choose z hz using h
  obtain ⟨s, t, ne, k⟩ := cnt (fun s : ℂ =>
    (⟨M (z (s • y)) - s • y, by rw [AddMonoidHom.mem_ker, map_sub, hz, sub_self]⟩ : v.ker))
  refine ⟨(s - t)⁻¹ • (z (s • y) - z (t • y)), ?_⟩
  rw [map_smul, map_sub, sub_eq_sub_iff_sub_eq_sub.1 (congrArg Subtype.val k), ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 ne)]

theorem countable (h : Tor e Λ f) : Countable Λ := by
  obtain ⟨b, rfl⟩ := h.basis
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))

theorem exists_lin {σ : K →+* ℂ} {V : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ AdditiveValuedPoints A σ} (hv : IsExp t v) {w : E →+ AdditiveValuedPoints A σ} (hw : ExponentialDifferentials.Hol w)
    (s : Function.Surjective w) : ∃ M : E →L[ℂ] (Fin (dim A) → ℂ), Function.Surjective M ∧
      ∀ z, w z = v (M z) := by
  have k := (ExponentialDifferentials.main hv).2.2 _ w _ hw (hasFDerivAt_pi.2 fun i => (hw.hol _ (t i) (by
    rw [map_zero, ← v.map_zero]; exact hv.mem)).2.hasFDerivAt)
  have := (ExponentialDifferentials.main hv).1.1
  exact ⟨_, onto (TopologicalSpace.separableSpace_iff_countable.1 inferInstance) fun y =>
    (s (v y)).imp fun z hz => (k z).symm.trans hz, k⟩

theorem exists_equiv (h : Tor e Λ f) (k : IsUniformization₂ e A c Λ f u) {V : A.X.left.Opens}
    {t : Fin (dim A) → Γ(A.X.left, V)}
    {v : (Fin (dim A) → ℂ) →+ AdditiveValuedPoints A (e.comp (algebraMap K Qb))} (hv : IsExp t v) :
    ∃ M : E ≃L[ℂ] (Fin (dim A) → ℂ), ∀ z, u z = v (M z) := by
  obtain ⟨M, h1, h2⟩ := exists_lin hv (hol h k) k.surj
  have := countable h
  refine ⟨(LinearEquiv.ofBijective M.toLinearMap ⟨(injective_iff_map_eq_zero M).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv, h2⟩
  obtain ⟨s, t, ne, e⟩ := cnt (fun s : ℂ => (⟨s • z, by
    rw [← k.ker, AddMonoidHom.mem_ker, h2, map_smul, hz, smul_zero, map_zero]⟩ : Λ))
  exact by_contra fun z0 => ne (smul_left_injective ℂ z0 (congrArg Subtype.val e))

end UniformizationExponential

open UniformizationExponential

theorem map_inj (A : AbVar K) (e : Qb →+* ℂ) :
    Function.Injective fun P : Geo A => AdditiveValuedPoints.map A e rfl P :=
  ptMap_injective A e rfl

theorem IsUniformization₂.geo (k : IsUniformization₂ e A c Λ f u) (z : E) : (∃ P : Geo A, AdditiveValuedPoints.map A e rfl P = u z) ↔
    ∃ (c : ℂ) (y : ι → Qb), f z = c • fun i => e (y i) := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨y, hy⟩ := c.exists_at P.mor
    obtain ⟨a, ha⟩ := (at_iff (k.co z) (Q := AdditiveValuedPoints.map A e rfl P) (Coord.IsCoordinateVector.map c e hy)).1 hP.symm
    exact ⟨a, y, ha⟩
  · rintro ⟨a, y, h⟩
    have a0 : a ≠ 0 := fun z0 => at_ne (k.co z) (by rw [h, z0, zero_smul])
    obtain ⟨Q, -, h2⟩ := Coord.IsCoordinateVector.descend c (algebraMap K Qb) e (P := (u z).hom) (x := y)
      ((Coord.IsCoordinateVector.smul c (k.co z)).2 ⟨(Units.mk0 a a0)⁻¹, by
        rw [h, eq_inv_smul_iff]; rfl⟩)
    exact ⟨Additive.ofMul Q, AdditiveValuedPoints.ext h2⟩

theorem IsUniformization₂.gal (k : IsUniformization₂ e A c Λ f u) {g : Gal K} {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g.1 x))
    {P : Geo A} {z : E} (hP : AdditiveValuedPoints.map A e rfl P = u z) (w : E) :
    AdditiveValuedPoints.map A e rfl (g • P) = u w ↔ ∃ c : ℂ, (fun i => σ (f z i)) = c • f w := by
  refine at_iff ?_ (k.co w)
  have := Coord.IsCoordinateVector.map c (σ : ℂ →+* ℂ) (k.co z)
  rw [← hP, ptMap_mor, ← Category.assoc, StructureMorphism.specMap_comp,
    show (σ : ℂ →+* ℂ).comp e = e.comp (g.1 : Qb →+* Qb) from RingHom.ext hσ, ← StructureMorphism.specMap_comp,
    Category.assoc] at this
  exact this

theorem IsUniformization₂.dim (h : Tor e Λ f) (k : IsUniformization₂ e A c Λ f u) : dim A = Module.finrank ℂ E := by
  obtain ⟨a⟩ := expExists K A
  obtain ⟨v, hv⟩ := a.exp (e.comp (algebraMap K Qb))
  obtain ⟨M, -⟩ := exists_equiv h k hv
  simpa using M.toLinearEquiv.finrank_eq.symm

theorem IsUniformization₂.exp (h : Tor e Λ f) (k : IsUniformization₂ e A c Λ f u) {I : Type} [Fintype I]
    {U : A.X.left.Opens} {t : I → Γ(A.X.left, U)}
    {w : (I → ℂ) →+ AdditiveValuedPoints A (e.comp (algebraMap K Qb))} (hw : IsExp t w) :
    ∃ T : (I → ℂ) ≃L[ℂ] E, ∀ z, w z = u (T z) := by
  obtain ⟨a⟩ := expExists K A
  obtain ⟨v, hv⟩ := a.exp (e.comp (algebraMap K Qb))
  obtain ⟨M, hM⟩ := exists_equiv h k hv
  obtain ⟨N, h1, h2⟩ := exists_lin hv (ExponentialDifferentials.hol_of hw) hw.surj
  refine ⟨(LinearEquiv.ofBijective N.toLinearMap ⟨(injective_iff_map_eq_zero N).2 fun z hz => ?_,
    h1⟩).toContinuousLinearEquiv.trans M.symm, fun z => (h2 z).trans ?_⟩
  · have d := hw.deriv.comp_hasDerivAt_of_eq (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).smul_const z)
      (by simp)
    have e0 : ∀ s : ℂ, w (s • z) = 0 := fun s => by
      rw [h2, map_smul, hz, smul_zero, map_zero]
    simp only [Function.comp_def, e0] at d
    simpa using d.unique (hasDerivAt_const _ _)
  · rw [hM, ContinuousLinearEquiv.trans_apply, M.apply_symm_apply]
    rfl

end ThetaAlgebraization

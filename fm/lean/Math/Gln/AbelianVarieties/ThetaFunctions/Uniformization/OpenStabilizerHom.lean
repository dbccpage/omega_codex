import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexEmbedding
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ConjugateExponentialStatement
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Conjugate
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChangeMorphism
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizer
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.OpenStabilizer
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChange
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ExponentialLatticeStatement
import Gln.AbelianVarieties.ThetaFunctions.TorusEmbedding.Defs

namespace ThetaUniformization.OpenStabilizer₃

open TorusMeromorphicFunctions
open Five ThetaGeometricPoints Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem pt_map_map_eq {K : Fld} {A : AbVar K} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : AdditiveValuedPoints A i) :
    AdditiveValuedPoints.map A ψ' h' (AdditiveValuedPoints.map A ψ h P) = AdditiveValuedPoints.map A χ h'' P := by
  subst w
  apply AdditiveValuedPoints.ext
  show CategoryTheory.CategoryStruct.comp (specMap ψ')
    (CategoryTheory.CategoryStruct.comp (specMap ψ) P.mor) = _
  rw [← CategoryTheory.Category.assoc, StructureMorphism.specMap_comp]
  rfl

variable {K : Fld} {A : AbVar K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits ValuativeLift ComplexPointConvergence TensorProduct ExponentialDifferentials
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem ext_lin {F : Fld} {B : AbVar F} {φ : ThetaGeometricPoints.Geo A →+ ThetaGeometricPoints.Geo B} (h : IsAlg φ) (a : Chart A) (b : Chart B) :
    ∃ J : Matrix (Fin (dim B)) (Fin (dim A)) Qb, ∀ (e : Qb →+* ℂ) σ σ' (p : e.comp (algebraMap K Qb) = σ)
      (p' : e.comp (algebraMap F Qb) = σ') (u : _ →+ AdditiveValuedPoints A σ) (v : _ →+ AdditiveValuedPoints B σ'), IsExp a.t u → IsExp b.t v →
        ∀ z, GeometricBaseChange.ext h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := et_dim A
  have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, hu₀⟩ := a.exp (e₀.comp (algebraMap K Qb))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F Qb))
  obtain ⟨c, hc⟩ := C.jac (C.origin.1 (u₀.map_zero ▸ hu₀.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] Qb)) ⟶ GeometricBaseChange.bar A := pullback.lift
    (sp (includeLeft (R := K) (S := K) (B := Qb)).toRingHom ≫ lf C.θ)
    (sp (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show lf C.θ ≫ A.X.hom = sp (algebraMap K C.S) from Over.w C.θ,
        ← sp_comp, ← sp_comp]
      exact congrArg sp (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : Qb →+* Ω) (P : AdditiveValuedPoints A (e.comp (algebraMap K Qb)))
      (w : C.S ⊗[K] Qb →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) → (∀ q, w (1 ⊗ₜ q) = e q) →
      P.mor = sp z ≫ lf C.θ → (GeometricBaseChange.ext h e rfl rfl P).mor = sp w ≫ j ≫ GeometricBaseChange.mor h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ GeometricBaseChange.mor h) (pullback.hom_ext ?_ ?_)
    · rw [GeometricBaseChange.sec_fst, Category.assoc, pullback.lift_fst, ← Category.assoc, ← sp_comp, h3]
      exact congrArg (sp · ≫ _) (RingHom.ext h1).symm
    · rw [GeometricBaseChange.sec_snd, Category.assoc, pullback.lift_snd, ← sp_comp]
      exact congrArg sp (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (sp (productMap ((Algebra.ofId K Qb).comp C.o) (AlgHom.id K Qb)).toRingHom ≫
      j ≫ GeometricBaseChange.mor h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id Qb) 0 _ ((Algebra.ofId K Qb).comp C.o).toRingHom (by simp) (by simp)
      (congrArg lf C.one_eq), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (AdditiveValuedPoints.map B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (sp e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    cot (comb_tensor C.o fun a => comb_etale (n := dim A) C.o.toRingHom a 0) _ h0 (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K Qb), ?_⟩
  rintro e _ _ rfl rfl u v hu hv z
  obtain ⟨L, M, l1, l2, l3⟩ := hc _ _ u (hol_of hu)
  obtain rfl := hu.deriv.unique l2
  obtain ⟨-, c2⟩ := unit_of l3
  obtain ⟨Z, z0, z1, z2, z3⟩ := C.exists_Z (hol_of hu)
  obtain ⟨Y, y1, y2⟩ : ∃ Y : _ → C.S ⊗[K] Qb →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K Qb)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, z1 x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have y3 : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← y1, ← y2 x, ← map_mul]
    simp
  have y4 : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [y3] using (z2 a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have y0 : Y 0 = e.comp (productMap ((Algebra.ofId K Qb).comp C.o) (AlgHom.id K Qb)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [y3, z0]
      | add a b h k => simp only [map_add, h, k]
  have y5 : ∀ᶠ x in 𝓝 0, (((GeometricBaseChange.ext h e rfl rfl).comp u) x).mor = sp (Y x) ≫ j ≫ GeometricBaseChange.mor h :=
    z3.mono fun x hx => key e _ _ _ (y1 x) (y2 x) hx
  have hw : Hol ((GeometricBaseChange.ext h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨k1, k2⟩ := hol_loc _ y4 (y5.self_of_nhds ▸ hs) s
    exact ⟨(k1.and y5).mono fun x hx => hx.2 ▸ hx.1,
      k2.congr_of_eventuallyEq (y5.mono fun x hx => congrArg (ev · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.hol _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact hv.mem)).2.hasFDerivAt
  refine ((ExponentialDifferentials.main hv).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i => ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.t l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (z3.mono fun x hx => by simp only [hx, C.ev_s])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (y5.mono fun x hx => congrArg (ev · b.U (b.t i)) hx), hc' i e _ Y y0 y2 y4, Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, y1, ← k, Et.t]

theorem lin_zero {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H] [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (d : TorusEmbedding.HasDiscreteKernel u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ, smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ := Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end ThetaUniformization.OpenStabilizer₃

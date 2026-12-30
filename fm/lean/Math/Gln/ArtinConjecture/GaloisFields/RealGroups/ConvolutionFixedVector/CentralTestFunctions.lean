import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.CentralConvolution
set_option autoImplicit false
open Matrix MeasureTheory Filter
open scoped Topology
noncomputable section
namespace ArtinGaloisProofs.HarishChandraConvolution
open ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N : ℕ}

abbrev ComplexMatrixAlgebra (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev InvertibleComplexMatrix (N : ℕ) := {g : ComplexMatrixAlgebra N // IsUnit g.det}

open Classical in
def ext (f : InvertibleComplexMatrix N → ℂ) (g : ComplexMatrixAlgebra N) : ℂ := if h : IsUnit g.det then f ⟨g, h⟩ else 0

theorem ext_apply (f : InvertibleComplexMatrix N → ℂ) {g : ComplexMatrixAlgebra N} (h : IsUnit g.det) : ext f g = f ⟨g, h⟩ := by
  unfold ext
  rw [dif_pos h]

theorem ext_add (f f' : InvertibleComplexMatrix N → ℂ) (g : ComplexMatrixAlgebra N) : ext (f + f') g = ext f g + ext f' g := by
  by_cases h : IsUnit g.det
  · simp only [ext_apply _ h, Pi.add_apply]
  · unfold ext
    simp only [dif_neg h, add_zero]

theorem ext_smul (c : ℂ) (f : InvertibleComplexMatrix N → ℂ) (g : ComplexMatrixAlgebra N) : ext (c • f) g = c * ext f g := by
  by_cases h : IsUnit g.det
  · simp only [ext_apply _ h, Pi.smul_apply, smul_eq_mul]
  · unfold ext
    simp only [dif_neg h, mul_zero]

theorem isOpen_gl : IsOpen {x : ComplexMatrixAlgebra N | IsUnit x.det} := by
  simp only [isUnit_iff_ne_zero]
  exact isOpen_ne.preimage (Continuous.matrix_det continuous_id)

theorem rightConvolution_congr {h w w' : ComplexMatrixAlgebra N → ℂ} (hs : TestGL h)
    (e : ∀ y : ComplexMatrixAlgebra N, IsUnit y.det → w y = w' y) {g : ComplexMatrixAlgebra N} (hg : IsUnit g.det) :
    RightConvolutionAction h w g = RightConvolutionAction h w' g := by
  unfold RightConvolutionAction
  congr 1
  funext x
  by_cases hx : h (Matrix.of x) = 0
  · simp [hx]
  · have : IsUnit (Matrix.of x).det := hs.2.2 (subset_tsupport h hx)
    rw [e _ (by rw [Matrix.det_mul]; exact hg.mul this)]

theorem integ {h w : ComplexMatrixAlgebra N → ℂ} (hs : TestGL h) (hw : ContinuousOn w {g | IsUnit g.det})
    {g : ComplexMatrixAlgebra N} (hg : IsUnit g.det) :
    Integrable (fun x : Fin N → Fin N → ℂ => h (Matrix.of x) * w (g * Matrix.of x)) := by
  have hc : Continuous (fun x : ComplexMatrixAlgebra N => h x * w (g * x)) := by
    apply continuous_of_tsupport
    intro x hx
    have hx' : IsUnit x.det := hs.2.2 (tsupport_mul_subset_left hx)
    have hgx : IsUnit (g * x).det := by rw [Matrix.det_mul]; exact hg.mul hx'
    have h1 : ContinuousAt w (g * x) := hw.continuousAt (isOpen_gl.mem_nhds hgx)
    have h2 : Continuous (fun y : ComplexMatrixAlgebra N => g * y) := continuous_const.matrix_mul continuous_id
    exact hs.1.continuous.continuousAt.mul (ContinuousAt.comp' h1 h2.continuousAt)
  have hk : HasCompactSupport (fun x : ComplexMatrixAlgebra N => h x * w (g * x)) := hs.2.1.mul_right
  exact Continuous.integrable_of_hasCompactSupport (X := Fin N → Fin N → ℂ) hc hk

variable (F : Submodule ℂ (InvertibleComplexMatrix N → ℂ))

def Rel (h : ComplexMatrixAlgebra N → ℂ) (S : Module.End ℂ F) : Prop :=
  ∀ (f : F) (g : InvertibleComplexMatrix N), ((S f : F) : InvertibleComplexMatrix N → ℂ) g = RightConvolutionAction h (ext (f : InvertibleComplexMatrix N → ℂ)) g.1

def Good (h : ComplexMatrixAlgebra N → ℂ) : Prop := TestGL h ∧ IsUnitaryConjInvariant h

theorem good_smul {h : ComplexMatrixAlgebra N → ℂ} (c : ℂ) (hh : Good h) : Good (fun x => c * h x) := by
  refine ⟨⟨contDiff_const.mul hh.1.1, hh.1.2.1.mul_left, ?_⟩, ?_⟩
  · exact (tsupport_mul_subset_right).trans hh.1.2.2
  · intro k hk x
    simp [hh.2 k hk x]

theorem good_add {h h' : ComplexMatrixAlgebra N → ℂ} (a : Good h) (b : Good h') : Good (fun x => h x + h' x) := by
  refine ⟨⟨a.1.1.add b.1.1, a.1.2.1.add b.1.2.1, ?_⟩, ?_⟩
  · exact (tsupport_add h h').trans (Set.union_subset a.1.2.2 b.1.2.2)
  · intro k hk x
    simp [a.2 k hk x, b.2 k hk x]

variable {F}

theorem exists_rel (hF : ∀ f ∈ F, ContinuousOn (ext f) {g | IsUnit g.det})
    (hst : ∀ h, Good h → ∀ f ∈ F, (fun g : InvertibleComplexMatrix N => RightConvolutionAction h (ext f) g.1) ∈ F)
    {h : ComplexMatrixAlgebra N → ℂ} (hh : Good h) : ∃ S : Module.End ℂ F, Rel F h S := by
  refine ⟨{ toFun := fun f => ⟨_, hst h hh f.1 f.2⟩, map_add' := ?_, map_smul' := ?_ }, fun f g => rfl⟩
  · intro f f'
    apply Subtype.ext
    funext g
    show RightConvolutionAction h (ext ((f : InvertibleComplexMatrix N → ℂ) + f')) g.1 = RightConvolutionAction h (ext f.1) g.1 + RightConvolutionAction h (ext f'.1) g.1
    simp only [RightConvolutionAction, ext_add, mul_add]
    exact integral_add (integ hh.1 (hF _ f.2) g.2) (integ hh.1 (hF _ f'.2) g.2)
  · intro c f
    apply Subtype.ext
    funext g
    show RightConvolutionAction h (ext (c • (f : InvertibleComplexMatrix N → ℂ))) g.1 = c * RightConvolutionAction h (ext f.1) g.1
    simp only [RightConvolutionAction, ext_smul, mul_left_comm _ c]
    exact integral_const_mul c _

theorem rel_add (hF : ∀ f ∈ F, ContinuousOn (ext f) {g | IsUnit g.det})
    {h h' : ComplexMatrixAlgebra N → ℂ} {S S' : Module.End ℂ F} (a : Good h) (b : Good h')
    (r : Rel F h S) (r' : Rel F h' S') : Rel F (fun x => h x + h' x) (S + S') := by
  intro f g
  show ((S f : F) : InvertibleComplexMatrix N → ℂ) g + ((S' f : F) : InvertibleComplexMatrix N → ℂ) g = _
  rw [r f g, r' f g]
  simp only [RightConvolutionAction, add_mul]
  exact (integral_add (integ a.1 (hF _ f.2) g.2) (integ b.1 (hF _ f.2) g.2)).symm

theorem rel_smul {h : ComplexMatrixAlgebra N → ℂ} {S : Module.End ℂ F} (c : ℂ) (r : Rel F h S) :
    Rel F (fun x => c * h x) (c • S) := by
  intro f g
  show c * ((S f : F) : InvertibleComplexMatrix N → ℂ) g = _
  rw [r f g]
  simp only [RightConvolutionAction, mul_assoc]
  exact (integral_const_mul c _).symm

theorem rel_mul (hC : TestFunctionConvolution) (hF : ∀ f ∈ F, ContinuousOn (ext f) {g | IsUnit g.det})
    {h h' : ComplexMatrixAlgebra N → ℂ} {S S' : Module.End ℂ F} (a : Good h) (b : Good h')
    (r : Rel F h S) (r' : Rel F h' S') : Good (matrixConvolution h h') ∧ Rel F (matrixConvolution h h') (S * S') := by
  obtain ⟨t, k, e⟩ := hC N h h' a.1 b.1
  refine ⟨⟨t, k a.2 b.2⟩, fun f g => ?_⟩
  show ((S (S' f) : F) : InvertibleComplexMatrix N → ℂ) g = _
  rw [r (S' f) g, ← e _ (hF _ f.2) g.1 g.2]
  apply rightConvolution_congr a.1 ?_ g.2
  intro y hy
  rw [ext_apply _ hy]
  exact r' f ⟨y, hy⟩

theorem exists_inv [FiniteDimensional ℂ F] (hC : TestFunctionConvolution)
    (hF : ∀ f ∈ F, ContinuousOn (ext f) {g | IsUnit g.det})
    (hst : ∀ h, Good h → ∀ f ∈ F, (fun g : InvertibleComplexMatrix N => RightConvolutionAction h (ext f) g.1) ∈ F)
    (φ : ℕ → ComplexMatrixAlgebra N → ℂ) (hφ : ∀ n, Good (φ n))
    (hlim : ∀ f ∈ F, ∀ g : InvertibleComplexMatrix N, Tendsto (fun n => RightConvolutionAction (φ n) (ext f) g.1) atTop (𝓝 (f g))) :
    ∃ h, Good h ∧ Rel F h 1 := by
  choose T hT using fun n => exists_rel hF hst (hφ n)
  have ht : ∀ f : F, Tendsto (fun n => T n f) atTop (𝓝 f) := by
    intro f
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro g
    simpa only [hT _ f g] using hlim f.1 f.2 g
  let b := Module.finBasis ℂ F
  have hm : Tendsto (fun n => LinearMap.toMatrix b b (T n)) atTop (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h1 := ((b.coord i).continuous_of_finiteDimensional.tendsto (b j)).comp (ht (b j))
    simpa [Function.comp_def, LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply,
      eq_comm] using h1
  have hd : Tendsto (fun n => (LinearMap.toMatrix b b (T n)).det) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((Continuous.matrix_det continuous_id).tendsto 1).comp hm
  obtain ⟨n, hn⟩ := (hd.eventually_ne one_ne_zero).exists
  rw [LinearMap.det_toMatrix] at hn
  set U := T n with hU
  set p := U.charpoly with hp
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0
    apply hn
    rw [LinearMap.det_eq_sign_charpoly_coeff, ← hp, h0, mul_zero]
  have key : ∀ q : Polynomial ℂ, ∃ h, Good h ∧ Rel F h (U * Polynomial.aeval U q) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q q' i1 i2 =>
      obtain ⟨h, a, r⟩ := i1
      obtain ⟨h', a', r'⟩ := i2
      exact ⟨_, good_add a a', by rw [map_add, mul_add]; exact rel_add hF a a' r r'⟩
    | monomial k c =>
      have hp : ∃ h, Good h ∧ Rel F h (U ^ (k + 1)) := by
        induction k with
        | zero => exact ⟨φ n, hφ n, by rw [zero_add, pow_one]; exact hT n⟩
        | succ k ih =>
          obtain ⟨h, a, r⟩ := ih
          rw [pow_succ']
          exact ⟨_, rel_mul hC hF (hφ n) a (hT n) r⟩
      obtain ⟨h, a, r⟩ := hp
      refine ⟨_, good_smul c a, ?_⟩
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, mul_smul_comm, ← pow_succ']
      exact rel_smul c r
  have e := LinearMap.aeval_self_charpoly U
  rw [← hp, ← Polynomial.X_mul_divX_add p, map_add, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at e
  obtain ⟨h, a, r⟩ := key p.divX
  refine ⟨_, good_smul (-(p.coeff 0)⁻¹) a, ?_⟩
  have := rel_smul (-(p.coeff 0)⁻¹) r
  have e2 : U * Polynomial.aeval U p.divX = -(p.coeff 0 • 1) :=
    eq_neg_of_add_eq_zero_left (G := Module.End ℂ F) e
  have e3 : (-(p.coeff 0)⁻¹) • (U * Polynomial.aeval U p.divX) = 1 := by
    rw [e2]
    apply LinearMap.ext
    intro f
    simp [smul_smul, hc0]
  rwa [e3] at this

end ArtinGaloisProofs.HarishChandraConvolution

namespace ArtinGalois.EllipticWhittakerLocal
open ArtinGaloisProofs.HarishChandraConvolution
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem cayleyHamiltonOfConvolution_holds : ArtinGalois.EllipticWhittakerLocal.CayleyHamiltonOfConvolution := by
  unfold ArtinGalois.EllipticWhittakerLocal.CayleyHamiltonOfConvolution
  intro hC N E hfin hcont φ hφ hlim hst v hv
  let res : E →ₗ[ℂ] (InvertibleComplexMatrix N → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (Subtype.val : InvertibleComplexMatrix N → ComplexMatrixAlgebra N)).comp E.subtype
  have hres : ∀ w : E, ∀ y : ComplexMatrixAlgebra N, IsUnit y.det → ext (res w) y = (w : ComplexMatrixAlgebra N → ℂ) y := by
    intro w y hy
    rw [ext_apply _ hy]
    rfl
  have hF : ∀ f ∈ LinearMap.range res, ContinuousOn (ext f) {g | IsUnit g.det} := by
    rintro _ ⟨w, rfl⟩
    exact (hcont _ w.2).congr (hres w)
  have hst' : ∀ h, Good h → ∀ f ∈ LinearMap.range res,
      (fun g : InvertibleComplexMatrix N => RightConvolutionAction h (ext f) g.1) ∈ LinearMap.range res := by
    rintro h hh _ ⟨w, rfl⟩
    obtain ⟨w', hw', e⟩ := hst h hh.1 hh.2 w.1 w.2
    refine ⟨⟨w', hw'⟩, funext fun g => ?_⟩
    show w' g.1 = RightConvolutionAction h (ext (res w)) g.1
    rw [rightConvolution_congr hh.1 (hres w) g.2, e g.1 g.2]
  have hl : ∀ f ∈ LinearMap.range res, ∀ g : InvertibleComplexMatrix N,
      Tendsto (fun n => RightConvolutionAction (φ n) (ext f) g.1) atTop (𝓝 (f g)) := by
    rintro _ ⟨w, rfl⟩ g
    simp only [fun n => rightConvolution_congr (hφ n).1 (hres w) g.2]
    exact hlim w.1 w.2 g.1 g.2
  obtain ⟨h, hg, hr⟩ := exists_inv hC hF hst' φ hφ hl
  refine ⟨h, hg.1, fun g hg' => ?_⟩
  have e := hr ⟨res ⟨v, hv⟩, LinearMap.mem_range_self _ _⟩ ⟨g, hg'⟩
  rw [rightConvolution_congr hg.1 (hres ⟨v, hv⟩) hg'] at e
  exact e

end ArtinGalois.EllipticWhittakerLocal

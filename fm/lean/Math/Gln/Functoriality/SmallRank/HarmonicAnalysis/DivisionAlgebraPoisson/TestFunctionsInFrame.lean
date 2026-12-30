import Gln.Functoriality.SmallRank.HarmonicAnalysis.DivisionAlgebraPoisson.LatticeSums
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField MeasureTheory
open AutomorphicRepresentationsGL (RP CP GA)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped SimpleTraceFormula.BoundedConductorFiniteness
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
  {S : Finset (Pl E)} (f : Fr A S) {Φ0 : RankinSelbergTheory.AdelicRowVector E ι → ℂ}
omit [FiniteDimensional E B] [Algebra.IsCentral E B] in
theorem u_fst (x : DivisionAlgebraAdelicUnits A) (i : A.I) : (u A x).1 i = (x.1 i).val := rfl
omit [FiniteDimensional E B] [Algebra.IsCentral E B] in
theorem u_snd (x : DivisionAlgebraAdelicUnits A) : (u A x).2 = x.2.val := rfl
omit [FiniteDimensional E B] [Algebra.IsCentral E B] in
theorem toAlgebra_rationalUnits_fst (ξ : Bˣ) (i : A.I) : (u A (rationalUnits A ξ)).1 i = (rB A (ξ : B)).1 i := rfl
omit [FiniteDimensional E B] [Algebra.IsCentral E B] in
theorem toAlgebra_rationalUnits_snd (ξ : Bˣ) : (u A (rationalUnits A ξ)).2 = (rB A (ξ : B)).2 := rfl
omit [FiniteDimensional E B] [Algebra.IsCentral E B] in
theorem toAlgebra_rationalUnits (ξ : Bˣ) : u A (rationalUnits A ξ) = rB A (ξ : B) := Prod.ext (funext (toAlgebra_rationalUnits_fst A ξ)) (toAlgebra_rationalUnits_snd A ξ)
omit [FiniteDimensional E B] [Algebra.IsCentral E B] in
theorem u_apply (x : DivisionAlgebraAdelicUnits A) : u A x = (fun i => (x.1 i).val, x.2.val) :=
  Prod.ext (funext (u_fst A x)) (u_snd A x)
omit [FiniteDimensional E B] [Algebra.IsCentral E B] in
theorem u_cont : Continuous (u A) :=
  Continuous.prodMk (continuous_pi fun i => Units.continuous_val.comp ((continuous_apply i).comp continuous_fst))
    (Units.continuous_val.comp continuous_snd)
omit [FiniteDimensional E B] [Algebra.IsCentral E B] in
theorem continuous_frameInclusion : Continuous f.j :=
  f.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
theorem continuous_frameCoords_testFunction : Continuous (ka e hn hd f) :=
  (continuous_adelicCoordinates₂ A e hn hd).comp ((u_cont A).comp (continuous_frameInclusion A f))
omit [FiniteDimensional E B] [Algebra.IsCentral E B] in
theorem frameEquiv_frameInclusion (g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) : f.e (f.j g) = (g, 1) := f.e.apply_symm_apply _
omit [Algebra.IsCentral E B] in
theorem away_inf (w : DivisionAlgebraAdelicUnits A) : (f.j (f.e w).1).1 = w.1 := by
  have h1 := f.inf w
  have h2 := f.inf (f.j (f.e w).1)
  rw [frameEquiv_frameInclusion] at h2
  exact (DivisionAlgebraAdeles.archimedeanGLEquiv A).injective (h2.symm.trans h1)
omit [Algebra.IsCentral E B] in
theorem away_fin (w : DivisionAlgebraAdelicUnits A) (v : Pl E) (hv : v ∉ S) : prB v (f.j (f.e w).1).2 = prB v w.2 := by
  have h1 := f.fin w v hv
  have h2 := f.fin (f.j (f.e w).1) v hv
  rw [frameEquiv_frameInclusion] at h2
  exact Units.map_injective (f := (f.ψ v hv).toRingEquiv.toRingHom.toMonoidHom)
    (f.ψ v hv).toRingEquiv.injective (h2.symm.trans h1)
omit [IsTotallyComplex E] [Algebra.IsCentral E B] in
theorem ev_repr (v : Pl E) (x : Ad E ⊗[E] B) (j : ι) :
    DefiniteUnitaryGroup.ev v ((e.baseChange (Ad E)).repr x j) = (e.baseChange (DefiniteUnitaryGroup.Ew E v)).repr (DefiniteUnitaryGroup.pr B v x) j := by
  rw [DivisionAlgebraAdeles.repr_localProj]; rfl
theorem away (w : DivisionAlgebraAdelicUnits A) (j : ι) :
    (cf A e hn hd (u A w) j - ka e hn hd f (f.e w).1 j).1 = 0 ∧
      ∀ v ∉ S, DefiniteUnitaryGroup.ev v (cf A e hn hd (u A w) j - ka e hn hd f (f.e w).1 j).2 = 0 := by
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [ka, cf, u_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, away_inf, Prod.fst_sub, sub_self]
  · have hp : DefiniteUnitaryGroup.pr B v (f.j (f.e w).1).2.val = DefiniteUnitaryGroup.pr B v w.2.val := congrArg Units.val (away_fin A f w v hv)
    simp only [ka, cf, u_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_sub, map_sub, ev_repr, hp, sub_self]
theorem sum_repr_tmul_eq_localProj (v : Pl E) (x : Ad E ⊗[E] B) :
    (∑ j, DefiniteUnitaryGroup.ev v ((e.baseChange (Ad E)).repr x j) ⊗ₜ[E] e j : LocalAlgebraAt B v) = DefiniteUnitaryGroup.pr B v x := by
  conv_rhs => rw [← (e.baseChange (DefiniteUnitaryGroup.Ew E v)).sum_repr (DefiniteUnitaryGroup.pr B v x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ev_repr, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
theorem testFunction_coords_eq_tensorFunction (hS : ∀ y t : RankinSelbergTheory.AdelicRowVector E ι, (∀ j, (t j).1 = 0 ∧ ∀ v ∉ S, DefiniteUnitaryGroup.ev v (t j).2 = 0) → Φ0 (y + t) = Φ0 y)
    (m : S → ℕ) (w : DivisionAlgebraAdelicUnits A) :
    PhV e S Φ0 m (cf A e hn hd (u A w)) = PoissonOperatorIdentity.PrincipalUnitTensorFunction f (fun g => Φ0 (ka e hn hd f g)) m w := by
  unfold PhV PoissonOperatorIdentity.PrincipalUnitTensorFunction
  congr 1
  · have := hS (ka e hn hd f (f.e w).1) (cf A e hn hd (u A w) - ka e hn hd f (f.e w).1)
      (fun j => away A e hn hd f w j)
    rwa [add_sub_cancel] at this
  · refine Finset.prod_congr rfl fun v _ => ?_
    congr 1
    have h2 : ∀ j, (cf A e hn hd (u A w) j).2 = (e.baseChange (Ad E)).repr w.2.val j := fun j => by
      simp [cf, u_apply]
    simp only [h2, sum_repr_tmul_eq_localProj, f.ram]
    rfl
end SimpleTraceFormula.DivisionAlgebraPoissonSum

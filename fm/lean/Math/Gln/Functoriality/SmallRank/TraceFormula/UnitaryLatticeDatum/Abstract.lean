import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.TraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.AdelicSplitting
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.MatrixFrames
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumSpectrum
open UnitaryBaseChange.FlathDecompositionLemmas
theorem unitaryRep_irreducible {G : Type} [Group G] [TopologicalSpace G] (X : URep G) : IsIrreducibleUnitaryRep X := by
  have := X.nontriv
  refine ⟨⟨isClosed_univ, fun _ _ _ => trivial⟩, top_ne_bot, fun W _ h => X.irr W h.1 h.2⟩
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {Z : Submodule ℂ g.π.E}
theorem comp_ (lg : HasCompactOpenSubgroupBasis Gf) (hZ : g.π.IrrSub Z) : ∃ X : URep G, IsIrreducibleUnitaryRep X ∧ IsArchComponent g X Z :=
  let ⟨X, o⟩ := exX g lg hZ
  ⟨X, unitaryRep_irreducible X, o⟩
variable {s₀ : G} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
theorem cochain_eq_zero_of_card_ne_degree (lg : HasCompactOpenSubgroupBasis Gf) (h : IsHarm g w s₀ M i I) (hZ : g.π.IrrSub Z) {X : URep G} (o : IsArchComponent g X Z) (D : ℕ)
    (hX : ∀ c, IsHarmonicInvariantCochain w (ur X) c → ∀ p, p.1.card ≠ D → c p = 0) (y) (hy : ∀ p, i y p ∈ Z) :
    ∀ p, p.1.card ≠ D → i y p = 0 := by
  obtain ⟨ip, P⟩ := pk' g lg hZ o
  obtain ⟨m, e, he⟩ := expand hZ P lg (i y) hy (harmonic_cochain_mem_smooth h y)
  intro p hp
  rw [← he p]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨co, en⟩ := (h.range _).1 ⟨y, rfl⟩
  have hB : ∀ x v, adjoint (lf hZ (e a)) (g.π1.ρ x v) = (ur X).ρ x (adjoint (lf hZ (e a)) v) := fun x v =>
    adj_tw _ _ _ (lf_mem_HomG hZ (e a) x) v
  have hc : IsHarmonicInvariantCochain w (ur X) (fun p => adjoint (lf hZ (e a)) (i y p)) :=
    ⟨adj_co hZ (e a) co, fun p => ⟨smoothVector_map (S := S) (π := g.π1) (π' := ur X) _ hB (en p).2.1,
      casimir_eigenvector_map_intertwiner (S := S) (π := g.π1) (π' := ur X) _ hB (en p).2.1 (en p).2.2⟩⟩
  rw [hX _ hc p hp, map_zero]
theorem part_ne_bot_of_harmonicCochain (lg : HasCompactOpenSubgroupBasis Gf) (h : IsHarm g w s₀ M i I) (hZ : g.π.IrrSub Z) {X : URep G} (o : IsArchComponent g X Z)
    (hc : ∃ c, IsHarmonicInvariantCochain w (ur X) c ∧ c ≠ 0) : part g i Z ≠ ⊥ := by
  obtain ⟨ip, P⟩ := pk' g lg hZ o
  have := P.irr.1
  obtain ⟨T, T0⟩ := exists_ne (0 : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2)
  obtain ⟨c, ⟨co, en⟩, c0⟩ := hc
  have hB : ∀ x v, lf hZ T ((ur X).ρ x v) = g.π1.ρ x (lf hZ T v) := fun x v => lf_mem_HomG hZ T x v
  obtain ⟨y, hy⟩ := (h.range fun p => lf hZ T (c p)).2 ⟨lf_comp_mem_chevalleyEilenbergAlgebra hZ T co, fun p => ⟨(lift_eventually_fixed hZ T).mono fun _ e => e _,
    smoothVector_map (S := S) (π := ur X) (π' := g.π1) _ hB (en p).1,
    casimir_eigenvector_map_intertwiner (S := S) (π := ur X) (π' := g.π1) _ hB (en p).1 (en p).2⟩⟩
  refine (Submodule.ne_bot_iff _).2 ⟨y, (mem_part g).2 fun p => ?_, fun z => c0 (funext fun p => ?_)⟩
  · rw [hy]; exact lift_apply_mem hZ T _
  · refine eq_zero_of_lf_eq_zero hZ P T0 ?_
    have := congrFun hy p
    rw [z, map_zero] at this
    exact this.symm
end
end UnitaryBaseChange.LatticeDatumSpectrum
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Matrix
open UnitaryLift (V OddUnitaryIndex OddFormMatrix ixE)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumSpectrum
def res {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : Matrix ι ι ℂ} {S' : Matrix ι' ι' ℂ}
    (f : GL ι ℂ ≃ₜ* GL ι' ℂ) (h : ∀ g, g ∈ UnitaryWhittaker.UC S ↔ f g ∈ UnitaryWhittaker.UC S') : UnitaryWhittaker.UC S ≃ₜ* UnitaryWhittaker.UC S' where
  toFun g := ⟨f g.1, (h _).1 g.2⟩
  invFun g := ⟨f.symm g.1, (h _).2 (by simpa using g.2)⟩
  left_inv g := Subtype.ext (by simp)
  right_inv g := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (map_mul f a.1 b.1)
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _
theorem res_val {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : Matrix ι ι ℂ}
    {S' : Matrix ι' ι' ℂ} (f : GL ι ℂ ≃ₜ* GL ι' ℂ) (h : ∀ g, g ∈ UnitaryWhittaker.UC S ↔ f g ∈ UnitaryWhittaker.UC S') (g : UnitaryWhittaker.UC S) : (res f h g).1 = f g.1 := rfl
theorem res_symm {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : Matrix ι ι ℂ}
    {S' : Matrix ι' ι' ℂ} (f : GL ι ℂ ≃ₜ* GL ι' ℂ) (h : ∀ g, g ∈ UnitaryWhittaker.UC S ↔ f g ∈ UnitaryWhittaker.UC S') (g : UnitaryWhittaker.UC S') : ((res f h).symm g).1 = f.symm g.1 := rfl
variable {n : ℕ}
def reindexGLEquiv (n : ℕ) : GL (OddUnitaryIndex n) ℂ ≃ₜ* GL (Fin (2 * n + 1)) ℂ where
  toEquiv := (Units.mapEquiv (MatrixAlgebraFrames.Rx n ℂ).toMulEquiv).toEquiv
  map_mul' := map_mul (Units.mapEquiv (MatrixAlgebraFrames.Rx n ℂ).toMulEquiv)
  continuous_toFun := Continuous.units_map (MatrixAlgebraFrames.Rx n ℂ).toRingEquiv.toRingHom.toMonoidHom (by
    show Continuous fun x : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) ℂ => x.submatrix (ixE n).symm (ixE n).symm
    exact continuous_id.matrix_submatrix _ _)
  continuous_invFun := Continuous.units_map (MatrixAlgebraFrames.Rx n ℂ).symm.toRingEquiv.toRingHom.toMonoidHom (by
    show Continuous fun x : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ => x.submatrix (ixE n) (ixE n)
    exact continuous_id.matrix_submatrix _ _)
theorem reindexGLEquiv_val (x : GL (OddUnitaryIndex n) ℂ) : (reindexGLEquiv n x).val = MatrixAlgebraFrames.Rx n ℂ x.val := rfl
def adT {ι : Type} [Fintype ι] [DecidableEq ι] (c : GL ι ℂ) : GL ι ℂ ≃ₜ* GL ι ℂ where
  toFun x := c * x * c⁻¹
  invFun x := c⁻¹ * x * c
  left_inv x := by group
  right_inv x := by group
  map_mul' x y := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const
theorem conjugationGL_apply {ι : Type} [Fintype ι] [DecidableEq ι] (c x : GL ι ℂ) : adT c x = c * x * c⁻¹ := rfl
section
variable {c : GL (Fin (2 * n + 1)) ℂ} (hc : c.valᴴ * c.val = 1) {S : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ}
  (hS : S = c.val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * (c⁻¹).val)
include hc hS
theorem cm_iff (g : GL (OddUnitaryIndex n) ℂ) : g ∈ UnitaryWhittaker.UC (OddFormMatrix n ℂ) ↔ ((reindexGLEquiv n).trans (adT c)) g ∈ UnitaryWhittaker.UC S := by
  have h1 : (c⁻¹).val * c.val = 1 := c.inv_val
  have h2 : c.val * (c⁻¹).val = 1 := c.val_inv
  have e1 : c.valᴴ = (c⁻¹).val := by
    calc c.valᴴ = c.valᴴ * (c.val * (c⁻¹).val) := by rw [h2, Matrix.mul_one]
      _ = (c⁻¹).val := by rw [← Matrix.mul_assoc, hc, Matrix.one_mul]
  have e2 : (c⁻¹).valᴴ = c.val := by rw [← e1, conjTranspose_conjTranspose]
  have hv : (((reindexGLEquiv n).trans (adT c)) g).val = c.val * MatrixAlgebraFrames.Rx n ℂ g.val * (c⁻¹).val := rfl
  have hR : (MatrixAlgebraFrames.Rx n ℂ g.val)ᴴ = MatrixAlgebraFrames.Rx n ℂ g.valᴴ := by
    simp only [MatrixAlgebraFrames.Rx, Matrix.coe_reindexAlgEquiv, Matrix.conjTranspose_reindex]
  have key : (c.val * MatrixAlgebraFrames.Rx n ℂ g.val * (c⁻¹).val) * S * (c.val * MatrixAlgebraFrames.Rx n ℂ g.val * (c⁻¹).val)ᴴ =
      c.val * MatrixAlgebraFrames.Rx n ℂ (g.val * OddFormMatrix n ℂ * g.valᴴ) * (c⁻¹).val := by
    rw [hS, conjTranspose_mul, conjTranspose_mul, e1, e2, hR, map_mul, map_mul]
    calc _ = c.val * MatrixAlgebraFrames.Rx n ℂ g.val * ((c⁻¹).val * c.val) * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * ((c⁻¹).val * c.val) *
          MatrixAlgebraFrames.Rx n ℂ g.valᴴ * (c⁻¹).val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  show g.val * OddFormMatrix n ℂ * g.valᴴ = OddFormMatrix n ℂ ↔ (((reindexGLEquiv n).trans (adT c)) g).val * S * (((reindexGLEquiv n).trans (adT c)) g).valᴴ = S
  rw [hv, key]
  constructor
  · intro h; rw [h, hS]
  · intro h
    rw [hS] at h
    have h3 := congrArg (fun X => (c⁻¹).val * X * c.val) h
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at h3
    simp only [Matrix.mul_assoc, h1, Matrix.mul_one] at h3
    exact (MatrixAlgebraFrames.Rx n ℂ).injective (by rw [Matrix.mul_assoc]; exact h3)
def cM : UnitaryLift.RealOddUnitary n ≃ₜ* UnitaryWhittaker.UC S := res ((reindexGLEquiv n).trans (adT c)) (cm_iff hc hS)
theorem cM_val (x : UnitaryLift.RealOddUnitary n) : (cM hc hS x).1.val = c.val * MatrixAlgebraFrames.Rx n ℂ x.1.val * (c⁻¹).val := rfl
end
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)}
def ixA (A : Arc (E := E) 𝔅 (2 * n + 1)) (w : AutomorphicRepresentationsGL.CP E) : A.I := (A.bij.2 w.1).choose
theorem ixA_place_eq_self (w : AutomorphicRepresentationsGL.CP E) : UnitaryCoefficientWeight.pl (A.φ (ixA A w)) = w := Subtype.ext (A.bij.2 w.1).choose_spec
theorem ixA_place_embedding_eq_self (i : A.I) : ixA A (UnitaryCoefficientWeight.pl (A.φ i)) = i := A.bij.1 (A.bij.2 (UnitaryCoefficientWeight.pl (A.φ i)).1).choose_spec
def archimedeanProductEquiv (c : A.I → GL (Fin (2 * n + 1)) ℂ) (hc : ∀ i, (c i).valᴴ * (c i).val = 1)
    (hS : ∀ i, A.S i = (c i).val * MatrixAlgebraFrames.Rx n ℂ (OddFormMatrix n ℂ) * ((c i)⁻¹).val) : (AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n) ≃ₜ* A.ArchimedeanUnitaryProduct where
  toFun x i := cM (hc i) (hS i) (x (UnitaryCoefficientWeight.pl (A.φ i)))
  invFun y w := (cM (hc _) (hS _)).symm (y (ixA A w))
  left_inv x := funext fun w => by simp [ixA_place_eq_self]
  right_inv y := funext fun i => by
    have : ∀ j (h : j = i), cM (hc i) (hS i) ((cM (hc j) (hS j)).symm (y j)) = y i := by
      rintro _ rfl; simp
    simpa using this _ (ixA_place_embedding_eq_self i)
  map_mul' x y := funext fun i => map_mul (cM (hc i) (hS i)) _ _
  continuous_toFun := continuous_pi fun i => (cM (hc i) (hS i)).continuous.comp (continuous_apply _)
  continuous_invFun := continuous_pi fun w => (cM (hc _) (hS _)).symm.continuous.comp (continuous_apply _)
end UnitaryBaseChange.LatticeDatumSpectrum
end
end
section
open Matrix MeasureTheory
open scoped InnerProductSpace
open SymplecticTransfer LocalHarmonicAnalysis UnitaryWhittaker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumSpectrum
section tr
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {Aa : Type} [Ring Aa] [Algebra ℂ Aa]
def Th (ε : ι ≃ ι') (c : GL ι' ℂ) : Matrix ι' ι' ℂ →ₐ[ℂ] Matrix ι ι ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ ε.symm).toAlgHom.comp
    { toFun := fun X => (c⁻¹).val * X * c.val
      map_one' := by rw [Matrix.mul_one]; exact c.inv_val
      map_mul' := fun X Y => by
        have h : c.val * (c⁻¹).val = 1 := c.val_inv
        calc (c⁻¹).val * (X * Y) * c.val = (c⁻¹).val * X * (c.val * (c⁻¹).val) * Y * c.val := by
              rw [h]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        congr 1
        exact c.inv_val }
theorem Th_apply (ε : ι ≃ ι') (c : GL ι' ℂ) (X) : Th ε c X = ((c⁻¹).val * X * c.val).submatrix ε ε := rfl
theorem sing (c : GL ι' ℂ) (a b : ι') : (c⁻¹).val * Matrix.single a b (1 : ℂ) * c.val =
    ∑ p, ∑ q, ((c⁻¹).val p a * c.val b q) • Matrix.single p q (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  simp [Matrix.mul_apply, Matrix.single_apply, Finset.sum_ite_eq, ite_and]
theorem EM_Th (ε : ι ≃ ι') (c : GL ι' ℂ) (L : Matrix ι ι ℂ →ₗ[ℂ] Aa) (a b : ι') :
    ElementaryImageMatrix (L ∘ₗ (Th ε c).toLinearMap) a b =
      ∑ p, ∑ q, algebraMap ℂ Aa ((c⁻¹).val p a * c.val b q) * ElementaryImageMatrix L (ε.symm p) (ε.symm q) := by
  show L (Th ε c (Matrix.single a b 1)) = _
  rw [Th_apply, sing, show ∀ M : Matrix ι' ι' ℂ, M.submatrix ε ε = Matrix.reindexAlgEquiv ℂ ℂ ε.symm M from fun _ => rfl,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, map_smul, Algebra.smul_def]
  congr 1
  show L _ = L _
  congr 1
  ext i j
  simp [Matrix.single_apply, Equiv.symm_apply_eq]
theorem trace_EM (ε : ι ≃ ι') (c : GL ι' ℂ) (L : Matrix ι ι ℂ →ₗ[ℂ] Aa) (k : ℕ) :
    (ElementaryImageMatrix (L ∘ₗ (Th ε c).toLinearMap) ^ k).trace = (ElementaryImageMatrix L ^ k).trace := by
  set Mr : Matrix ι' ι' Aa := Matrix.reindexAlgEquiv ℂ Aa ε (ElementaryImageMatrix L) with hMr
  set P : Matrix ι' ι' Aa := ((c⁻¹).valᵀ).map (algebraMap ℂ Aa) with hP
  set Q : Matrix ι' ι' Aa := (c.valᵀ).map (algebraMap ℂ Aa) with hQ
  have QP : Q * P = 1 := by
    rw [hP, hQ, ← Matrix.map_mul, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have PQ : P * Q = 1 := by
    rw [hP, hQ, ← Matrix.map_mul, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have e1 : ElementaryImageMatrix (L ∘ₗ (Th ε c).toLinearMap) = P * Mr * Q := by
    ext a b
    rw [EM_Th, Matrix.mul_apply, Finset.sum_comm]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    have hm : Mr p q = ElementaryImageMatrix L (ε.symm p) (ε.symm q) := rfl
    simp only [hP, hQ, Matrix.map_apply, Matrix.transpose_apply, hm]
    rw [map_mul, mul_assoc, mul_assoc, Algebra.commutes (c.val b q) (ElementaryImageMatrix L (ε.symm p) (ε.symm q))]
  have e2 : ∀ k, (P * Mr * Q) ^ k = P * Mr ^ k * Q := fun k => by
    induction k with
    | zero => simp [PQ]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc _ = P * Mr ^ k * (Q * P) * Mr * Q := by simp only [mul_assoc]
        _ = _ := by rw [QP]; simp only [mul_one, mul_assoc]
  have e3 : ∀ X : Matrix ι' ι' Aa, (P * X * Q).trace = X.trace := fun X => by
    have t : ∀ a i j, P a i * X i j * Q j a = algebraMap ℂ Aa ((c⁻¹).val i a * c.val a j) * X i j := fun a i j => by
      simp only [hP, hQ, Matrix.map_apply, Matrix.transpose_apply]
      rw [map_mul, mul_assoc, mul_assoc, Algebra.commutes (c.val a j) (X i j)]
    calc (P * X * Q).trace = ∑ a, ∑ j, ∑ i, algebraMap ℂ Aa ((c⁻¹).val i a * c.val a j) * X i j := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, t]
      _ = ∑ j, ∑ i, ∑ a, algebraMap ℂ Aa ((c⁻¹).val i a * c.val a j) * X i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j, ∑ i, algebraMap ℂ Aa ((1 : Matrix ι' ι' ℂ) i j) * X i j := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, Units.inv_mul]
      _ = X.trace := by
          simp [Matrix.trace, Matrix.one_apply, apply_ite]
  rw [e1, e2, e3, ← map_pow]
  show ∑ a, (ElementaryImageMatrix L ^ k) (ε.symm a) (ε.symm a) = _
  exact Equiv.sum_comp ε.symm fun i => (ElementaryImageMatrix L ^ k) i i
theorem Th_cont (ε : ι ≃ ι') (c : GL ι' ℂ) : Continuous (Th ε c) := by
  show Continuous fun X : Matrix ι' ι' ℂ => ((c⁻¹).val * X * c.val).submatrix ε ε
  exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_submatrix _ _
theorem Th_exp (ε : ι ≃ ι') (c : GL ι' ℂ) (X : Matrix ι' ι' ℂ) :
    Th ε c (NormedSpace.exp X) = NormedSpace.exp (Th ε c X) := by
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℚ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedRing (Matrix ι' ι' ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℚ (Matrix ι' ι' ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℂ (Matrix ι' ι' ℂ) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Matrix ι' ι' ℂ) := FiniteDimensional.complete ℂ _
  exact NormedSpace.map_exp (Th ε c) (Th_cont ε c) X
end tr
end UnitaryBaseChange.LatticeDatumSpectrum
end
end
section
open Matrix MeasureTheory
open scoped InnerProductSpace
open SymplecticTransfer LocalHarmonicAnalysis UnitaryWhittaker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.LatticeDatumSpectrum
section inf
theorem tr_map {ι R T : Type} [Fintype ι] [DecidableEq ι] [Ring R] [Ring T] [Algebra ℂ R] [Algebra ℂ T] (f : R ≃ₐ[ℂ] T)
    (M : Matrix ι ι R) (k : ℕ) : ((M.map f) ^ k).trace = f ((M ^ k).trace) := by
  have e : (M.map f) ^ k = (M ^ k).map f := (map_pow (f : R →+* T).mapMatrix M k).symm
  rw [e]
  simp [Matrix.trace, map_sum]
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : Matrix ι ι ℂ} {S' : Matrix ι' ι' ℂ}
theorem infChar_tr (ε : ι ≃ ι') (c : GL ι' ℂ) (f : UC S' →* UC S) (hf : ∀ g, UnitaryWhittaker.mat (f g) = Th ε c (UnitaryWhittaker.mat g))
    (hK : ∀ k ∈ RealUnitaryMaximalCompact S', f k ∈ RealUnitaryMaximalCompact S) (hK' : ∀ k ∈ RealUnitaryMaximalCompact S, ∃ k' ∈ RealUnitaryMaximalCompact S', f k' = k) {σ : URep (UC S)} {σ' : URep (UC S')}
    (e : σ.E ≃ₗᵢ[ℂ] σ'.E) (he : ∀ g x, σ'.ρ g (e x) = e (σ.ρ (f g) x)) {lam : ι → ℂ} {lam' : ι' → ℂ}
    (hp : ∀ k, pp lam' k = pp lam k) (h : InfChar σ lam) : InfChar σ' lam' := by
  obtain ⟨d, h1, h2⟩ := h
  let De : d.D ≃ₗ[ℂ] d.D.map e.toLinearEquiv.toLinearMap := e.toLinearEquiv.submoduleMap d.D
  have hDe : ∀ u, (De u).1 = e u.1 := fun u => rfl
  let Ad : Module.End ℂ d.D ≃ₐ[ℂ] Module.End ℂ (d.D.map e.toLinearEquiv.toLinearMap) := De.conjAlgEquiv ℂ
  have hAd : ∀ (T : Module.End ℂ d.D) u, Ad T (De u) = De (T u) := fun T u => by
    show De (T (De.symm (De u))) = _
    rw [LinearEquiv.symm_apply_apply]
  let L' : Matrix ι' ι' ℂ →ₗ[ℂ] Module.End ℂ (d.D.map e.toLinearEquiv.toLinearMap) :=
    Ad.toLinearMap ∘ₗ d.L ∘ₗ (Th ε c).toLinearMap
  have hL' : ∀ X, L' X = Ad (d.L (Th ε c X)) := fun X => rfl
  refine ⟨⟨d.D.map e.toLinearEquiv.toLinearMap, L', fun X Y => ?_, fun X γ hγ u => ?_,
    fun k hk u hu => ?_, fun u hu => ?_⟩, fun u hu => ?_, fun k => ?_⟩
  · simp only [hL', map_sub, map_mul, d.br]
  · obtain ⟨u₀, rfl⟩ := De.surjective u
    have hg : IsOneParameterSubgroup₂ (Th ε c X) fun t => f (γ t) := fun t => by
      rw [hf, hγ t, Th_exp, ← Complex.coe_smul, map_smul, Complex.coe_smul]
    have := ((e.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) (d.der _ _ hg u₀)
    rw [hL', hAd, hDe]
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    exact he _ _
  · obtain ⟨u₀, hu₀, rfl⟩ := hu
    exact ⟨_, d.compact_stable _ (hK k hk) _ hu₀, (he k u₀).symm⟩
  · obtain ⟨u₀, hu₀, rfl⟩ := hu
    have : FiniteDimensional ℂ _ := d.kf u₀ hu₀
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => (ur σ).ρ k u₀) '' (RealUnitaryMaximalCompact S : Set (UC S)))).map
      e.toLinearEquiv.toLinearMap) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨f k, hK k hk, rfl⟩, (he k u₀).symm⟩
  · have : FiniteDimensional ℂ _ := hu
    have hk : IsKFiniteVector₃ (ur σ) (e.symm u) := by
      refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => (ur σ').ρ k u) '' (RealUnitaryMaximalCompact S' : Set (UC S')))).map
        e.symm.toLinearEquiv.toLinearMap) (Submodule.span_le.2 ?_)
      rintro _ ⟨k, hk, rfl⟩
      obtain ⟨k', hk', rfl⟩ := hK' k hk
      refine ⟨_, Submodule.subset_span ⟨k', hk', rfl⟩, ?_⟩
      show e.symm ((ur σ').ρ k' u) = _
      have := he k' (e.symm u)
      rw [e.apply_symm_apply] at this
      show e.symm (σ'.ρ k' u) = _
      rw [this, e.symm_apply_apply]
    exact ⟨_, h1 _ hk, e.apply_symm_apply u⟩
  · have hEM : ElementaryImageMatrix L' = (ElementaryImageMatrix (d.L ∘ₗ (Th ε c).toLinearMap)).map Ad :=
      Matrix.ext fun a b => hL' (Matrix.single a b 1)
    have h3 := tr_map Ad (ElementaryImageMatrix (d.L ∘ₗ (Th ε c).toLinearMap)) k
    have h4 := trace_EM ε c d.L k
    have h5 := h2 k
    show (ElementaryImageMatrix L' ^ k).trace = algebraMap ℂ _ (pp lam' k)
    rw [hEM, h3, h4, h5, hp]
    exact Ad.commutes _
end inf
end UnitaryBaseChange.LatticeDatumSpectrum
end
end

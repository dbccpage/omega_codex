import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
section

open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ RationalPoints prG jG Datum Frame Hyp Spl Comp Const HasNonzeroFixedVector IsHighestWeightRep act IsUnramifiedTwist IsConjugateRep)

namespace TameTaylorWilesSystems
noncomputable section

def HighestWeightDatumExists : Prop := UnitaryBaseChange.ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S A =>
  ∀ a : (E →+* ℂ) → Fin N → ℤ, (∀ τ, Antitone (a τ)) →
    (∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev) → ∃ l : UnitaryBaseChange.HighestWeightDatum A, l.a = a

def FormsLeSupConstituents : Prop := UnitaryBaseChange.ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S A =>
  ∀ l : UnitaryBaseChange.HighestWeightDatum A, UnitaryBaseChange.AlgebraicAutomorphicForms C l ≤ sSup {π | UnitaryBaseChange.ConstA l π}

def Soft4 : Prop := UnitaryBaseChange.ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S A =>
  ∀ (l : UnitaryBaseChange.HighestWeightDatum A) (π π' : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)), UnitaryBaseChange.ConstA l π → UnitaryBaseChange.ConstA l π' → ∀ w ∈ S,
    ∀ σ : Rp (GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent π w σ → ∀ (d : ℕ) (ρ : FiniteAdelicUnitaryGroup₄ B C →* Mat d ℂ)
      (j j' : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)),
    Function.Injective j → Function.Injective j' → 0 < d → (∀ y, j y ∈ π ∧ j' y ∈ π') →
    (∀ g ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet B N C w, ∀ y, j (ρ g *ᵥ y) = act UnitaryBaseChange.t1 g (j y) ∧ j' (ρ g *ᵥ y) = act UnitaryBaseChange.t1 g (j' y)) →
    ∃ σ' : Rp (GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent π' w σ' ∧ IsUnramifiedTwist σ' σ

theorem highestWeightDatumExists₂ : HighestWeightDatumExists := by
  intro E _ _ B _ _ _ _ _ N C S A _ _ _ _ a ha hc
  choose d ξ hw using fun i => DefiniteUnitaryGroup.tHW N (a (A.φ i)) (ha _)
  exact ⟨⟨a, ha, hc, d, ξ, hw⟩, rfl⟩

end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical DefiniteUnitaryGroup
open NumberField
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ RationalPoints prG jG Datum act)

namespace TameTaylorWilesSystems.UnitaryFormsExistence
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {A : UnitaryTraceComparison.Arch N (E := E) B}

theorem act_trivial_apply {Γ κ : Type} [Group Γ] [Fintype κ] [DecidableEq κ] (g : Γ) (F : Γ → κ → ℂ) (h : Γ) :
    act UnitaryBaseChange.t1 g F h = F (h * g) := by
  simp [act, UnitaryBaseChange.t1]

omit [FiniteDimensional E B] in
theorem equivariant_and_smooth_of_mem_SFa (l : UnitaryBaseChange.HighestWeightDatum A) {F : FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ} (hF : F ∈ UnitaryBaseChange.AlgebraicAutomorphicForms C l) :
    (∀ γ g, F (jG B C γ * g) = l.ρ γ *ᵥ F g) ∧
      ∃ U : Subgroup (FiniteAdelicUnitaryGroup₄ B C), IsOpen (U : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧ ∀ u ∈ U, act UnitaryBaseChange.t1 u F = F := by
  induction hF using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨fun γ g => by simp, ⊤, isOpen_univ, fun u _ => map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨h1, U, hU, hU'⟩ := hx
    obtain ⟨h2, V, hV, hV'⟩ := hy
    refine ⟨fun γ g => by simp [h1, h2, Matrix.mulVec_add], U ⊓ V, ?_, fun u hu => ?_⟩
    · rw [Subgroup.coe_inf]; exact hU.inter hV
    · rw [map_add, hU' u hu.1, hV' u hu.2]
  | smul a x _ hx =>
    obtain ⟨h1, U, hU, hU'⟩ := hx
    exact ⟨fun γ g => by simp [h1, Matrix.mulVec_smul], U, hU, fun u hu => by rw [map_smul, hU' u hu]⟩

variable (C) in
def FixedAlgebraicForms (l : UnitaryBaseChange.HighestWeightDatum A) (U : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) where
  carrier := {F | F ∈ UnitaryBaseChange.AlgebraicAutomorphicForms C l ∧ ∀ u ∈ U, act UnitaryBaseChange.t1 u F = F}
  add_mem' {F F'} hF hF' := ⟨add_mem hF.1 hF'.1, fun u hu => by rw [map_add, hF.2 u hu, hF'.2 u hu]⟩
  zero_mem' := ⟨zero_mem _, fun u _ => map_zero _⟩
  smul_mem' c F hF := ⟨Submodule.smul_mem _ c hF.1, fun u hu => by rw [map_smul, hF.2 u hu]⟩

theorem finiteDimensional_fixedAlgebraicForms (l : UnitaryBaseChange.HighestWeightDatum A) (U : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (hU : IsOpen (U : Set (FiniteAdelicUnitaryGroup₄ B C)))
    (hpos : 0 < Module.finrank E B) : FiniteDimensional ℂ (FixedAlgebraicForms C l U) := by
  have : Nonempty (Fin (Module.finrank E B)) := ⟨⟨0, hpos⟩⟩
  obtain ⟨X, hX⟩ := DefiniteUnitaryGroup.cls_fin (Module.finBasis E B) C U hU
  let Φ : FixedAlgebraicForms C l U →ₗ[ℂ] (X → l.κ → ℂ) :=
    { toFun := fun F a => F.1 a
      map_add' := fun F F' => rfl
      map_smul' := fun c F => rfl }
  refine Module.Finite.of_injective Φ fun F F' h => Subtype.ext (funext fun x => ?_)
  obtain ⟨γ, hγ, a, ha, k, hk, rfl⟩ := hX x
  rw [← DefiniteUnitaryGroup.range_jG_eq_rationalPoints] at hγ
  obtain ⟨γ', rfl⟩ := hγ
  have e : ∀ G : FixedAlgebraicForms C l U, G.1 (jG B C γ' * a * k) = l.ρ γ' *ᵥ G.1 a := fun G => by
    rw [mul_assoc, (equivariant_and_smooth_of_mem_SFa l G.2.1).1, ← act_trivial_apply k G.1 a, G.2.2 k hk]
  rw [e, e, show F.1 a = F'.1 a from congrFun h ⟨a, ha⟩]

end
end TameTaylorWilesSystems.UnitaryFormsExistence
end
section

open scoped NumberField Matrix Topology
open NumberField MeasureTheory Matrix
open WeilDeligneTheory (Mat)

namespace TameTaylorWilesSystems.UnitaryFormsExistence
noncomputable section

theorem unitary_isCompact (n : Type) [Fintype n] [DecidableEq n] :
    IsCompact (unitary (Matrix n n ℂ) : Set (Matrix n n ℂ)) := by
  have hc : IsClosed (unitary (Matrix n n ℂ) : Set (Matrix n n ℂ)) := isClosed_unitary
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hc fun (M : Matrix n n ℂ) hM => ?_
  intro i _ j _
  have h1 : (star M * M) j j = (1 : Matrix n n ℂ) j j :=
    congrFun (congrFun (Unitary.star_mul_self_of_mem (R := Matrix n n ℂ) hM) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : ∀ k, ‖M k j‖ ^ 2 = (star (M k j) * M k j).re := fun k => by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h3 : ∑ k, ‖M k j‖ ^ 2 = 1 := by
    simp only [h2]
    rw [← Complex.re_sum]
    simpa [Matrix.star_apply] using congrArg Complex.re h1
  have h4 : ‖M i j‖ ^ 2 ≤ 1 := by
    rw [← h3]; exact Finset.single_le_sum (f := fun k => ‖M k j‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg (M i j)]

instance unitaryGroup_compact (n : Type) [Fintype n] [DecidableEq n] :
    CompactSpace (unitaryGroup n ℂ) :=
  isCompact_iff_compactSpace.1 (unitary_isCompact n)


section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {N : ℕ} {A : UnitaryTraceComparison.Arch N (E := E) B}

variable (A) in
abbrev CompactUnitaryProduct : Type := A.I → unitaryGroup (Fin N) ℂ

def tau (l : UnitaryBaseChange.HighestWeightDatum A) : CompactUnitaryProduct A →* Matrix l.κ l.κ ℂ :=
  DefiniteUnitaryGroup.piHom fun i => (l.ξ i).comp (Unitary.toUnits.comp (Pi.evalMonoidHom (fun _ => unitaryGroup (Fin N) ℂ) i))

def unitaryComponents (γ : unitary B) : CompactUnitaryProduct A := fun i => ⟨A.ψ i (γ : B), Unitary.mem_iff.2
  ⟨by rw [Matrix.star_eq_conjTranspose, ← A.adj, ← map_mul, Unitary.star_mul_self_of_mem (R := B) γ.2, map_one],
   by rw [Matrix.star_eq_conjTranspose, ← A.adj, ← map_mul, Unitary.mul_star_self_of_mem (R := B) γ.2, map_one]⟩⟩

theorem rho_eq (l : UnitaryBaseChange.HighestWeightDatum A) (γ : unitary B) : l.ρ γ = tau l (unitaryComponents γ) := by
  ext a b
  simp only [UnitaryBaseChange.HighestWeightDatum.ρ, tau, DefiniteUnitaryGroup.piHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, MonoidHom.comp_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  refine congrArg (fun g => (l.ξ j g) (a j) (b j)) ?_
  exact Units.ext rfl

theorem xi_cont {n d : ℕ} {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (hw : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (x y : Fin d) :
    Continuous fun u : unitaryGroup (Fin n) ℂ => ξ (Unitary.toUnits u) x y := by
  obtain ⟨⟨M, P, hP⟩, -⟩ := hw
  have hd : ∀ u : unitaryGroup (Fin n) ℂ, (u : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := fun u =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit (Unitary.toUnits u))).ne_zero
  have e : ∀ u : unitaryGroup (Fin n) ℂ, ξ (Unitary.toUnits u) x y =
      MvPolynomial.eval (fun p => (u : Matrix (Fin n) (Fin n) ℂ) p.1 p.2) (P x y) /
        (u : Matrix (Fin n) (Fin n) ℂ).det ^ M := fun u => by
    rw [eq_div_iff (pow_ne_zero _ (hd u))]
    exact hP _ x y
  rw [funext e]
  have hv : Continuous fun u : unitaryGroup (Fin n) ℂ => (u : Matrix (Fin n) (Fin n) ℂ) := continuous_subtype_val
  refine ((MvPolynomial.continuous_eval _).comp (continuous_pi fun p => ?_)).div
    (hv.matrix_det.pow M) fun u => pow_ne_zero _ (hd u)
  exact (continuous_apply p.2).comp ((continuous_apply p.1).comp hv)

theorem tau_cont (l : UnitaryBaseChange.HighestWeightDatum A) : Continuous (tau l) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [tau, DefiniteUnitaryGroup.piHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, MonoidHom.comp_apply]
  exact continuous_finsetProd _ fun j _ => (xi_cont (l.hw j) (a j) (b j)).comp (continuous_apply j)

end

end
end TameTaylorWilesSystems.UnitaryFormsExistence
end
section

open scoped NumberField Matrix Topology ComplexConjugate
open NumberField MeasureTheory Matrix

namespace TameTaylorWilesSystems.UnitaryFormsExistence
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {N : ℕ} {A : UnitaryTraceComparison.Arch N (E := E) B}

instance compactUnitary_measurableSpace : MeasurableSpace (CompactUnitaryProduct A) := borel _
instance : BorelSpace (CompactUnitaryProduct A) := ⟨rfl⟩

variable (A) in
def muK : Measure (CompactUnitaryProduct A) := Measure.haar

instance : (muK A).IsHaarMeasure := by unfold muK; infer_instance

def hI (l : UnitaryBaseChange.HighestWeightDatum A) (x y : l.κ → ℂ) (k : CompactUnitaryProduct A) : ℂ := star (tau l k⁻¹ *ᵥ x) ⬝ᵥ (tau l k⁻¹ *ᵥ y)

def formH (l : UnitaryBaseChange.HighestWeightDatum A) (x y : l.κ → ℂ) : ℂ := ∫ k, hI l x y k ∂muK A

theorem hI_cont (l : UnitaryBaseChange.HighestWeightDatum A) (x y : l.κ → ℂ) : Continuous (hI l x y) := by
  have hc : Continuous fun k : CompactUnitaryProduct A => tau l k⁻¹ := (tau_cont l).comp continuous_inv
  exact ((hc.matrix_mulVec continuous_const).star).dotProduct (hc.matrix_mulVec continuous_const)

theorem hI_int (l : UnitaryBaseChange.HighestWeightDatum A) (x y : l.κ → ℂ) : Integrable (hI l x y) (muK A) :=
  (hI_cont l x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem invariantHermitianForm_add (l : UnitaryBaseChange.HighestWeightDatum A) (x y y' : l.κ → ℂ) : formH l x (y + y') = formH l x y + formH l x y' := by
  unfold formH
  rw [← integral_add (hI_int l x y) (hI_int l x y')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp [hI, Matrix.mulVec_add, dotProduct_add]

theorem invariantHermitianForm_smul (l : UnitaryBaseChange.HighestWeightDatum A) (x y : l.κ → ℂ) (c : ℂ) : formH l x (c • y) = c * formH l x y := by
  unfold formH
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp [hI, Matrix.mulVec_smul, dotProduct_smul]

theorem conj_invariantHermitianForm (l : UnitaryBaseChange.HighestWeightDatum A) (x y : l.κ → ℂ) : conj (formH l x y) = formH l y x := by
  unfold formH
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [hI]
  rw [show ∀ z : ℂ, (starRingEnd ℂ) z = star z from fun _ => rfl, ← star_dotProduct_star, star_star]

theorem invariantHermitianForm_compact_mulVec (l : UnitaryBaseChange.HighestWeightDatum A) (k0 : CompactUnitaryProduct A) (x y : l.κ → ℂ) :
    formH l (tau l k0 *ᵥ x) (tau l k0 *ᵥ y) = formH l x y := by
  unfold formH
  have := integral_mul_left_eq_self (μ := muK A) (hI l x y) k0⁻¹
  rw [← this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [hI, Matrix.mulVec_mulVec, ← map_mul, _root_.mul_inv_rev, inv_inv]

theorem invariantHermitianForm_unitary_mulVec (l : UnitaryBaseChange.HighestWeightDatum A) (γ : unitary B) (x y : l.κ → ℂ) :
    formH l (l.ρ γ *ᵥ x) (l.ρ γ *ᵥ y) = formH l x y := by
  rw [rho_eq, invariantHermitianForm_compact_mulVec]


def hR (l : UnitaryBaseChange.HighestWeightDatum A) (x : l.κ → ℂ) (k : CompactUnitaryProduct A) : ℝ := ∑ i, ‖(tau l k⁻¹ *ᵥ x) i‖ ^ 2

theorem hI_self (l : UnitaryBaseChange.HighestWeightDatum A) (x : l.κ → ℂ) (k : CompactUnitaryProduct A) : hI l x x k = (hR l x k : ℂ) := by
  simp only [hI, hR, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem invariantHermitianForm_self (l : UnitaryBaseChange.HighestWeightDatum A) (x : l.κ → ℂ) : formH l x x = ((∫ k, hR l x k ∂muK A : ℝ) : ℂ) := by
  unfold formH
  calc ∫ k, hI l x x k ∂muK A = ∫ k, ((hR l x k : ℝ) : ℂ) ∂muK A :=
        integral_congr_ae (Filter.Eventually.of_forall fun k => hI_self l x k)
    _ = _ := integral_ofReal

theorem hermitianIntegrand_nonneg (l : UnitaryBaseChange.HighestWeightDatum A) (x : l.κ → ℂ) (k : CompactUnitaryProduct A) : 0 ≤ hR l x k :=
  Finset.sum_nonneg fun i _ => by positivity

theorem invariantHermitianForm_self_re_nonneg (l : UnitaryBaseChange.HighestWeightDatum A) (x : l.κ → ℂ) : 0 ≤ (formH l x x).re ∧ (formH l x x).im = 0 := by
  rw [invariantHermitianForm_self, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨integral_nonneg (hermitianIntegrand_nonneg l x), rfl⟩

theorem invariantHermitianForm_self_re_pos (l : UnitaryBaseChange.HighestWeightDatum A) (x : l.κ → ℂ) (hx : x ≠ 0) : 0 < (formH l x x).re := by
  rw [invariantHermitianForm_self, Complex.ofReal_re]
  have hc : Continuous fun k : CompactUnitaryProduct A => tau l k⁻¹ := (tau_cont l).comp continuous_inv
  have hrc : Continuous (hR l x) := continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp (hc.matrix_mulVec continuous_const)).norm).pow 2
  refine hrc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (hermitianIntegrand_nonneg l x) (x := 1) fun h => hx ?_
  simp only [hR, inv_one, map_one, Matrix.one_mulVec] at h
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h i (Finset.mem_univ i)
  simpa using this

end
end TameTaylorWilesSystems.UnitaryFormsExistence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical DefiniteUnitaryGroup
open NumberField
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ RationalPoints prG jG Datum act)

namespace TameTaylorWilesSystems.UnitaryFormsExistence
noncomputable section

theorem exists_eig {X : Type} [AddCommGroup X] [Module ℂ X] (T : X →ₗ[ℂ] X) (M : Submodule ℂ X)
    [FiniteDimensional ℂ M] (hM : ∀ x ∈ M, T x ∈ M) (x0 : X) (h0 : x0 ∈ M) (h1 : x0 ≠ 0) :
    ∃ x ∈ M, x ≠ 0 ∧ ∃ c : ℂ, T x = c • x := by
  have : Nontrivial M := ⟨⟨⟨x0, h0⟩, 0, fun h => h1 (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict hM)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  refine ⟨x.1, x.2, fun h => hx.2 (Subtype.ext h), c, ?_⟩
  have := congrArg Subtype.val hx.apply_eq_smul
  simpa using this

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)} {F : DefiniteUnitaryGroup.Frame N B C S}


variable (FF : DefiniteUnitaryGroup.FrameFacts F)

omit [FiniteDimensional E B] in
theorem mem_localGL_iff {w : AutomorphyLiftingStatement.Pl E} {g : FiniteAdelicUnitaryGroup₄ B C} :
    g ∈ LocalUnitarySubgroup₂ B C w ↔ ∀ v, v ≠ w → v ≠ AutomorphyLiftingStatement.conjPlace E w → prG C v g = 1 := by
  simp [DefiniteUnitaryGroup.LocalUnitarySubgroup₂, Subgroup.mem_iInf, MonoidHom.mem_ker, and_imp]

include FF in
theorem adelicGroup_ext {a b : FiniteAdelicUnitaryGroup₄ B C} (h : ∀ v, prG C v a = prG C v b) : a = b :=
  Subtype.ext (Units.ext (FF.ext _ _ fun v => congrArg Units.val (h v)))

include FF in
theorem localComponent_conj_eq_one (w : AutomorphyLiftingStatement.Pl E) (k : FiniteAdelicUnitaryGroup₄ B C) (hk : prG C w k = 1) : prG C (AutomorphyLiftingStatement.conjPlace E w) k = 1 := by
  have h0 : DefiniteUnitaryGroup.pr B w ((k : (AutomorphyLiftingStatement.Ad E ⊗[E] B)ˣ) : AutomorphyLiftingStatement.Ad E ⊗[E] B) = 1 := congrArg Units.val hk
  have h1 : DefiniteUnitaryGroup.pr B w (((k : (AutomorphyLiftingStatement.Ad E ⊗[E] B)ˣ) : AutomorphyLiftingStatement.Ad E ⊗[E] B) - 1) = 0 := by
    rw [map_sub, h0, map_one, sub_self]
  have h2 := FF.dagger_local w _ h1
  rw [map_sub, map_sub, DefiniteUnitaryGroup.dagger_one, map_one, sub_eq_zero] at h2
  have h3 : DefiniteUnitaryGroup.dag B (DefiniteUnitaryGroup.adc C) ((k : (AutomorphyLiftingStatement.Ad E ⊗[E] B)ˣ) : AutomorphyLiftingStatement.Ad E ⊗[E] B) *
      ((k : (AutomorphyLiftingStatement.Ad E ⊗[E] B)ˣ) : AutomorphyLiftingStatement.Ad E ⊗[E] B) = 1 := k.2
  have h4 := congrArg (DefiniteUnitaryGroup.pr B (AutomorphyLiftingStatement.conjPlace E w)) h3
  rw [map_mul, h2, one_mul, map_one] at h4
  exact Units.ext h4

section split
variable {w : AutomorphyLiftingStatement.Pl E} (hw : AutomorphyLiftingStatement.conjPlace E w ≠ w) (ι : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* FiniteAdelicUnitaryGroup₄ B C)
  (hι : ∀ x, prG C w (ι x) = x) (hιr : ι.range = LocalUnitarySubgroup₂ B C w)

include hιr in
theorem iota_v (x : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) (v : AutomorphyLiftingStatement.Pl E) (h1 : v ≠ w) (h2 : v ≠ AutomorphyLiftingStatement.conjPlace E w) : prG C v (ι x) = 1 :=
  mem_localGL_iff.1 (hιr ▸ ⟨x, rfl⟩ : ι x ∈ LocalUnitarySubgroup₂ B C w) v h1 h2

omit [FiniteDimensional E B] in
include hι in
theorem localComponent_awayPart_self (g : FiniteAdelicUnitaryGroup₄ B C) : prG C w ((ι (prG C w g))⁻¹ * g) = 1 := by
  rw [map_mul, map_inv, hι, inv_mul_cancel]

include FF hι in
theorem prG_cPl_inv_mul_eq_one (g : FiniteAdelicUnitaryGroup₄ B C) : prG C (AutomorphyLiftingStatement.conjPlace E w) ((ι (prG C w g))⁻¹ * g) = 1 :=
  localComponent_conj_eq_one FF w _ (localComponent_awayPart_self ι hι g)

include hιr in
theorem localComponent_awayPart_of_ne (g : FiniteAdelicUnitaryGroup₄ B C) (v : AutomorphyLiftingStatement.Pl E) (h1 : v ≠ w) (h2 : v ≠ AutomorphyLiftingStatement.conjPlace E w) :
    prG C v ((ι (prG C w g))⁻¹ * g) = prG C v g := by
  rw [map_mul, map_inv, iota_v ι hιr _ v h1 h2, inv_one, one_mul]

include FF hι hιr in
theorem awayPart_mul_comm (g : FiniteAdelicUnitaryGroup₄ B C) (x : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) :
    (ι (prG C w g))⁻¹ * g * ι x = ι x * ((ι (prG C w g))⁻¹ * g) := by
  have e1 := localComponent_awayPart_self ι hι g
  have e2 := prG_cPl_inv_mul_eq_one FF ι hι g
  generalize (ι (prG C w g))⁻¹ * g = h at e1 e2 ⊢
  refine adelicGroup_ext FF fun v => ?_
  rw [map_mul, map_mul]
  by_cases h1 : v = w
  · rw [h1, e1]; simp
  by_cases h2 : v = AutomorphyLiftingStatement.conjPlace E w
  · rw [h2, e2]; simp
  rw [iota_v ι hιr x v h1 h2]; simp

def hmH : FiniteAdelicUnitaryGroup₄ B C →* FiniteAdelicUnitaryGroup₄ B C where
  toFun g := (ι (prG C w g))⁻¹ * g
  map_one' := by simp
  map_mul' g g' := by
    have hc := awayPart_mul_comm FF ι hι hιr g (prG C w g')⁻¹
    rw [map_inv] at hc
    show (ι (prG C w (g * g')))⁻¹ * (g * g') = (ι (prG C w g))⁻¹ * g * ((ι (prG C w g'))⁻¹ * g')
    rw [← mul_assoc ((ι (prG C w g))⁻¹ * g), hc, map_mul, map_mul]
    group

theorem awayPartHom_apply (g : FiniteAdelicUnitaryGroup₄ B C) : hmH FF ι hι hιr g = (ι (prG C w g))⁻¹ * g := rfl

theorem awayPartHom_localEmbedding (x : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) : hmH FF ι hι hιr (ι x) = 1 := by
  rw [awayPartHom_apply, hι, inv_mul_cancel]

theorem continuous_awayPartHom (hc : Continuous ι) : Continuous (hmH FF ι hι hιr) := by
  have := FF.top
  exact (continuous_inv.comp (hc.comp (FF.projectionContinuous₂ w))).mul continuous_id

end split

end
end TameTaylorWilesSystems.UnitaryFormsExistence
end

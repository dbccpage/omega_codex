import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.InducedFamilies
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.SumsOfFamilies
import Gln.Functoriality.Statements.AutomorphicForms.AdjointLift.LocalLifts
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.StandardCharacterFactors
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.LocalShape
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.LocalComponentTwists
import Gln.Functoriality.Statements.ArchimedeanParameters.FormalSums
import Gln.Functoriality.Statements.ArchimedeanParameters.ExistenceUniquenessWeights
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
namespace EulerProductFamilies
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
open AdmissibleField.In (IndFin IndInf)
open CompletedLFunctionResults (pol)
def EntireNowhereZero (e : ℂ → ℂ) : Prop := Differentiable ℂ e ∧ ∀ s, e s ≠ 0
theorem EntireNowhereZero.mul {e e' : ℂ → ℂ} (a : EntireNowhereZero e) (b : EntireNowhereZero e') : EntireNowhereZero fun s => e s * e' s :=
  ⟨a.1.mul b.1, fun s => mul_ne_zero (a.2 s) (b.2 s)⟩
theorem EntireNowhereZero.prod {ι : Type} (S : Finset ι) {e : ι → ℂ → ℂ} (a : ∀ i, EntireNowhereZero (e i)) : EntireNowhereZero fun s => ∏ i ∈ S, e i s := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨differentiable_const 1, fun _ => one_ne_zero⟩
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (a i).mul ih
theorem dc {F : ℂ → ℂ} (h : Differentiable ℂ F) : Differentiable ℂ fun s => F (1 - s) :=
  h.comp ((differentiable_const _).sub differentiable_id)
theorem fac_ne {α : Type} {g : α → ℂ} {y : ℂ} (H : HasProd g y) (hy : y ≠ 0) (v : α) : g v ≠ 0 := by
  intro z
  have t : Tendsto (fun S : Finset α => ∏ b ∈ S, g b) atTop (nhds y) := by simpa [HasProd] using H
  refine hy (tendsto_nhds_unique t ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ({v} : Finset α)] with S hS
  exact (Finset.prod_eq_zero (hS (Finset.mem_singleton_self v)) z).symm
section
variable {k : Fld} [NumberField k]
def HasEulerProductFunctionalEquation (φ : TotallyRealAndCMFunctoriality.Fam k) (e : ℂ → ℂ) : Prop := ∃ f g P Q : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ Differentiable ℂ P ∧
  Differentiable ℂ Q ∧ EuI 1 φ P f ∧ EuI 1 (dualF φ) Q g ∧
  (∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → f s ≠ 0 ∧ g s ≠ 0 ∧ P s ≠ 0 ∧ Q s ≠ 0) ∧
  ∀ s, f s * Q (1 - s) * LI (dualF φ) (1 - s) = e s * (g (1 - s) * P s) * LI φ s
def Cof (c : kˣ) (φ : TotallyRealAndCMFunctoriality.Fam k) : Prop := ∀ᶠ v in cofinite, eF c φ v = 1
theorem finiteLFactor_addFamily (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (v s) : LF (addFamily φ ψ) v s = LF φ v s * LF ψ v s := VerticalStripDecay.finiteLFactor_familyAdd φ ψ v s
theorem infiniteLFactor_addFamily (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (s) : LI (addFamily φ ψ) s = LI φ s * LI ψ s := VerticalStripDecay.infiniteLFactor_familyAdd φ ψ s
theorem dual_add (φ ψ : TotallyRealAndCMFunctoriality.Fam k) : dualF (addFamily φ ψ) = addFamily (dualF φ) (dualF ψ) := VerticalStripDecay.dual_add φ ψ
theorem eulerProduct_addFamily {x : ℝ} {φ ψ : TotallyRealAndCMFunctoriality.Fam k} {P P' f f' : ℂ → ℂ} (h : EuI x φ P f) (h' : EuI x ψ P' f') :
    EuI x (addFamily φ ψ) (fun s => P s * P' s) (fun s => f s * f' s) := fun s hs => by
  obtain ⟨y, hy, e⟩ := h s hs
  obtain ⟨y', hy', e'⟩ := h' s hs
  refine ⟨y * y', ?_, ?_⟩
  · simp only [finiteLFactor_addFamily, mul_inv]
    exact hy.mul hy'
  · show f s * f' s = _
    rw [e, e']; ring
theorem ev_add {φ ψ : TotallyRealAndCMFunctoriality.Fam k} {e e' : ℂ → ℂ} (a : HasEulerProductFunctionalEquation φ e) (b : HasEulerProductFunctionalEquation ψ e') : HasEulerProductFunctionalEquation (addFamily φ ψ) fun s => e s * e' s := by
  obtain ⟨f, g, P, Q, df, dg, dP, dQ, ef, eg, n, q⟩ := a
  obtain ⟨f', g', P', Q', df', dg', dP', dQ', ef', eg', n', q'⟩ := b
  refine ⟨fun s => f s * f' s, fun s => g s * g' s, fun s => P s * P' s, fun s => Q s * Q' s, df.mul df', dg.mul dg', dP.mul dP',
    dQ.mul dQ', eulerProduct_addFamily ef ef', ?_, fun s h1 h2 => ?_, fun s => ?_⟩
  · rw [dual_add]; exact eulerProduct_addFamily eg eg'
  · obtain ⟨a1, a2, a3, a4⟩ := n s h1 h2
    obtain ⟨b1, b2, b3, b4⟩ := n' s h1 h2
    exact ⟨mul_ne_zero a1 b1, mul_ne_zero a2 b2, mul_ne_zero a3 b3, mul_ne_zero a4 b4⟩
  · have u := q s
    have u' := q' s
    rw [dual_add, infiniteLFactor_addFamily, infiniteLFactor_addFamily]
    linear_combination (f' s * Q' (1 - s) * LI (dualF ψ) (1 - s)) * u + (e s * (g (1 - s) * P s) * LI φ s) * u'
theorem ev_zeroFamily_one : HasEulerProductFunctionalEquation (VerticalStripDecay.zeroFamily : TotallyRealAndCMFunctoriality.Fam k) fun _ => 1 := by
  have E : ∀ ψ : TotallyRealAndCMFunctoriality.Fam k, ψ = VerticalStripDecay.zeroFamily → EuI 1 ψ (fun _ => 1) fun _ => 1 := fun ψ e s _ => by
    subst e
    refine ⟨1, ?_, by simp⟩
    simp only [VerticalStripDecay.LF_zeroFamily, inv_one]
    exact hasProd_one
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1, differentiable_const _, differentiable_const _, differentiable_const _,
    differentiable_const _, E _ rfl, E _ VerticalStripDecay.dualF_zeroFamily, by simp, fun s => ?_⟩
  simp [VerticalStripDecay.dualF_zeroFamily, VerticalStripDecay.LI_zeroFamily]
theorem ev_sumS {ι : Type} (S : Finset ι) {φ : ι → TotallyRealAndCMFunctoriality.Fam k} {e : ι → ℂ → ℂ} (h : ∀ i, HasEulerProductFunctionalEquation (φ i) (e i)) :
    HasEulerProductFunctionalEquation (VerticalStripDecay.familyFinsetSum S φ) fun s => ∏ i ∈ S, e i s := by
  induction S using Finset.induction_on with
  | empty => rw [VerticalStripDecay.familyFinsetSum_empty]; simpa using ev_zeroFamily_one
  | insert a S ha ih =>
    have q : VerticalStripDecay.familyFinsetSum (insert a S) φ = addFamily (φ a) (VerticalStripDecay.familyFinsetSum S φ) := VerticalStripDecay.familyFinsetSum_insert ha φ
    rw [q]
    simp only [Finset.prod_insert ha]
    exact ev_add (h a) ih
theorem ev_sumF {ι : Type} [Fintype ι] {φ : ι → TotallyRealAndCMFunctoriality.Fam k} {e : ι → ℂ → ℂ} (h : ∀ i, HasEulerProductFunctionalEquation (φ i) (e i)) :
    HasEulerProductFunctionalEquation (familySum φ) fun s => ∏ i, e i s := ev_sumS Finset.univ h
theorem eulerProduct_of_addFamily {x : ℝ} {φ ψ : TotallyRealAndCMFunctoriality.Fam k} {P P' f f' : ℂ → ℂ} (h : EuI x (addFamily φ ψ) P f) (h' : EuI x ψ P' f')
    (n : ∀ s : ℂ, x < s.re → f' s ≠ 0) : EuI x φ (fun s => P s * f' s) (fun s => f s * P' s) := fun s hs => by
  obtain ⟨y, hy, e⟩ := h s hs
  obtain ⟨y', hy', e'⟩ := h' s hs
  have y0 : y' ≠ 0 := fun z => n s hs (by rw [e', z, mul_zero])
  refine ⟨y / y', ?_, ?_⟩
  · refine (hy.div₀ hy' y0).congr_fun fun v => ?_
    have w := fac_ne hy' y0 v
    rw [finiteLFactor_addFamily, mul_inv, mul_div_assoc, div_self w, mul_one]
  · show f s * P' s = P s * f' s * (y / y')
    rw [e, e']
    field_simp
theorem ev_sub (G : InfiniteLFactorGammaRealProduct) {φ ψ : TotallyRealAndCMFunctoriality.Fam k} {e e' : ℂ → ℂ} (a : HasEulerProductFunctionalEquation (addFamily φ ψ) e) (b : HasEulerProductFunctionalEquation ψ e') (de : Differentiable ℂ e)
    (ge : EntireNowhereZero e') : HasEulerProductFunctionalEquation φ fun s => e s / e' s := by
  obtain ⟨f, g, P, Q, df, dg, dP, dQ, ef, eg, n, q⟩ := a
  obtain ⟨f', g', P', Q', df', dg', dP', dQ', ef', eg', n', q'⟩ := b
  have one : ∀ s : ℂ, (1 : ℝ) < s.re → 1 ≤ s.re ∧ s ≠ 1 := fun s h =>
    ⟨h.le, fun z => by rw [z] at h; simp at h⟩
  refine ⟨fun s => f s * P' s, fun s => g s * Q' s, fun s => P s * f' s, fun s => Q s * g' s, df.mul dP', dg.mul dQ', dP.mul df',
    dQ.mul dg', eulerProduct_of_addFamily ef ef' fun s h => (n' s (one s h).1 (one s h).2).1, ?_, fun s h1 h2 => ?_, fun s => ?_⟩
  · rw [dual_add] at eg
    exact eulerProduct_of_addFamily eg eg' fun s h => (n' s (one s h).1 (one s h).2).2.1
  · obtain ⟨a1, a2, a3, a4⟩ := n s h1 h2
    obtain ⟨b1, b2, b3, b4⟩ := n' s h1 h2
    exact ⟨mul_ne_zero a1 b3, mul_ne_zero a2 b4, mul_ne_zero a3 b1, mul_ne_zero a4 b2⟩
  · have nN : InducedFamilyEpsilon.EntireNonzero (LI ψ) := ⟨(G k ψ 0).2.2.1, (G k ψ 0).2.2.2.1⟩
    have nD : InducedFamilyEpsilon.EntireNonzero fun s => LI (dualF ψ) (1 - s) := InducedFamilyEpsilon.EntireNonzero.comp ⟨(G k (dualF ψ) 0).2.2.1, (G k (dualF ψ) 0).2.2.2.1⟩
    have dN : Differentiable ℂ (LI φ) := (G k φ 0).2.2.1
    have dD : Differentiable ℂ fun s => LI (dualF φ) (1 - s) := dc (G k (dualF φ) 0).2.2.1
    have dF : Differentiable ℂ fun s => e' s * (f s * P' s * (Q (1 - s) * g' (1 - s)) * LI (dualF φ) (1 - s)) -
        e s * (g (1 - s) * Q' (1 - s) * (P s * f' s) * LI φ s) :=
      (ge.1.mul (((df.mul dP').mul ((dc dQ).mul (dc dg'))).mul dD)).sub
        (de.mul ((((dc dg).mul (dc dQ')).mul (dP.mul df')).mul dN))
    have z := InducedFamilyEpsilon.cancel dF (nN.mul nD) fun s => by
      have u := q s
      have u' := q' s
      rw [dual_add, infiniteLFactor_addFamily, infiniteLFactor_addFamily] at u
      linear_combination (e' s * (g' (1 - s) * P' s) * LI ψ s) * u - (e s * (g (1 - s) * P s) * LI φ s * LI ψ s) * u'
    have w := congrFun z s
    simp only [Pi.zero_apply] at w
    have h0 := ge.2 s
    field_simp
    linear_combination w
end
section
variable {f k : Fld} [NumberField f] [NumberField k]
theorem prod_up (h : f ≤ k) (g : AdelicSymplecticBasics.Pl k → ℂ) {y : ℂ} (H : HasProd g y) :
    HasProd (fun v => ∏ w ∈ (finite_placeLiesOver h v).toFinset, g w) y := by
  have H1 : HasProd (g ∘ (Equiv.sigmaFiberEquiv (InducedFamilyEpsilon.und h))) y :=
    (Equiv.sigmaFiberEquiv (InducedFamilyEpsilon.und h)).hasProd_iff.2 H
  refine H1.sigma fun v => ?_
  have e := Finset.hasProd (finite_placeLiesOver h v).toFinset g
  let q : ((finite_placeLiesOver h v).toFinset : Set (AdelicSymplecticBasics.Pl k)) ≃ {w // InducedFamilyEpsilon.und h w = v} :=
    Equiv.subtypeEquivRight fun w => by simp [InducedFamilyEpsilon.liesOver_iff_under_eq h v w]
  exact (q.hasProd_iff (f := fun c : {w // InducedFamilyEpsilon.und h w = v} => g c.1)).1 e
theorem eulerProduct_of_induced (I1 : InducedFiniteFactors) (h : f ≤ k) {x : ℝ} {φ' : TotallyRealAndCMFunctoriality.Fam k} {φ : TotallyRealAndCMFunctoriality.Fam f} {P F : ℂ → ℂ} (I : IndFin h φ' φ)
    (E : EuI x φ' P F) : EuI x φ P F := fun s hs => by
  obtain ⟨y, H, e⟩ := E s hs
  refine ⟨y, ?_, e⟩
  refine (prod_up h _ H).congr_fun fun v => ?_
  rw [LF, I v, (I1 f k h φ' v).1 s, Finset.prod_inv_distrib]
theorem ev_ind (I1 : InducedFiniteFactors) (I2 : InducedParameterCompatibility) (h : f ≤ k) {φ' : TotallyRealAndCMFunctoriality.Fam k} {φ : TotallyRealAndCMFunctoriality.Fam f} {e : ℂ → ℂ} (I : IndFin h φ' φ)
    (J : IndInf h φ' φ) (a : HasEulerProductFunctionalEquation φ' e) : HasEulerProductFunctionalEquation φ e := by
  obtain ⟨F, g, P, Q, dF, dg, dP, dQ, eF', eg, n, q⟩ := a
  refine ⟨F, g, P, Q, dF, dg, dP, dQ, eulerProduct_of_induced I1 h I eF', eulerProduct_of_induced I1 h (InducedFamilyEpsilon.dualFin I1 h I) eg, n, fun s => ?_⟩
  rw [InducedFamilyEpsilon.infiniteLFactor_eq_of_induced I2 h J s, InducedFamilyEpsilon.infiniteLFactor_eq_of_induced I2 h ((I2.1 f k h).1 φ' φ J).1 (1 - s)]
  exact q s
end
section
variable {k : Fld} [NumberField k]
theorem pol_ne {T : Multiset ℝ} (hT : T = 0 ∨ T = {0}) {s : ℂ} (hs : s ≠ 1) :
    pol (T.map fun t => 1 + t * I) s ≠ 0 ∧ pol ((T.map (-·) : Multiset ℝ).map fun t => 1 + t * I) s ≠ 0 := by
  have h : s - 1 ≠ 0 := sub_ne_zero.2 hs
  rw [InducedFamilyEpsilon.cm, InducedFamilyEpsilon.cm]
  rcases hT with rfl | rfl
  · simp [pol]
  · simpa [pol] using h
theorem ev_pre {φ : TotallyRealAndCMFunctoriality.Fam k} {T : Multiset ℝ} (h : HasFunctionalEquationWithPoles φ T) (hT : T = 0 ∨ T = {0}) :
    ∃ e, EntireNowhereZero e ∧ HasEulerProductFunctionalEquation φ e ∧ ∀ c, Cof c φ ∧ ∀ s, eG c φ s = e s := by
  obtain ⟨f, f', a, B, F, F', a0, B0, E, Q⟩ := h
  have hB : (B : ℂ) ≠ 0 := by exact_mod_cast B0.ne'
  refine ⟨fun s => a * (B : ℂ) ^ s, ⟨(differentiable_const _).mul fun s => (differentiableAt_id).const_cpow (Or.inl hB), fun s => ?_⟩,
    ⟨f, f', _, _, F.1, F'.1, Du.diffPol _, Du.diffPol _, F.2.2.1, F'.2.2.1, fun s h1 h2 =>
      ⟨F.2.2.2 s h1, ?_, (pol_ne hT h2).1, (pol_ne hT h2).2⟩, fun s => ?_⟩, E⟩
  · refine mul_ne_zero a0 ?_
    rw [Complex.cpow_def_of_ne_zero hB]
    exact Complex.exp_ne_zero _
  · exact F'.2.2.2 s h1
  · have q := Q s
    rw [InducedFamilyEpsilon.pol2 T s, InducedFamilyEpsilon.polePolynomial_one_sub T s]
    show _ = a * (B : ℂ) ^ s * _ * _
    linear_combination ((-1 : ℂ) ^ Multiset.card T) * q
theorem cof_add {c : kˣ} {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (a : Cof c φ) (b : Cof c ψ) : Cof c (addFamily φ ψ) := by
  filter_upwards [a, b] with v h1 h2
  funext s
  have e : eF c (addFamily φ ψ) v s = eF c φ v s * eF c ψ v s := VerticalStripDecay.finiteEpsilon_familyAdd c φ ψ v s
  rw [e, h1, h2]; simp
theorem cof_sub {c : kˣ} {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (a : Cof c (addFamily φ ψ)) (b : Cof c ψ) : Cof c φ := by
  filter_upwards [a, b] with v h1 h2
  funext s
  have e : eF c (addFamily φ ψ) v s = eF c φ v s * eF c ψ v s := VerticalStripDecay.finiteEpsilon_familyAdd c φ ψ v s
  rw [h1, h2] at e
  simpa using e.symm
theorem globalEpsilon_addFamily {c : kˣ} {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (a : Cof c φ) (b : Cof c ψ) (s) : eG c (addFamily φ ψ) s = eG c φ s * eG c ψ s :=
  VerticalStripDecay.globalEpsilon_familyAdd a b s
theorem globalEpsilon_familyFinsetSum {ι : Type} (S : Finset ι) {c : kˣ} {φ : ι → TotallyRealAndCMFunctoriality.Fam k} (h : ∀ i, Cof c (φ i)) :
    Cof c (VerticalStripDecay.familyFinsetSum S φ) ∧ ∀ s, eG c (VerticalStripDecay.familyFinsetSum S φ) s = ∏ i ∈ S, eG c (φ i) s := by
  induction S using Finset.induction_on with
  | empty =>
    rw [VerticalStripDecay.familyFinsetSum_empty]
    exact ⟨Eventually.of_forall fun v => funext fun s => VerticalStripDecay.eF_zeroFamily c v s, fun s => by simp [eG, VerticalStripDecay.eF_zeroFamily, VerticalStripDecay.eI_zeroFamily]⟩
  | insert a S ha ih =>
    have q : VerticalStripDecay.familyFinsetSum (insert a S) φ = addFamily (φ a) (VerticalStripDecay.familyFinsetSum S φ) := VerticalStripDecay.familyFinsetSum_insert ha φ
    rw [q]
    refine ⟨cof_add (h a) ih.1, fun s => ?_⟩
    rw [globalEpsilon_addFamily (h a) ih.1, ih.2, Finset.prod_insert ha]
theorem globalEpsilon_familySum {ι : Type} [Fintype ι] {c : kˣ} {φ : ι → TotallyRealAndCMFunctoriality.Fam k} (h : ∀ i, Cof c (φ i)) :
    Cof c (familySum φ) ∧ ∀ s, eG c (familySum φ) s = ∏ i, eG c (φ i) s := globalEpsilon_familyFinsetSum Finset.univ h
theorem cross {x : ℝ} {φ : TotallyRealAndCMFunctoriality.Fam k} {P P' f f' : ℂ → ℂ} (df : Differentiable ℂ f) (df' : Differentiable ℂ f')
    (dP : Differentiable ℂ P) (dP' : Differentiable ℂ P') (h : EuI x φ P f) (h' : EuI x φ P' f') (s : ℂ) :
    f s * P' s = f' s * P s := by
  have da : AnalyticOnNhd ℂ (fun s => f s * P' s) Set.univ := fun z _ => (df.mul dP').analyticAt z
  have db : AnalyticOnNhd ℂ (fun s => f' s * P s) Set.univ := fun z _ => (df'.mul dP).analyticAt z
  have key : (fun s => f s * P' s) =ᶠ[nhds ((x + 1 : ℝ) : ℂ)] fun s => f' s * P s := by
    have o : {s : ℂ | x < s.re} ∈ nhds ((x + 1 : ℝ) : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [o] with s hs
    obtain ⟨y, Hy, ey⟩ := h s hs
    obtain ⟨y', Hy', ey'⟩ := h' s hs
    rw [ey, ey', Hy.unique Hy']; ring
  exact congrFun (da.eq_of_eventuallyEq db key) s
theorem ev_uniq (G : InfiniteLFactorGammaRealProduct) {φ : TotallyRealAndCMFunctoriality.Fam k} {e e' : ℂ → ℂ} (de : Differentiable ℂ e) (de' : Differentiable ℂ e')
    (a : HasEulerProductFunctionalEquation φ e) (b : HasEulerProductFunctionalEquation φ e') : e = e' := by
  obtain ⟨f, g, P, Q, df, dg, dP, dQ, ef, eg, n, q⟩ := a
  obtain ⟨f', g', P', Q', df', dg', dP', dQ', ef', eg', n', q'⟩ := b
  have two : (1 : ℝ) ≤ (2 : ℂ).re ∧ (2 : ℂ) ≠ 1 := ⟨by simp, by norm_num⟩
  have nN : InducedFamilyEpsilon.EntireNonzero (LI φ) := ⟨(G k φ 0).2.2.1, (G k φ 0).2.2.2.1⟩
  have nD : InducedFamilyEpsilon.EntireNonzero fun s => LI (dualF φ) (1 - s) := InducedFamilyEpsilon.EntireNonzero.comp ⟨(G k (dualF φ) 0).2.2.1, (G k (dualF φ) 0).2.2.2.1⟩
  have n1 : InducedFamilyEpsilon.EntireNonzero f' := InducedFamilyEpsilon.nzOf df' (n' 2 two.1 two.2).1
  have n2 : InducedFamilyEpsilon.EntireNonzero P := InducedFamilyEpsilon.nzOf dP (n 2 two.1 two.2).2.2.1
  have n3 : InducedFamilyEpsilon.EntireNonzero fun s => Q (1 - s) := (InducedFamilyEpsilon.nzOf dQ (n 2 two.1 two.2).2.2.2).comp
  have n4 : InducedFamilyEpsilon.EntireNonzero fun s => g' (1 - s) := (InducedFamilyEpsilon.nzOf dg' (n' 2 two.1 two.2).2.1).comp
  have z := InducedFamilyEpsilon.cancel (de'.sub de) (((((n1.mul n2).mul n3).mul n4).mul nD).mul nN) fun s => by
    have u := q s
    have u' := q' s
    have c1 := cross df df' dP dP' ef ef' s
    have c2 := cross dg dg' dQ dQ' eg eg' (1 - s)
    simp only [Pi.sub_apply]
    linear_combination (e' s * g' (1 - s) * P' s * LI φ s) * u - (e s * g (1 - s) * P s * LI φ s) * u' -
      (e' s * Q (1 - s) * g' (1 - s) * LI (dualF φ) (1 - s) * LI φ s) * c1 +
      (e s * f' s * P s * LI (dualF φ) (1 - s) * LI φ s) * c2
  funext s
  have w := congrFun z s
  simp only [Pi.sub_apply, Pi.zero_apply] at w
  exact (sub_eq_zero.1 w).symm
end
end EulerProductFamilies
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
namespace EulerProductFamilies
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AdmissibleField.In (IndFin IndInf)
open AutomorphicRepComparison (famC)
section
variable {k : Fld} [NumberField k]
theorem core (G : InfiniteLFactorGammaRealProduct) {J : Type} [Fintype J] (a b : J → ℕ) (N : ℕ) {φ o : TotallyRealAndCMFunctoriality.Fam k} {x y : J → TotallyRealAndCMFunctoriality.Fam k} {eo : ℂ → ℂ}
    {e d : J → ℂ → ℂ} (go : EntireNowhereZero eo) (ge : ∀ j, EntireNowhereZero (e j)) (gd : ∀ j, EntireNowhereZero (d j)) (vo : HasEulerProductFunctionalEquation o eo) (vx : ∀ j, HasEulerProductFunctionalEquation (x j) (e j))
    (vy : ∀ j, HasEulerProductFunctionalEquation (y j) (d j)) (co : ∀ c, Cof c o ∧ ∀ s, eG c o s = eo s) (cx : ∀ c j, Cof c (x j)) (cy : ∀ c j, Cof c (y j))
    (ny : ∀ c j s, eG c (y j) s ≠ 0) (rel : ∀ c j s, eG c (x j) s * d j s = eG c (y j) s * e j s)
    (E : addFamily φ (addFamily (familySum fun p : Σ j, Fin (b j) => x p.1) (familySum fun p : Σ j, Fin (a j) => y p.1)) =
      addFamily (familySum fun _ : Fin N => o) (addFamily (familySum fun p : Σ j, Fin (a j) => x p.1) (familySum fun p : Σ j, Fin (b j) => y p.1))) :
    HasMeromorphicFunctionalEquation φ := by
  have sg : ∀ (m : J → ℕ) (t : J → ℂ), ∏ p : Σ j, Fin (m j), t p.1 = ∏ j, t j ^ m j := fun m t => by
    rw [Fintype.prod_sigma]; simp
  have vA := ev_sumF (φ := fun p : Σ j, Fin (b j) => x p.1) (e := fun p => e p.1) fun p => vx p.1
  have vB := ev_sumF (φ := fun p : Σ j, Fin (a j) => y p.1) (e := fun p => d p.1) fun p => vy p.1
  have vC := ev_sumF (φ := fun p : Σ j, Fin (a j) => x p.1) (e := fun p => e p.1) fun p => vx p.1
  have vD := ev_sumF (φ := fun p : Σ j, Fin (b j) => y p.1) (e := fun p => d p.1) fun p => vy p.1
  have vO := ev_sumF (φ := fun _ : Fin N => o) (e := fun _ => eo) fun _ => vo
  have gA : EntireNowhereZero fun s => ∏ p : Σ j, Fin (b j), e p.1 s := EntireNowhereZero.prod Finset.univ fun p => ge p.1
  have gB : EntireNowhereZero fun s => ∏ p : Σ j, Fin (a j), d p.1 s := EntireNowhereZero.prod Finset.univ fun p => gd p.1
  have gC : EntireNowhereZero fun s => ∏ p : Σ j, Fin (a j), e p.1 s := EntireNowhereZero.prod Finset.univ fun p => ge p.1
  have gD : EntireNowhereZero fun s => ∏ p : Σ j, Fin (b j), d p.1 s := EntireNowhereZero.prod Finset.univ fun p => gd p.1
  have gO : EntireNowhereZero fun s => ∏ _ : Fin N, eo s := EntireNowhereZero.prod Finset.univ fun _ => go
  have v1 := ev_add vO (ev_add vC vD)
  rw [← E] at v1
  obtain ⟨f, g, P, Q, df, dg, dP, dQ, ef, eg, n, q⟩ := ev_sub G v1 (ev_add vA vB) (gO.mul (gC.mul gD)).1 (gA.mul gB)
  have key : ∀ c, Cof c φ ∧ ∀ s, eG c φ s = ((∏ _ : Fin N, eo s) * ((∏ p : Σ j, Fin (a j), e p.1 s) * ∏ p : Σ j, Fin (b j), d p.1 s)) /
      ((∏ p : Σ j, Fin (b j), e p.1 s) * ∏ p : Σ j, Fin (a j), d p.1 s) := fun c => by
    have kA := globalEpsilon_familySum (c := c) (φ := fun p : Σ j, Fin (b j) => x p.1) fun p => cx c p.1
    have kB := globalEpsilon_familySum (c := c) (φ := fun p : Σ j, Fin (a j) => y p.1) fun p => cy c p.1
    have kC := globalEpsilon_familySum (c := c) (φ := fun p : Σ j, Fin (a j) => x p.1) fun p => cx c p.1
    have kD := globalEpsilon_familySum (c := c) (φ := fun p : Σ j, Fin (b j) => y p.1) fun p => cy c p.1
    have kO := globalEpsilon_familySum (c := c) (φ := fun _ : Fin N => o) fun _ => (co c).1
    have c2 := cof_add kA.1 kB.1
    have c3 := cof_add kC.1 kD.1
    have c1 : Cof c (addFamily φ (addFamily (familySum fun p : Σ j, Fin (b j) => x p.1) (familySum fun p : Σ j, Fin (a j) => y p.1))) := by
      rw [E]; exact cof_add kO.1 c3
    have cφ := cof_sub c1 c2
    refine ⟨cφ, fun s => ?_⟩
    have I := congrArg (fun χ => eG c χ s) E
    beta_reduce at I
    rw [globalEpsilon_addFamily cφ c2, globalEpsilon_addFamily kA.1 kB.1, globalEpsilon_addFamily kO.1 c3, globalEpsilon_addFamily kC.1 kD.1, kA.2, kB.2, kC.2, kD.2, kO.2, (co c).2 s,
      sg b fun j => eG c (x j) s, sg a fun j => eG c (y j) s, sg a fun j => eG c (x j) s, sg b fun j => eG c (y j) s] at I
    rw [sg a fun j => e j s, sg b fun j => d j s, sg b fun j => e j s, sg a fun j => d j s]
    have R : ∀ m : J → ℕ, (∏ j, eG c (x j) s ^ m j) * (∏ j, d j s ^ m j) = (∏ j, eG c (y j) s ^ m j) * ∏ j, e j s ^ m j := fun m => by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← mul_pow, ← mul_pow, rel c j s]
    have Ra := R a
    have Rb := R b
    have nY : ∀ m : J → ℕ, (∏ j, eG c (y j) s ^ m j) ≠ 0 := fun m =>
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (ny c j s)
    have nE : (∏ j, e j s ^ b j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ ((ge j).2 s)
    have nD : (∏ j, d j s ^ a j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ ((gd j).2 s)
    have nYa := nY a
    have nYb := nY b
    generalize (∏ j, eG c (y j) s ^ a j) = Ya at *
    generalize (∏ j, eG c (y j) s ^ b j) = Yb at *
    generalize (∏ j, eG c (x j) s ^ a j) = Xa at *
    generalize (∏ j, eG c (x j) s ^ b j) = Xb at *
    generalize (∏ j, e j s ^ a j) = Ea at *
    generalize (∏ j, e j s ^ b j) = Eb at *
    generalize (∏ j, d j s ^ a j) = Da at *
    generalize (∏ j, d j s ^ b j) = Db at *
    generalize (∏ _ : Fin N, eo s) = O at *
    generalize eG c φ s = Gs at *
    rw [eq_div_iff (mul_ne_zero nE nD)]
    refine mul_left_cancel₀ (mul_ne_zero nYa nYb) ?_
    linear_combination (Da * Db) * I - (Gs * Ya * Da) * Rb + (O * Yb * Db) * Ra
  refine ⟨f, g, P, Q, df, dg, dP, dQ, ef, eg, n, fun c => ⟨(key c).1, funext fun s => ?_⟩, fun s => ?_⟩
  · rw [(key c).2, (key 1).2]
  · rw [(key 1).2 s]
    exact q s
theorem one_pre (S : SupercuspidalCorrespondenceExists) (P : RankinSelbergPairFunctionalEquation) : HasFunctionalEquationWithPoles (famC (Hecke.one k).cusp) {0} := by
  have u : (Hecke.one k).cusp.Unitary := AutomorphicTensorProduct.one_unit
  have q := (P k 1 1 _ _ one_pos one_pos u u).2 0 ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero, Hecke.one_dual]⟩
  rwa [Du.ten_one S] at q
theorem eta_pre (S : SupercuspidalCorrespondenceExists) (P : RankinSelbergPairFunctionalEquation) (η : Cusp k (Fin 1)) (u : η.Unitary)
    (du : ∀ t, RankinSelbergTheory.Du η (Hecke.one k).cusp t → t = 0) : ∃ T : Multiset ℝ, (T = 0 ∨ T = {0}) ∧ HasFunctionalEquationWithPoles (famC η) T := by
  have Q := P k 1 1 η _ one_pos one_pos u AutomorphicTensorProduct.one_unit
  rw [Du.ten_one S] at Q
  by_cases e : ∃ t, RankinSelbergTheory.Du η (Hecke.one k).cusp t
  · obtain ⟨t, ht⟩ := e
    obtain rfl := du t ht
    exact ⟨{0}, Or.inr rfl, Q.2 0 ht⟩
  · exact ⟨0, Or.inl rfl, Q.1 (not_exists.1 e)⟩
theorem one_eq (S : SupercuspidalCorrespondenceExists) {o : TotallyRealAndCMFunctoriality.Fam k} (h : IsOne o) : o = famC (Hecke.one k).cusp :=
  (LocalAdjointLifts.isOne_eq h).trans (LocalAdjointLifts.isOne_eq (Du.ten_one S)).symm
end
theorem step (S : SupercuspidalCorrespondenceExists) (LA : EpsilonInductivityDegreeZero) (P : RankinSelbergPairFunctionalEquation) (I1 : InducedFiniteFactors) (I2 : InducedParameterCompatibility) {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L)
    (η : Cusp L (Fin 1)) (u : η.Unitary) (du : ∀ t, RankinSelbergTheory.Du η (Hecke.one L).cusp t → t = 0) {o' : TotallyRealAndCMFunctoriality.Fam L} (ho : IsOne o')
    {x y : TotallyRealAndCMFunctoriality.Fam k} (F1 : IndFin h (famC η) x) (J1 : IndInf h (famC η) x) (F2 : IndFin h o' y) (J2 : IndInf h o' y) :
    ∃ e d, EntireNowhereZero e ∧ EntireNowhereZero d ∧ HasEulerProductFunctionalEquation x e ∧ HasEulerProductFunctionalEquation y d ∧ ∀ c, Cof c x ∧ Cof c y ∧ ∀ s, eG c y s ≠ 0 ∧ eG c x s * d s = eG c y s * e s := by
  obtain rfl := one_eq S ho
  obtain ⟨T, hT, p⟩ := eta_pre S P η u du
  obtain ⟨e, ge, ve, ce⟩ := ev_pre p hT
  obtain ⟨d, gd, vd, cd⟩ := ev_pre (one_pre S P (k := L)) (Or.inr rfl)
  refine ⟨e, d, ge, gd, ev_ind I1 I2 h F1 J1 ve, ev_ind I1 I2 h F2 J2 vd, fun c => ?_⟩
  have t := LA k L h _ (famC η) y x 1 c ho F2 J2 (fun w => WeilDeligneDictionary.LocalComponentParameter.dim_par S (ptV L w) η) (ArchimedeanWeilGroup.FormalSumsOnModel.card_at ArchimedeanWeilGroup.archimedeanDictionary_holds η)
    (StandardCharacterFactors.unr_par S η one_pos) F1 J1
  have t' := LA k L h _ _ y y 1 c ho F2 J2 (fun w => WeilDeligneDictionary.LocalComponentParameter.dim_par S (ptV L w) (Hecke.one L).cusp)
    (ArchimedeanWeilGroup.FormalSumsOnModel.card_at ArchimedeanWeilGroup.archimedeanDictionary_holds _) (StandardCharacterFactors.unr_par S _ one_pos) F2 J2
  refine ⟨t.1, t'.1, fun s => ⟨(t.2.2.1 s).2, ?_⟩⟩
  have w := t.2.2.2 s
  rwa [pow_one, pow_one, (ce _).2 s, (cd _).2 s] at w
end EulerProductFamilies
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AutomorphicRepComparison (famC)
theorem artinLFunctionOfBrauer_holds : ArtinLFunctionOfBrauer := by
  intro S B LA P D G I1 I2 k _ N ρ φ fl ar ai
  obtain ⟨tm, J, _, a, b, L, nL, h, η, o', x, y, H, E⟩ := B S k N ρ φ (famC (Hecke.one k).cusp) fl ar ai (Du.ten_one S)
  refine ⟨?_, tm⟩
  have st : ∀ j, ∃ e d, EulerProductFamilies.EntireNowhereZero e ∧ EulerProductFamilies.EntireNowhereZero d ∧ EulerProductFamilies.HasEulerProductFunctionalEquation (x j) e ∧ EulerProductFamilies.HasEulerProductFunctionalEquation (y j) d ∧ ∀ c, EulerProductFamilies.Cof c (x j) ∧ EulerProductFamilies.Cof c (y j) ∧
      ∀ s, eG c (y j) s ≠ 0 ∧ eG c (x j) s * d s = eG c (y j) s * e s := fun j => by
    have := nL j
    exact EulerProductFamilies.step S LA P I1 I2 (h j) (η j) (H j).1 (H j).2.2.1 (H j).2.1 (H j).2.2.2.1 (H j).2.2.2.2.1 (H j).2.2.2.2.2.1
      (H j).2.2.2.2.2.2
  choose e d ge gd vx vy cc using st
  obtain ⟨eo, go, vo, co⟩ := EulerProductFamilies.ev_pre (EulerProductFamilies.one_pre S P (k := k)) (Or.inr rfl)
  exact EulerProductFamilies.core G a b N go ge gd vo vx vy co (fun c j => (cc j c).1) (fun c j => (cc j c).2.1) (fun c j s => ((cc j c).2.2 s).1)
    (fun c j s => ((cc j c).2.2 s).2) E
theorem inducedTrivialEpsilonReduction_holds : InducedTrivialEpsilonReduction := by
  intro S AC PM P D G I1 I2 f k _ _ h o i c ho F J
  obtain ⟨N, ρ, fl, R⟩ := PM f k h
  obtain ⟨ar, ai⟩ := R o i ho F J
  obtain ⟨⟨f1, g1, P1, Q1, d1, d2, d3, d4, e1, e2, n, ic, fe⟩, -⟩ := AC f N ρ i fl ar ai
  obtain ⟨e, ge, ve, ce⟩ := EulerProductFamilies.ev_pre (EulerProductFamilies.one_pre S P (k := k)) (Or.inr rfl)
  obtain rfl := EulerProductFamilies.one_eq S ho
  have vi : EulerProductFamilies.HasEulerProductFunctionalEquation i e := EulerProductFamilies.ev_ind I1 I2 h F J ve
  have v1 : EulerProductFamilies.HasEulerProductFunctionalEquation i (eG 1 i) := ⟨f1, g1, P1, Q1, d1, d2, d3, d4, e1, e2, n, fe⟩
  obtain ⟨a, B, a0, B0, sh⟩ := shape f i (ic 1).1
  have hB : (B : ℂ) ≠ 0 := by exact_mod_cast B0.ne'
  have d : Differentiable ℂ (eG 1 i) := by
    rw [show eG 1 i = fun s => a * (B : ℂ) ^ s from funext sh]
    exact (differentiable_const _).mul fun s => (differentiableAt_id).const_cpow (Or.inl hB)
  have q := EulerProductFamilies.ev_uniq G d ge.1 v1 vi
  funext s
  rw [(ic c).2, q, (ce _).2 s]
end CompletedLFunctionTheory
end
end

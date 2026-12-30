import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.QuadraticBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.CuspidalTransport
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.Assembly
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.PrincipalSeries
open NumberField Filter Topology IsDedekindDomain
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData WeilDeligneTheory EulerProductAnalysis AutomorphicComparison
variable {X : GaloisHodgeTateData} {K : TotallyRealSubfield}
def symSquareTraceCoeff (M : Multiset ℂ) (k : ℕ) : ℂ := (DirichletSeriesPositivity.trPow M k ^ 2 + DirichletSeriesPositivity.trPow M (2 * k)) / 2
theorem csym_add_eq_add_trPow_mul (M N : Multiset ℂ) (k) :
    symSquareTraceCoeff (M + N) k = symSquareTraceCoeff M k + symSquareTraceCoeff N k + DirichletSeriesPositivity.trPow M k * DirichletSeriesPositivity.trPow N k := by
  simp only [symSquareTraceCoeff, trPow_add]; ring
def MeromorphicNonvanishingAtOne (c : TotallyRealFieldFinitePlace K → ℕ → ℂ) (S : Finset (SymmetricPowerDeduction.Pl K)) : Prop := ∃ (L : ℂ → ℂ) (x₀ : ℝ),
  MeromorphicAt L 1 ∧ meromorphicOrderAt L 1 ≤ 0 ∧ DifferentiableOn ℂ L H1 ∧ ∀ s : ℂ, x₀ < s.re → HasPartialEulerProduct c S s (L s)
theorem MeromorphicNonvanishingAtOne.add {c c' : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S} (h : MeromorphicNonvanishingAtOne c S) (h' : MeromorphicNonvanishingAtOne c' S) : MeromorphicNonvanishingAtOne (c + c') S := by
  obtain ⟨L, x, a1, a2, a3, a4⟩ := h; obtain ⟨L', x', b1, b2, b3, b4⟩ := h'
  exact ⟨L * L', max x x', a1.mul b1, meromorphicOrderAt_mul a1 b1 ▸ add_nonpos a2 b2, a3.mul b3, fun s hs =>
    (a4 s ((le_max_left _ _).trans_lt hs)).add (b4 s ((le_max_right _ _).trans_lt hs))⟩
theorem meromorphicNonvanishingAtOne_zero (S : Finset (SymmetricPowerDeduction.Pl K)) : MeromorphicNonvanishingAtOne 0 S :=
  ⟨fun _ => 1, 0, .const _ _, ord_le ⟨1, one_pos, by simp⟩, differentiableOn_const _, fun s _ => eul_zero S s⟩
def projectionDatum {n : ℕ} (y : Fin n → ℂ) : Multiset ℂ :=
  (Finset.univ.sigma fun i : Fin n => Finset.Ici i).val.map fun p => y p.1 * y p.2
theorem prod_one_sub_prs_eq_iSym {n : ℕ} (y : Fin n → ℂ) (Z : ℂ) : ((projectionDatum y).map fun α => 1 - α * Z).prod = SymplecticTransfer.iSym y Z := by
  rw [projectionDatum, Multiset.map_map, SymplecticTransfer.iSym, Finset.prod_sigma']; rfl
theorem trPow_prs_eq_csym {n : ℕ} (y : Fin n → ℂ) (k : ℕ) : DirichletSeriesPositivity.trPow (projectionDatum y) k = symSquareTraceCoeff (Finset.univ.val.map y) k := by
  have e : DirichletSeriesPositivity.trPow (projectionDatum y) k = ∑ i, ∑ j ∈ Finset.Ici i, y i ^ k * y j ^ k := by
    rw [projectionDatum, DirichletSeriesPositivity.trPow, Multiset.map_map, Finset.sum_sigma']; simp only [Function.comp_def, mul_pow]; rfl
  have e' : ∑ i, ∑ j ∈ Finset.Ici i, y i ^ k * y j ^ k = ∑ i, ∑ j ∈ Finset.Iic i, y i ^ k * y j ^ k :=
    (Finset.sum_comm' (t' := Finset.univ) (s' := Finset.Iic) (by simp)).trans (by simp only [mul_comm])
  have k2 : ∀ i, ∑ j ∈ Finset.Ici i, y i ^ k * y j ^ k + ∑ j ∈ Finset.Iic i, y i ^ k * y j ^ k =
      y i ^ k * ∑ j, y j ^ k + y i ^ (2 * k) := fun i => by
    rw [← Finset.sum_union_inter, show Finset.Ici i ∪ Finset.Iic i = Finset.univ by
      ext j; simpa using le_total i j, show Finset.Ici i ∩ Finset.Iic i = {i} by
      ext j; simp [le_antisymm_iff, and_comm], Finset.mul_sum]
    simp; ring
  have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => k2 i
  rw [Finset.sum_add_distrib, ← e', Finset.sum_add_distrib, ← Finset.sum_mul] at this
  rw [e]
  simp only [symSquareTraceCoeff, DirichletSeriesPositivity.trPow, Multiset.map_map, Function.comp_def]
  change _ = ((∑ j, y j ^ k) ^ 2 + ∑ j, y j ^ (2 * k)) / 2
  linear_combination this / 2
theorem norm_eq_one_of_mem_prs {n : ℕ} {y : Fin n → ℂ} (h : ∀ i, ‖y i‖ = 1) : ∀ α ∈ projectionDatum y, ‖α‖ = 1 := fun α hα => by
  obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hα
  simp [h]
theorem norm_csym_le_sq_add {n : ℕ} {y : Fin n → ℂ} (h : ∀ i, ‖y i‖ = 1) (k) : ‖symSquareTraceCoeff (Finset.univ.val.map y) k‖ ≤ n ^ 2 + n := by
  have : ∀ k, ‖DirichletSeriesPositivity.trPow (Finset.univ.val.map y) k‖ ≤ n := fun k => by
    rw [DirichletSeriesPositivity.trPow, Multiset.map_map]
    exact (norm_sum_le _ _).trans (by simp [h])
  rw [symSquareTraceCoeff, norm_div, Complex.norm_two]
  refine (half_le_self (norm_nonneg _)).trans ((norm_add_le _ _).trans (add_le_add ?_ (this _)))
  rw [norm_pow]; gcongr; exact this _
theorem hasProd_euler_multiset_exp {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S : Finset (SymmetricPowerDeduction.Pl K)} {s y : ℂ} (M : Out S → Multiset ℂ)
    (h : ∀ v, c v.1 = DirichletSeriesPositivity.trPow (M v)) (hb : ∀ v, ∀ α ∈ M v, ‖α‖ = 1) (hs : 0 < s.re) (hy : HasSum (term c S s) y) :
    HasProd (fun v : Out S => (((M v).map fun α => 1 - α * (qv v.1 : ℂ) ^ (-s)).prod)⁻¹) (Complex.exp y) := by
  have key : ∀ v : Out S, ∃ g, HasSum (fun k : ℕ => term c S s (v, k)) g ∧
      Complex.exp g = (((M v).map fun α => 1 - α * (qv v.1 : ℂ) ^ (-s)).prod)⁻¹ := fun v => by
    have q2 : (2 : ℝ) ≤ qv v.1 := by exact_mod_cast two_le_qv₂ v.1
    obtain ⟨g, h1, h2⟩ := log_exists_hasSum_tracePow_exp_eq_inv_prod (M v) ((qv v.1 : ℂ) ^ (-s)) fun α hα => norm_lt (by
      rw [hb v α hα]; exact Real.one_lt_rpow (by linarith) hs)
    refine ⟨g, ?_, h2⟩
    convert h1 using 2 with k
    simp only [term, h]
    rw [← Complex.cpow_nat_mul]; push_cast; congr 3; ring
  choose g h1 h2 using key
  have := (hy.prod_fiberwise h1).cexp
  convert this using 1
  ext v; exact (h2 v).symm
namespace AutomorphicLFunctionHypotheses
variable (A : AutomorphicLFunctionHypotheses) (lf : LocalFacts (world X)) (sh : AutomorphicComparison.LocalFactorShape (world X))
include A lf
theorem zeta (S : Finset (SymmetricPowerDeduction.Pl K)) (s : ℂ) (hs : 1 < s.re) : Summable (term (fun _ _ => 1) S s) := by
  have u : ∀ v : TotallyRealFieldFinitePlace K, Unr ((UC.one K.K).par (.inl v)) := fun v a ha => by
    rw [A.par_one, Multiset.mem_singleton] at ha
    exact ha ▸ (lf.unr_one K v).1
  convert A.G.jacquetShalikaConvergence K _ _ S (fun v _ => ⟨u v, u v⟩) s hs using 3 with v k
  have e := (congrFun (A.pairParameter_one lf (UC.one K.K)) (.inl v)).trans (A.par_one (.inl v))
  have e' : sat (pp X (UC.one K.K) (UC.one K.K) (.inl v)) = {1} := by
    rw [e, sat, Multiset.map_singleton]
    erw [(lf.unr_one K v).2]; simp
  erw [e']
  funext k; simp [DirichletSeriesPositivity.trPow]
include sh
theorem meromorphicNonvanishingAtOne_pair {ι : Type} (ρ : UC K.K) (π : ι → UC K.K) (I : Finset ι) : ∀ᶠ S in atTop, MeromorphicNonvanishingAtOne (fun v k =>
    DirichletSeriesPositivity.trPow (sat (ρ.par (.inl v))) k * DirichletSeriesPositivity.trPow (∑ i ∈ I, sat ((π i).par (.inl v))) k) S := by
  induction I using Finset.induction_on with
  | empty => exact .of_forall fun S => by convert meromorphicNonvanishingAtOne_zero S using 3; simp [DirichletSeriesPositivity.trPow]
  | insert i I hi ih =>
    obtain ⟨f, g, e, Q, C⟩ := A.core lf sh ρ (π i)
    filter_upwards [ih, A.big ρ (π i)] with S h b
    obtain ⟨h1, -, h3, h4, h5⟩ := A.part lf sh b C
    convert MeromorphicNonvanishingAtOne.add ⟨_, 1, mero_div h1 C.dQ 1, ord_le (h5 1 (by simp)), h4, fun s hs => (h3 s hs).congr
      (c' := fun v k => DirichletSeriesPositivity.trPow (sat (ρ.par (.inl v))) k * DirichletSeriesPositivity.trPow (sat ((π i).par (.inl v))) k)
      fun v hv => funext fun k => (lf.laws K (.inl v)).trPow_satake_tensorParameter (GaloisRepresentationBasics.q_pos (pt K v)).ne' (b.2 v hv).1
        (b.2 v hv).2 k⟩ h using 3
    simp [Finset.sum_insert hi, trPow_add, mul_add]
theorem meromorphicNonvanishingAtOne_symSquare {ι : Type} (π : ι → UC K.K) (I : Finset ι) :
    ∀ᶠ S in atTop, MeromorphicNonvanishingAtOne (fun v => symSquareTraceCoeff (∑ i ∈ I, sat ((π i).par (.inl v)))) S := by
  induction I using Finset.induction_on with
  | empty => exact .of_forall fun S => by convert meromorphicNonvanishingAtOne_zero S using 3; funext k; simp [DirichletSeriesPositivity.trPow, symSquareTraceCoeff]
  | insert i I hi ih =>
    filter_upwards [ih, A.sym lf sh (π i), A.meromorphicNonvanishingAtOne_pair lf sh (π i) π I] with S h1 h2 h3
    convert ((show MeromorphicNonvanishingAtOne _ S from h2).add h1).add h3 using 3
    funext k; rw [Finset.sum_insert hi, csym_add_eq_add_trPow_mul]; rfl
end AutomorphicLFunctionHypotheses
end AutomorphicRepresentationsGL

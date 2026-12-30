import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.CyclicModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodesLiftCharts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsOnBranches
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.ReductionHeights
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.MatrixRepresentation
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.BaseChange

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lf
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.UltrafilterModuleSystem Classical
open JetModuleSystems.Vl hiding ex
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S.Kv (le_one)
open JetModuleSystems.S (one deg_map mulCoeffMatrix_map quasiIso_for_most_places)
open MumfordTateTateForms.LU MumfordTateTateForms.LG Cx Rc
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ M : ExponentialSizeIndexSets c.b} {e a a₀ q : BoxSides c.b c.V} {v : Win c.F}

theorem num {β V τ h : ℕ} {C : ℝ} (t : 1 ≤ τ) (b : (β : ℝ) ≤ Real.exp (|C| * τ ^ h)) :
    ((β : ℝ) * ((τ ^ 3 : ℕ) + 1) ^ V * ((β * (3 * τ ^ 3) : ℕ) + 1) ^ (τ ^ 3 * V) * Real.exp (τ ^ 3)) ^ 3 ≤ Real.exp (3 * (|C| + V * (|C| + 4) + 1) * (τ ^ (h + 6) : ℕ)) := by
  have t : (1 : ℝ) ≤ τ := Nat.one_le_cast.2 t
  have p : ∀ i ≤ h + 6, (τ : ℝ) ^ i ≤ τ ^ (h + 6) := fun _ => pow_le_pow_right₀ t
  have m : ((β * (3 * τ ^ 3) : ℕ) + 1 : ℝ) ≤ Real.exp (|C| * τ ^ h + 3 * τ ^ 3) := by
    rw [Real.exp_add]; push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _))
    rw [mul_add, mul_one]; exact add_le_add (by gcongr) (Real.one_le_exp (by positivity))
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul b (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) V)
    (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) m _) (by positivity) (by positivity)) (Real.exp_nonneg _)) 3).trans ?_
  simp only [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  push_cast
  have a := mul_le_mul_of_nonneg_left (p h (by omega)) (abs_nonneg C)
  have a' := mul_le_mul_of_nonneg_left (p (h + 3) (by omega)) (by positivity : 0 ≤ V * |C|)
  have a₃ := mul_le_mul_of_nonneg_left (p 3 (by omega)) V.cast_nonneg
  have a₆ := mul_le_mul_of_nonneg_left (p 6 (by omega)) V.cast_nonneg
  rw [pow_add _ h 3] at a'
  nlinarith [p 3 (by omega)]
variable (c)
theorem HT : Tendsto c.b.H₀ c.b.U atTop := tendsto_atTop_mono' _ c.H₀_ge ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp c.τ_top))
abbrev oK : MvPolynomial c.V (𝓞 K) →+* MvPolynomial c.V K := MvPolynomial.map (algebraMap _ K)
theorem integralInclusion_injective : Function.Injective (oK c) := map_injective _ RingOfIntegers.coe_injective
def ai : ∀ j, Option (c.β.ι j) → Matrix (c.β.ι j) (c.β.ι j) (MvPolynomial c.V (𝓞 K)) := c.a_int.choose
theorem integralCoordinate_map_eq_and_height : ∀ᶠ j in c.UU, ∀ i, (ai c j i).map (oK c) = c.cov.a j i ∧ ∀ x, HasEntriesOfHouseLe (c.τ j ^ 3) ((ai c j i).map (·.coeff x)) := c.a_int.choose_spec
theorem ind' (j) (p : c.β.ι j → _) (h : ∑ i, c.cov.y j (p i) * c.cov.fr j i = 0) : p = 0 := let ⟨_, G⟩ := c.ex_good; (G.2 j).2.2.2.1 p h
theorem co_eq {j} {p p' : c.β.ι j → _} (h : ∑ i, c.yo j (p i) * c.cov.fr j i = ∑ i, c.yo j (p' i) * c.cov.fr j i) (i) : p i = p' i :=
  integralInclusion_injective c (sub_eq_zero.1 (congrFun (ind' c j (fun i => oK c (p i) - oK c (p' i)) (by simpa only [map_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero, yo] using h)) i))
theorem nd : ∀ᶠ j in c.UU, FAlg (ai c j) ∧ ((fT (ai c j)).map (oK c)).det ≠ 0 ∧ (∀ x i, c.cov.h j * x.elim 1 (c.cov.fr j) * c.cov.fr j i = ∑ y, c.yo j (ai c j x y i) * c.cov.fr j y) ∧
    ∀ n i, c.cov.h j ^ n * c.cov.fr j i = ∑ x, c.yo j ((ai c j none ^ n) x i) * c.cov.fr j x ∧
      c.cov.h j ^ n * c.cov.fr j i ^ (n + 1) = ∑ x, c.yo j (fP (ai c j) n x i) * c.cov.fr j x := (integralCoordinate_map_eq_and_height c).mono fun j z => by
  obtain ⟨_, G⟩ := c.ex_good
  obtain ⟨_, h, -, i, s⟩ := G.2 j
  have r := c.cov.a_eq j
  have := finiteAlgebraMatrixProperty_holds _ _ _ _ _ _ _ h r i (s 1)
  rw [← funext fun i => (z i).1] at this r
  refine ⟨.of_map _ (integralInclusion_injective c) this.1, by rw [traceForm_map]; exact this.2.1, r, fun n i => ?_⟩
  have := this.2.2 n i
  rwa [← powerMatrix_map, ← Matrix.map_pow] at this
variable {c}
variable (v) in
abbrev rq (θ : PM (fun _ => 𝓞 K) c.V κ ι) : PM (fun j => (v j).k) c.V κ ι := fun j => (θ j).map (MvPolynomial.map (ρq v j))
variable (v) in
def aq : ∀ j, Option (c.β.ι j) → Matrix (c.β.ι j) (c.β.ι j) (MvPolynomial c.V (v j).k) := fun j i => (ai c j i).map (MvPolynomial.map (ρq v j))
abbrev nq (v : Win c.F) (j : ℕ) : ℕ := qK v j - 1
theorem exponent_add_one_eq_modulus (j) : nq v j + 1 = qK v j := Nat.sub_add_cancel (Nat.pos_of_ne_zero (pow_ne_zero _ (v j).p.2.ne_zero))
theorem co_mul {j} {ι κ : Type} [Fintype κ] [DecidableEq κ] {f} {θ : Matrix (κ × c.β.ι j) (κ × c.β.ι j) _} {θ' : Matrix (κ × c.β.ι j) ι _}
    (h : ∀ a x i, (if a = i then f else 0) * c.cov.fr j x = ∑ x', c.yo j (θ (a, x') (i, x)) * c.cov.fr j x') (a y) :
    ∑ x', c.yo j ((θ * θ') (a, x') y) * c.cov.fr j x' = f * ∑ x', c.yo j (θ' (a, x') y) * c.cov.fr j x' := by
  simp only [yo, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul] at h ⊢
  rw [Finset.sum_comm, sum_prod_type, Finset.sum_eq_single a (fun i _ n => Finset.sum_eq_zero fun x _ => ?_) (by simp), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_right_comm _ _ (c.cov.fr j _), ← Finset.sum_mul, ← h, if_true]; ring
  · simp only [mul_right_comm _ _ (c.cov.fr j _), ← Finset.sum_mul, ← h, if_neg n.symm, zero_mul]
theorem oneKronecker_map {O L α β : Type} [CommRing O] [CommRing L] [DecidableEq α] (f : O →+* L) (θ : Matrix β β O) : (oneKronecker α θ).map f = oneKronecker α (θ.map f) := by
  ext1; simp [one_apply, apply_ite f]
theorem em_mem (j) (f : (c.X j).S) : c.embedIntoCoverHom j f ∈ c.IntegralFunctionSubring j := Subring.subset_closure (.inl ⟨f, c.em_eq j f⟩)
theorem integralCoordinate_mem (j p) : c.yo j p ∈ c.IntegralFunctionSubring j := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have m : cst Φ ((r : K) : ℂ) ∈ (c.X j).S := (c.X j).le (pol_le (cst_pol (Subring.subset_closure (.inr ⟨(r : K).2, r.isIntegral_coe.map (algebraMap K ℂ).toIntAlgHom⟩))))
    rw [yo, map_C]; exact ((c.iso_eq j).2 (c.inS j ⟨_, m⟩)).2.1 _ rfl ▸ em_mem j ⟨_, m⟩
  | add p q a a' => rw [yo, map_add, map_add]; exact add_mem a a'
  | mul_X p u a => rw [yo, map_mul, map_mul, map_X]; exact mul_mem a (Subring.subset_closure (.inr ⟨u, rfl⟩))
theorem bd_S (j) : MumfordTateTateForms.LG.bd Φ ∈ (c.X j).S := (c.X j).le (pol_le (bd_mem c.st))
theorem fr_mem (j x) : c.cov.fr j x ∈ c.IntegralFunctionSubring j :=
  ((c.iso_eq j).2 (c.inS j (⟨_, bd_S j⟩ ^ _ * (c.fr j).b _ * ⟨_, (c.X j).le a_mem⟩ ^ _))).2.2 x rfl ▸ em_mem j _
theorem h_mem (j) : c.cov.h j ∈ c.IntegralFunctionSubring j := let ⟨s, _, h⟩ := c.h_eq j; h (c.inS j (⟨_, bd_S j⟩ ^ s * (c.fr j).h)) rfl ▸ em_mem j _
variable (c) in
def yS (j : ℕ) : MvPolynomial c.V (𝓞 K) →+* c.IntegralFunctionSubring j := ((c.cov.y j).comp (oK c)).codRestrict _ (integralCoordinate_mem j)
abbrev fS (j) (x : c.β.ι j) : c.IntegralFunctionSubring j := ⟨_, fr_mem j x⟩
abbrev hS (c : Cx A Φ K l k δ Ax) (j) : c.IntegralFunctionSubring j := ⟨_, h_mem j⟩
variable {ψ : ∀ j, c.IntegralFunctionSubring j →+* Matrix (ν.ι j) (ν.ι j) (v j).k}
theorem ρ_surj (j) : Function.Surjective (MvPolynomial.map (σ := c.V) (ρq v j)) := map_surjective _ Ideal.Quotient.mk_surjective
theorem ex_Y (m : MoO (ρq v) ψ) : ∃ Y : PolynomialModuleFamily (fun j => (v j).k) c.V ν, ∀ j p, Y j (p.map (ρq v j)) = ψ j (yS c j p) := by
  have z : ∀ j, RingHom.ker (MvPolynomial.map (σ := c.V) (ρq v j)) ≤ RingHom.ker ((ψ j).comp (yS c j)) := fun j => by
    rw [MvPolynomial.ker_map, Ideal.map_le_iff_le_comap]
    exact fun r h => (m j r _).trans (by rw [show ρq v j r = 0 from h, zero_smul])
  have o := fun j => RingHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv (ρ_surj (c := c) (v := v) j)) ⟨_, z j⟩
  refine ⟨fun j => ⟨_, fun r => ?_⟩, o⟩
  obtain ⟨r, rfl⟩ : ∃ x, ρq v j x = r := Ideal.Quotient.mk_surjective r
  exact (congrArg _ (map_C _ _).symm).trans ((o j _).trans ((m j r _).trans (Algebra.algebraMap_eq_smul_one _).symm))
theorem ap_eq {j} {T : Type} [Ring T] (φ : c.IntegralFunctionSubring j →+* T) (f : c.IntegralFunctionSubring j) : ap φ f.1 = φ f := dif_pos f.2
variable {Y : PolynomialModuleFamily (fun j => (v j).k) c.V ν} (hY : ∀ j p, Y j (p.map (ρq v j)) = ψ j (yS c j p))
include hY
theorem Y_mon (j m) : Y j (monomial m 1) = ψ j (yS c j (monomial m 1)) ∧ c.cov.y j (monomial m 1) = (yS c j (monomial m 1)).1 :=
  ⟨by rw [← hY, map_monomial, RingHom.map_one], congrArg (c.cov.y j) (by rw [map_monomial, RingHom.map_one])⟩
theorem rel {j} {f : c.IntegralFunctionSubring j} {p : c.β.ι j → _} (h : f.1 = ∑ x, c.yo j (p x) * c.cov.fr j x) : ψ j f = ∑ x, ψ j (fS j x) * Y j ((p x).map (ρq v j)) := by
  simp only [hY, ← map_mul, ← map_sum]
  exact congrArg _ (Subtype.ext (h.trans (by rw [AddSubmonoidClass.coe_finset_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)))
theorem Y_comm (j f p) : Commute (ψ j f) (Y j p) := by obtain ⟨p, rfl⟩ := ρ_surj j p; exact hY j p ▸ (Commute.all _ _).map _

end TranscendenceDegreeOne.E.Lf

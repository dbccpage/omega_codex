import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.PowerSeriesStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen.P
open Matrix Module Polynomial
open ProPGrothendieck.NumberFieldCase₂ (pp)
open MvPowerSeries in
theorem pderiv_subst_chain_rule {σ τ R : Type} [Fintype σ] [CommRing R] {a : σ → MvPowerSeries τ R} (h : HasSubst a) (i : τ) (f : MvPowerSeries σ R) : pderiv (R := R) i (f.subst a) = ∑ j, (pderiv (R := R) j f).subst a * pderiv (R := R) i (a j) := by
  classical
  let _ : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  open MvPowerSeries.WithPiTopology in
  have c : ∀ {σ : Type} (j : σ), Continuous (pderiv (R := R) j : MvPowerSeries σ R → _) := fun j => continuous_pi fun d => (continuous_coeff R _).mul continuous_const
  open MvPowerSeries.WithPiTopology in
  refine (denseRange_toMvPowerSeries (R := R) (σ := σ)).induction_on f (isClosed_eq ((c i).comp (continuous_subst h)) (continuous_finsetSum _ fun j _ => ((continuous_subst h).comp (c j)).mul continuous_const)) fun g => ?_
  simp only [pderiv_coe, subst_coe]
  induction g using MvPolynomial.induction_on with
  | C x => simp
  | add x y u v => simp [u, v, add_mul, Finset.sum_add_distrib]
  | mul_X x j u => simp [u, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply, apply_ite, mul_assoc]
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℚ_[p]) (b b' : Fin n → ℚ_[p])
theorem hasSubst_linearForm_transpose : MvPowerSeries.HasSubst fun i => (lf (γᵀ i) : MvPowerSeriesOverPadicSeries p n) := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp [lf]
def substitutionDerivation : Derivation ℚ_[p] (MvPowerSeriesOverPadicSeries p n) (MvPowerSeriesOverPadicSeries p n) := ∑ i, b i • (CompatibilityTheory.MvPowerSeries.pderiv _ i).restrictScalars ℚ_[p]
theorem derivationSubst_d (f : MvPowerSeriesOverPadicSeries p n) : dS b f = substitutionDerivation b f := ((congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ_[p]) (A := MvPowerSeriesOverPadicSeries p n) (M := MvPowerSeriesOverPadicSeries p n)) (fun i => b i • (CompatibilityTheory.MvPowerSeries.pderiv (PowerSeries ℚ_[p]) i).restrictScalars ℚ_[p]) _) f).trans (Finset.sum_apply _ _ _)).symm
def lA : MvPowerSeriesOverPadicSeries p n →ₐ[ℚ_[p]] MvPowerSeriesOverPadicSeries p n := (MvPowerSeries.substAlgHom (hasSubst_linearForm_transpose γ)).restrictScalars ℚ_[p]
theorem derivationSubst_l (f : MvPowerSeriesOverPadicSeries p n) : ls γ f = lA γ f := (MvPowerSeries.substAlgHom_apply (hasSubst_linearForm_transpose γ) f).symm
theorem derivation_apply_X (i : Fin n) : substitutionDerivation b (.X i : MvPowerSeriesOverPadicSeries p n) = b i • 1 := by simp [← derivationSubst_d, dS, MvPowerSeries.pderiv_X, Pi.single_apply]
theorem dD_lA_eq_lA_dD_vecMul (f : MvPowerSeriesOverPadicSeries p n) : substitutionDerivation b (lA γ f) = lA γ (substitutionDerivation (b ᵥ* γ) f) := by
  have e : ∀ j, dS b (lf (γᵀ j)) = (b ᵥ* γ) j • (1 : MvPowerSeriesOverPadicSeries p n) := fun j => by simp [derivationSubst_d, lf, derivation_apply_X, smul_smul, ← Finset.sum_smul, vecMul, dotProduct, mul_comm]
  rw [← derivationSubst_d, ← derivationSubst_d, ← derivationSubst_l, ls, dS, dS, map_sum]
  simp only [pderiv_subst_chain_rule (hasSubst_linearForm_transpose γ), Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp only [← mul_smul_comm, ← Finset.mul_sum]; rw [← dS, e, map_smul, ← derivationSubst_l, mul_smul_comm, mul_one]; rfl
theorem hasSubst_exponential_sub_one {r : ℕ} (a : Fin r → Fin n → ℚ_[p]) : MvPowerSeries.HasSubst fun i => (th (a i) 0 - 1 : MvPowerSeriesOverPadicSeries p n) := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
  have h : PowerSeries.HasSubst (lf (a i) : MvPowerSeriesOverPadicSeries p n) := .of_constantCoeff_zero (by simp [lf])
  rw [th, map_sub, map_mul, PowerSeries.constantCoeff_subst h, finsum_eq_single _ 0 fun d o => by simp [lf, o]]
  simp
theorem exponential_substitution_smul {r : ℕ} (a : Fin r → Fin n → ℚ_[p]) (c : ℚ_[p]) (g : MvPowerSeriesOverPadicSeries p r) : sb a (c • g) = c • sb a g := by
  simp only [sb, ← MvPowerSeries.substAlgHom_apply (hasSubst_exponential_sub_one a)]
  exact map_smul ((MvPowerSeries.substAlgHom (hasSubst_exponential_sub_one a)).restrictScalars ℚ_[p]) c g
theorem mem_orthogonal_span_iff_dotProduct_eq_zero {r : ℕ} {a : Fin r → Fin n → ℚ_[p]} {b} : b ∈ pp (Submodule.span ℚ_[p] (Set.range a)) ↔ ∀ j, b ⬝ᵥ a j = 0 := by
  simp only [pp, Submodule.mem_iInf]
  exact ⟨fun h j => (dotProduct_comm _ _).trans (h _ (Submodule.subset_span ⟨j, rfl⟩)), fun h u m => (dotProduct_comm u b).trans ((Submodule.span_le (p := (dotProductBilin ℚ_[p] ℚ_[p] b).ker)).2 (by rintro _ ⟨j, rfl⟩; exact h j) m)⟩
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen.P

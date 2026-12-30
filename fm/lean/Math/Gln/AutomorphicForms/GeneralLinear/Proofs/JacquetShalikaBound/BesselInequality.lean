import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.ParsevalUnfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Tower.Coefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.AveragingRules

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology InnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaParsevalBessel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.MirabolicTowerConvergence (AdelicCharacterRules ps_of psi_zero conj_mul_psi psi_neg rational_dotProduct_eq_algebraMap cont_dot)
open GeneralLinearForms.Proofs₂.L_c69 (avg_const avg_mul_const)

theorem additiveCharacter_half_inv_finrank (k : Type) [Field k] [NumberField k] :
    ee (algebraMap ℝ (EE k) (1 / (2 * (Module.finrank ℚ k : ℝ)))) = -1 := by
  have hd : (Module.finrank ℚ k : ℝ) ≠ 0 := by
    have : 0 < Module.finrank ℚ k := Module.finrank_pos
    positivity
  unfold ee
  rw [Algebra.trace_algebraMap, mixedEmbedding.finrank, nsmul_eq_mul]
  have e : (Module.finrank ℚ k : ℝ) * (1 / (2 * (Module.finrank ℚ k : ℝ))) = 1 / 2 := by field_simp
  rw [e]
  have e2 : 2 * (Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = Real.pi * I := by push_cast; ring
  rw [e2, Complex.exp_pi_mul_I]

variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι]

def e (ξ : ι → k) (x : ι → Ad k) : ℂ := psi (ra ξ ⬝ᵥ x)

theorem e_cont (h : AdelicCharacterRules k) (ξ : ι → k) : Continuous (e ξ) := h.cont.comp (cont_dot _)
theorem e_add (h : AdelicCharacterRules k) (ξ : ι → k) (x y : ι → Ad k) : e ξ (x + y) = e ξ x * e ξ y := by
  unfold e; rw [dotProduct_add, h.add]
theorem e_per (h : AdelicCharacterRules k) (ξ : ι → k) : Per (e ξ) := by
  intro η x; rw [e_add h]; unfold e; rw [rational_dotProduct_eq_algebraMap, h.rat, one_mul]
theorem e_sub (h : AdelicCharacterRules k) (ξ η : ι → k) (x : ι → Ad k) : e (η - ξ) x = e η x * conj (e ξ x) := by
  unfold e
  have : ra (η - ξ) ⬝ᵥ x = ra η ⬝ᵥ x + -(ra ξ ⬝ᵥ x) := by
    rw [← neg_dotProduct, ← add_dotProduct]; congr 1; funext i; simp [ra, sub_eq_add_neg]
  rw [this, h.add, psi_neg h]

theorem nontriv (hb : St_bas) (hp : St_psi) (ξ : ι → k) (hξ : ξ ≠ 0) : ∃ y, e ξ y ≠ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ξ i ≠ 0 := by by_contra hh; push Not at hh; exact hξ (funext hh)
  obtain ⟨x, hx⟩ : ∃ x : Ad k, x = infiniteInclusion (algebraMap ℝ (EE k) (1 / (2 * (Module.finrank ℚ k : ℝ)))) := ⟨_, rfl⟩
  have hI : IsIntegralAdele₂ x := by
    intro v; rw [hx, ((hb k).infiniteEmbeddingComponents _).2 v]; simp
  have h3 := (hp k).2.2.2.2 x hI
  rw [hx, ((hb k).infiniteEmbeddingComponents _).1, additiveCharacter_half_inv_finrank, ← hx] at h3
  refine ⟨Pi.single i (algebraMap k _ (ξ i)⁻¹ * x), ?_⟩
  unfold e
  rw [dotProduct_single]
  have : ra ξ i * (algebraMap k (Ad k) (ξ i)⁻¹ * x) = x := by
    unfold ra; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hi, map_one, one_mul]
  rw [this, h3]; norm_num

variable [AdeleTopologyProperties k]

theorem orth (hb : St_bas) (hp : St_psi) (ha : St_avg) (ξ : ι → k) : avg (e ξ) = if ξ = 0 then 1 else 0 := by
  have h := ps_of (k := k) hp
  split_ifs with h0
  · subst h0
    have : e (0 : ι → k) = fun _ => (1 : ℂ) := by
      funext x; unfold e
      have : ra (0 : ι → k) = 0 := by funext i; simp [ra]
      rw [this, zero_dotProduct, psi_zero h]
    rw [this, avg_const ha]
  · obtain ⟨y, hy⟩ := nontriv hb hp ξ h0
    have s := (ha k ι).shift (e ξ) y (e_cont h ξ) (e_per h ξ)
    simp only [e_add h] at s
    rw [avg_mul_const] at s
    have : avg (e ξ) * (e ξ y - 1) = 0 := by rw [mul_sub, s]; ring
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd (sub_eq_zero.1 h1) hy

abbrev mu (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (ι : Type) [Fintype ι] : Measure (ι → Ad k) :=
  (muP k ι).restrict (Set.univ.pi fun _ => D0 k)

theorem mem2 (ha : St_avg) (H : (ι → Ad k) → ℂ) (hH : Continuous H) : MemLp H 2 (mu k ι) := by
  have i1 : Integrable H (mu k ι) := (ha k ι).int H hH
  refine (memLp_two_iff_integrable_sq_norm i1.1).2 ?_
  have i2 : Integrable (fun x => ((‖H x‖ ^ 2 : ℝ) : ℂ)) (mu k ι) := (ha k ι).int _ (by fun_prop)
  exact i2.re.congr (ae_of_all _ fun x => Complex.ofReal_re _)

theorem inner_toLp {f g : (ι → Ad k) → ℂ} (hf : MemLp f 2 (mu k ι)) (hg : MemLp g 2 (mu k ι)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = avg fun x => g x * conj (f x) := by
  rw [L2.inner_def]; unfold avg
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply]

theorem bessel (hb : St_bas) (hp : St_psi) (ha : St_avg) (F : (ι → Ad k) → ℂ) (hF : Continuous F) :
    Summable fun ξ : ι → k => ‖cf F ξ‖ ^ 2 := by
  have h := ps_of (k := k) hp
  let v : (ι → k) → Lp ℂ 2 (mu k ι) := fun ξ => (mem2 ha (e ξ) (e_cont h ξ)).toLp (e ξ)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro ξ η
    rw [inner_toLp]
    simp only [← e_sub h]
    rw [show (fun x => e (η - ξ) x) = e (η - ξ) from rfl, orth hb hp ha]
    simp only [sub_eq_zero, eq_comm]
  have := hv.inner_products_summable ((mem2 ha F hF).toLp F)
  refine this.congr fun ξ => ?_
  rw [inner_toLp]; rfl

end GeneralLinearForms.Proofs₂.JacquetShalikaParsevalBessel

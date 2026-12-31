import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.CharacterOnCosets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistsOfForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.TwistsAndConjugates

variable {k : Type} [Field k] [NumberField k]

def tw {n : ℕ} (φ : G k n → ℂ) (ψ : G k 1 → ℂ) : G k n → ℂ := fun x => φ x * ψ (dt x)

theorem tw_cusp {n : ℕ} {φ : G k n → ℂ} {ψ : G k 1 → ℂ} (hf : IsCuspForm φ) (hψ : IsCuspForm ψ) :
    IsCuspForm (tw φ ψ) where
  cont := hf.cont.mul (hψ.cont.comp continuous_dt₂)
  inv γ g := by simp only [tw, map_mul, detGLOne_map]; rw [hf.inv, hψ.inv]
  cen z := by
    obtain ⟨c, hc⟩ := hf.cen z
    refine ⟨c * (ψ (dt (blockScalarDiagonal n z : G k n)) / ψ 1), fun g => ?_⟩
    have h1 := ps_one_ne hψ.cen hψ.ne
    have h2 := ps_mul hψ.cen (dt (blockScalarDiagonal n z : G k n)) (dt g)
    simp only [tw, map_mul, hc]
    rw [show ψ (dt (blockScalarDiagonal n z : G k n) * dt g) = ψ (dt (blockScalarDiagonal n z : G k n)) * ψ (dt g) / ψ 1 by rw [eq_div_iff h1, h2]]
    ring
  bdd := by
    obtain ⟨C1, h1⟩ := hf.bdd
    obtain ⟨C2, h2⟩ := hψ.bdd
    refine ⟨C1 * C2, fun g => ?_⟩
    rw [tw, norm_mul]
    exact mul_le_mul (h1 g) (h2 _) (norm_nonneg _) ((norm_nonneg _).trans (h1 g))
  cusp i hi hin μ _ D hD g := by
    simp only [tw, map_mul, dt_uni_eq_one, one_mul]
    rw [MeasureTheory.integral_mul_const, hf.cusp i hi hin μ D hD g, zero_mul]
  ne := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf.ne
    exact Function.ne_iff.mpr ⟨x, mul_ne_zero hx (ps_ne hψ.cen hψ.ne _)⟩

theorem tw_sat (hp : UniformiserAndDetCompatibility) (v : Pl k) {n : ℕ} {φ : G k n → ℂ} {ψ : G k 1 → ℂ} {a : Multiset ℂ} {z : ℂ}
    (ha : Sat v φ a) (hz : Sat v ψ {z}) : Sat v (tw φ ψ) (a.map (· * z)) := by
  refine ⟨by rw [Multiset.card_map]; exact ha.1, fun m hm g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · simp only [tw, map_mul, dt_jFin_eq_jFin_dia_det hp]
    rw [ha.2.1 m hm, hz.2.1 _ ((hp k n v).2.2.2.1 m hm)]
  · have e1 : hecke v (blockScalarDiagonal i ϖ) (tw φ ψ) g = hecke v (blockScalarDiagonal i ϖ) φ g * (z ^ i * ψ (dt g)) := by
      unfold hecke
      rw [finsum_mem_mul]
      refine finsum_mem_congr rfl fun h hh => ?_
      simp only [tw, map_mul]
      rw [ps_coset hp v hz hϖ (blockScalarDiagonal i ϖ) (det_partialScalar₄ hi ϖ) h hh]
    rw [e1, ha.2.2 ϖ hϖ i hi g]
    have e2 : a.map (· * z) = a.map (z • ·) := by
      congr 1; funext w; simp [mul_comm]
    rw [e2, ← Multiset.pow_smul_esymm, smul_eq_mul]
    simp only [tw]; ring

end GeneralLinearForms.Proofs₂.TwistsOfForms

import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.MatrixCoefficient.BasicProperties

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixCoefficientProperties₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.Proofs₂.GoodIntegrandPeriodBound

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem pi0_left (hc : AdelicAnalysis.St_cmp) (hsl : ReductionTheory.St_sl) (hn : 0 < n) {v : Pl k} {φ : G k n → ℂ} (h : IsBoundedAutomorphicUnitary φ)
    (hK : ∀ x ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g) {hh : G k n} (hv : gv v hh = 1)
    (x : GL (Fin n) (kv v)) (hx : x ∈ KO v n) (y : GL (Fin n) (kv v)) :
    TranslatedInnerProduct φ φ (hh * finitePlaceEmbedding v (x * y)) = TranslatedInnerProduct φ φ (hh * finitePlaceEmbedding v y) := by
  obtain ⟨B, hB⟩ := sl_good (k := k) hsl hn
  have hJ := Gf_P0f_of_Wv h (hh * finitePlaceEmbedding v y)
  obtain ⟨C, hC⟩ := hJ.bd
  have hr := (hB _ hJ C hC).2.2.1 (finitePlaceEmbedding v x)
  refine Eq.trans ?_ hr
  show per 0 _ = per 0 _
  congr 1; funext g
  simp only [P0f]
  rw [hK x hx g, map_mul, ← mul_assoc hh, ← GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace.comm1 (hc k n) hv x]
  simp only [mul_assoc]

theorem pi0_right {v : Pl k} {φ : G k n → ℂ} (hK : ∀ x ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g)
    (hh : G k n) (y x : GL (Fin n) (kv v)) (hx : x ∈ KO v n) :
    TranslatedInnerProduct φ φ (hh * finitePlaceEmbedding v (y * x)) = TranslatedInnerProduct φ φ (hh * finitePlaceEmbedding v y) := by
  simp only [TranslatedInnerProduct, map_mul, ← mul_assoc, hK x hx]

theorem pi0_hecke (hsl : ReductionTheory.St_sl) (hcos : SymmetricFunctions.St_cos) (hn : 0 < n) {v : Pl k} {a : Multiset ℂ} {φ : G k n → ℂ}
    (h : IsBoundedAutomorphicUnitary φ) (hs : Sat v φ a) {ϖ : (kv v)ˣ} (hϖ : Unif v ϖ) (hh : G k n) (i : ℕ) (hi : i ≤ n) (g : GL (Fin n) (kv v)) :
    ∑ᶠ c ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n), TranslatedInnerProduct φ φ (hh * finitePlaceEmbedding v (g * c.out)) =
      √(q v) ^ (i * (n - i)) * a.esymm i * TranslatedInnerProduct φ φ (hh * finitePlaceEmbedding v g) := by
  have hfin := GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace.orb_fin hcos v i ϖ hϖ hi
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  obtain ⟨B, hB⟩ := sl_good (k := k) hsl hn
  have hint : ∀ y, IntegrableOn (P0f φ y) S0 (qm k n n) := fun y =>
    (hB _ (Gf_P0f_of_Wv h y) _ (Gf_P0f_of_Wv h y).bd.choose_spec).2.1
  show ∑ c ∈ hfin.toFinset, per 0 (P0f φ (hh * finitePlaceEmbedding v (g * c.out))) = _ * per 0 (P0f φ (hh * finitePlaceEmbedding v g))
  simp only [period_zero_eq_setIntegral]
  rw [← integral_finsetSum _ (fun c _ => hint _), ← integral_const_mul]
  congr 1; funext z
  have hk := hs.2.2 ϖ hϖ i hi (z * (hh * finitePlaceEmbedding v g))
  rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hfin] at hk
  simp only [P0f, map_mul, ← mul_assoc] at hk ⊢
  rw [← Finset.sum_mul, hk]

theorem matrixCoefficient_factor_zonal (hsl : ReductionTheory.St_sl) (hc : AdelicAnalysis.St_cmp) (hcos : SymmetricFunctions.St_cos) (hsU : LocalSphericalIntegrals.SphericalFunctionUniqueness) (hn : 0 < n)
    {v : Pl k} {a : Multiset ℂ} {φ : G k n → ℂ} (h : IsBoundedAutomorphicUnitary φ) (hs : Sat v φ a)
    {ϖ : (kv v)ˣ} {ω : GL (Fin n) (kv v) → ℂ} (hϖ : Unif v ϖ) (ha : a.prod ≠ 0) (hz : Zon ϖ a ω) :
    PeriodLemmas.Fa v ω (TranslatedInnerProduct φ φ) := by
  intro hh y hv
  set D : GL (Fin n) (kv v) → ℂ := fun y => TranslatedInnerProduct φ φ (hh * finitePlaceEmbedding v y) - TranslatedInnerProduct φ φ hh * ω y with hD
  have hsph : Sph ϖ a D := by
    refine ⟨fun x hx g => ?_, fun i hi g => ?_⟩
    · simp only [hD, pi0_right hs.2.1 hh g x hx, hz.1.1 x hx g]
    · have hfin := GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace.orb_fin hcos v i ϖ hϖ hi
      have h1 := pi0_hecke hsl hcos hn h hs hϖ hh i hi g
      have h2 := hz.1.2 i hi g
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h1 h2 ⊢
      simp only [hD, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
      ring
  have hleft : ∀ x ∈ KO v n, ∀ g, D (x * g) = D g := fun x hx g => by
    simp only [hD, pi0_left hc hsl hn h hs.2.1 hv x hx g, hz.2.1 x hx g]
  have h1 : D 1 = 0 := by simp only [hD, map_one, mul_one, hz.2.2, sub_self]
  have h0 := hsU k v n ϖ a D hϖ hs.1 ha hsph hleft h1
  have := congrFun h0 y
  simp only [hD, Pi.zero_apply, sub_eq_zero] at this
  exact this

end GeneralLinearForms.Proofs₂.MatrixCoefficientProperties₂

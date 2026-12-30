import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.CosetPermutation
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.OneStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {v : Pl k}

noncomputable def T (R : Finset (GL (Fin n) (v.adicCompletion k))) (Λ : ℂ) (F : G k n → ℂ) (g : G k n) : ℂ :=
  ∑ x₀ ∈ R, F (g * finitePlaceEmbedding v x₀) - Λ * F g
noncomputable def mu (R : Finset (GL (Fin n) (v.adicCompletion k))) (Λ : ℂ) : G k n →₀ ℂ :=
  ∑ x₀ ∈ R, Finsupp.single (finitePlaceEmbedding v x₀ : G k n) 1 + Finsupp.single 1 (-Λ)

theorem act_add {H : Type} [Group H] (μ μ' : H →₀ ℂ) (φ : H → ℂ) (g : H) : act (μ + μ') φ g = act μ φ g + act μ' φ g := by
  unfold act
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem act_mu (R : Finset (GL (Fin n) (v.adicCompletion k))) (Λ : ℂ) (F : G k n → ℂ) : act (mu R Λ) F = T R Λ F := by
  funext g
  unfold mu T
  rw [act_add, act_single, mul_one, neg_mul, ← sub_eq_add_neg]
  congr 1
  induction R using Finset.induction_on with
  | empty => simp [act]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, act_add, act_single, one_mul, ih]

theorem T_cont (R : Finset (GL (Fin n) (v.adicCompletion k))) (Λ : ℂ) {F : G k n → ℂ} (hF : Continuous F) : Continuous (T R Λ F) := by
  unfold T
  exact (continuous_finsetSum _ fun x _ => hF.comp (continuous_mul_const _)).sub (continuous_const.mul hF)

theorem T_inv (R : Finset (GL (Fin n) (v.adicCompletion k))) (Λ : ℂ) {F : G k n → ℂ} {p : ℕ} (hF : IsInvariantRationalUnipotentFromRow p F) : IsInvariantRationalUnipotentFromRow p (T R Λ F) := by
  intro γ g hγ
  unfold T
  simp only [mul_assoc, hF γ _ hγ]

theorem T_k1 (hb : St_bas) (hc : St_cmp) {M : (Ad k)ˣ} {j : ℕ} {R : Finset (GL (Fin (m + 1)) (v.adicCompletion k))}
    (h1 : ∀ x ∈ IntegralLastRowDeterminantSet v M j, ∃! x₀, x₀ ∈ R ∧ K1 v M (x₀⁻¹ * x)) (h2 : ∀ x₀ ∈ R, x₀ ∈ IntegralLastRowDeterminantSet v M j) (Λ : ℂ)
    {F : G k (m + 1) → ℂ} (hF : ∀ κ, K1 v M κ → ∀ g, F (g * finitePlaceEmbedding v κ) = F g) {κ} (hκ : K1 v M κ) (g : G k (m + 1)) :
    T R Λ F (g * finitePlaceEmbedding v κ) = T R Λ F g := by
  unfold T
  rw [hF κ hκ]
  congr 1
  have := perm hb hc M j R h1 h2 (fun x => F (g * finitePlaceEmbedding v x)) (fun x κ' h' => by
    show F (g * finitePlaceEmbedding v (x * κ')) = _
    rw [map_mul, ← mul_assoc, hF κ' h']) hκ
  simpa only [map_mul, mul_assoc] using this

theorem T_lev (hb : St_bas) (hc : St_cmp) {M : (Ad k)ˣ} {j : ℕ} {R : Finset (GL (Fin (m + 1)) (v.adicCompletion k))}
    (h1 : ∀ x ∈ IntegralLastRowDeterminantSet v M j, ∃! x₀, x₀ ∈ R ∧ K1 v M (x₀⁻¹ * x)) (h2 : ∀ x₀ ∈ R, x₀ ∈ IntegralLastRowDeterminantSet v M j) (Λ : ℂ)
    {F : G k (m + 1) → ℂ} (hF : ∀ κ, K1 v M κ → ∀ g, F (g * finitePlaceEmbedding v κ) = F g) (hL : Lev Set.univ M F) : Lev Set.univ M (T R Λ F) := by
  intro y g hy
  have hκ : K1 v M (gv v y) := ⟨(hy.2.2 v).1, fun b => (hy.2.2 v).2 _ b⟩
  set y' := (finitePlaceEmbedding v (gv v y))⁻¹ * y with hy'
  have e : y = finitePlaceEmbedding v (gv v y) * y' := by rw [hy', mul_inv_cancel_left]
  have g1 : gv v y' = 1 := by rw [hy', map_mul, map_inv, ((hc k (m + 1)).jF v _).2.1, inv_mul_cancel]
  have hn : Near Set.univ 0 M y' := by
    refine ⟨?_, fun w hw => absurd (Set.mem_univ w) hw, fun w => ?_⟩
    · rw [hy', map_mul, map_inv, ((hc k (m + 1)).jF v _).1, inv_one, one_mul]; exact hy.1
    · by_cases hw : w = v
      · subst hw; rw [g1]; exact ⟨one_mem _, fun a b => by simp⟩
      · rw [hy', map_mul, map_inv, ((hc k (m + 1)).jF v _).2.2 w hw, inv_one, one_mul]; exact hy.2.2 w
  have key : ∀ κ, T R Λ F (g * (finitePlaceEmbedding v κ * y')) = T R Λ F (g * finitePlaceEmbedding v κ) := by
    intro κ
    unfold T
    rw [← mul_assoc, hL y' _ hn]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc _ y', comm1 hc g1, ← mul_assoc, hL y' _ hn]
  rw [← T_k1 hb hc h1 h2 Λ hF hκ g, ← key, ← e]

theorem T_cen (hc : St_cmp) {S : Finset (Pl k)} {R : Finset (GL (Fin (m + 1)) (v.adicCompletion k))} (hR : ∀ x₀ ∈ R, HasLastRowZeroOffDiagonal x₀) (Λ : ℂ)
    {F : G k (m + 1) → ℂ} (z : (v.adicCompletion k)ˣ) (w : ℂ) (h : ∀ g ∈ CentreMirabolicLocus S, F (g * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z)) = w * F g) :
    ∀ g ∈ CentreMirabolicLocus S, T R Λ F (g * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z)) = w * T R Λ F g := by
  intro g hg
  unfold T
  rw [h g hg, mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [mul_assoc, ← map_mul, scalarMatrix_commute_left, map_mul, ← mul_assoc, h _ (mul_localEmbed_mem_centreMirabolicSet hc hg (hR x hx))]
  · ring

theorem zeroCoeff_vanishing_heckeOperator [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {S : Finset (Pl k)} {c : k}
    {R : Finset (GL (Fin (m + 1)) (v.adicCompletion k))} (hR : ∀ x₀ ∈ R, HasLastRowZeroOffDiagonal x₀) (Λ : ℂ)
    {F : G k (m + 1) → ℂ} (hF : Continuous F) (hI : IsInvariantRationalUnipotentFromRow (m + 1) F) (hZ : ColumnMeansVanishOn c (CentreMirabolicLocus S) F) : ColumnMeansVanishOn c (CentreMirabolicLocus S) (T R Λ F) := by
  intro p hp hpm g hg
  rw [← act_mu, hL k (m + 1) c p _ F hF, act_mu]
  have hCc := (hC k (m + 1) c F (m + 1) hF hI p (by omega)).1
  have hint : ∀ t : G k (m + 1), IntegrableOn (fun x : Fin p → Ad k => co c p F (RankinSelbergDefinitions.col p x * g * t)) (Set.univ.pi fun _ => D0 k) (muP k (Fin p)) :=
    fun t => (K.avg k (Fin p)).int _ (hCc.comp (((GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.cont_col p).mul continuous_const).mul continuous_const))
  have hint1 : IntegrableOn (fun x : Fin p → Ad k => co c p F (RankinSelbergDefinitions.col p x * g)) (Set.univ.pi fun _ => D0 k) (muP k (Fin p)) :=
    (K.avg k (Fin p)).int _ (hCc.comp ((GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.cont_col p).mul continuous_const))
  unfold T avg
  rw [integral_sub (integrable_finsetSum _ fun x _ => hint _) (hint1.const_mul _), integral_finsetSum _ fun x _ => hint _,
    integral_const_mul]
  have z1 := hZ p hp hpm g hg
  unfold avg at z1
  rw [z1, mul_zero, sub_zero]
  refine Finset.sum_eq_zero fun x hx => ?_
  have z2 := hZ p hp hpm _ (mul_localEmbed_mem_centreMirabolicSet K.cmp hg (hR x hx))
  unfold avg at z2
  simpa only [mul_assoc] using z2

end GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

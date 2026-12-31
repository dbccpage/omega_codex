import Mathlib
import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.Statements.CuspForms.VectorForm
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.GindikinKarpelevich
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.MatrixGroups
section
open Filter Topology
open scoped NNReal ENNReal ComplexConjugate
noncomputable section
namespace RamanujanSelberg.CoefficientDecayFromExponents.CommutingFamilyGrowth

theorem pow_bound {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
    (a : A) (r : ℝ≥0) (hr0 : 0 < r) (hr : spectralRadius ℂ a < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖a ^ k‖ ≤ C * (r : ℝ) ^ k := by
  have h := (tendsto_order.1 (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius a)).2 _ hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  refine ⟨∑ n ∈ Finset.range (N + 1), ‖a ^ n‖ / (r : ℝ) ^ n + 1, by positivity, fun k => ?_⟩
  have hS : 0 ≤ ∑ n ∈ Finset.range (N + 1), ‖a ^ n‖ / (r : ℝ) ^ n := by positivity
  by_cases hk : k < N + 1
  · have h1 : ‖a ^ k‖ / (r : ℝ) ^ k ≤ ∑ n ∈ Finset.range (N + 1), ‖a ^ n‖ / (r : ℝ) ^ n :=
      Finset.single_le_sum (f := fun n => ‖a ^ n‖ / (r : ℝ) ^ n) (fun n _ => by positivity)
        (Finset.mem_range.2 hk)
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) ^ k)).1 h1
    nlinarith [pow_pos hrR k]
  · have hkN : N ≤ k := by omega
    have hk0 : 0 < k := by omega
    have h1 := hN k hkN
    have h2 : ((‖a ^ k‖₊ : ℝ≥0∞) ^ (1 / k : ℝ)) ^ k < (r : ℝ≥0∞) ^ k :=
      ENNReal.pow_lt_pow_left hk0.ne' h1
    have h3 : ((‖a ^ k‖₊ : ℝ≥0∞) ^ (1 / k : ℝ)) ^ k = (‖a ^ k‖₊ : ℝ≥0∞) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div,
        inv_mul_cancel₀ (by exact_mod_cast hk0.ne'), ENNReal.rpow_one]
    rw [h3] at h2
    have h4 : ‖a ^ k‖₊ < r ^ k := by exact_mod_cast h2
    have h5 : ‖a ^ k‖ < (r : ℝ) ^ k := by exact_mod_cast h4
    nlinarith [pow_pos hrR k]

theorem P_single {R : Type*} [Monoid R] {ι : Type*} [DecidableEq ι] (P : (ι → ℕ) → R)
    (h0 : P 0 = 1) (hadd : ∀ a b, P (a + b) = P a * P b) (i : ι) (k : ℕ) :
    P (Pi.single i k) = P (Pi.single i 1) ^ k := by
  induction k with
  | zero => simp [h0]
  | succ k ih => rw [Pi.single_add, hadd, ih, pow_succ]

theorem spec_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Nontrivial E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → ℕ) → Module.End ℂ E) (r : ι → ℝ) (h0 : P 0 = 1)
    (hadd : ∀ a b, P (a + b) = P a * P b) (hr : ∀ i, 0 < r i)
    (hev : ∀ i c, (P (Pi.single i 1)).HasEigenvalue c → ‖c‖ < r i) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (a : ι → ℕ) (x : E), ‖P a x‖ ≤ D * (∏ i, r i ^ a i) * ‖x‖ := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  let φ := Module.End.toContinuousLinearMap (𝕜 := ℂ) E
  have hb : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖(φ (P (Pi.single i 1))) ^ k‖ ≤ C * r i ^ k := by
    intro i
    have := pow_bound (φ (P (Pi.single i 1))) ⟨r i, (hr i).le⟩ (by exact_mod_cast hr i) ?_
    · obtain ⟨C, h1, h2⟩ := this
      exact ⟨C, h1, h2⟩
    · refine spectrum.spectralRadius_lt_of_forall_lt _ fun k hk => ?_
      rw [AlgEquiv.spectrum_eq] at hk
      have := hev i k (Module.End.hasEigenvalue_iff_mem_spectrum.2 hk)
      exact_mod_cast this
  choose C hC0 hC using hb
  have hQ : ∀ s : Finset ι, ∀ a : ι → ℕ,
      ‖φ (P (fun i => if i ∈ s then a i else 0))‖ ≤ ∏ i ∈ s, (C i * r i ^ a i) := by
    intro s a
    induction s using Finset.induction_on with
    | empty =>
      have : (fun i => if i ∈ (∅ : Finset ι) then a i else 0) = (0 : ι → ℕ) := by
        funext i; simp
      rw [this, h0, map_one]; simp
    | insert j s hj ih =>
      have : (fun i => if i ∈ insert j s then a i else 0)
          = Pi.single j (a j) + (fun i => if i ∈ s then a i else 0) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij]
      rw [this, hadd, map_mul, P_single P h0 hadd, map_pow, Finset.prod_insert hj]
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hC j _) ih (norm_nonneg _) (mul_nonneg (hC0 j) (pow_nonneg (hr j).le _)))
  refine ⟨∏ i, C i, Finset.prod_nonneg fun i _ => hC0 i, fun a x => ?_⟩
  have h1 := hQ Finset.univ a
  simp only [Finset.mem_univ, if_true, Finset.prod_mul_distrib] at h1
  exact ((φ (P a)).le_opNorm x).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg x))

theorem H_bound {E κ : Type*} [AddCommGroup E] [Module ℂ E] [Fintype κ]
    (b : Module.Basis κ ℂ E) (H : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (y : E) (N : ℝ)
    (hN : ∀ j, ‖b.repr y j‖ ≤ N) : ‖H y y‖ ≤ (∑ j, ∑ k, ‖H (b j) (b k)‖) * N ^ 2 := by
  have key : ∀ c : κ → ℂ, H (∑ j, c j • b j) (∑ j, c j • b j)
      = ∑ j, ∑ k, c j * conj (c k) * H (b j) (b k) := by
    intro c
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hy : H y y = ∑ j, ∑ k, b.repr y j * conj (b.repr y k) * H (b j) (b k) := by
    rw [← key (fun j => b.repr y j), b.sum_repr]
  rw [hy, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm, pow_two]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hN j) (hN k) (norm_nonneg _) ((norm_nonneg _).trans (hN j))) (norm_nonneg _)

theorem spec_aux (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ι : Type)
    [Fintype ι] [DecidableEq ι] (P : (ι → ℕ) → Module.End ℂ W) (r : ι → ℝ) (h0 : P 0 = 1)
    (hadd : ∀ a b, P (a + b) = P a * P b) (hr : ∀ i, 0 < r i)
    (hev : ∀ i c, (P (Pi.single i 1)).HasEigenvalue c → ‖c‖ < r i)
    (H : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (x : W) :
    ∃ C : ℝ, ∀ a, ‖H (P a x) (P a x)‖ ≤ C * (∏ i, r i ^ a i) ^ 2 := by
  by_cases hW : Subsingleton W
  · refine ⟨0, fun a => ?_⟩
    have : P a x = 0 := Subsingleton.elim _ _
    simp [this]
  have : Nontrivial W := not_subsingleton_iff_nontrivial.1 hW
  let b := Module.finBasis ℂ W
  let e := b.equivFun
  let : NormedAddCommGroup W := NormedAddCommGroup.induced W _ e e.injective
  let : NormedSpace ℂ W := NormedSpace.induced ℂ W _ e
  obtain ⟨D, hD0, hD⟩ := spec_normed P r h0 hadd hr hev
  refine ⟨(∑ j, ∑ k, ‖H (b j) (b k)‖) * (D * ‖x‖) ^ 2, fun a => ?_⟩
  have h1 := H_bound b H (P a x) (D * (∏ i, r i ^ a i) * ‖x‖) fun j =>
    (norm_le_pi_norm (e (P a x)) j).trans (hD a x)
  refine h1.trans (le_of_eq ?_)
  ring

end RamanujanSelberg.CoefficientDecayFromExponents.CommutingFamilyGrowth
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
def L2e {k : Type} [Field k] [TopologicalSpace k] {n : ℕ} (c : GL (Fin n) k → ℂ) : Prop :=
  letI : MeasurableSpace (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker := borel _
  ∀ ν : Measure (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker, ν.IsHaarMeasure →
    ∀ p : ℝ, 2 < p → MemLp (fun x => c x.1) (ENNReal.ofReal p) ν
def L2F : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K) (ρ : Rp (GLv (Fin n) v))
  (B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ), SymplecticTransfer.Admis ρ.π → CasselmanExponentBound₂ ρ → (∀ g a b, B (ρ.π g a) (ρ.π g b) = B a b) →
  (∀ a b, B a b = conj (B b a)) → (∀ a, a ≠ 0 → 0 < (B a a).re) → ∀ y y', L2e fun h => B (ρ.π h y) y'
def L2I : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : GK K n → ℂ) (π : Cusp K (Fin n)) B, PeterssonProductProperties φ π B →
  (∀ w, (∀ a ∈ π.parR w, a.2 = 0) → ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ L2e fun h => B (rt (jR w h) ψ) ψ) ∧
  ∀ w, (∀ a ∈ π.parC w, a.2.re = 0) → ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ L2e fun h => B (rt (jC w h) ψ) ψ
def VectorFormSatakeComparison : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : G K n → ℂ),
  (∀ v a, UnitaryCuspidalRepresentation.HasSatake φ v a ↔ Sat v φ a) ∧ ((∃ c : UnitaryCuspidalRepresentation.Cusp n K, c.φ = φ) ↔
    0 < n ∧ IsCuspForm φ ∧ ∀ᶠ v in cofinite, ∃ a, Sat v φ a)
def Part3S (F : Type) [Field F] [NumberField F] : Prop :=
  (∀ a ≤ 5, ∀ π : UnitaryCuspidalRepresentation.Cusp a F, ∀ v, π.SatakeTemperedAt v) ∧
  (∀ (K : Type) [Field K] [NumberField K] [Algebra F K],
    Group.IsSolvable (Gal(IntermediateField.normalClosure F K (AlgebraicClosure K)/F)) →
    ∀ a ≤ 5, ∀ π : UnitaryCuspidalRepresentation.Cusp a K, ∀ v, π.SatakeTemperedAt v) ∧
  ∀ a ≥ 6, ∀ π : UnitaryCuspidalRepresentation.Cusp a F, (∃ v α, UnitaryCuspidalRepresentation.HasSatake π.φ v α ∧ ∀ x ∈ α, ‖x‖ = 1) → ∀ v, π.SatakeTemperedAt v
def VectorFormOfSatakeForm : Prop := VectorFormSatakeComparison → TotallyRealFunctorialityTheorem → ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F →
  UnitaryCuspidalRepresentation.VectorFormAutomorphicInduction F ∧ UnitaryCuspidalRepresentation.VectorFormTensorProductLift F ∧ Part3S F ∧ UnitaryCuspidalRepresentation.VectorFormSymmetricPowerLift F ∧ UnitaryCuspidalRepresentation.VectorFormArtinAutomorphy F ∧ UnitaryCuspidalRepresentation.VectorFormBaseChange F
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
def QuotientMeasurePeterssonProduct : Prop := AdelicModelComparisonProperties → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (e : G K n ≃ₜ* GK K n) (μ₁ : Measure (G1 K (Fin n))) D,
  0 < n → IsAdelicModelComparison e → μ₁.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K _) D μ₁ → ∃ (μ : Measure (G K n ⧸ RationalTimesCentre K n)) (κ : ℂ), κ ≠ 0 ∧ IsProbabilityMeasure μ ∧
    SMulInvariantMeasure (G K n) _ μ ∧ ∀ ψ : GK K n → ℂ, Cb ψ → ∀ x x' : G K n,
      ∫ y, ψ (e (y.out⁻¹ * x)) * star (ψ (e (y.out⁻¹ * x'))) ∂μ = κ * ipK μ₁ D (rt (e x) ψ) (rt (e x') ψ)
def L2G : Prop := L2F → SatakeLocalComponentProperties → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : GK K n → ℂ) (π : Cusp K (Fin n)) B (v : Pl K),
  PeterssonProductProperties φ π B → CasselmanExponentBound₂ (π.loc v) → ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ L2e fun h => B (rt (finitePlaceEmbeddingGL v h) ψ) ψ
def HalfIntegralExponentsVanish : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : UC K), (∀ τ, ∀ z ∈ inf π τ, ∃ m : ℤ, 2 * z.re = m) →
  (∀ w, ∀ a ∈ π.1.2.parR w, a.2 = 0) ∧ ∀ w, ∀ a ∈ π.1.2.parC w, a.2.re = 0
def TemperedAtOfKFiniteVector : Prop := AdelicModelComparisonExists → AdelicModelComparisonProperties → FundamentalDomainCuspidalityTest → AdelicModelCuspidalityTransfer → Bdd → Spec2 → HkL → SatakeLocalComponentProperties → UpH → QuotientMeasurePeterssonProduct →
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : G K n → ℂ) (π : Cusp K (Fin n)) (e : G K n ≃ₜ* GK K n), 0 < n → π.Unitary → IsAdelicModelComparison e →
  (∀ v a, Sat v φ a → (π.loc v).Sph ∧ satR π v = a) → ∀ (k : Type) [Field k] [TopologicalSpace k] (j : GL (Fin n) k →* G K n),
  (∀ φ' B, PeterssonProductProperties φ' π B → ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ L2e fun h => B (rt (e (j h)) ψ) ψ) → IsTemperedAtPlace j φ
def DnF : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : Form K), ∃ π : UC K, π.1.1 = f.n ∧
  (∀ v a, Sat v f.φ a → sph π v ∧ sat π v = a) ∧ (∀ τ l, HasInfinitesimalCharacter τ f.φ l → inf π τ = l) ∧
  (∀ v, HasUnitarySupercuspidalSupport v f.φ → HasUnitaryJacquetExponents (π.1.2.loc v)) ∧ (TpR π → f.Tempered)
def AsF : Prop := Down → HkL → SatakeLocalComponentProperties → LinkedFormLocalComparison → JacquetContractingOperatorEigenvalueBound → LocalUnitarySupportTransfer → AdelicModelComparisonExists → AdelicModelComparisonProperties → FundamentalDomainCuspidalityTest → AdelicModelCuspidalityTransfer → Bdd → Spec2 → UpH → QuotientMeasurePeterssonProduct → TemperedAtOfKFiniteVector →
  L2F → L2G → L2I → HalfIntegralExponentsVanish → DnF
def RepresentationToFormClauses : Prop := DnF → Up → IsobaricSumRealization → RkL → Rks → ∀ (F : Type) [Field F] [NumberField F], (R2 F → C2 F) ∧ (R3' F → R3u F → TemperednessOfUnitarySupport F) ∧
  (R4 F → SymmetricPowerLifts F) ∧ (R5 F → StrongArtinAllDimensions F) ∧ (R3 F → ∀ f : Form F, f.n ≤ 5 → f.Tempered) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], (R1 F K → C1 F K) ∧ (R6 F K → BaseChangeExists F K)
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.CoefficientDecayFromExponents
open AutomorphicComparison (Rp GLv)
def mu {n : ℕ} (c : ℤ) (a : Fin (n - 1) → ℕ) (x : Fin n) : ℤ := c + ∑ i, if x.val < i.val + 1 then (a i : ℤ) else 0
def wt {n : ℕ} (a : Fin (n - 1) → ℕ) : ℕ := ∑ i, (i.val + 1) * (n - (i.val + 1)) * a i
def Cell {K : Type} [Field K] [NumberField K] {n : ℕ} (v : Pl K) (a : Fin (n - 1) → ℕ) (g : GLv (Fin n) v) : Prop :=
  ∃ c : ℤ, ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∃ k' ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), g = k * (LocalHarmonicAnalysis.Jac.glD v (Fin n)).t (mu c a) * k'
def Cov : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K) (g : GLv (Fin n) v), ∃ a, Cell v a g
def Vol : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K),
  letI : MeasurableSpace (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker := borel _
  ∀ ν : Measure (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker, ν.IsHaarMeasure →
    ∃ C : ℝ, ∀ a, ν {x | Cell v a x.1} ≤ ENNReal.ofReal (C * q v ^ wt a)
def Spec : Prop := ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ι : Type) [Fintype ι] [DecidableEq ι]
  (P : (ι → ℕ) → Module.End ℂ W) (r : ι → ℝ), P 0 = 1 → (∀ a b, P (a + b) = P a * P b) → (∀ i, 0 < r i) →
  (∀ i c, (P (Pi.single i 1)).HasEigenvalue c → ‖c‖ < r i) → ∀ (H : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (x : W),
  ∃ C : ℝ, ∀ a, ‖H (P a x) (P a x)‖ ≤ C * (∏ i, r i ^ a i) ^ 2
def Dec : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K) (ρ : Rp (GLv (Fin n) v))
  (B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ), SymplecticTransfer.Admis ρ.π → CasselmanExponentBound₂ ρ → (∀ g a b, B (ρ.π g a) (ρ.π g b) = B a b) →
  (∀ a b, B a b = conj (B b a)) → (∀ a, a ≠ 0 → 0 < (B a a).re) → ∀ y y' (r : ℝ), 1 < r * √(q v) →
  ∃ C : ℝ, ∀ a g, Cell v a g → ‖B (ρ.π g y) y'‖ ≤ C * r ^ wt a
def Asm : Prop := Cov → Vol → Dec → L2F
end RamanujanSelberg.CoefficientDecayFromExponents
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.CoefficientDecayFromExponents
open AutomorphicComparison (Rp GLv)
namespace MemLpFromCoverBounds
theorem exists_radius_sqrt_lt_and_rpow_lt {q p : ℝ} (hq : 1 < q) (hp : 2 < p) : ∃ r : ℝ, 0 < r ∧ 1 < r * √q ∧ r ^ p * q < 1 := by
  have q0 : 0 < q := by linarith
  have p0 : 0 < p := by linarith
  have i1 : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hp
  have i0 : (1 / p) * p = 1 := by field_simp
  set t := (1 / p + 1 / 2) / 2 with ht
  refine ⟨q ^ (-t), Real.rpow_pos_of_pos q0 _, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_add q0]
    exact Real.one_lt_rpow hq (by rw [ht]; linarith)
  · rw [← Real.rpow_mul q0.le]
    nth_rw 2 [← Real.rpow_one q]
    rw [← Real.rpow_add q0]
    refine Real.rpow_lt_one_of_one_lt_of_neg hq ?_
    have : (1 / p) * p < t * p := mul_lt_mul_of_pos_right (by rw [ht]; linarith) p0
    linarith
theorem tsum_fin (s : ℝ≥0∞) (m : ℕ) : ∑' a : Fin m → ℕ, ∏ i, s ^ a i = (∑' k : ℕ, s ^ k) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih, pow_succ]
    exact mul_comm _ _
theorem pw {n : ℕ} (a : Fin (n - 1) → ℕ) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : s ^ wt a ≤ ∏ i, s ^ a i := by
  rw [wt, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg s0 _) fun i _ => pow_le_pow_of_le_one s0 s1 ?_
  have := i.2
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
theorem cont {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (L : V → ℂ) (y : V) (h : IsOpen {g | π g y = y}) :
    Continuous fun g : G => L (π g y) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun x =>
    ⟨(fun g => x⁻¹ * g) ⁻¹' {g | π g y = y}, h.preimage (continuous_const.mul continuous_id), ?_, fun g hg => ?_⟩)
  · change π (x⁻¹ * x) y = y
    simp
  · have hg' : π (x⁻¹ * g) y = y := hg
    have : π g y = π x y := by
      calc π g y = π (x * (x⁻¹ * g)) y := by simp
        _ = π x (π (x⁻¹ * g) y) := by rw [map_mul]; rfl
        _ = π x y := by rw [hg']
    simp only [this]
theorem core {X ι : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Countable ι] (ν : Measure X)
    {f : X → ℂ} (hf : Continuous f) {p : ℝ} (hp : 0 < p) (S : ι → Set X) (cov : ∀ x, ∃ a, x ∈ S a)
    (b m : ι → ℝ≥0∞) (hb : ∀ a, ∀ x ∈ S a, ‖f x‖ₑ ^ p ≤ b a) (hm : ∀ a, ν (S a) ≤ m a)
    (hs : ∑' a, b a * m a < ⊤) : MemLp f (ENNReal.ofReal p) ν := by
  rw [memLp_iff]
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hg : Measurable fun x => ‖f x‖ₑ ^ p := hf.measurable.enorm.pow_const p
  have hU : (⋃ a, S a) = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (cov x)
  have cell : ∀ a, ∫⁻ x in S a, ‖f x‖ₑ ^ p ∂ν ≤ b a * m a := fun a => by
    have T : MeasurableSet {x | ‖f x‖ₑ ^ p ≤ b a} := measurableSet_le hg measurable_const
    have ae : ∀ᵐ x ∂(ν.restrict (S a)), ‖f x‖ₑ ^ p ≤ b a := by
      rw [ae_iff]
      change (ν.restrict (S a)) {x | ‖f x‖ₑ ^ p ≤ b a}ᶜ = 0
      rw [Measure.restrict_apply T.compl]
      have : {x | ‖f x‖ₑ ^ p ≤ b a}ᶜ ∩ S a = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => h.1 (hb a x h.2)
      rw [this, measure_empty]
    calc ∫⁻ x in S a, ‖f x‖ₑ ^ p ∂ν ≤ ∫⁻ x in S a, b a ∂ν := lintegral_mono_ae ae
      _ = b a * ν (S a) := by rw [setLIntegral_const]
      _ ≤ b a * m a := by gcongr; exact hm a
  calc ∫⁻ x, ‖f x‖ₑ ^ p ∂ν = ∫⁻ x in ⋃ a, S a, ‖f x‖ₑ ^ p ∂ν := by rw [hU, Measure.restrict_univ]
    _ ≤ ∑' a, ∫⁻ x in S a, ‖f x‖ₑ ^ p ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' a, b a * m a := ENNReal.tsum_le_tsum cell
    _ < ⊤ := hs
theorem term {C C' r Q p : ℝ} (r0 : 0 < r) (Q0 : 0 < Q) (p0 : 0 < p) (w : ℕ) :
    (|C| * r ^ w) ^ p * (|C'| * Q ^ w) = |C| ^ p * |C'| * (r ^ p * Q) ^ w := by
  rw [Real.mul_rpow (abs_nonneg _) (pow_nonneg r0.le _), mul_pow, ← Real.rpow_natCast r, ← Real.rpow_natCast (r ^ p),
    ← Real.rpow_mul r0.le, ← Real.rpow_mul r0.le, mul_comm (w : ℝ) p]
  ring
end MemLpFromCoverBounds
open MemLpFromCoverBounds in
theorem asm : Asm := by
  intro cov vol dec K _ _ n v ρ B adm jb inv herm pos y y' ν hν p hp
  have p0 : 0 < p := by linarith
  have q1 : 1 < q v := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 : 0 < q v := by linarith
  obtain ⟨r, r0, hr, hs⟩ := exists_radius_sqrt_lt_and_rpow_lt q1 hp
  obtain ⟨C, hC⟩ := dec K n v ρ B adm jb inv herm pos y y' r hr
  obtain ⟨C', hC'⟩ := vol K n v ν hν
  have s0 : 0 < r ^ p * q v := mul_pos (Real.rpow_pos_of_pos r0 _) q0
  have := (LocalHarmonicAnalysis.Jac.glD v (Fin n)).tg
  have hc := (cont ρ.π (fun z => B z y') y (adm.1 y)).comp
    (continuous_subtype_val (p := fun x => x ∈ (GeneralLinearGroup.det : GLv (Fin n) v →* _).ker))
  refine @core _ _ _ (borel _) (@BorelSpace.mk _ _ (borel _) rfl) _ ν _ hc p p0 (fun a : Fin (n - 1) → ℕ => {x | Cell v a x.1})
    (fun x => cov K n v x.1) (fun a => ENNReal.ofReal ((|C| * r ^ wt a) ^ p))
    (fun a => ENNReal.ofReal (|C'| * q v ^ wt a)) ?_ ?_ ?_
  · intro a x hx
    have h : ‖B (ρ.π x.1 y) y'‖ ≤ |C| * r ^ wt a :=
      (hC a x.1 hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg r0.le _))
    change ‖B (ρ.π x.1 y) y'‖ₑ ^ p ≤ _
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p0.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) h p0.le)
  · intro a
    exact (hC' a).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C') (pow_nonneg q0.le _)))
  · have e : ∀ a : Fin (n - 1) → ℕ, ENNReal.ofReal ((|C| * r ^ wt a) ^ p) * ENNReal.ofReal (|C'| * q v ^ wt a) ≤
        ENNReal.ofReal (|C| ^ p * |C'|) * ∏ i, ENNReal.ofReal (r ^ p * q v) ^ a i := fun a => by
      have A0 : 0 ≤ |C| ^ p * |C'| := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)
      have e1 : ∏ i, ENNReal.ofReal (r ^ p * q v) ^ a i = ENNReal.ofReal (∏ i, (r ^ p * q v) ^ a i) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg s0.le _]
        exact Finset.prod_congr rfl fun i _ => (ENNReal.ofReal_pow s0.le _).symm
      rw [e1, ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg r0.le _)) _),
        ← ENNReal.ofReal_mul A0, term r0 q0 p0]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pw a s0.le hs.le) A0)
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum e) ?_
    rw [ENNReal.tsum_mul_left, tsum_fin, ENNReal.tsum_geometric]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ?_)
    rw [ENNReal.inv_lt_top, tsub_pos_iff_lt]
    exact ENNReal.ofReal_lt_one.2 hs
end RamanujanSelberg.CoefficientDecayFromExponents
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg.CoefficientDecayFromExponents
namespace AntitoneWeightCover
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents
theorem mu_step {n : ℕ} (c : ℤ) (a : Fin (n - 1) → ℕ) (i : Fin (n - 1)) (x y : Fin n) (hx : x.val = i.val) (hy : y.val = i.val + 1) :
    mu c a x = mu c a y + a i := by
  simp only [mu]
  rw [add_assoc, add_right_inj, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · have h1 : x.val < i.val + 1 := by omega
    have h2 : ¬ y.val < i.val + 1 := by omega
    simp [h1, h2]
  · intro j _ e
    have : j.val ≠ i.val := fun h => e (Fin.ext h)
    have : x.val < j.val + 1 ↔ y.val < j.val + 1 := by omega
    simp [this]
  · simp
theorem anti_mu {n : ℕ} (n0 : 0 < n) (ν : Fin n → ℤ) (h : Antitone ν) :
    ν = mu (ν ⟨n - 1, by omega⟩) (fun i => (ν ⟨i.val, by omega⟩ - ν ⟨i.val + 1, by omega⟩).toNat) := by
  have key : ∀ k, ∀ x : Fin n, x.val + k = n - 1 →
      ν x = mu (ν ⟨n - 1, by omega⟩) (fun i => (ν ⟨i.val, by omega⟩ - ν ⟨i.val + 1, by omega⟩).toNat) x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have e : x = ⟨n - 1, by omega⟩ := Fin.ext (by simpa using hx)
      simp only [mu]
      rw [Finset.sum_eq_zero, add_zero, ← e]
      intro i _
      have := i.2
      rw [if_neg (by omega)]
    | succ k ih =>
      intro x hx
      have hi : x.val < n - 1 := by omega
      rw [mu_step _ _ ⟨x.val, hi⟩ x ⟨x.val + 1, by omega⟩ rfl rfl, ← ih ⟨x.val + 1, by omega⟩ (by simp only; omega)]
      have : ν ⟨x.val + 1, by omega⟩ ≤ ν ⟨x.val, by omega⟩ := h (Fin.mk_le_mk.2 (by omega))
      simp only [Fin.eta]
      rw [Int.toNat_of_nonneg (by simpa using this)]
      ring
  exact funext fun x => key (n - 1 - x.val) x (by have := x.2; omega)
end AntitoneWeightCover
open AntitoneWeightCover LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents SymplecticTransfer
theorem AntitoneWeightCover.cov0 : Cov := by
  intro K _ _ n v g
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · have : Subsingleton (GL (Fin 0) (AdelicSymplecticBasics.Fv K v)) := inferInstance
    exact ⟨0, 0, 1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩
  obtain ⟨k, hk, μ, -, k', hk', rfl⟩ := (glD v (Fin n)).cartan g
  let s := Tuple.sort (-μ)
  have an : Antitone (μ ∘ s) := fun a b e => neg_le_neg_iff.1 (Tuple.monotone_sort (-μ) e)
  have e : (glD v (Fin n)).t μ = permGL _ s * (glD v (Fin n)).t (μ ∘ s) * (permGL _ s)⁻¹ := Units.ext (Matrix.ext fun a b => by
    obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
    rw [LocalHarmonicAnalysis.Jac.perm_conj_apply₂, gl_t, gl_t]; simp [uniformizerTorus_val, diagonal_apply])
  generalize μ ∘ s = ν at an e
  refine ⟨fun i => (ν ⟨i.val, by omega⟩ - ν ⟨i.val + 1, by omega⟩).toNat, ν ⟨n - 1, by omega⟩,
    k * permGL _ s, mul_mem hk (permGL_mem s), (permGL _ s)⁻¹ * k', mul_mem (inv_mem (permGL_mem s)) hk', ?_⟩
  rw [← anti_mu n0 ν an, e]
  simp only [mul_assoc]
end RamanujanSelberg.CoefficientDecayFromExponents
end
end
section
theorem RamanujanSelberg.CoefficientDecayFromExponents.cov : RamanujanSelberg.CoefficientDecayFromExponents.Cov := RamanujanSelberg.CoefficientDecayFromExponents.AntitoneWeightCover.cov0
end
section
open NumberField IsDedekindDomain Filter
open NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
namespace TemperedAlmostEverywhereComparison
theorem isTemperedAlmostEverywhere_of_form {K : Type} [Field K] [NumberField K] {f : Form K} {π : UC K}
    (hs : ∀ v a, Sat v f.φ a → sph π v ∧ sat π v = a) (h : f.IsTemperedAtAlmostAllPlaces) : IsTemperedAlmostEverywhere₄ π := by
  show ∀ᶠ v in cofinite, TpV π v
  refine Filter.Eventually.mono h fun v hv => ?_
  obtain ⟨a, ha, hz⟩ := hv
  obtain ⟨p, e⟩ := hs v a ha
  exact ⟨p, by rw [e]; exact hz⟩
end TemperedAlmostEverywhereComparison

theorem asF : AsF := by
  intro dn hL sU lD jE lU iA iB sD iD bd s2 uH cM tA l2f l2g l2i eZ K _ _ f
  obtain ⟨π, hU, hl⟩ := dn K f
  have hd := fun v => lD hL sU K f.n f.φ π v hl
  have hI := hl.2
  have hs : ∀ v a, Sat v f.φ a → (π.loc v).Sph ∧ satR π v = a := fun v a h => (hd v).1 a h
  obtain ⟨e, he⟩ := iA K f.n
  obtain ⟨-, hjF, hjR, hjC, -⟩ := iB K f.n e he
  refine ⟨⟨⟨f.n, π⟩, f.pos, hU⟩, rfl, hs, hI, fun v h => lU sU K f.n f.φ π v hl h, fun hT => ?_⟩
  have hz := eZ K ⟨⟨f.n, π⟩, f.pos, hU⟩ hT.2.2
  obtain ⟨h1, h2, h3⟩ := hT
  have hB : f.Bounds := by
    unfold Form.Bounds
    refine ⟨fun v a h z hz => ?_, fun v i c hi hi' h => ?_, fun τ l h z hz => ?_⟩
    · obtain ⟨hs', ha⟩ := (hd v).1 a h
      exact (h1 v hs').2 z (by show z ∈ satR π v; rw [ha]; exact hz)
    · exact jE K f.n v _ (sU K f.n π v).1.1 (h2 v) i c hi hi' ((hd v).2.2 i c h)
    · exact h3 τ z (by show z ∈ π.inf τ; rw [hI τ l h]; exact hz)
  refine ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_, hB⟩
  · refine tA iA iB sD iD bd s2 hL sU uH cM K f.n f.φ π e f.pos hU he hs _ (finitePlaceEmbedding v) fun φ' B hS => ?_
    simp only [hjF]
    exact l2g l2f sU K f.n φ' π B v hS (h2 v)
  · refine tA iA iB sD iD bd s2 hL sU uH cM K f.n f.φ π e f.pos hU he hs ℝ
      (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) fun φ' B hS => ?_
    have e1 : ∀ h, e (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw) h) = jR ⟨w, hw⟩ h := hjR ⟨w, hw⟩
    simp only [e1]
    exact (l2i K f.n φ' π B hS).1 ⟨w, hw⟩ (hz.1 ⟨w, hw⟩)
  · refine tA iA iB sD iD bd s2 hL sU uH cM K f.n f.φ π e f.pos hU he hs ℂ
      (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) fun φ' B hS => ?_
    have e1 : ∀ h, e (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw) h) = jC ⟨w, hw⟩ h := hjC ⟨w, hw⟩
    simp only [e1]
    exact (l2i K f.n φ' π B hS).2 ⟨w, hw⟩ (hz.2 ⟨w, hw⟩)

theorem representationToFormClauses_holds : RepresentationToFormClauses := by
  intro dn up ups rkl rks F _ _
  have upS := ups up
  have rk := rks up rkl F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h f f'
    obtain ⟨π, n1, hs, hi, -, -⟩ := dn F f
    obtain ⟨π', n2, hs', hi', -, -⟩ := dn F f'
    obtain ⟨S, h1, h2⟩ := h π π'
    obtain ⟨S', r, u, s, i⟩ := upS F S
    refine ⟨S', ?_, fun v a a' ha ha' => ?_, fun ht => ?_⟩
    · exact r.trans ((rk.1 π π' S h1).trans (by rw [n1, n2]))
    · obtain ⟨p, e⟩ := hs v a ha
      obtain ⟨p', e'⟩ := hs' v a' ha'
      have := h1 v p p'
      rw [e, e'] at this
      exact s _ _ this
    · have := h2 (ht.imp (TemperedAlmostEverywhereComparison.isTemperedAlmostEverywhere_of_form hs) (TemperedAlmostEverywhereComparison.isTemperedAlmostEverywhere_of_form hs'))
      refine ⟨u this.1, fun τ l l' hl hl' => ?_⟩
      have e := this.2 τ
      rw [hi τ l hl, hi' τ l' hl'] at e
      rw [← e]; exact i τ
  · intro h hu f hf
    obtain ⟨π, -, hs, hi, hc, ht⟩ := dn F f
    refine ht ?_
    rcases hf with ⟨v, a, ha, hz⟩ | ⟨v, hv⟩ | ⟨τ, l, hl, hz⟩
    · obtain ⟨p, e⟩ := hs v a ha
      exact h π (Or.inl ⟨v, p, by rw [e]; exact hz⟩)
    · exact hu π ⟨v, hc v hv⟩
    · exact h π (Or.inr (Or.inr ⟨τ, by rw [hi τ l hl]; exact hz⟩))
  · intro h f hn k
    obtain ⟨π, hn', hs, hi, -, -⟩ := dn F f
    obtain ⟨S, u, h1, h2⟩ := h π (hn'.trans hn) k
    obtain ⟨S', r, u', s, i⟩ := upS F S
    refine ⟨S', r.trans (rk.2.1 π k S (hn'.trans hn) h2), u' u, fun v α β hab => ?_, fun τ a b hab => ?_⟩
    · obtain ⟨p, e⟩ := hs v _ hab
      exact s _ _ (h1 v α β p e)
    · rw [← h2 τ a b (hi τ _ hab)]; exact i τ
  · intro h N ρ c hN ir cj
    obtain ⟨π, e, hv, hi⟩ := h N ρ c hN ir cj
    obtain ⟨f, fn, fs, fi⟩ := up F π
    refine ⟨f, fn.trans e, fun v P σ hP hu hin hfr => ?_, fun τ => ?_⟩
    · obtain ⟨p, e'⟩ := hv v P σ hP hu hin hfr
      rw [← e']; exact fs v p
    · rw [← hi τ]; exact fi τ
  · intro h f hf
    obtain ⟨π, e, -, -, -, ht⟩ := dn F f
    exact ht (h π (e.le.trans hf))
  · intro K _ _ _
    refine ⟨fun h f => ?_, fun h f => ?_⟩
    · obtain ⟨π, n1, hs, hi, -, -⟩ := dn K f
      obtain ⟨S, u, h1, h2⟩ := h π
      obtain ⟨S', r, u', s, i⟩ := upS F S
      refine ⟨S', r.trans (((rk.2.2 K).1 π S h2).trans (by rw [n1])), u' u, fun v b hb => ?_, fun τ l hl => ?_⟩
      · have := h1 v fun w hw => ⟨(hb w hw).1, (hs w _ (hb w hw).2).1⟩
        have e : (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v},
            (sat π w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))) =
            ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v},
              (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))) :=
          finsum_mem_congr rfl fun w hw => by rw [(hs w _ (hb w hw).2).2]
        rw [e] at this
        exact s _ _ this
      · have e : ∑ τ' : K →+* ℂ with τ'.comp (algebraMap F K) = τ, inf π τ' =
            ∑ τ' : K →+* ℂ with τ'.comp (algebraMap F K) = τ, l τ' :=
          Finset.sum_congr rfl fun τ' h' => hi τ' _ (hl τ' (Finset.mem_filter.1 h').2)
        have := i τ
        rw [h2 τ, e] at this
        exact this
    · obtain ⟨π, n1, hs, hi, -, -⟩ := dn F f
      obtain ⟨S, u, h1, h2⟩ := h π
      obtain ⟨S', r, u', s, i⟩ := upS K S
      refine ⟨S', r.trans (((rk.2.2 K).2 π S h2).trans n1), u' u, fun w a ha => ?_, fun τ l hl => ?_⟩
      · obtain ⟨p, e⟩ := hs _ _ ha
        have := h1 w p
        rw [e] at this
        exact s _ _ this
      · have := i τ
        rw [h2 τ, hi _ _ hl] at this
        exact this
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg
namespace CentralEquivariantCoefficient
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
instance instBorelSpaceQuotientGSubgroupZG : BorelSpace (G K n ⧸ RationalTimesCentre K n) := ⟨rfl⟩
theorem cen_le {ψ : GK K n → ℂ} (hψ : Cb ψ) {z : IdeleGroup₃ K} {c : ℂ} (hc : ∀ g, ψ (scA z * g) = c * ψ g) : ‖c‖ ≤ 1 := by
  obtain ⟨g₀, h₀⟩ := Function.ne_iff.1 hψ.ne
  replace h₀ : ψ g₀ ≠ 0 := h₀
  obtain ⟨C, hC⟩ := hψ.bdd
  have p : 0 < ‖ψ g₀‖ := norm_pos_iff.2 h₀
  have pw : ∀ k : ℕ, ψ ((scA z : GK K n) ^ k * g₀) = c ^ k * ψ g₀ := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, hc, ih, pow_succ']; ring
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖ψ g₀‖) h
  have := hC ((scA z : GK K n) ^ k * g₀)
  rw [pw, norm_mul, norm_pow] at this
  rw [div_lt_iff₀ p] at hk
  linarith
theorem cen_one {ψ : GK K n → ℂ} (hψ : Cb ψ) {z : IdeleGroup₃ K} {c : ℂ} (hc : ∀ g, ψ (scA z * g) = c * ψ g) : ‖c‖ = 1 := by
  obtain ⟨c', hc'⟩ := hψ.cen z⁻¹
  obtain ⟨g₀, h₀⟩ := Function.ne_iff.1 hψ.ne
  replace h₀ : ψ g₀ ≠ 0 := h₀
  have e : c * c' = 1 := by
    have := hc (scA z⁻¹ * g₀)
    rw [hc', ← mul_assoc, ← adelicScalar_mul, mul_inv_cancel, adelicScalar_one, one_mul, ← mul_assoc] at this
    exact mul_right_cancel₀ h₀ (by rw [one_mul]; exact this.symm)
  have h1 := cen_le hψ hc
  have h2 := cen_le hψ hc'
  have h3 : ‖c‖ * ‖c'‖ = 1 := by rw [← norm_mul, e, norm_one]
  exact le_antisymm h1 (by nlinarith [norm_nonneg c, norm_nonneg c'])
theorem dia_rank_eq_scalar (t : (Ad K)ˣ) : (blockScalarDiagonal n t : G K n) = GeneralLinearGroup.scalar (Fin n) t := by
  apply Units.ext
  ext a b
  simp [blockScalarDiagonal, GeneralLinearGroup.scalar, Matrix.diagonal_apply, Matrix.scalar_apply]
def P (e : G K n ≃ₜ* GK K n) (ψ : GK K n → ℂ) (x x' g : G K n) : ℂ := ψ (e (g * x)) * star (ψ (e (g * x')))
variable {e : G K n ≃ₜ* GK K n} {ψ : GK K n → ℂ}
theorem P_cont (hψ : Cb ψ) (x x' : G K n) : Continuous (P e ψ x x') := by
  unfold P
  have c1 : ∀ y : G K n, Continuous fun g : G K n => ψ (e (g * y)) := fun y =>
    hψ.cont.comp (e.continuous.comp (continuous_id.mul continuous_const))
  exact (c1 x).mul (continuous_star.comp (c1 x'))
theorem invariant_rationalTimesCentre_mul (hB : AdelicModelComparisonProperties) (he : IsAdelicModelComparison e) (hψ : Cb ψ) (x x' : G K n) : ∀ u ∈ RationalTimesCentre K n, ∀ g, P e ψ x x' (u * g) = P e ψ x x' g := by
  let H : Subgroup (G K n) :=
    { carrier := {u | ∀ g, P e ψ x x' (u * g) = P e ψ x x' g}
      mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
      one_mem' := fun g => by rw [one_mul]
      inv_mem' := fun {a} ha g => by rw [← ha (a⁻¹ * g), mul_inv_cancel_left] }
  have hR := (hB K n e he).1
  have hS := (hB K n e he).2.2.2.2.2
  have : RationalTimesCentre K n ≤ H := sup_le (by
    rintro _ ⟨γ, rfl⟩ g
    simp only [P, mul_assoc, map_mul, hR, hψ.inv]) (by
    rintro _ ⟨t, rfl⟩ g
    obtain ⟨z, hz⟩ := hS t
    rw [← dia_rank_eq_scalar] 
    obtain ⟨c, hc⟩ := hψ.cen z
    have c1 : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, cen_one hψ hc]; simp
    simp only [P, mul_assoc, map_mul, hz, hc, star_mul']
    linear_combination (ψ (e g * e x) * star (ψ (e g * e x'))) * c1)
  exact fun u hu => this hu
theorem P_out (hB : AdelicModelComparisonProperties) (he : IsAdelicModelComparison e) (hψ : Cb ψ) (x x' g : G K n) :
    P e ψ x x' ((g : G K n ⧸ RationalTimesCentre K n).out⁻¹) = P e ψ x x' g⁻¹ := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (RationalTimesCentre K n) g
  rw [hh, _root_.mul_inv_rev, invariant_rationalTimesCentre_mul hB he hψ x x' _ (inv_mem h.2)]
theorem Q_cont (hB : AdelicModelComparisonProperties) (he : IsAdelicModelComparison e) (hψ : Cb ψ) (x x' : G K n) :
    Continuous fun q : G K n ⧸ RationalTimesCentre K n => P e ψ x x' q.out⁻¹ := by
  refine (isQuotientMap_quotient_mk' (s := QuotientGroup.leftRel (RationalTimesCentre K n))).continuous_iff.2 ?_
  have : Continuous fun g : G K n => P e ψ x x' ((g : G K n ⧸ RationalTimesCentre K n).out⁻¹) := by
    simp only [P_out hB he hψ x x']
    exact (P_cont hψ x x').comp continuous_inv
  exact this
def F (e : G K n ≃ₜ* GK K n) (y : G1 K (Fin n)) : G K n ⧸ RationalTimesCentre K n := ((e.symm y.1)⁻¹ : G K n)
theorem F_cont : Continuous (F e) :=
  continuous_quotient_mk'.comp ((e.symm.continuous.comp continuous_subtype_val).inv)
theorem F_meas : Measurable (F e) := F_cont.measurable
theorem symm_scalar_mem_rationalTimesCentre (hB : AdelicModelComparisonProperties) (he : IsAdelicModelComparison e) (z : IdeleGroup₃ K) : e.symm (scA z) ∈ RationalTimesCentre K n := by
  obtain ⟨t, ht⟩ := (hB K n e he).2.2.2.2.1 z
  rw [← ht, e.symm_apply_apply, dia_rank_eq_scalar]
  exact Subgroup.mem_sup_right ⟨t, rfl⟩
theorem F_gam (hB : AdelicModelComparisonProperties) (he : IsAdelicModelComparison e) (γ : G1 K (Fin n)) (hγ : γ ∈ Γ1 K (Fin n)) (y) : F e (γ * y) = F e y := by
  obtain ⟨c, hc⟩ := mem_Γ1.1 hγ
  have h : e.symm γ.1 ∈ RationalTimesCentre K n := by
    rw [← hc, ← (hB K n e he).1 c, e.symm_apply_apply]
    exact Subgroup.mem_sup_left ⟨c, rfl⟩
  refine QuotientGroup.eq.2 ?_
  have : (e.symm (γ * y).1)⁻¹⁻¹ * (e.symm y.1)⁻¹ = e.symm γ.1 := by
    simp [map_mul]
  rw [this]; exact h
theorem F_smul (hB : AdelicModelComparisonProperties) (he : IsAdelicModelComparison e) (c : G K n) (y) : c • F e y = F e (y * pj (e c⁻¹)) := by
  set p := pj (e c⁻¹)
  set a := e.symm (scA (aI (tG (e c⁻¹))))
  have ha : a ∈ RationalTimesCentre K n := symm_scalar_mem_rationalTimesCentre hB he _
  have h1 : c⁻¹ = a * e.symm p.1 := e.injective (by simp [a, p, adelicScalar_mul_normOneProj])
  have h2 : ∀ g, a * g = g * a := fun g => e.injective (by simp [a, map_mul, adelicScalar_comm])
  have h3 : c = (e.symm p.1)⁻¹ * a⁻¹ := by rw [← _root_.mul_inv_rev, ← h1, inv_inv]
  refine QuotientGroup.eq.2 ?_
  have e1 : e.symm (y * p).1 = e.symm y.1 * e.symm p.1 := by simp [map_mul]
  have : (c * (e.symm y.1)⁻¹)⁻¹ * (e.symm (y * p).1)⁻¹ = a := by
    rw [e1, _root_.mul_inv_rev c, inv_inv, h1]
    calc e.symm y.1 * (a * e.symm p.1) * (e.symm y.1 * e.symm p.1)⁻¹
        = a * (e.symm y.1 * e.symm p.1) * (e.symm y.1 * e.symm p.1)⁻¹ := by
          rw [← mul_assoc (e.symm y.1), ← h2, mul_assoc a]
      _ = a := mul_inv_cancel_right _ _
  change (c * (e.symm y.1)⁻¹)⁻¹ * (e.symm (y * p).1)⁻¹ ∈ _
  rw [this]; exact ha
end CentralEquivariantCoefficient
open CentralEquivariantCoefficient in
theorem quotientMeasurePeterssonProduct_holds : QuotientMeasurePeterssonProduct := fun hB K _ _ n e μ₁ D n0 he hμ hD => by
  have hf := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D hμ hD).1
  have := WhittakerFunctionals.right_of_lattice μ₁ hD hf
  have hD' : IsFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin n)) D μ₁ := hD
  have d0 : μ₁ D ≠ 0 := hD'.measure_ne_zero (NeZero.ne μ₁)
  have dT := hf.ne
  refine ⟨((μ₁ D)⁻¹ • μ₁.restrict D).map (F e), (((μ₁ D).toReal)⁻¹ : ℝ), ?_, ⟨?_⟩, ⟨fun c s hs => ?_⟩, fun ψ hψ x x' => ?_⟩
  · exact_mod_cast inv_ne_zero (ENNReal.toReal_ne_zero.2 ⟨d0, dT⟩)
  · rw [Measure.map_apply F_meas MeasurableSet.univ]
    simp [ENNReal.inv_mul_cancel d0 dT]
  · have hA : MeasurableSet (F e ⁻¹' s) := F_meas hs
    have hc : Measurable fun q : G K n ⧸ RationalTimesCentre K n => c • q := (continuous_const_smul c).measurable
    have hA' : MeasurableSet ((· * AutomorphicRepresentationsGL.pj (e c⁻¹)) ⁻¹' (F e ⁻¹' s)) := (measurable_mul_const _) hA
    have key : F e ⁻¹' ((fun q => c • q) ⁻¹' s) = (· * AutomorphicRepresentationsGL.pj (e c⁻¹)) ⁻¹' (F e ⁻¹' s) := by
      ext y; simp [F_smul hB he]
    rw [Measure.map_apply F_meas (hc hs), Measure.map_apply F_meas hs, key, Measure.smul_apply, Measure.smul_apply]
    congr 1
    rw [← lintegral_indicator_one hA', ← lintegral_indicator_one hA]
    have := SymplecticTransfer.WhittakerL2Bounds.setLIntegral_fundamentalDomain_mul_right (μ := μ₁) hD' (f := (F e ⁻¹' s).indicator 1)
      (fun γ hγ g => by simp only [Set.indicator, Set.mem_preimage, F_gam hB he γ hγ, Pi.one_apply]) (AutomorphicRepresentationsGL.pj (e c⁻¹))
    exact this
  · have hQ := Q_cont hB he hψ x x'
    have eq : ∀ y, P e ψ x x' ((F e y).out⁻¹) = SymplecticTransfer.rt (e x) ψ y.1 * conj (SymplecticTransfer.rt (e x') ψ y.1) := fun y => by
      unfold F
      rw [P_out hB he hψ, inv_inv]
      simp [P, SymplecticTransfer.rt, map_mul]
    have i1 := integral_map (μ := (μ₁ D)⁻¹ • μ₁.restrict D) (F_meas (e := e)).aemeasurable
      (f := fun q : G K n ⧸ RationalTimesCentre K n => P e ψ x x' q.out⁻¹) hQ.aestronglyMeasurable
    refine i1.trans ?_
    rw [integral_smul_measure]
    simp only [eq]
    rw [ipK, ENNReal.toReal_inv, Complex.real_smul]
end RamanujanSelberg
end
end
section
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def HarishChandraXi₃ (g : GLFin n 𝕜) : ℝ := ∫ k : MaximalCompactGL 𝕜 n, ph 0 (k.1 * g) ∂hm _
def IsDiagonalExp (H : Fin n → ℝ) (a : GLFin n 𝕜) : Prop := a.val = diagonal fun i => ((Real.exp (H i) : ℝ) : 𝕜)
def rh (𝕜 : Type) [RCLike 𝕜] (H : Fin n → ℝ) : ℝ := -(dk 𝕜 * ∑ a, (rhoB n a).re * H a)
def mn (i : ℕ) (g : GLFin n 𝕜) : 𝕜 :=
  (g.val.submatrix (Subtype.val : {a : Fin n // i ≤ a.val} → _) (Subtype.val : {a : Fin n // i ≤ a.val} → _)).det
def IsUpperUnitriangular₉ (u : GLFin n 𝕜) : Prop := u.val.BlockTriangular id ∧ ∀ a, u.val a a = 1
abbrev SLn (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := (GeneralLinearGroup.det : GLFin n 𝕜 →* 𝕜ˣ).ker
end
variable (𝕜 : Type) [RCLike 𝕜]
def KAKDecomposition : Prop := ∀ (n : ℕ) (g : GLFin n 𝕜), ∃ k ∈ MaximalCompactGL 𝕜 n, ∃ k' ∈ MaximalCompactGL 𝕜 n, ∃ H a, Monotone H ∧ IsDiagonalExp H a ∧ g = k * a * k'
def Sph : Prop := ∀ (n : ℕ) (s : ℝ), 0 ≤ s → s < dk 𝕜 →
  ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), ∏ b, (‖k.1.val (Fin.last n) b‖ₑ ^ s)⁻¹ ∂hm _ < ⊤
def Mnr : Prop := ∀ (n : ℕ) (s : ℝ), 0 ≤ s → s < dk 𝕜 → ∫⁻ k : MaximalCompactGL 𝕜 n, ∏ i : Fin n, (‖mn i k.1‖ₑ ^ s)⁻¹ ∂hm _ < ⊤
def MinorBoundOfSpherical : Prop := Sph 𝕜 → Mnr 𝕜
def XiB : Prop := ∀ (n : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, ∀ H (a : GLFin n 𝕜), Monotone H → IsDiagonalExp H a →
  HarishChandraXi₃ a ≤ C * Real.exp (-(1 - η) * rh 𝕜 H)
def XiI : Prop := Mnr 𝕜 → XiB 𝕜
def Cov : Prop := ∀ (n : ℕ) (U : Set (GLFin n 𝕜)), IsCompact U → ∃ (s : Finset (GLFin n 𝕜)) (R : ℝ), ∀ x ∈ U, ∃ g ∈ s, ∃ u b : GLFin n 𝕜,
  x = g * u * b ∧ IsUpperUnitriangular₉ u ∧ (∀ i j, i < j → b.val i j = 0) ∧ ∀ i j, ‖u.val i j‖ ≤ R ∧ ‖b.val i j‖ ≤ R ∧ ‖(b⁻¹).val i j‖ ≤ R
def Lat : Prop := ∀ (n : ℕ) (R : ℝ), ∃ (C : ℝ) (U : Set (GLFin n 𝕜)), IsCompact U ∧ ∀ H : Fin n → ℝ, Monotone H →
  ∃ s : Finset (GLFin n 𝕜), (s.card : ℝ) ≤ C * Real.exp (2 * rh 𝕜 H) ∧ ∀ u : GLFin n 𝕜, IsUpperUnitriangular₉ u →
    (∀ i j, i < j → ‖u.val i j‖ ≤ R * Real.exp (H j - H i)) → ∃ γ ∈ s, ∃ x ∈ U, u = γ * x
def Vol : Prop := ∀ (n : ℕ) [MeasurableSpace (SLn 𝕜 n)] [BorelSpace (SLn 𝕜 n)] (ν : Measure (SLn 𝕜 n)), ν.IsHaarMeasure →
  ∀ U : Set (GLFin n 𝕜), IsCompact U → ∃ C : ℝ, ∀ H (a : GLFin n 𝕜), Monotone H → IsDiagonalExp H a →
    ν {x | ∃ u ∈ U, ∃ u' ∈ U, x.1 = u * a * u'} ≤ ENNReal.ofReal (C * Real.exp (2 * rh 𝕜 H))
def VolumeBoundOfCoveringAndLattice : Prop := Cov 𝕜 → Lat 𝕜 → Vol 𝕜
def Ser : Prop := ∀ (n : ℕ) (ε : ℝ), 0 < ε →
  Summable fun μ : {μ : Fin n → ℤ // Monotone μ ∧ |∑ a, μ a| ≤ n} => Real.exp (-ε * rh 𝕜 fun a => (μ.1 a : ℝ))
def XiL : Prop := ∀ n : ℕ, L2e fun g : GLFin n 𝕜 => (HarishChandraXi₃ g : ℂ)
def XiIntegrabilityOfKAK : Prop := KAKDecomposition 𝕜 → XiB 𝕜 → Vol 𝕜 → Ser 𝕜 → XiL 𝕜
end RamanujanSelberg.HarishChandraXiIntegrability
end
end
section
open Matrix
open scoped ComplexOrder
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
namespace LatticeSumConvergence
theorem sumFin (n : ℕ) : ∑ a : Fin n, (a.val : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, ih, Fin.val_last]
    push_cast; ring
theorem key {n : ℕ} (m : Fin n → ℤ) (hm : Monotone m) (hs : |∑ a, m a| ≤ n) :
    ∑ a, |(m a : ℝ)| ≤ 2 * ∑ a : Fin n, ((a.val : ℝ) - ((n : ℝ) - 1) / 2) * m a + n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs' : |∑ a, (m a : ℝ)| ≤ n := by exact_mod_cast hs
  have aux : ∀ a b : Fin n, a < b → |(m a : ℝ) - m b| ≤ ((a.val : ℝ) - b.val) * ((m a : ℝ) - m b) := by
    intro a b h
    have e1 : (m a : ℝ) ≤ m b := by exact_mod_cast hm h.le
    have e2 : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  have h1 : ∀ a b : Fin n, |(m a : ℝ) - m b| ≤ ((a.val : ℝ) - b.val) * ((m a : ℝ) - m b) := by
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · exact aux a b h
    · simp
    · rw [abs_sub_comm]
      exact (aux b a h).trans_eq (by ring)
  have h2 : ∑ a : Fin n, ∑ b : Fin n, ((a.val : ℝ) - b.val) * ((m a : ℝ) - m b) =
      2 * n * ∑ a : Fin n, ((a.val : ℝ) - ((n : ℝ) - 1) / 2) * m a := by
    have e : ∀ a b : Fin n, ((a.val : ℝ) - b.val) * ((m a : ℝ) - m b) =
        a.val * m a - a.val * m b - b.val * m a + b.val * m b := fun _ _ => by ring
    have e' : ∀ a : Fin n, ((a.val : ℝ) - ((n : ℝ) - 1) / 2) * m a =
        a.val * m a - ((n : ℝ) - 1) / 2 * m a := fun _ => by ring
    simp only [e, e', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sumFin]
    have e5 : ∑ x : Fin n, (x.val : ℝ) * n * m x = n * ∑ x : Fin n, (x.val : ℝ) * m x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    ring_nf
    rw [e5]
    ring
  have h3 : ∀ a, (n : ℝ) * |(m a : ℝ)| ≤ ∑ b, |(m a : ℝ) - m b| + n := by
    intro a
    have e : (n : ℝ) * m a = ∑ b, ((m a : ℝ) - m b) + ∑ b, (m b : ℝ) := by
      simp [Finset.sum_sub_distrib]
    calc (n : ℝ) * |(m a : ℝ)| = |(n : ℝ) * m a| := by rw [abs_mul, Nat.abs_cast]
      _ ≤ _ := by
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) hs')
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : (n : ℝ) * ∑ a, |(m a : ℝ)| ≤
      n * (2 * ∑ a : Fin n, ((a.val : ℝ) - ((n : ℝ) - 1) / 2) * m a + n) := by
    calc (n : ℝ) * ∑ a, |(m a : ℝ)| = ∑ a, (n : ℝ) * |(m a : ℝ)| := Finset.mul_sum _ _ _
      _ ≤ ∑ a : Fin n, (∑ b : Fin n, ((a.val : ℝ) - b.val) * ((m a : ℝ) - m b) + n) :=
        Finset.sum_le_sum fun a _ => (h3 a).trans (add_le_add (Finset.sum_le_sum fun b _ => h1 a b) le_rfl)
      _ = _ := by
        rw [Finset.sum_add_distrib, h2]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  exact le_of_mul_le_mul_left h4 hn'
theorem sumInt {c : ℝ} (hc : 0 < c) : Summable fun x : ℤ => Real.exp (-c * |(x : ℝ)|) := by
  have h : Summable fun k : ℕ => Real.exp (-c * (k : ℝ)) := by
    have e : (fun k : ℕ => Real.exp (-c * (k : ℝ))) = fun k : ℕ => Real.exp (-c) ^ k := by
      funext k
      rw [mul_comm, Real.exp_nat_mul]
    rw [e]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_zero ▸ Real.exp_lt_exp.2 (by linarith : -c < 0))
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using h
theorem sumPi {n : ℕ} {f : ℤ → ℝ} (h0 : ∀ x, 0 ≤ f x) (hf : Summable f) :
    Summable fun x : Fin n → ℤ => ∏ a, f (x a) := by
  classical
  refine summable_of_sum_le (c := ∏ _a : Fin n, ∑' x, f x)
    (fun x => Finset.prod_nonneg fun a _ => h0 _) fun u => ?_
  let t : Fin n → Finset ℤ := fun a => u.image (· a)
  have hu : u ⊆ Fintype.piFinset t := fun x hx =>
    Fintype.mem_piFinset.2 fun a => Finset.mem_image_of_mem _ hx
  calc ∑ x ∈ u, ∏ a, f (x a) ≤ ∑ x ∈ Fintype.piFinset t, ∏ a, f (x a) :=
        Finset.sum_le_sum_of_subset_of_nonneg hu fun x _ _ => Finset.prod_nonneg fun a _ => h0 _
    _ = ∏ a, ∑ x ∈ t a, f x := (Finset.prod_univ_sum t _).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun a _ => Finset.sum_nonneg fun x _ => h0 x)
      fun a _ => hf.sum_le_tsum _ fun x _ => h0 x
end LatticeSumConvergence
theorem ser (𝕜 : Type) [RCLike 𝕜] : Ser 𝕜 := by
  intro n ε hε
  have hd : (1 : ℝ) ≤ dk 𝕜 := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := 𝕜)
  have hF := ((LatticeSumConvergence.sumPi (n := n) (fun x => (Real.exp_pos _).le) (LatticeSumConvergence.sumInt (half_pos hε))).mul_left
    (Real.exp (ε * dk 𝕜 * n / 2))).subtype {μ : Fin n → ℤ | Monotone μ ∧ |∑ a, μ a| ≤ n}
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun μ => ?_) hF
  show Real.exp _ ≤ Real.exp (ε * dk 𝕜 * n / 2) * ∏ a, Real.exp (-(ε / 2) * |(μ.1 a : ℝ)|)
  rw [← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have k := LatticeSumConvergence.key μ.1 μ.2.1 μ.2.2
  have e : rh 𝕜 (fun a => (μ.1 a : ℝ)) = dk 𝕜 * ∑ a : Fin n, ((a.val : ℝ) - ((n : ℝ) - 1) / 2) * μ.1 a := by
    unfold rh
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    simp [rhoB]
    ring
  rw [e, ← Finset.mul_sum]
  set T := ∑ a, |(μ.1 a : ℝ)|
  set S := ∑ a : Fin n, ((a.val : ℝ) - ((n : ℝ) - 1) / 2) * μ.1 a
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : T ≤ 2 * ((dk 𝕜 : ℝ) * S) + dk 𝕜 * n := by
    have := mul_le_mul_of_nonneg_left k (by linarith : (0 : ℝ) ≤ dk 𝕜)
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 (half_pos hε).le
  nlinarith
theorem kakDecomposition_holds (𝕜 : Type) [RCLike 𝕜] : KAKDecomposition 𝕜 := by
  intro n g
  have hP : (g.valᴴ * g.val).PosDef :=
    (posSemidef_conjTranspose_mul_self g.val).posDef_iff_isUnit.2 ((g.isUnit.star).mul g.isUnit)
  have e := hP.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at e
  obtain ⟨U, hUd⟩ : ∃ U : Matrix (Fin n) (Fin n) 𝕜, U = hP.1.eigenvectorUnitary := ⟨_, rfl⟩
  have hU1 : star U * U = 1 := hUd ▸ hP.1.eigenvectorUnitary.2.1
  rw [← hUd] at e
  obtain ⟨ev, hevd⟩ : ∃ ev, ev = hP.1.eigenvalues := ⟨_, rfl⟩
  rw [← hevd] at e
  have hev : ∀ i, 0 < ev i := hevd ▸ hP.eigenvalues_pos
  have e2 : star U * (g.valᴴ * g.val) * U = diagonal (RCLike.ofReal ∘ ev) := by
    calc star U * (g.valᴴ * g.val) * U
        = star U * (U * diagonal (RCLike.ofReal ∘ ev) * star U) * U := by rw [← e]
      _ = _ := by
        simp only [Matrix.mul_assoc, hU1, Matrix.mul_one]
        rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  let σ := Tuple.sort ev
  let μ : Fin n → ℝ := ev ∘ σ
  have hμ : ∀ i, 0 < μ i := fun i => hev _
  have hmono : Monotone μ := Tuple.monotone_sort ev
  let W : Matrix (Fin n) (Fin n) 𝕜 := U.submatrix id σ
  have hW1 : Wᴴ * W = 1 := by
    have : Wᴴ * W = (star U * U).submatrix σ σ := by
      ext i j
      simp [W, Matrix.mul_apply, star_eq_conjTranspose]
    rw [this, hU1, submatrix_one_equiv]
  have hW2 : W * Wᴴ = 1 := mul_eq_one_comm.1 hW1
  have hD : Wᴴ * (g.valᴴ * g.val) * W = diagonal fun i => ((μ i : ℝ) : 𝕜) := by
    have : Wᴴ * (g.valᴴ * g.val) * W = (star U * (g.valᴴ * g.val) * U).submatrix σ σ := by
      ext i j
      simp [W, Matrix.mul_apply, star_eq_conjTranspose]
    rw [this, e2, submatrix_diagonal_equiv]
    rfl
  let H : Fin n → ℝ := fun i => Real.log (μ i) / 2
  have hexp : ∀ i, Real.exp (-H i) * μ i * Real.exp (-H i) = 1 := by
    intro i
    have h2 : Real.exp (H i) * Real.exp (H i) = μ i := by
      rw [← Real.exp_add, add_halves, Real.exp_log (hμ i)]
    rw [← h2, Real.exp_neg]
    have := (Real.exp_pos (H i)).ne'
    field_simp
  have hA : ∀ s : ℝ, (diagonal fun i => ((Real.exp (s * H i) : ℝ) : 𝕜)) *
      (diagonal fun i => ((Real.exp (-s * H i) : ℝ) : 𝕜)) = 1 := by
    intro s
    rw [diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg _ (funext fun i => ?_)
    rw [← RCLike.ofReal_mul, ← Real.exp_add]
    simp
  let a : GLFin n 𝕜 := ⟨diagonal fun i => ((Real.exp (H i) : ℝ) : 𝕜), diagonal fun i => ((Real.exp (-H i) : ℝ) : 𝕜),
    by simpa using hA 1, by simpa using hA (-1)⟩
  let w : GLFin n 𝕜 := ⟨W, Wᴴ, hW2, hW1⟩
  refine ⟨g * w * a⁻¹, AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 ?_, w⁻¹, inv_mem (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 hW1), H, a,
    fun i j h => ?_, rfl, by group⟩
  · have e3 : (g * w * a⁻¹).val = g.val * W * diagonal fun i => ((Real.exp (-H i) : ℝ) : 𝕜) := rfl
    have e4 : (diagonal fun i => ((Real.exp (-H i) : ℝ) : 𝕜))ᴴ = diagonal fun i => ((Real.exp (-H i) : ℝ) : 𝕜) := by
      rw [diagonal_conjTranspose]
      refine congrArg _ (funext fun i => ?_)
      simp
    rw [e3, conjTranspose_mul, conjTranspose_mul, e4]
    calc _ = (diagonal fun i => ((Real.exp (-H i) : ℝ) : 𝕜)) * (Wᴴ * (g.valᴴ * g.val) * W) *
          diagonal fun i => ((Real.exp (-H i) : ℝ) : 𝕜) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hD, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
        refine congrArg _ (funext fun i => ?_)
        rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, hexp]
        simp
  · have := Real.log_le_log (hμ i) (hmono h)
    show Real.log (μ i) / 2 ≤ Real.log (μ j) / 2
    linarith
end RamanujanSelberg.HarishChandraXiIntegrability
end
end
section
open MeasureTheory Matrix Metric
open scoped ENNReal
noncomputable section
namespace RamanujanSelberg.LastRowWeightIntegral
variable {𝕜 : Type} [RCLike 𝕜]
def InverseNormPowWeight (s : ℝ) (z : 𝕜) : ℝ≥0∞ := (‖z‖ₑ ^ s)⁻¹
theorem measurable_Gw (s : ℝ) : Measurable (InverseNormPowWeight (𝕜 := 𝕜) s) :=
  (measurable_enorm.pow_const s).inv
theorem Gw_antitone_enorm {s : ℝ} (hs : 0 ≤ s) {a b : 𝕜} (h : ‖a‖ₑ ≤ ‖b‖ₑ) : InverseNormPowWeight s b ≤ InverseNormPowWeight s a :=
  ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hs)
theorem one_dim (ν : Measure 𝕜) [ν.IsAddHaarMeasure] {s : ℝ} (h1 : s < Module.finrank ℝ 𝕜) :
    ∫⁻ z in ball (0 : 𝕜) 1, InverseNormPowWeight s z ∂ν < ⊤ := by
  have hd : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
  have hI : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ 𝕜 - 1) • y ^ (-s)) (Set.Ioo 0 1) := by
    have h : IntervalIntegrable (fun y : ℝ => y ^ ((Module.finrank ℝ 𝕜 : ℝ) - 1 - s)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioo
    have hy0 : 0 < y := hy.1
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_add hy0, Nat.cast_sub hd]
    simp [sub_eq_add_neg]
  have h2 := (integrableOn_fun_norm_addHaar ν (f := fun y : ℝ => y ^ (-s)) (r := 1)).2 hI
  have h3 := hasFiniteIntegral_iff_enorm.1 h2.2
  refine lt_of_le_of_lt (le_of_eq ?_) h3
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  have h0 : ∀ᵐ z ∂ν, z ≠ (0 : 𝕜) := by
    rw [ae_iff]; simp
  filter_upwards [h0] with z hz
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [InverseNormPowWeight, Real.enorm_of_nonneg (Real.rpow_nonneg hp.le _), ← ofReal_norm, Real.rpow_neg hp.le,
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hp _), ENNReal.ofReal_rpow_of_pos hp]
theorem pi_prod (ν : Measure 𝕜) [SigmaFinite ν] (g : 𝕜 → ℝ≥0∞) (hg : Measurable g) : ∀ n : ℕ,
    ∫⁻ x, ∏ b : Fin n, g (x b) ∂(Measure.pi fun _ : Fin n => ν) = (∫⁻ z, g z ∂ν) ^ n
  | 0 => by simp
  | n + 1 => by
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    have h := mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun p : 𝕜 × (Fin n → 𝕜) => g p.1 * ∏ b, g (p.2 b))
    have e : ∀ x : Fin (n + 1) → 𝕜, (g (MeasurableEquiv.piFinSuccAbove (fun _ => 𝕜) 0 x).1 *
        ∏ b, g ((MeasurableEquiv.piFinSuccAbove (fun _ => 𝕜) 0 x).2 b)) = ∏ b, g (x b) := fun x => by
      rw [Fin.prod_univ_succ]; rfl
    simp only [e] at h
    have hm : AEMeasurable (fun y : Fin n → 𝕜 => ∏ b, g (y b)) (Measure.pi fun _ : Fin n => ν) :=
      (Finset.measurable_prod _ fun b _ => hg.comp (measurable_pi_apply b)).aemeasurable
    have := lintegral_prod_mul (μ := ν) (ν := Measure.pi fun _ : Fin n => ν) hg.aemeasurable hm
    exact h.symm.symm.trans (this.trans (by rw [pi_prod ν g hg n, pow_succ']))
end RamanujanSelberg.LastRowWeightIntegral
end
end
section
open Matrix
noncomputable section
namespace RamanujanSelberg.LastRowWeightIntegral
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}
def nq (x : Fin m → 𝕜) : ℝ := ∑ b, ‖x b‖ ^ 2
theorem coe_nq_eq_dotProduct_star (x : Fin m → 𝕜) : ((nq x : ℝ) : 𝕜) = x ⬝ᵥ star x := by
  simp only [nq, dotProduct, Pi.star_apply, RCLike.star_def, RCLike.mul_conj]
  push_cast; rfl
theorem nq_vecMul_of_unitary {k : Matrix (Fin m) (Fin m) 𝕜} (hk : k * kᴴ = 1) (x : Fin m → 𝕜) : nq (x ᵥ* k) = nq x := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [coe_nq_eq_dotProduct_star, coe_nq_eq_dotProduct_star, star_vecMul, dotProduct_mulVec, vecMul_vecMul, hk, vecMul_one]
theorem nq_vecMul_of_mem_KK {k : LocalHarmonicAnalysis.Lr.G 𝕜 m} (hk : k ∈ MaximalCompactGL 𝕜 m) (x : Fin m → 𝕜) : nq (x ᵥ* k.val) = nq x :=
  nq_vecMul_of_unitary (mul_eq_one_comm.1 (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk)) x
theorem ex_row (i0 : Fin m) (y : Fin m → 𝕜) (hy : nq y = 1) :
    ∃ k ∈ MaximalCompactGL 𝕜 m, k.val i0 = y := by
  let E := EuclideanSpace 𝕜 (Fin m)
  let v : Fin m → E := fun _ => WithLp.toLp 2 (star y)
  have hn : ‖v i0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [v, Pi.star_apply, RCLike.star_def, RCLike.norm_conj]
    have : ∑ i, ‖y i‖ ^ 2 = 1 := hy
    simp [this]
  have hv : Orthonormal 𝕜 (({i0} : Set (Fin m)).domRestrict v) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · obtain ⟨i, rfl⟩ := i
      exact hn
    · exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
  let M : Matrix (Fin m) (Fin m) 𝕜 := (EuclideanSpace.basisFun (Fin m) 𝕜).toBasis.toMatrix b
  have hM := (EuclideanSpace.basisFun (Fin m) 𝕜).toMatrix_orthonormalBasis_mem_unitary b
  have h1 : M * Mᴴ = 1 := mem_unitaryGroup_iff.1 hM
  have h2 : Mᴴ * M = 1 := mem_unitaryGroup_iff'.1 hM
  refine ⟨⟨Mᴴ, M, h2, h1⟩, AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (by simpa using h1), ?_⟩
  funext j
  have e : M j i0 = star (y j) := by
    have : M j i0 = (b i0) j := by simp [M, Module.Basis.toMatrix_apply]
    rw [this, hb i0 rfl]; rfl
  simp [conjTranspose_apply, e]
end RamanujanSelberg.LastRowWeightIntegral
end
end
section
open MeasureTheory Matrix Metric
open scoped ENNReal
noncomputable section
namespace RamanujanSelberg.LastRowWeightIntegral
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}
def ProductNormPowWeight (s : ℝ) (x : Fin m → 𝕜) : ℝ≥0∞ := ∏ b, InverseNormPowWeight s (x b)
theorem measurable_Fw₂ (s : ℝ) : Measurable (ProductNormPowWeight (𝕜 := 𝕜) (m := m) s) :=
  Finset.measurable_prod _ fun b _ => (measurable_Gw s).comp (measurable_pi_apply b)
def PuncturedUnitBall (𝕜 : Type) [RCLike 𝕜] (m : ℕ) : Set (Fin m → 𝕜) := {x | 0 < nq x ∧ nq x < 1}
theorem continuous_nq : Continuous (nq (𝕜 := 𝕜) (m := m)) := by
  unfold nq; fun_prop
theorem isOpen_Bs : IsOpen (PuncturedUnitBall 𝕜 m) :=
  (isOpen_lt continuous_const continuous_nq).inter (isOpen_lt continuous_nq continuous_const)
theorem Bs_succ_nonempty (n : ℕ) : (PuncturedUnitBall 𝕜 (n + 1)).Nonempty := by
  have : nq (Pi.single 0 ((1 / 2 : ℝ) : 𝕜) : Fin (n + 1) → 𝕜) = 1 / 4 := by
    rw [nq, Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp),
      Pi.single_eq_same, RCLike.norm_ofReal, abs_of_pos (by norm_num)]
    norm_num
  exact ⟨_, by show 0 < _ ∧ _ < 1; rw [this]; norm_num⟩
theorem apply_mem_ball_of_mem_Bs {x : Fin m → 𝕜} (hx : x ∈ PuncturedUnitBall 𝕜 m) (b : Fin m) : x b ∈ ball (0 : 𝕜) 1 := by
  have h : ‖x b‖ ^ 2 ≤ nq x :=
    Finset.single_le_sum (f := fun b => ‖x b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
  have := hx.2
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (x b)]
def RightMulContinuousEquiv (k : LocalHarmonicAnalysis.Lr.G 𝕜 m) : (Fin m → 𝕜) ≃L[𝕜] (Fin m → 𝕜) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x => x ᵥ* k.val
    invFun := fun x => x ᵥ* (k⁻¹).val
    map_add' := fun x y => add_vecMul _ x y
    map_smul' := fun c x => smul_vecMul c x _
    left_inv := fun x => by
      show (x ᵥ* k.val) ᵥ* (k⁻¹).val = x
      rw [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
    right_inv := fun x => by
      show (x ᵥ* (k⁻¹).val) ᵥ* k.val = x
      rw [vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one] }
theorem vecMulMap_apply (k : LocalHarmonicAnalysis.Lr.G 𝕜 m) (x : Fin m → 𝕜) : RightMulContinuousEquiv k x = x ᵥ* k.val := by
  simp [RightMulContinuousEquiv]
theorem measurePreserving_vecMulMap (μ : Measure (Fin m → 𝕜)) [μ.IsAddHaarMeasure] (hB : (PuncturedUnitBall 𝕜 m).Nonempty)
    {k : LocalHarmonicAnalysis.Lr.G 𝕜 m} (hk : k ∈ MaximalCompactGL 𝕜 m) : MeasurePreserving (RightMulContinuousEquiv k) μ μ := by
  have hc : Measurable (RightMulContinuousEquiv k) := (RightMulContinuousEquiv k).continuous.measurable
  refine ⟨hc, ?_⟩
  obtain ⟨c, hh⟩ : ∃ c : NNReal, μ.map (RightMulContinuousEquiv k) = c • μ := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hpre : (RightMulContinuousEquiv k) ⁻¹' PuncturedUnitBall 𝕜 m = PuncturedUnitBall 𝕜 m := by
    ext x; simp [PuncturedUnitBall, vecMulMap_apply, nq_vecMul_of_mem_KK hk]
  have e1 : μ.map (RightMulContinuousEquiv k) (PuncturedUnitBall 𝕜 m) = μ (PuncturedUnitBall 𝕜 m) := by
    rw [Measure.map_apply hc isOpen_Bs.measurableSet, hpre]
  have ha0 : μ (PuncturedUnitBall 𝕜 m) ≠ 0 := (isOpen_Bs.measure_pos μ hB).ne'
  have hsub : PuncturedUnitBall 𝕜 m ⊆ closedBall 0 1 := fun x hx => mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => (mem_ball_zero_iff.1 (apply_mem_ball_of_mem_Bs hx b)).le)
  have hat : μ (PuncturedUnitBall 𝕜 m) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall _ _).measure_lt_top).ne
  rw [hh, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e1
  have hc1 : ((c : NNReal) : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj ha0 hat).1 (by rw [e1, one_mul])
  rw [hh, show c = 1 by exact_mod_cast hc1, one_smul]
theorem row_le {n : ℕ} {s : ℝ} (h0 : 0 ≤ s) {x : Fin (n + 1) → 𝕜} (hx : x ∈ PuncturedUnitBall 𝕜 (n + 1)) :
    ∃ K0 : MaximalCompactGL 𝕜 (n + 1), ∀ k : MaximalCompactGL 𝕜 (n + 1), ProductNormPowWeight s ((K0 * k).1.val (Fin.last n)) ≤
      (PuncturedUnitBall 𝕜 (n + 1)).indicator (ProductNormPowWeight s) (x ᵥ* k.1.val) := by
  have hp := hx.1
  set r := √(nq x) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hp
  have hr2 : r ^ 2 = nq x := Real.sq_sqrt hp.le
  have hr1 : r ≤ 1 := by nlinarith [hx.2]
  let y : Fin (n + 1) → 𝕜 := fun b => ((r⁻¹ : ℝ) : 𝕜) * x b
  have hy : nq y = 1 := by
    have : nq y = (r⁻¹) ^ 2 * nq x := by
      simp only [nq, y, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hr0), mul_pow, Finset.mul_sum]
    rw [this, ← hr2]
    field_simp
  obtain ⟨k0, hk0, hrow⟩ := ex_row (Fin.last n) y hy
  refine ⟨⟨k0, hk0⟩, fun k => ?_⟩
  have hmem : x ᵥ* k.1.val ∈ PuncturedUnitBall 𝕜 (n + 1) := by
    simpa [PuncturedUnitBall, nq_vecMul_of_mem_KK k.2] using hx
  rw [Set.indicator_of_mem hmem]
  have hxy : x = (r : 𝕜) • y := by
    funext b
    have : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hr0.ne'
    simp [y, this]
  have e : x ᵥ* k.1.val = (r : 𝕜) • (((⟨k0, hk0⟩ : MaximalCompactGL 𝕜 (n + 1)) * k).1.val (Fin.last n)) := by
    conv_lhs => rw [hxy]
    rw [smul_vecMul, ← hrow]
    simp [mul_apply_eq_vecMul]
  rw [e]
  refine Finset.prod_le_prod' fun b _ => Gw_antitone_enorm h0 ?_
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hr0]
  exact mul_le_of_le_one_left (norm_nonneg _) hr1
end RamanujanSelberg.LastRowWeightIntegral
end
end
section
open MeasureTheory Matrix Metric
open scoped ENNReal
noncomputable section
namespace RamanujanSelberg.LastRowWeightIntegral
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜]
theorem measurable_comp_vecMul_prod {n : ℕ} {W : (Fin (n + 1) → 𝕜) → ℝ≥0∞} (hW : Measurable W) :
    Measurable fun p : MaximalCompactGL 𝕜 (n + 1) × (Fin (n + 1) → 𝕜) => W (p.2 ᵥ* p.1.1.val) := by
  refine hW.comp (measurable_pi_lambda fun b => ?_)
  show Measurable fun p : MaximalCompactGL 𝕜 (n + 1) × (Fin (n + 1) → 𝕜) => ∑ i, p.2 i * p.1.1.val i b
  refine Finset.measurable_sum _ fun i _ => ?_
  have hE : Measurable fun k : MaximalCompactGL 𝕜 (n + 1) => k.1.val i b :=
    (Continuous.matrix_elem (Units.continuous_val.comp continuous_subtype_val) i b).measurable
  exact ((measurable_pi_apply i).comp measurable_snd).mul (hE.comp measurable_fst)
theorem sph_aux (n : ℕ) (s : ℝ) (h0 : 0 ≤ s) (h1 : s < dk 𝕜) :
    ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), ProductNormPowWeight s (k.1.val (Fin.last n)) ∂hm _ < ⊤ := by
  have hP := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 (n + 1))
  have hH := hm_isHaarMeasure (MaximalCompactGL 𝕜 (n + 1))
  let ν : Measure 𝕜 := Measure.addHaar
  let μ : Measure (Fin (n + 1) → 𝕜) := Measure.pi fun _ => ν
  let W := (PuncturedUnitBall 𝕜 (n + 1)).indicator (ProductNormPowWeight s)
  have hW : Measurable W := (measurable_Fw₂ s).indicator isOpen_Bs.measurableSet
  have hfin : ∫⁻ x, W x ∂μ < ⊤ := by
    have hle : ∀ x, W x ≤ ∏ b, (ball (0 : 𝕜) 1).indicator (InverseNormPowWeight s) (x b) := fun x => by
      by_cases hx : x ∈ PuncturedUnitBall 𝕜 (n + 1)
      · simp only [W, Set.indicator_of_mem hx]
        exact le_of_eq (Finset.prod_congr rfl fun b _ => (Set.indicator_of_mem (apply_mem_ball_of_mem_Bs hx b) _).symm)
      · simp [W, Set.indicator_of_notMem hx]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [pi_prod ν _ ((measurable_Gw s).indicator measurableSet_ball), lintegral_indicator measurableSet_ball]
    exact ENNReal.pow_lt_top (one_dim ν h1)
  have hinv : ∀ k : MaximalCompactGL 𝕜 (n + 1), ∫⁻ x, W (x ᵥ* k.1.val) ∂μ = ∫⁻ x, W x ∂μ := fun k =>
    (measurePreserving_vecMulMap μ (Bs_succ_nonempty n) k.2).lintegral_comp hW
  have hpt : ∀ x ∈ PuncturedUnitBall 𝕜 (n + 1), ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), ProductNormPowWeight s (k.1.val (Fin.last n)) ∂hm _ ≤
      ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), W (x ᵥ* k.1.val) ∂hm _ := fun x hx => by
    obtain ⟨K0, hK⟩ := row_le h0 hx
    rw [← lintegral_mul_left_eq_self _ K0]
    exact lintegral_mono hK
  have hsw : ∫⁻ x, W x ∂μ = ∫⁻ x, ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), W (x ᵥ* k.1.val) ∂hm _ ∂μ := by
    rw [lintegral_lintegral_swap (f := fun x (k : MaximalCompactGL 𝕜 (n + 1)) => W (x ᵥ* k.1.val))
      ((measurable_comp_vecMul_prod hW).comp measurable_swap).aemeasurable]
    simp [hinv]
  set J := ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), ProductNormPowWeight s (k.1.val (Fin.last n)) ∂hm _
  have hJ : J * μ (PuncturedUnitBall 𝕜 (n + 1)) ≤ ∫⁻ x, W x ∂μ := by
    rw [hsw]
    calc J * μ (PuncturedUnitBall 𝕜 (n + 1)) = ∫⁻ _ in PuncturedUnitBall 𝕜 (n + 1), J ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in PuncturedUnitBall 𝕜 (n + 1), ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), W (x ᵥ* k.1.val) ∂hm _ ∂μ :=
        setLIntegral_mono' isOpen_Bs.measurableSet hpt
      _ ≤ _ := setLIntegral_le_lintegral _ _
  by_contra hc
  have hT : J = ⊤ := not_lt_top_iff.1 hc
  rw [hT, ENNReal.top_mul (isOpen_Bs.measure_pos μ (Bs_succ_nonempty n)).ne'] at hJ
  exact absurd (lt_of_le_of_lt hJ hfin) (lt_irrefl _)
end RamanujanSelberg.LastRowWeightIntegral
theorem RamanujanSelberg.HarishChandraXiIntegrability.sph (𝕜 : Type) [RCLike 𝕜] : RamanujanSelberg.HarishChandraXiIntegrability.Sph 𝕜 := fun n s h0 h1 => RamanujanSelberg.LastRowWeightIntegral.sph_aux n s h0 h1
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability.Lim
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def lr (i : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜) : Matrix {a : Fin n // i ≤ a.val} {a : Fin n // i ≤ a.val} 𝕜 :=
  A.submatrix Subtype.val Subtype.val
theorem lr_mul (i : ℕ) (A b : Matrix (Fin n) (Fin n) 𝕜) (hb : ∀ a c : Fin n, a < c → b a c = 0) :
    lr i (A * b) = lr i A * lr i b := by
  ext a c
  simp only [lr, submatrix_apply, mul_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter fun d : Fin n => i ≤ d.val) (by simp) (fun d => A a.1 d * b d c.1)]
  refine (Finset.sum_filter_of_ne fun d _ h => ?_).symm
  by_contra e
  exact h (by rw [hb d c.1 (Fin.lt_def.2 (by have := c.2; omega))]; simp)
def sc (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := fun a b =>
  M a.castSucc b.castSucc - M a.castSucc (Fin.last n) * (M (Fin.last n) (Fin.last n))⁻¹ * M (Fin.last n) b.castSucc
def eqv (i : ℕ) (hi : i ≤ n) : {a : Fin n // i ≤ a.val} ⊕ Unit ≃ {a : Fin (n + 1) // i ≤ a.val} :=
  Equiv.ofBijective (Sum.elim (fun a => ⟨a.1.castSucc, a.2⟩) fun _ => ⟨Fin.last n, hi⟩) (by
    constructor
    · rintro (a | a) (b | b) h
      · simpa [Subtype.ext_iff, Fin.ext_iff] using h
      · have := a.1.2
        simp [Subtype.ext_iff, Fin.ext_iff] at h; omega
      · have := b.1.2
        simp [Subtype.ext_iff, Fin.ext_iff] at h; omega
      · rfl
    · rintro ⟨a, h⟩
      induction a using Fin.lastCases with
      | last => exact ⟨Sum.inr (), rfl⟩
      | cast a => exact ⟨Sum.inl ⟨a, h⟩, rfl⟩)
theorem det_lr (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (hz : M (Fin.last n) (Fin.last n) ≠ 0) {i : ℕ} (hi : i ≤ n) :
    (lr i M).det = M (Fin.last n) (Fin.last n) * (lr i (sc M)).det := by
  rw [← det_submatrix_equiv_self (eqv i hi)]
  set z := M (Fin.last n) (Fin.last n) with hzd
  let A : Matrix {a : Fin n // i ≤ a.val} {a : Fin n // i ≤ a.val} 𝕜 := fun a c => M a.1.castSucc c.1.castSucc
  let B : Matrix {a : Fin n // i ≤ a.val} Unit 𝕜 := fun a _ => M a.1.castSucc (Fin.last n)
  let C : Matrix Unit {a : Fin n // i ≤ a.val} 𝕜 := fun _ c => M (Fin.last n) c.1.castSucc
  let D : Matrix Unit Unit 𝕜 := z • 1
  let _ : Invertible D := ⟨z⁻¹ • 1, by simp [D, smul_smul, hz], by simp [D, smul_smul, hz]⟩
  have e : (lr i M).submatrix (eqv i hi) (eqv i hi) = fromBlocks A B C D := by
    ext (a | a) (c | c)
    · rfl
    · rfl
    · rfl
    · show z = (z • (1 : Matrix Unit Unit 𝕜)) a c
      simp
  rw [e, det_fromBlocks₂₂]
  have : ⅟D = z⁻¹ • 1 := rfl
  rw [this]
  congr 1
  · simp [D]
  · congr 1
    ext a c
    rw [Matrix.sub_apply]
    simp only [Matrix.mul_smul, mul_one, Matrix.smul_apply, mul_apply, Finset.univ_unique, Finset.sum_singleton, one_apply_eq]
    simp only [lr, sc, A, B, C, submatrix_apply, smul_eq_mul, ← hzd]
    ring
theorem exists_compact_mul_lowerTriangular (S : GLFin n 𝕜) : ∃ h ∈ MaximalCompactGL 𝕜 n, ∃ b : GLFin n 𝕜, S = h * b ∧ ∀ a c, a < c → b.val a c = 0 := by
  obtain ⟨k, hk, b, e, hb, -⟩ := LocalHarmonicAnalysis.NumberFieldFlath.iwasawa_archimedeanGL (star S⁻¹)
  have sk : star k = k⁻¹ := eq_inv_of_mul_eq_one_left (Units.ext (by rw [Units.val_mul, Units.coe_star, Units.val_one, star_eq_conjTranspose]; exact AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk))
  refine ⟨k, hk, star b⁻¹, ?_, fun a c h => ?_⟩
  · have := congrArg star e
    rw [star_star, star_mul, sk] at this
    rw [← _root_.inv_inj, _root_.mul_inv_rev, this, star_inv]
    simp
  · have t : (b⁻¹).val.BlockTriangular id := by
      have := b.invertible
      rw [Matrix.coe_units_inv]; exact blockTriangular_inv_of_blockTriangular hb
    have := t h
    rw [Units.coe_star, Matrix.star_apply, this, star_zero]
theorem gram (k : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (hk : kᴴ * k = 1) (hz : k (Fin.last n) (Fin.last n) ≠ 0) :
    (sc k)ᴴ * sc k = 1 + vecMulVec (star fun b => k (Fin.last n) b.castSucc * (k (Fin.last n) (Fin.last n))⁻¹)
      fun b => k (Fin.last n) b.castSucc * (k (Fin.last n) (Fin.last n))⁻¹ := by
  have E : ∀ a b : Fin (n + 1), ∑ d : Fin n, star (k d.castSucc a) * k d.castSucc b + star (k (Fin.last n) a) * k (Fin.last n) b
      = (1 : Matrix _ _ 𝕜) a b := fun a b => by
    have := congrFun (congrFun hk a) b
    simpa [mul_apply, Fin.sum_univ_castSucc] using this
  ext a b
  have E1 := E a.castSucc b.castSucc
  have E2 := E a.castSucc (Fin.last n)
  have E3 := E (Fin.last n) b.castSucc
  have E4 := E (Fin.last n) (Fin.last n)
  have o : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) a.castSucc b.castSucc = (1 : Matrix (Fin n) (Fin n) 𝕜) a b := by
    simp [one_apply]
  have o2 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) a.castSucc (Fin.last n) = 0 := by
    simp [one_apply, (Fin.castSucc_lt_last a).ne]
  have o3 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (Fin.last n) b.castSucc = 0 := by
    simp [one_apply, (Fin.castSucc_lt_last b).ne']
  rw [o] at E1; rw [o2] at E2; rw [o3] at E3; rw [one_apply_eq] at E4
  set z := k (Fin.last n) (Fin.last n)
  have hzi : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  simp only [Matrix.add_apply, mul_apply, conjTranspose_apply, sc, vecMulVec_apply, Pi.star_apply, star_sub, star_mul', star_inv₀]
  set ra := star (k (Fin.last n) a.castSucc)
  set rb := k (Fin.last n) b.castSucc
  have ex : ∀ d : Fin n, (star (k d.castSucc a.castSucc) - star (k d.castSucc (Fin.last n)) * (star z)⁻¹ * ra) *
      (k d.castSucc b.castSucc - k d.castSucc (Fin.last n) * z⁻¹ * rb) =
      star (k d.castSucc a.castSucc) * k d.castSucc b.castSucc - z⁻¹ * rb * (star (k d.castSucc a.castSucc) * k d.castSucc (Fin.last n))
      - (star z)⁻¹ * ra * (star (k d.castSucc (Fin.last n)) * k d.castSucc b.castSucc)
      + (star z)⁻¹ * ra * (z⁻¹ * rb) * (star (k d.castSucc (Fin.last n)) * k d.castSucc (Fin.last n)) := fun d => by ring
  simp only [show k (Fin.last n) (Fin.last n) = z from rfl, ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination E1 - z⁻¹ * rb * E2 - (star z)⁻¹ * ra * E3 + (star z)⁻¹ * ra * (z⁻¹ * rb) * E4 + ra * rb * (1 - (star z)⁻¹ * star z) * hzi
theorem det_rk {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → 𝕜) :
    (1 + vecMulVec (star v) v : Matrix ι ι 𝕜).det = ((1 + ∑ a, ‖v a‖ ^ 2 : ℝ) : 𝕜) := by
  have : vecMulVec (star v) v = replicateCol Unit (star v) * replicateRow Unit v := by
    ext a b; simp [vecMulVec_apply, mul_apply]
  rw [this, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, RCLike.mul_conj, ← starRingEnd_apply]
theorem low (b : Matrix (Fin n) (Fin n) 𝕜) (hb : ∀ a c : Fin n, a < c → b a c = 0) (v : Fin n → 𝕜)
    (e : bᴴ * b = 1 + vecMulVec (star v) v) (i : Fin n) : ‖v i‖ ≤ ‖(lr i.val b).det‖ := by
  have h1 : lr i.val (bᴴ * b) = (lr i.val b)ᴴ * lr i.val b := by rw [lr_mul _ _ _ hb]; rfl
  have h2 : lr i.val (1 + vecMulVec (star v) v) =
      1 + vecMulVec (star fun a : {a : Fin n // i.val ≤ a.val} => v a.1) fun a => v a.1 := by
    ext a c
    simp [lr, one_apply, vecMulVec_apply, Subtype.ext_iff]
  have h3 : star (lr i.val b).det * (lr i.val b).det = ((1 + ∑ a : {a : Fin n // i.val ≤ a.val}, ‖v a.1‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← det_conjTranspose, ← det_mul, ← h1, e, h2, det_rk]
  rw [← starRingEnd_apply, RCLike.conj_mul] at h3
  have h4 : ‖(lr i.val b).det‖ ^ 2 = 1 + ∑ a : {a : Fin n // i.val ≤ a.val}, ‖v a.1‖ ^ 2 := by exact_mod_cast h3
  have h5 : ‖v i‖ ^ 2 ≤ ∑ a : {a : Fin n // i.val ≤ a.val}, ‖v a.1‖ ^ 2 :=
    Finset.single_le_sum (f := fun a : {a : Fin n // i.val ≤ a.val} => ‖v a.1‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ ⟨i, le_rfl⟩)
  exact abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _) |>.2
theorem blockDiag_castSucc_castSucc (A : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) :
    bm A (1 : Matrix (Fin 1) (Fin 1) 𝕜) a.castSucc b.castSucc = A a b :=
  bm_apply_eq_fromBlocks A (1 : Matrix (Fin 1) (Fin 1) 𝕜) (.inl a) (.inl b)
theorem blockDiag_castSucc_last (A : Matrix (Fin n) (Fin n) 𝕜) (a : Fin n) :
    bm A (1 : Matrix (Fin 1) (Fin 1) 𝕜) a.castSucc (Fin.last n) = 0 :=
  bm_apply_eq_fromBlocks A (1 : Matrix (Fin 1) (Fin 1) 𝕜) (.inl a) (.inr 0)
theorem blockDiag_last_castSucc (A : Matrix (Fin n) (Fin n) 𝕜) (a : Fin n) :
    bm A (1 : Matrix (Fin 1) (Fin 1) 𝕜) (Fin.last n) a.castSucc = 0 :=
  bm_apply_eq_fromBlocks A (1 : Matrix (Fin 1) (Fin 1) 𝕜) (.inr 0) (.inl a)
theorem blockDiag_last_last (A : Matrix (Fin n) (Fin n) 𝕜) : bm A (1 : Matrix (Fin 1) (Fin 1) 𝕜) (Fin.last n) (Fin.last n) = 1 :=
  bm_apply_eq_fromBlocks A (1 : Matrix (Fin 1) (Fin 1) 𝕜) (.inr 0) (.inr 0)
theorem bm_one_mul_apply_last (A : Matrix (Fin n) (Fin n) 𝕜) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (b) :
    (bm A (1 : Matrix (Fin 1) (Fin 1) 𝕜) * M) (Fin.last n) b = M (Fin.last n) b := by
  rw [mul_apply, Fin.sum_univ_castSucc]; simp [blockDiag_last_castSucc, blockDiag_last_last]
theorem bm_one_mul_apply_castSucc (A : Matrix (Fin n) (Fin n) 𝕜) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (a : Fin n) (b) :
    (bm A (1 : Matrix (Fin 1) (Fin 1) 𝕜) * M) a.castSucc b = ∑ d, A a d * M d.castSucc b := by
  rw [mul_apply, Fin.sum_univ_castSucc]; simp [blockDiag_castSucc_castSucc, blockDiag_castSucc_last]
theorem submatrix_blockDiag_mul (A : Matrix (Fin n) (Fin n) 𝕜) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :
    sc (bm A (1 : Matrix (Fin 1) (Fin 1) 𝕜) * M) = A * sc M := by
  ext a b
  rw [mul_apply]
  simp only [sc, bm_one_mul_apply_last, bm_one_mul_apply_castSucc, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
theorem trailingMinor_eq_det (i : ℕ) (g : GLFin n 𝕜) : mn i g = (lr i g.val).det := rfl
theorem key (k : GLFin (n + 1) 𝕜) (hk : k ∈ MaximalCompactGL 𝕜 (n + 1)) (hz : k.val (Fin.last n) (Fin.last n) ≠ 0) :
    ∃ h ∈ MaximalCompactGL 𝕜 n, ∃ m : Fin n → 𝕜,
      (∀ i, ‖k.val (Fin.last n) i.castSucc‖ ≤ ‖k.val (Fin.last n) (Fin.last n) * m i‖) ∧
      ∀ k' : GLFin n 𝕜, (∀ i : Fin n, mn i.val (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k' * k) = k.val (Fin.last n) (Fin.last n) * (m i * mn i.val (k' * h))) ∧
        mn n (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k' * k) = k.val (Fin.last n) (Fin.last n) := by
  have hkk := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk
  have gr := gram k.val hkk hz
  set z := k.val (Fin.last n) (Fin.last n) with hzd
  set v : Fin n → 𝕜 := fun b => k.val (Fin.last n) b.castSucc * z⁻¹ with hv
  have hd : (sc k.val).det ≠ 0 := fun d => by
    have := congrArg det gr
    rw [det_mul, det_conjTranspose, d, mul_zero, det_rk] at this
    have h2 : (1 + ∑ a, ‖v a‖ ^ 2 : ℝ) = 0 := by exact_mod_cast this.symm
    have : 0 ≤ ∑ a, ‖v a‖ ^ 2 := by positivity
    linarith
  obtain ⟨h, hh, b, e, lb⟩ := exists_compact_mul_lowerTriangular (GeneralLinearGroup.mkOfDetNeZero (sc k.val) hd)
  have eS : sc k.val = h.val * b.val := by rw [← Units.val_mul, ← e]; rfl
  have hhk := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hh
  have hbb : b.valᴴ * b.val = 1 + vecMulVec (star v) v := by
    rw [← gr, eS, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ h.val b.val, hhk, Matrix.one_mul]
  refine ⟨h, hh, fun i => (lr i.val b.val).det, fun i => ?_, fun k' => ?_⟩
  · have := low b.val lb v hbb i
    rw [norm_mul]
    have hv' : ‖k.val (Fin.last n) i.castSucc‖ = ‖z‖ * ‖v i‖ := by
      have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
      simp only [hv, norm_mul, norm_inv]
      field_simp
    rw [hv']; exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  · have E : (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k' * k).val = bm k'.val (1 : Matrix (Fin 1) (Fin 1) 𝕜) * k.val := rfl
    have Ez : (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k' * k).val (Fin.last n) (Fin.last n) = z := by rw [E, bm_one_mul_apply_last]
    have hz' : (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k' * k).val (Fin.last n) (Fin.last n) ≠ 0 := Ez ▸ hz
    have Es : sc (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k' * k).val = (k' * h).val * b.val := by
      rw [E, submatrix_blockDiag_mul, eS, Units.val_mul, Matrix.mul_assoc]
    refine ⟨fun i => ?_, ?_⟩
    · rw [trailingMinor_eq_det, det_lr _ hz' i.2.le, Ez, Es, lr_mul _ _ _ lb, det_mul, mul_comm (lr i.val (k' * h).val).det, trailingMinor_eq_det]
    · have : IsEmpty {a : Fin n // n ≤ a.val} := ⟨fun a => absurd a.1.2 (by have := a.2; omega)⟩
      rw [trailingMinor_eq_det, det_lr _ hz' le_rfl, Ez, det_isEmpty, mul_one]
end RamanujanSelberg.HarishChandraXiIntegrability.Lim
end
end
section
open MeasureTheory Matrix
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability.Lim
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def Fn (s : ℝ) (g : GLFin n 𝕜) : ℝ≥0∞ := ∏ i : Fin n, (‖mn i g‖ₑ ^ s)⁻¹
def LastRowWeight (s : ℝ) (g : GLFin (n + 1) 𝕜) : ℝ≥0∞ := ∏ b, (‖g.val (Fin.last n) b‖ₑ ^ s)⁻¹
theorem continuous_trailingMinor (i : ℕ) : Continuous (mn i : GLFin n 𝕜 → 𝕜) :=
  Continuous.matrix_det (Continuous.matrix_submatrix Units.continuous_val _ _)
theorem Fn_meas (s : ℝ) : Measurable (Fn s : GLFin n 𝕜 → ℝ≥0∞) :=
  Finset.measurable_fun_prod _ fun i _ => ((continuous_trailingMinor _).enorm.measurable.pow_const s).inv
theorem Wf_meas (s : ℝ) : Measurable (LastRowWeight s : GLFin (n + 1) 𝕜 → ℝ≥0∞) :=
  Finset.measurable_fun_prod _ fun b _ =>
    (Continuous.enorm (Continuous.matrix_elem Units.continuous_val _ _)).measurable.pow_const s |>.inv
theorem fac_ne {x : ℝ≥0∞} (hx : x ≠ ⊤) {s : ℝ} (hs : 0 < s) : (x ^ s)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg hs.le hx)
theorem z_ne {s : ℝ} (hs : 0 < s) {g : GLFin (n + 1) 𝕜} (h : LastRowWeight s g < ⊤) : g.val (Fin.last n) (Fin.last n) ≠ 0 := fun z => by
  refine h.ne ?_
  rw [LastRowWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (Fin.last n)), z, enorm_zero, ENNReal.zero_rpow_of_pos hs, ENNReal.inv_zero]
  exact ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun b _ => fac_ne enorm_ne_top hs)
theorem fac_le {s : ℝ} (hs : 0 < s) {y w x : 𝕜} (h : ‖y‖ ≤ ‖w‖) :
    (‖w * x‖ₑ ^ s)⁻¹ ≤ (‖x‖ₑ ^ s)⁻¹ * (‖y‖ₑ ^ s)⁻¹ := by
  have t : ∀ a : 𝕜, ‖a‖ₑ ^ s ≠ ⊤ := fun a => ENNReal.rpow_ne_top_of_nonneg hs.le enorm_ne_top
  rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.mul_inv (.inr (t _)) (.inl (t _)), mul_comm]
  gcongr
  exact enorm_le_iff_norm_le.2 h
theorem pt {s : ℝ} (hs : 0 < s) (k : GLFin (n + 1) 𝕜) {h : GLFin n 𝕜} {m : Fin n → 𝕜} (k' : GLFin n 𝕜)
    (h1 : ∀ i : Fin n, ‖k.val (Fin.last n) i.castSucc‖ ≤ ‖k.val (Fin.last n) (Fin.last n) * m i‖)
    (h2 : ∀ i : Fin n, mn i.val (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k' * k) = k.val (Fin.last n) (Fin.last n) * (m i * mn i.val (k' * h)))
    (h3 : mn n (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k' * k) = k.val (Fin.last n) (Fin.last n)) :
    Fn s (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k' * k) ≤ Fn s (k' * h) * LastRowWeight s k := by
  rw [Fn, Fn, LastRowWeight, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (f := fun b => (‖k.val (Fin.last n) b‖ₑ ^ s)⁻¹), ← mul_assoc]
  simp only [Fin.val_castSucc, Fin.val_last, h3]
  gcongr with i
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun i _ => ?_
  rw [h2, ← mul_assoc]
  exact fac_le hs (h1 i)
theorem step {s : ℝ} (hs : 0 < s) (hW : ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), LastRowWeight s k.1 ∂hm _ < ⊤) :
    ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), Fn s k.1 ∂hm _ ≤ (∫⁻ k : MaximalCompactGL 𝕜 n, Fn s k.1 ∂hm _) * ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), LastRowWeight s k.1 ∂hm _ := by
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 (n + 1))
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 (n + 1))
  have mW : Measurable fun k : MaximalCompactGL 𝕜 (n + 1) => LastRowWeight s k.1 := (Wf_meas s).comp measurable_subtype_coe
  have eK : ∀ k' : MaximalCompactGL 𝕜 n, ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), Fn s (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k'.1 * k.1) ∂hm _ =
      ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), Fn s k.1 ∂hm _ := fun k' =>
    lintegral_mul_left_eq_self (μ := hm (MaximalCompactGL 𝕜 (n + 1))) (fun k : MaximalCompactGL 𝕜 (n + 1) => Fn s k.1) ⟨LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k'.1, (LocalHarmonicAnalysis.Lr.L.emb_K k'.2).1⟩
  have mP : Measurable fun p : MaximalCompactGL 𝕜 n × MaximalCompactGL 𝕜 (n + 1) => Fn s (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 p.1.1 * p.2.1) :=
    (Fn_meas s).comp (Continuous.measurable (by
      have := LocalHarmonicAnalysis.Lr.L.emb_cont (𝕜 := 𝕜) (j := n) (l := 1)
      fun_prop))
  calc ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), Fn s k.1 ∂hm _
      = ∫⁻ _ : MaximalCompactGL 𝕜 n, ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), Fn s k.1 ∂hm _ ∂hm _ := by simp
    _ = ∫⁻ k' : MaximalCompactGL 𝕜 n, ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), Fn s (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k'.1 * k.1) ∂hm _ ∂hm _ :=
        lintegral_congr fun k' => (eK k').symm
    _ = ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), ∫⁻ k' : MaximalCompactGL 𝕜 n, Fn s (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k'.1 * k.1) ∂hm _ ∂hm _ :=
        lintegral_lintegral_swap mP.aemeasurable
    _ ≤ ∫⁻ k : MaximalCompactGL 𝕜 (n + 1), (∫⁻ k : MaximalCompactGL 𝕜 n, Fn s k.1 ∂hm _) * LastRowWeight s k.1 ∂hm _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_lt_top mW hW.ne] with k hk
        obtain ⟨h, hh, m, h1, h2⟩ := key k.1 k.2 (z_ne hs hk)
        calc ∫⁻ k' : MaximalCompactGL 𝕜 n, Fn s (LocalHarmonicAnalysis.Lr.L.emb (j := n) 1 k'.1 * k.1) ∂hm _
            ≤ ∫⁻ k' : MaximalCompactGL 𝕜 n, Fn s (k'.1 * h) * LastRowWeight s k.1 ∂hm _ :=
              lintegral_mono fun k' => pt hs k.1 k'.1 h1 (h2 k'.1).1 (h2 k'.1).2
          _ = (∫⁻ k' : MaximalCompactGL 𝕜 n, Fn s (k'.1 * h) ∂hm _) * LastRowWeight s k.1 :=
              lintegral_mul_const _ ((Fn_meas s).comp (measurable_subtype_coe.mul_const _))
          _ = _ := by
              rw [show (∫⁻ k' : MaximalCompactGL 𝕜 n, Fn s (k'.1 * h) ∂hm _) = ∫⁻ k : MaximalCompactGL 𝕜 n, Fn s k.1 ∂hm _ from
                lintegral_mul_right_eq_self (μ := hm (MaximalCompactGL 𝕜 n)) (fun k : MaximalCompactGL 𝕜 n => Fn s k.1) ⟨h, hh⟩]
    _ = _ := lintegral_const_mul _ mW
end RamanujanSelberg.HarishChandraXiIntegrability.Lim
end
end
section
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
theorem minorBoundOfSpherical_holds (𝕜 : Type) [RCLike 𝕜] : MinorBoundOfSpherical 𝕜 := by
  intro hS n s h0 hs
  have key : ∀ j : ℕ, ∫⁻ k : MaximalCompactGL 𝕜 j, (1 : ℝ≥0∞) ∂hm _ < ⊤ := fun j => by
    have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 j)
    simp
  rcases h0.eq_or_lt with rfl | hp
  · simpa using key n
  induction n with
  | zero => simpa using key 0
  | succ n ih => exact (Lim.step hp (hS n s h0 hs)).trans_lt (ENNReal.mul_lt_top ih (hS n s h0 hs))
end RamanujanSelberg.HarishChandraXiIntegrability
end
end
section
open MeasureTheory Matrix
open scoped ENNReal Nat
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability.XiExponentBound
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.B SymplecticTransfer AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev sb (i : ℕ) (M : Matrix (Fin n) (Fin n) 𝕜) : Matrix {a : Fin n // i ≤ a.val} {a : Fin n // i ≤ a.val} 𝕜 :=
  M.submatrix Subtype.val Subtype.val

theorem mn_blockTriangular_mul {b : GLFin n 𝕜} (hb : b.val.BlockTriangular id) (i : ℕ) (k : GLFin n 𝕜) :
    mn i (b * k) = (∏ q : Fin n with i ≤ q.val, b.val q q) * mn i k := by
  have e : sb i (b * k).val = sb i b.val * sb i k.val := by
    ext p q
    show (b * k).val p.1 q.1 = ∑ c : {a : Fin n // i ≤ a.val}, b.val p.1 c.1 * k.val c.1 q.1
    rw [Units.val_mul, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun a : Fin n => i ≤ a.val)]
    have z : ∑ x : {a : Fin n // ¬ i ≤ a.val}, b.val p.1 x.1 * k.val x.1 q.1 = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [tri_P hb i p.1 c.1 p.2 c.2, zero_mul]
    rw [z, add_zero]
  have t : (sb i b.val).BlockTriangular id :=
    fun p q hh => hb (show q.1 < p.1 from hh)
  rw [mn, show (b * k).val.submatrix _ _ = _ from e, det_mul, det_of_isUpperTriangular t, mn,
    Finset.prod_subtype (Finset.univ.filter fun q : Fin n => i ≤ q.val) (p := fun q => i ≤ q.val) (by simp)]
  rfl

theorem trailingMinor_mul_diagonalExp {H : Fin n → ℝ} {a : GLFin n 𝕜} (h : IsDiagonalExp H a) (i : ℕ) (k : GLFin n 𝕜) :
    mn i (k * a) = mn i k * ∏ q : Fin n with i ≤ q.val, ((Real.exp (H q) : ℝ) : 𝕜) := by
  have e : sb i (k * a).val = sb i k.val * diagonal fun p : {a : Fin n // i ≤ a.val} => ((Real.exp (H p.1) : ℝ) : 𝕜) := by
    ext p q
    show (k * a).val p.1 q.1 = _
    rw [Units.val_mul, h, mul_diagonal, mul_diagonal]; rfl
  rw [mn, show (k * a).val.submatrix _ _ = _ from e, det_mul, det_diagonal, mn,
    Finset.prod_subtype (Finset.univ.filter fun q : Fin n => i ≤ q.val) (p := fun q => i ≤ q.val) (by simp)]

theorem key {H : Fin n → ℝ} {a : GLFin n 𝕜} (h : IsDiagonalExp H a) (i : ℕ) (k : GLFin n 𝕜) :
    ∃ k' ∈ MaximalCompactGL 𝕜 n, ‖mn i k‖ * Real.exp (∑ q : Fin n with i ≤ q.val, H q) = RowExteriorNorm i (k * a) * ‖mn i k'‖ := by
  obtain ⟨b, k', h1, h2, e⟩ := iwasawa_decomposition₂ (k * a)
  refine ⟨k', h1, ?_⟩
  have E : mn i (k * a) = (∏ q : Fin n with i ≤ q.val, b.val q q) * mn i k' := by rw [e]; exact mn_blockTriangular_mul h2 i k'
  have := congrArg (fun x : 𝕜 => ‖x‖) ((trailingMinor_mul_diagonalExp h i k).symm.trans E)
  rw [norm_mul, norm_mul, norm_prod, norm_prod] at this
  simp only [RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)] at this
  rw [Real.exp_sum, this, RowExteriorNorm, e]
  simp only [dI_triangular_mul_compact h2 h1]

theorem row {k : GLFin n 𝕜} (hk : k ∈ MaximalCompactGL 𝕜 n) (c : Fin n) : ∑ j, ‖k.val c j‖ ^ 2 = 1 := by
  have := congrFun (congrFun (K_mul hk) c) c
  rw [mul_apply, one_apply_eq] at this
  simp only [conjTranspose_apply, RCLike.star_def, RCLike.mul_conj] at this
  exact_mod_cast this

theorem ent {k : GLFin n 𝕜} (hk : k ∈ MaximalCompactGL 𝕜 n) (c j : Fin n) : ‖k.val c j‖ ≤ 1 := by
  have h : ‖k.val c j‖ ^ 2 ≤ ∑ j, ‖k.val c j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖k.val c j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
  rw [row hk] at h
  nlinarith [norm_nonneg (k.val c j)]

theorem norm_trailingMinor_le_factorial {k : GLFin n 𝕜} (hk : k ∈ MaximalCompactGL 𝕜 n) (i : ℕ) : ‖mn i k‖ ≤ (n ! : ℝ) := by
  have h := det_le (A := sb i k.val)
    (abv := NormedField.toAbsoluteValue 𝕜) (x := 1) (fun p q => ent hk _ _)
  have c : (Fintype.card {a : Fin n // i ≤ a.val})! ≤ n ! :=
    Nat.factorial_le (by simpa using Fintype.card_subtype_le (fun a : Fin n => i ≤ a.val))
  calc ‖mn i k‖ = NormedField.toAbsoluteValue 𝕜 (sb i k.val).det := rfl
    _ ≤ ((Fintype.card {a : Fin n // i ≤ a.val})! : ℝ) := by simpa using h
    _ ≤ (n ! : ℝ) := by exact_mod_cast c

theorem mn0 {k : GLFin n 𝕜} (hk : k ∈ MaximalCompactGL 𝕜 n) : ‖mn 0 k‖ = 1 := by
  have e : mn 0 k = k.val.det :=
    det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (p := fun a : Fin n => 0 ≤ a.val) fun _ => Nat.zero_le _) k.val
  have := congrArg det (mem_unitaryMaximalCompact.1 hk)
  rw [det_mul, det_conjTranspose, det_one] at this
  have := congrArg (fun x : 𝕜 => ‖x‖) this
  simp only [norm_mul, norm_star, norm_one] at this
  rw [e]
  exact (mul_self_eq_one_iff.1 this).resolve_right (by linarith [norm_nonneg k.val.det])

theorem exp_le_dI_mul {m : ℕ} {H : Fin (m + 1) → ℝ} {a : GLFin (m + 1) 𝕜} (hH : Monotone H) (h : IsDiagonalExp H a)
    {k : GLFin (m + 1) 𝕜} (hk : k ∈ MaximalCompactGL 𝕜 (m + 1)) (c : Fin (m + 1)) : Real.exp (H 0) ≤ dI (k * a) c := by
  obtain ⟨b, k', h1, h2, e⟩ := iwasawa_decomposition₂ (k * a)
  rw [e, dI_triangular_mul_compact h2 h1]
  have eb : b = k * a * k'⁻¹ := by rw [e]; simp
  have ai : (a⁻¹).val = diagonal fun i => ((Real.exp (-H i) : ℝ) : 𝕜) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    rw [← RCLike.ofReal_mul, ← Real.exp_add]; simp
  have bi : (b⁻¹).val = k'.val * (diagonal fun i => ((Real.exp (-H i) : ℝ) : 𝕜)) * k.valᴴ := by
    rw [eb, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc, Units.val_mul, Units.val_mul, ai, K_inv hk]
  have d := (tri_inv h2).2 c
  rw [bi, mul_apply] at d
  simp only [mul_diagonal, conjTranspose_apply, RCLike.star_def] at d
  have b0 := norm_pos_iff.2 (tri_ne h2 c)
  have u : ‖(b.val c c)⁻¹‖ ≤ Real.exp (-H 0) := by
    rw [← d]
    refine (norm_sum_le _ _).trans ?_
    have t (q) : ‖k'.val c q * ((Real.exp (-H q) : ℝ) : 𝕜) * (starRingEnd 𝕜) (k.val c q)‖ ≤
        Real.exp (-H 0) * ((‖k'.val c q‖ ^ 2 + ‖k.val c q‖ ^ 2) / 2) := by
      rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
      have x : Real.exp (-H q) ≤ Real.exp (-H 0) := Real.exp_le_exp.2 (neg_le_neg (hH (Fin.zero_le q)))
      have y : ‖k'.val c q‖ * ‖k.val c q‖ ≤ (‖k'.val c q‖ ^ 2 + ‖k.val c q‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖k'.val c q‖ - ‖k.val c q‖)]
      calc _ = Real.exp (-H q) * (‖k'.val c q‖ * ‖k.val c q‖) := by ring
        _ ≤ _ := mul_le_mul x y (by positivity) (Real.exp_pos _).le
    refine (Finset.sum_le_sum fun q _ => t q).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, row h1, row hk]
    norm_num
  rw [norm_inv, Real.exp_neg, inv_le_inv₀ b0 (Real.exp_pos _)] at u
  exact u

end RamanujanSelberg.HarishChandraXiIntegrability.XiExponentBound
end
end
section
open Set Filter Topology Matrix
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability
namespace BigCellCoordinates
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
abbrev E (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := Fin n → Fin n → 𝕜
def pr (i j : Fin n) : E 𝕜 n →L[𝕜] 𝕜 :=
  (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n => 𝕜) j).comp
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n => Fin n → 𝕜) i)
def cu (i j : Fin n) : E 𝕜 n →L[𝕜] 𝕜 := if i < j then pr i j else 0
def cl (i j : Fin n) : E 𝕜 n →L[𝕜] 𝕜 := if i < j then 0 else pr i j
def up (A : E 𝕜 n) : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j => cu i j A
def lo (A : E 𝕜 n) : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j => cl i j A
def F (A : E 𝕜 n) : E 𝕜 n := fun i j =>
  (1 : Matrix (Fin n) (Fin n) 𝕜) i j + (pr i j A + ∑ k, cu i k A * cl k j A)
theorem cu_add_cl_eq_pr (i j : Fin n) (A : E 𝕜 n) : cu i j A + cl i j A = pr i j A := by
  unfold cu cl; split_ifs <;> simp
theorem F_eq (A : E 𝕜 n) : Matrix.of (F A) = (1 + up A) * (1 + lo A) := by
  have h : (1 + up A) * (1 + lo A) = 1 + lo A + up A + up A * lo A := by noncomm_ring
  rw [h]
  ext i j
  simp only [Matrix.add_apply, F, Matrix.mul_apply, up, lo, Matrix.of_apply]
  rw [← cu_add_cl_eq_pr i j A]; ring
theorem F_zero : Matrix.of (F (0 : E 𝕜 n)) = 1 := by
  ext i j; simp [F]
theorem F_deriv : HasStrictFDerivAt (F : E 𝕜 n → E 𝕜 n) (ContinuousLinearMap.id 𝕜 (E 𝕜 n)) 0 := by
  rw [hasStrictFDerivAt_pi']
  intro i
  rw [hasStrictFDerivAt_pi']
  intro j
  have h : ∀ k, HasStrictFDerivAt (fun A : E 𝕜 n => cu i k A * cl k j A) (0 : E 𝕜 n →L[𝕜] 𝕜) 0 := fun k => by
    have h1 := (cu (𝕜 := 𝕜) i k).hasStrictFDerivAt (x := (0 : E 𝕜 n))
    have h2 := (cl (𝕜 := 𝕜) k j).hasStrictFDerivAt (x := (0 : E 𝕜 n))
    refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun A => ?_)
    simp
  have h0 := (pr (𝕜 := 𝕜) i j).hasStrictFDerivAt (x := (0 : E 𝕜 n))
  have h2 := h0.add
    (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun k _ => h k)
  have h3 := h2.const_add ((1 : Matrix (Fin n) (Fin n) 𝕜) i j)
  have h4 : HasStrictFDerivAt (fun A : E 𝕜 n => F A i j) (pr i j + ∑ _k : Fin n, (0 : E 𝕜 n →L[𝕜] 𝕜)) 0 := h3
  refine h4.congr_fderiv (ContinuousLinearMap.ext fun A => ?_)
  simp [pr]
theorem one_le (i j : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) 𝕜) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp
theorem norm_cu_le_one {A : E 𝕜 n} (h : ∀ i j, ‖A i j‖ ≤ 1) (i j : Fin n) : ‖cu i j A‖ ≤ 1 := by
  unfold cu; split_ifs
  · exact h i j
  · simp
theorem cl_le {A : E 𝕜 n} (h : ∀ i j, ‖A i j‖ ≤ 1) (i j : Fin n) : ‖cl i j A‖ ≤ 1 := by
  unfold cl; split_ifs
  · simp
  · exact h i j
def cv (x : GLFin n 𝕜) : E 𝕜 n := x.val
theorem continuous_cv : Continuous (cv : GLFin n 𝕜 → E 𝕜 n) :=
  (Units.continuous_val : Continuous (Units.val : GLFin n 𝕜 → Matrix (Fin n) (Fin n) 𝕜))
def BoundedBigCell (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Set (GLFin n 𝕜) := {x | ∃ u b : GLFin n 𝕜, x = u * b ∧ IsUpperUnitriangular₉ u ∧
  (∀ i j, i < j → b.val i j = 0) ∧ ∀ i j, ‖u.val i j‖ ≤ 2 ∧ ‖b.val i j‖ ≤ 2 ∧ ‖(b⁻¹).val i j‖ ≤ 2}
theorem nh : BoundedBigCell 𝕜 n ∈ 𝓝 (1 : GLFin n 𝕜) := by
  have hP : {g : GLFin n 𝕜 | ∀ i j, ‖(g⁻¹).val i j‖ < 2} ∈ 𝓝 (1 : GLFin n 𝕜) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have c : Continuous fun g : GLFin n 𝕜 => ‖(g⁻¹).val i j‖ :=
      ((Units.continuous_val.comp (continuous_inv (G := GLFin n 𝕜))).matrix_elem i j).norm
    refine (c.tendsto 1).eventually_lt_const ?_
    simpa using lt_of_le_of_lt (one_le (𝕜 := 𝕜) i j) one_lt_two
  rw [LocalHarmonicAnalysis.NumberFieldFlath.val_emb.isInducing.nhds_eq_comap] at hP
  obtain ⟨O, hO, hOP⟩ := Filter.mem_comap.1 hP
  have hc : Continuous (fun A : E 𝕜 n => (1 + lo A : Matrix (Fin n) (Fin n) 𝕜)) :=
    continuous_const.add (continuous_matrix fun i j => (cl i j).continuous)
  have h0 : (1 + lo (0 : E 𝕜 n) : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    ext i j; simp [lo]
  have hW : {A : E 𝕜 n | (1 + lo A : Matrix (Fin n) (Fin n) 𝕜) ∈ O ∧ ∀ i j, ‖A i j‖ ≤ 1} ∈ 𝓝 (0 : E 𝕜 n) := by
    refine inter_mem (hc.continuousAt.preimage_mem_nhds (by rw [h0]; exact hO)) ?_
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have c : Continuous fun A : E 𝕜 n => ‖pr i j A‖ := (pr i j).continuous.norm
    refine ((c.tendsto 0).eventually_lt_const (u := 1) (by simp)).mono fun A h => h.le
  have hI := image_mem_map (m := F) hW
  rw [F_deriv.map_nhds_eq_of_surj (by simp)] at hI
  have e1 : cv (1 : GLFin n 𝕜) = F 0 := (F_zero (𝕜 := 𝕜) (n := n)).symm
  have hV := continuous_cv.continuousAt.preimage_mem_nhds (x := (1 : GLFin n 𝕜)) (by rw [e1]; exact hI)
  refine mem_of_superset hV ?_
  rintro x ⟨A, ⟨h1, h2⟩, e⟩
  have e' : x.val = (1 + up A) * (1 + lo A) := (congrArg Matrix.of e).symm.trans (F_eq A)
  have hz : ∀ i j : Fin n, j < i → (1 + up A) i j = 0 := fun i j h => by
    simp [up, cu, h.ne', h.not_gt]
  have hd1 : ∀ i : Fin n, (1 + up A) i i = 1 := fun i => by simp [up, cu]
  have hu : (1 + up A).det = 1 := by
    rw [Matrix.det_of_upperTriangular (fun i j h => hz i j h)]; simp [hd1]
  have hd := (isUnit_iff_isUnit_det _).1 x.isUnit
  rw [e', det_mul, hu, one_mul] at hd
  let u : GLFin n 𝕜 := GeneralLinearGroup.mkOfDetNeZero (1 + up A) (by rw [hu]; exact one_ne_zero)
  let b : GLFin n 𝕜 := GeneralLinearGroup.mkOfDetNeZero (1 + lo A) hd.ne_zero
  have bO : b.val ∈ O := h1
  refine ⟨u, b, Units.ext e', ⟨fun i j h => hz i j h, hd1⟩, fun i j h => ?_, fun i j => ⟨?_, ?_, (hOP bO i j).le⟩⟩
  · show (1 + lo A) i j = 0
    simp [lo, cl, h.ne, h]
  · show ‖(1 + up A) i j‖ ≤ 2
    refine (norm_add_le _ _).trans ?_
    linarith [one_le (𝕜 := 𝕜) i j, norm_cu_le_one h2 i j, show ‖up A i j‖ = ‖cu i j A‖ from rfl]
  · show ‖(1 + lo A) i j‖ ≤ 2
    refine (norm_add_le _ _).trans ?_
    linarith [one_le (𝕜 := 𝕜) i j, cl_le h2 i j, show ‖lo A i j‖ = ‖cl i j A‖ from rfl]
end BigCellCoordinates
theorem cov (𝕜 : Type) [RCLike 𝕜] : Cov 𝕜 := by
  intro n U hU
  have hn : ∀ g ∈ U, {x | g⁻¹ * x ∈ BigCellCoordinates.BoundedBigCell 𝕜 n} ∈ 𝓝 g := fun g _ =>
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using BigCellCoordinates.nh)
  obtain ⟨t, -, hc⟩ := hU.elim_nhds_subcover _ hn
  refine ⟨t, 2, fun x hx => ?_⟩
  obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.1 (hc hx)
  obtain ⟨u, b, e, h1, h2, h3⟩ := hxg
  exact ⟨g, hg, u, b, by rw [mul_assoc, ← e]; simp, h1, h2, h3⟩
end RamanujanSelberg.HarishChandraXiIntegrability
end
end
section
open Matrix
noncomputable section
namespace RamanujanSelberg.HarishChandraXiIntegrability.Lil
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜]
def Lam (x : 𝕜) : Prop := ∃ a b : ℤ, x = (a : 𝕜) + (b : 𝕜) * RCLike.I
theorem lam_near (t : 𝕜) : ∃ l : 𝕜, Lam l ∧ ‖l - t‖ ≤ 2 := by
  refine ⟨(round (RCLike.re t) : 𝕜) + (round (RCLike.im t) : 𝕜) * RCLike.I, ⟨_, _, rfl⟩, ?_⟩
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  have e : (round (RCLike.re t) : 𝕜) + (round (RCLike.im t) : 𝕜) * RCLike.I - t =
      (((round (RCLike.re t) : ℝ) - RCLike.re t : ℝ) : 𝕜) +
        (((round (RCLike.im t) : ℝ) - RCLike.im t : ℝ) : 𝕜) * RCLike.I := by
    have := RCLike.re_add_im t
    push_cast
    linear_combination this
  rw [e]
  have a1 : |(round (RCLike.re t) : ℝ) - RCLike.re t| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round _
  have a2 : |(round (RCLike.im t) : ℝ) - RCLike.im t| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
  have := mul_le_mul a2 hI (norm_nonneg _) (by norm_num)
  linarith
theorem lam_count (r : ℝ) (hr : 0 ≤ r) : ∃ T : Finset 𝕜, (T.card : ℝ) ≤ (2 * r + 1) ^ dk 𝕜 ∧
    ∀ x : 𝕜, Lam x → ‖x‖ ≤ r → x ∈ T := by
  classical
  have hN0 : 0 ≤ ⌊r⌋ := Int.floor_nonneg.2 hr
  have hN : 2 * (⌊r⌋ : ℝ) + 1 ≤ 2 * r + 1 := by linarith [Int.floor_le r]
  have hN1 : (0 : ℝ) ≤ 2 * (⌊r⌋ : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (⌊r⌋ : ℝ) := by exact_mod_cast hN0
    linarith
  have hcard : ((Finset.Icc (-⌊r⌋) ⌊r⌋).card : ℝ) = 2 * (⌊r⌋ : ℝ) + 1 := by
    rw [Int.card_Icc]
    have : ((⌊r⌋ + 1 - -⌊r⌋).toNat : ℤ) = 2 * ⌊r⌋ + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [← Int.cast_natCast (R := ℝ), this]
    push_cast
    ring
  have hmem : ∀ a : ℤ, |(a : ℝ)| ≤ r → a ∈ Finset.Icc (-⌊r⌋) ⌊r⌋ := by
    intro a h
    have h' := abs_le.1 h
    have b1 : a ≤ ⌊r⌋ := Int.le_floor.2 h'.2
    have b2 : -a ≤ ⌊r⌋ := Int.le_floor.2 (by push_cast; linarith [h'.1])
    exact Finset.mem_Icc.2 ⟨by omega, b1⟩
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
  · have d : dk 𝕜 = 1 := by
      rw [dk, (RCLike.realLinearIsometryEquiv h).toLinearEquiv.finrank_eq]; simp
    refine ⟨(Finset.Icc (-⌊r⌋) ⌊r⌋).image (fun a : ℤ => (a : 𝕜)), ?_, ?_⟩
    · rw [d, pow_one]
      calc _ ≤ ((Finset.Icc (-⌊r⌋) ⌊r⌋).card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ ≤ _ := by rw [hcard]; exact hN
    · rintro x ⟨a, b, rfl⟩ hx
      simp only [h, mul_zero, add_zero] at hx ⊢
      refine Finset.mem_image_of_mem _ (hmem a ?_)
      rw [← RCLike.ofReal_intCast, RCLike.norm_ofReal] at hx
      exact hx
  · have d : dk 𝕜 = 2 := by
      rw [dk, (RCLike.complexLinearIsometryEquiv h).toLinearEquiv.finrank_eq]
      exact Complex.finrank_real_complex
    refine ⟨(Finset.Icc (-⌊r⌋) ⌊r⌋ ×ˢ Finset.Icc (-⌊r⌋) ⌊r⌋).image
      (fun p : ℤ × ℤ => (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I), ?_, ?_⟩
    · rw [d]
      calc _ ≤ ((Finset.Icc (-⌊r⌋) ⌊r⌋ ×ˢ Finset.Icc (-⌊r⌋) ⌊r⌋).card : ℝ) := by
            exact_mod_cast Finset.card_image_le
        _ = (2 * (⌊r⌋ : ℝ) + 1) ^ 2 := by rw [Finset.card_product]; push_cast; rw [hcard]; ring
        _ ≤ _ := pow_le_pow_left₀ hN1 hN 2
    · rintro x ⟨a, b, rfl⟩ hx
      have e1 : RCLike.re ((a : 𝕜) + (b : 𝕜) * RCLike.I) = a := by simp
      have e2 : RCLike.im ((a : 𝕜) + (b : 𝕜) * RCLike.I) = b := by simp [h]
      refine Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨hmem a ?_, hmem b ?_⟩, rfl⟩
      · rw [← e1]; exact (RCLike.abs_re_le_norm _).trans hx
      · rw [← e2]; exact (RCLike.abs_im_le_norm _).trans hx
variable {n : ℕ}
theorem exists_m_aux (u : Matrix (Fin n) (Fin n) 𝕜) (hu : u.BlockTriangular id) (hd : ∀ a, u a a = 1)
    (d : ℕ) (hdn : d ≤ n) : ∃ m : Matrix (Fin n) (Fin n) 𝕜, m.BlockTriangular id ∧ (∀ a, m a a = 1) ∧
      (∀ i j, ‖m i j‖ ≤ 2) ∧ ∀ i j : Fin n, n - d ≤ i.val → i < j → Lam ((u * m) i j) := by
  classical
  induction d with
  | zero =>
    refine ⟨1, Matrix.blockTriangular_one, fun a => by simp, fun i j => ?_, fun i j h => ?_⟩
    · by_cases e : i = j
      · subst e; simp
      · simp [Matrix.one_apply_ne e]
    · have := i.2; omega
  | succ d ih =>
    obtain ⟨m, m1, m2, m3, m4⟩ := ih (by omega)
    let kk : Fin n := ⟨n - (d + 1), by omega⟩
    let S : Fin n → 𝕜 := fun j => ∑ l, if kk < l then u kk l * m l j else 0
    have hc : ∀ j, ∃ e : 𝕜, Lam (e + S j) ∧ ‖e‖ ≤ 2 := fun j => by
      obtain ⟨l, h1, h2⟩ := lam_near (S j)
      exact ⟨l - S j, by simpa using h1, h2⟩
    choose e e1 e2 using hc
    let m' : Matrix (Fin n) (Fin n) 𝕜 := fun i j => if i = kk ∧ kk < j then e j else m i j
    refine ⟨m', fun i j h => ?_, fun a => ?_,
      fun i j => ?_, fun i j hi hij => ?_⟩
    · have h' : j < i := h
      have : ¬ (i = kk ∧ kk < j) := fun c => by
        have := c.2; rw [← c.1] at this; exact absurd h' (not_lt.2 this.le)
      simp only [m', this, if_false]; exact m1 h
    · have : ¬ (a = kk ∧ kk < a) := fun c => by
        have := c.2; rw [← c.1] at this; exact lt_irrefl _ this
      simp only [m', this, if_false]; exact m2 a
    · dsimp only [m']; split_ifs
      · exact e2 j
      · exact m3 i j
    · by_cases hik : i = kk
      · subst hik
        have : (u * m') kk j = e j + S j := by
          have key : ∀ l, u kk l * (if l = kk ∧ kk < j then e j else m l j) =
              (if l = kk then e j else 0) + (if kk < l then u kk l * m l j else 0) := by
            intro l
            rcases lt_trichotomy l kk with c | c | c
            · have z : u kk l = 0 := hu c
              simp [z, c.ne, not_lt.2 c.le]
            · subst c; simp [hij, hd]
            · simp [c, c.ne']
          refine Matrix.mul_apply.trans ((Finset.sum_congr rfl fun l _ => key l).trans ?_)
          rw [Finset.sum_add_distrib]
          simp [S]
        rw [this]; exact e1 j
      · have hlt : kk < i := by
          refine lt_of_le_of_ne ?_ (Ne.symm hik)
          exact Fin.le_def.2 (by simpa [kk] using hi)
        have : (u * m') i j = (u * m) i j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases c : l = kk
          · subst c
            have z : u i kk = 0 := hu hlt
            simp [z]
          · simp [m', c]
        rw [this]
        exact m4 i j (by have : (kk : ℕ) < i := hlt
                         simp only [kk] at this; omega) hij
theorem exists_m (u : Matrix (Fin n) (Fin n) 𝕜) (hu : u.BlockTriangular id) (hd : ∀ a, u a a = 1) :
    ∃ m : Matrix (Fin n) (Fin n) 𝕜, m.BlockTriangular id ∧ (∀ a, m a a = 1) ∧
      (∀ i j, ‖m i j‖ ≤ 2) ∧ ∀ i j : Fin n, i < j → Lam ((u * m) i j) := by
  obtain ⟨m, a, b, c, e⟩ := exists_m_aux u hu hd n le_rfl
  exact ⟨m, a, b, c, fun i j => e i j (by omega)⟩
end RamanujanSelberg.HarishChandraXiIntegrability.Lil
end
end
section
namespace RamanujanSelberg.CoefficientDecayFromExponents

theorem spec : Spec := by
  intro W _ _ _ ι _ _ P r h0 hadd hr hev H x
  exact CommutingFamilyGrowth.spec_aux W ι P r h0 hadd hr hev H x

end RamanujanSelberg.CoefficientDecayFromExponents

end

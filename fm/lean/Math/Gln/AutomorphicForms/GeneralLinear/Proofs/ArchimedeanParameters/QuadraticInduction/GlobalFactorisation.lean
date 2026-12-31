import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.GammaFactorComparison
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.TwistInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.ParameterGodementJacquet GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter

theorem ER_map_add (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry) (x s : ℂ) : GaussianGammaProductRight 𝕜 (L.map (· + (0, x))) s = GaussianGammaProductRight 𝕜 L (s + x) := by
  simp only [GaussianGammaProductRight, Multiset.map_map, Function.comp, Prod.fst_add, Prod.snd_add, add_zero]
  congr 2; funext y; rw [show s + (y.2 + x) = s + x + y.2 by ring]
theorem EL_map_add (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry) (x s : ℂ) : GaussianGammaProductLeft 𝕜 (L.map (· + (0, x))) s = GaussianGammaProductLeft 𝕜 L (s + x) := by
  simp only [GaussianGammaProductLeft, Multiset.map_map, Function.comp, Prod.fst_add, Prod.snd_add, add_zero]
  congr 2; funext y; rw [show s + (y.2 + x) = s + x + y.2 by ring]

def ShiftedParameterMultiset {ι : Type} [Fintype ι] {r : ℕ} (x : Fin r → ℝ) (L : Fin r → ι → List CharacterEntry) : Multiset CharacterEntry :=
  ∑ τ, ∑ j, (L j τ : Multiset CharacterEntry).map (· + (0, (x j : ℂ)))

theorem multiset_map_finset_sum₂₇ {α β ι : Type} (f : α → β) (t : Finset ι) (g : ι → Multiset α) : (∑ i ∈ t, g i).map f = ∑ i ∈ t, (g i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ _

section
variable {ι : Type} [Fintype ι] {r : ℕ} (x : Fin r → ℝ) (L : Fin r → ι → List CharacterEntry)

theorem parameters_map_add_one_zero : ShiftedParameterMultiset x (fun j τ => (L j τ).map fun y => y + (1, 0)) = (ShiftedParameterMultiset x L).map (· + (1, 0)) := by
  simp only [ShiftedParameterMultiset, multiset_map_finset_sum₂₇, ← Multiset.map_coe, Multiset.map_map, Function.comp, add_right_comm]

theorem map_snd_shiftedParams : (ShiftedParameterMultiset x L).map Prod.snd = ∑ τ, ∑ j, (L j τ : Multiset CharacterEntry).map (fun y => y.2 + (x j : ℂ)) := by
  simp only [ShiftedParameterMultiset, multiset_map_finset_sum₂₇, Multiset.map_map, Function.comp, Prod.snd_add]

theorem ER_RR_eq_prod (s : ℂ) : GaussianGammaProductRight ℝ (ShiftedParameterMultiset x L) s = ∏ j, ∏ τ, GaussianGammaProductRight ℝ (L j τ) (s + x j) := by
  simp only [ShiftedParameterMultiset, ER_sum_eq_prod₃, ER_map_add]; exact Finset.prod_comm
theorem EL_RR_eq_prod (s : ℂ) : GaussianGammaProductLeft ℝ (ShiftedParameterMultiset x L) s = ∏ j, ∏ τ, GaussianGammaProductLeft ℝ (L j τ) (s + x j) := by
  simp only [ShiftedParameterMultiset, EL_sum_eq_prod₂, EL_map_add]; exact Finset.prod_comm

theorem comb (H H' : Fin r → ℂ → ℂ) (c b : Fin r → ℂ) (hc : ∀ i, c i ≠ 0)
    (fe : ∀ i s, H i s * ∏ τ, GaussianGammaProductRight ℝ (L i τ) s = c i * exp (b i * s) * H' i (1 - s) * ∏ τ, GaussianGammaProductLeft ℝ (L i τ) s) :
    ∃ C B : ℂ, C ≠ 0 ∧ ∀ s, (∏ i, H i (s + x i)) * GaussianGammaProductRight ℝ (ShiftedParameterMultiset x L) s = C * exp (B * s) * (∏ i, H' i ((1 - s) + ((-x i : ℝ) : ℂ))) * GaussianGammaProductLeft ℝ (ShiftedParameterMultiset x L) s := by
  refine ⟨∏ i, c i * exp (b i * x i), ∑ i, b i, Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (hc i) (exp_ne_zero _), fun s => ?_⟩
  rw [ER_RR_eq_prod, EL_RR_eq_prod, Finset.sum_mul, exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fe i, mul_add, exp_add, show (1 : ℂ) - (s + x i) = 1 - s + ((-x i : ℝ) : ℂ) by push_cast; ring]
  ring
end

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem glob (hcL : WhittakerExponentBound.St_cL) (hcIv : WhittakerExponentBound.St_cIv) (hup : NumberFieldPlaces.St_up) (T : Finset (Pl F)) (T' : Finset (Pl K)) (hOver : Over T T') (b : Sys K) {r : ℕ} (x : Fin r → ℝ)
    (a : Fin r → Sys F) (ha : ∀ v ∉ T, ind K b v = ∑ i, (a i v).map fun z : ℂ => z * (q v ^ (-x i) : ℝ)) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (HK HK' : ℂ → ℂ) (dK : Differentiable ℂ HK) (dK' : Differentiable ℂ HK')
    (EK : IsEuler T' (fun v => eulerFactorPolynomial ((b v).map (· * DeepCharacters.dc χ v))) HK) (EK' : IsEuler T' (fun v => eulerFactorPolynomial ((b v).map fun z => (z * DeepCharacters.dc χ v)⁻¹)) HK')
    (H H' : Fin r → ℂ → ℂ) (d : ∀ i, Differentiable ℂ (H i)) (d' : ∀ i, Differentiable ℂ (H' i))
    (E : ∀ i, IsEuler T (fun v => eulerFactorPolynomial ((a i v).map (· * DeepCharacters.dc χ v))) (H i)) (E' : ∀ i, IsEuler T (fun v => eulerFactorPolynomial ((a i v).map fun z => (z * DeepCharacters.dc χ v)⁻¹)) (H' i)) :
    (HK = fun s => ∏ i, H i (s + x i)) ∧ HK' = fun s => ∏ i, H' i (s + ((-x i : ℝ) : ℂ)) := by
  have hx : ∀ i, |x i| ≤ ∑ i, |x i| := fun i => Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have inv_map : ∀ (l : Multiset ℂ) (δ X : ℂ), eulerFactorPolynomial (l.map fun z => (z * δ)⁻¹) X = eulerFactorPolynomial (l.map (·⁻¹)) (δ⁻¹ * X) := fun l δ X => by
    rw [← eul_map, Multiset.map_map]; simp only [Function.comp, mul_inv]
  constructor
  · refine id_right dK (Differentiable.fun_finsetProd fun i _ => (d i).comp (differentiable_id.add (differentiable_const _))) (2 + ∑ i, |x i|) fun s hs => ?_
    have PK : LR T' b (characterBaseChange K (DeepCharacters.dc χ : Pl F → ℂ)) s (HK s) := by
      unfold LR
      refine (EK s (by have := Finset.sum_nonneg (s := Finset.univ) fun i _ => abs_nonneg (x i); linarith)).congr_fun ?_ |> fun h => h
      intro u; rw [← dirichletCharacter_eq_restriction hup, ← eul_map]
    have h1 : LR T (ind K b) (DeepCharacters.dc χ) s (HK s) := hcL F K T T' b _ s _ hOver PK
    have h2 : LR T (ind K b) (DeepCharacters.dc χ) s (∏ i, H i (s + x i)) :=
      prodE T a x (ind K b) (DeepCharacters.dc χ) (fun i v => eulerFactorPolynomial ((a i v).map (· * DeepCharacters.dc χ v))) H ha (fun i v _ X => eul_map _ _ _) E s fun i => ?_
    · exact h1.unique h2
    have := hx i; have := neg_abs_le (x i)
    simp only [add_re, ofReal_re]; linarith
  · refine id_right dK' (Differentiable.fun_finsetProd fun i _ => (d' i).comp (differentiable_id.add (differentiable_const _))) (2 + ∑ i, |x i|) fun s hs => ?_
    have PK : LR T' (iv b) (characterBaseChange K (fun v : Pl F => (DeepCharacters.dc χ v)⁻¹)) s (HK' s) := by
      unfold LR
      refine (EK' s (by have := Finset.sum_nonneg (s := Finset.univ) fun i _ => abs_nonneg (x i); linarith)).congr_fun ?_ |> fun h => h
      intro u
      simp only []
      rw [inv_map, dirichletCharacter_eq_restriction (F := F) hup]; simp only [iv, characterBaseChange, inv_pow]
    have h1 : LR T (ind K (iv b)) (fun v : Pl F => (DeepCharacters.dc χ v)⁻¹) s (HK' s) := hcL F K T T' (iv b) _ s _ hOver PK
    rw [← hcIv F K b] at h1
    have h2 : LR T (iv (ind K b)) (fun v : Pl F => (DeepCharacters.dc χ v)⁻¹) s (∏ i, H' i (s + ((-x i : ℝ) : ℂ))) :=
      prodE T (fun i => iv (a i)) (fun i => -x i) (iv (ind K b)) (fun v : Pl F => (DeepCharacters.dc χ v)⁻¹) (fun i v => eulerFactorPolynomial ((a i v).map fun z => (z * DeepCharacters.dc χ v)⁻¹)) H'
        (fun v hv => ?_) (fun i v _ X => inv_map _ _ _) E' s fun i => ?_
    · exact h1.unique h2
    · have h0 : (0 : ℝ) < q v := by linarith [GeneralLinearForms.Proofs₂.CharacterQuadraticExtension.q2 v]
      simp only [iv]
      rw [ha v hv, multiset_map_finset_sum₂₇]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Multiset.map_map, Function.comp, mul_inv]
      congr 1; funext z
      rw [Real.rpow_neg h0.le (-x i)]; push_cast; rfl
    · have := hx i; have := le_abs_self (x i)
      simp only [add_re, ofReal_re]; linarith

end GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum

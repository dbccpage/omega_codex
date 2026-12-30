import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.ParameterAtInfinity
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuadraticCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

theorem euler_factor_singleton (z X : ℂ) : eulerFactorPolynomial {z} X = 1 - z * X := by simp [eulerFactorPolynomial]
theorem euler_factor_pair (z z' X : ℂ) : eulerFactorPolynomial {z, z'} X = (1 - z * X) * (1 - z' * X) := by simp [eulerFactorPolynomial]

theorem norm_dirichletCharacter_inv_le_one {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ZMod N) : ‖χ x‖ ≤ 1 ∧ ‖(χ x)⁻¹‖ ≤ 1 := by
  refine ⟨DirichletCharacter.norm_le_one χ x, ?_⟩
  by_cases h : IsUnit x
  · obtain ⟨u, rfl⟩ := h
    rw [norm_inv, χ.unit_norm_eq_one u, inv_one]
  · rw [χ.map_nonunit h]; simp

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem dirichletCharacter_eq_restriction (hup : NumberFieldPlaces.St_up) {N : ℕ} (χ : DirichletCharacter ℂ N) (w : Pl K) : DeepCharacters.dc χ w = characterBaseChange K (DeepCharacters.dc χ : Pl F → ℂ) w := by
  have h := ((hup F K).2.2 w).2
  have h' : Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 F)).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 F) := by
    unfold q at h; exact_mod_cast h
  rw [characterBaseChange, DeepCharacters.dc, DeepCharacters.dc, h', Nat.cast_pow, map_pow]

theorem split (hcL : WhittakerExponentBound.St_cL) (T : Finset (Pl F)) (T' : Finset (Pl K)) (hOver : Over T T') (κ : Pl F → ℂ)
    (hind : ∀ v ∉ T, WhittakerExponentBound.ind K (SatakeSystemBackground.one : Sys K) v = {1, κ v}) (ε : Pl F → ℂ) (s LK L1 Lη : ℂ)
    (hK : HasProd (fun w : {w : Pl K // w ∉ T'} => (1 - characterBaseChange K ε w.1 * qs w.1 s)⁻¹) LK)
    (h1 : HasProd (fun v : {v : Pl F // v ∉ T} => (1 - ε v.1 * qs v.1 s)⁻¹) L1)
    (hη : HasProd (fun v : {v : Pl F // v ∉ T} => (1 - κ v.1 * ε v.1 * qs v.1 s)⁻¹) Lη) : LK = L1 * Lη := by
  have a : GammaMultiplicativity.LR T' (SatakeSystemBackground.one : Sys K) (characterBaseChange K ε) s LK := by
    unfold GammaMultiplicativity.LR
    have : (fun u : {u : Pl K // u ∉ T'} => (eulerFactorPolynomial ((SatakeSystemBackground.one : Sys K) u.1) (characterBaseChange K ε u.1 * qs u.1 s))⁻¹) =
        fun w : {w : Pl K // w ∉ T'} => (1 - characterBaseChange K ε w.1 * qs w.1 s)⁻¹ := funext fun u => by rw [SatakeSystemBackground.one, euler_factor_singleton, one_mul]
    rw [this]; exact hK
  have b := hcL F K T T' SatakeSystemBackground.one ε s LK hOver a
  unfold GammaMultiplicativity.LR at b
  have : (fun u : {u : Pl F // u ∉ T} => (eulerFactorPolynomial (WhittakerExponentBound.ind K (SatakeSystemBackground.one : Sys K) u.1) (ε u.1 * qs u.1 s))⁻¹) =
      fun v : {v : Pl F // v ∉ T} => (1 - ε v.1 * qs v.1 s)⁻¹ * (1 - κ v.1 * ε v.1 * qs v.1 s)⁻¹ := funext fun u => by
    rw [hind u.1 u.2, euler_factor_pair, one_mul, mul_inv, mul_assoc]
  rw [this] at b
  exact b.unique (h1.mul hη)

theorem card_eq [IsTotallyComplex K] (h : Module.finrank F K = 2) : Fintype.card (InfinitePlace K) = Fintype.card (F →+* ℂ) := by
  have h1 : Fintype.card (F →+* ℂ) = Module.finrank ℚ F := NumberField.Embeddings.card F ℂ
  have h2 := IsTotallyComplex.finrank K
  have h3 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h4 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h5 := Module.finrank_mul_finrank ℚ F K
  rw [h] at h5
  omega

theorem no_iso [IsTotallyReal F] (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℂ) : False := by
  have hr : (InfinitePlace.mk τ).IsReal := IsTotallyReal.isReal _
  let r := InfinitePlace.Completion.ringEquivRealOfIsReal hr
  have : (r (e.symm I)) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, I_sq, map_neg, map_one, map_neg, map_one]
  nlinarith [sq_nonneg (r (e.symm I))]

theorem sign_character_det_neg_one {n : ℕ} (hn : n = 1) : ArchimedeanWhittaker.ch ((1, 0) : CharacterEntry) (dt (-1 : GL (Fin n) ℝ)) = -1 := by
  subst hn
  have : (dt (-1 : GL (Fin 1) ℝ)).val = -1 := by
    show ((-1 : GL (Fin 1) ℝ).val).det = -1
    simp
  simp [ArchimedeanWhittaker.ch, this, cc]
end GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter

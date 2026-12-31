import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.ModulusSplitting

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTranslateBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

variable {c : k} {ϖ : (u.adicCompletion k)ˣ} {x : Fin (J + 1) → u.adicCompletion k} {X : ℝ} {M' : (Ad k)ˣ}
  {T : Finset (GL (Fin (J + 1)) (u.adicCompletion k))}

theorem whittakerCoeff_mul_right_of_invariant [AdeleTopologyProperties k] (K : AdelicBasicFacts) (c' : k) {F : G k (J + 1) → ℂ} {t : G k (J + 1)} (h : ∀ g, F (g * t) = F g) (g : G k (J + 1)) :
    co c' 0 F (g * t) = co c' 0 F g := by
  have e : (fun x => F (x * t)) = F := funext h
  rw [← (K.co1 k (J + 1) c').rt 0 F t g, e]

theorem sum_whittakerCoeff_eq_whittakerCoeff_act [AdeleTopologyProperties k] (D : TransversalLocalData c ϖ x X M' T) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {φ : G k (J + 1) → ℂ} (hc : Continuous φ)
    (hF : ∀ y ∈ KO u (J + 1), (∀ a b, ‖(y.val - 1) a b‖ ≤ ‖pv u M'.val‖) → ∀ g, φ (g * finitePlaceEmbedding u y) = φ g)
    (lam : Fin (J + 1) → ℤ) (hj : 0 ≤ lam (Fin.last J)) (y : G k (J + 1)) (hy : gv u y ∈ KO u (J + 1)) :
    ∑ κ ∈ T, psi (algebraMap k _ c * ev u ((ϖ ^ lam (Fin.last J) : (u.adicCompletion k)ˣ).val * ((gv u y * κ⁻¹).val *ᵥ x) (Fin.last J))) *
      co (-c) 0 φ (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹))
    = co (-c) 0 (act (mu T c ϖ x (lam (Fin.last J))) φ) (y * finitePlaceEmbedding u (gv u y)⁻¹ * finitePlaceEmbedding u (dg fun j => ϖ ^ lam j)) := by
  have hy' : gv u (y * finitePlaceEmbedding u (gv u y)⁻¹) = 1 := by
    rw [map_mul, ((D.K.cmp k _).jF u _).2.1, mul_inv_cancel]
  rw [hL k (J + 1) (-c) 0 _ φ hc, act_mu, comm1 D.K.cmp hy',
    ← tw D (F := co (-c) 0 φ) (fun y hy h g => whittakerCoeff_mul_right_of_invariant D.K (-c) (hF y hy h) g) hj _ hy]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have e : finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u (gv u y)⁻¹) * finitePlaceEmbedding u (gv u y * κ⁻¹)
      = finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹) := by
    simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
  rw [e]; rfl

theorem whittakerCoeff_torus_eq_central_mul_shifted [AdeleTopologyProperties k] (K : AdelicBasicFacts) (c' : k) {Φ : G k (J + 1) → ℂ} (lam : Fin (J + 1) → ℤ) (z : (Ad k)ˣ) (ω : ℂ)
    (hz : (finitePlaceEmbedding u (blockScalarDiagonal (J + 1) (ϖ ^ lam (Fin.last J))) : G k (J + 1)) = blockScalarDiagonal (J + 1) z) (hω : ∀ g, Φ (blockScalarDiagonal (J + 1) z * g) = ω * Φ g) (y' : G k (J + 1)) :
    co c' 0 Φ (y' * finitePlaceEmbedding u (dg fun j => ϖ ^ lam j)) * (√(q u) : ℂ) ^ twoRhoPairing lam
      = ω * NormalizedWhittakerSequence u c' ϖ Φ y' (fun i => lam i.castSucc - lam (Fin.last J)) := by
  rw [diagonal_zpow_eq_blockEmbed_mul_scalar K.mat, map_mul, hz, ← mul_assoc, ← GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.scalarMatrix_commute_left, (K.co1 k (J + 1) c').cen 0 Φ z ω hω, rho_split]
  unfold NormalizedWhittakerSequence
  ring

theorem act_cen {φ : G k (J + 1) → ℂ} (z : (Ad k)ˣ) (ω : ℂ) (hω : ∀ g, φ (blockScalarDiagonal (J + 1) z * g) = ω * φ g) (j : ℤ) (g : G k (J + 1)) :
    act (mu T c ϖ x j) φ (blockScalarDiagonal (J + 1) z * g) = ω * act (mu T c ϖ x j) φ g := by
  rw [act_mu, act_mu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [mul_assoc, hω]; ring

theorem mu_anti {lam : Fin (J + 1) → ℤ} (h : Antitone lam) :
    Antitone (fun i : Fin J => lam i.castSucc - lam (Fin.last J)) ∧ 0 ≤ fun i : Fin J => lam i.castSucc - lam (Fin.last J) :=
  ⟨fun a b hab => sub_le_sub_right (h (Fin.castSucc_le_castSucc_iff.2 hab)) _, fun i => sub_nonneg.2 (h (Fin.le_last _))⟩

theorem whittakerCoeff_torus_eq_sum_coefficients [AdeleTopologyProperties k] (D : TransversalLocalData c ϖ x X M' T) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {φ : G k (J + 1) → ℂ} (hc : Continuous φ)
    (hF : ∀ y ∈ KO u (J + 1), (∀ a b, ‖(y.val - 1) a b‖ ≤ ‖pv u M'.val‖) → ∀ g, φ (g * finitePlaceEmbedding u y) = φ g)
    (lam : Fin (J + 1) → ℤ) (ha : Antitone lam) (hj : 0 ≤ lam (Fin.last J)) (y : G k (J + 1)) (hy : K1 u M' (gv u y))
    (z : (Ad k)ˣ) (ω : ℂ) (hz : (finitePlaceEmbedding u (blockScalarDiagonal (J + 1) (ϖ ^ lam (Fin.last J))) : G k (J + 1)) = blockScalarDiagonal (J + 1) z)
    (hω : ∀ g, φ (blockScalarDiagonal (J + 1) z * g) = ω * φ g) (j' : ℤ) (hj' : mu T c ϖ x (lam (Fin.last J)) = mu T c ϖ x j')
    {N : ℕ} (e : Fin N → G k (J + 1) → ℂ) (cf : (Fin J → ℤ) → Fin N → ℂ) (he : ∀ r, K1F u M' (e r))
    (h3 : ∀ y, gv u y = 1 → ∀ μ, Antitone μ → 0 ≤ μ → NormalizedWhittakerSequence u (-c) ϖ (act (mu T c ϖ x j') φ) y μ = ∑ r, cf μ r * co (-c) 0 (e r) y) :
    (∑ κ ∈ T, psi (algebraMap k _ c * ev u ((ϖ ^ lam (Fin.last J) : (u.adicCompletion k)ˣ).val * ((gv u y * κ⁻¹).val *ᵥ x) (Fin.last J))) *
      co (-c) 0 φ (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹))) * (√(q u) : ℂ) ^ twoRhoPairing lam
    = ∑ r, ω * cf (fun i => lam i.castSucc - lam (Fin.last J)) r * co (-c) 0 (e r) y := by
  have hy' : gv u (y * finitePlaceEmbedding u (gv u y)⁻¹) = 1 := by
    rw [map_mul, ((D.K.cmp k _).jF u _).2.1, mul_inv_cancel]
  rw [sum_whittakerCoeff_eq_whittakerCoeff_act D hL hc hF lam hj y hy.1, whittakerCoeff_torus_eq_central_mul_shifted D.K (-c) lam z ω hz (act_cen z ω hω _), hj',
    h3 _ hy' _ (mu_anti ha).1 (mu_anti ha).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [whittakerCoeff_mul_right_of_invariant D.K (-c) (fun g => apply_mul_localEmbed_of_mirahoric D.K.bas D.K.cmp D.hε (he r) (k1_inv D.K.bas D.K.cmp M' hy) g), mul_assoc]

theorem mu_big (D : TransversalLocalData c ϖ x X M' T) {a j : ℤ} (ha : q u ^ (-a) * X ≤ 1) (hj : a ≤ j) : mu T c ϖ x j = mu T c ϖ x a := by
  unfold mu
  refine Finset.sum_congr rfl fun κ hκ => ?_
  have h2 := (D.K.q1 k).1 u
  have h1 : q u ^ (-j) * X ≤ 1 :=
    (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by linarith) (by omega)) D.hX).trans ha
  rw [chi_big D.K D.hU D.hϖ D.hX D.hx h1 (inv_mem (D.hT1 κ hκ)), chi_big D.K D.hU D.hϖ D.hX D.hx ha (inv_mem (D.hT1 κ hκ))]

theorem glue {A : ℕ} (Nn : ℕ → ℕ) (f : ∀ i : ℕ, Fin (Nn i) → ℂ) (P : Prop) (hP : P) (i0 : Fin A) :
    ∑ s : (Σ i : Fin A, Fin (Nn i)), (if P ∧ (s.1 : ℕ) = i0 then f s.1 s.2 else 0) = ∑ r, f i0 r := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i0]
  · simp [hP]
  · intro b _ hb
    have : (b : ℕ) ≠ i0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

end GeneralLinearForms.Proofs₂.WhittakerTranslateBound

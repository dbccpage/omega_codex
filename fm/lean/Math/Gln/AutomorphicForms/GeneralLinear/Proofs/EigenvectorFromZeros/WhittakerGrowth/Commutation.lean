import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.ResidueSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerGrowthCommutation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ GeneralLinearForms.Proofs₂.WhittakerLevelInvariance

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

def A (F : G k (J + 1) → ℂ) (g : G k (J + 1)) (b : Fin J → u.adicCompletion k) (H : GL (Fin J) (u.adicCompletion k)) : ℂ :=
  F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J b * up J.le_succ H))

theorem mirabolicHecke_eq_sum (K : AdelicBasicFacts) [Fintype (Fin J → 𝓞 k ⧸ u.asIdeal)] {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {i : ℕ} (hi : i ≤ J)
    (F : G k (J + 1) → ℂ) (g : G k (J + 1)) :
    IwahoriHeckeOperator₇ u ϖ i F g = ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ h ∈ (orb_fin K hϖ hi).toFinset, A F g (lf u c) h.out := by
  unfold IwahoriHeckeOperator₇
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ (orb_fin K hϖ hi)]
  rfl

theorem prod (hm : St_mat) {R : Type} [CommRing R] (b b' : Fin J → R) (h h' : GL (Fin J) R) :
    (RankinSelbergDefinitions.col J b : GL (Fin (J + 1)) R) * up J.le_succ h * (RankinSelbergDefinitions.col J b' * up J.le_succ h') = RankinSelbergDefinitions.col J (b + h.val *ᵥ b') * up J.le_succ (h * h') := by
  have e1 := ((hm R (J + 1)).cj J J.le_succ h b').1
  rw [((hm R (J + 1)).col J b (h.val *ᵥ b')).2.1, map_mul]
  calc _ = (RankinSelbergDefinitions.col J b : GL (Fin (J + 1)) R) * (up J.le_succ h * RankinSelbergDefinitions.col J b') * up J.le_succ h' := by group
    _ = _ := by rw [e1]; group

theorem A_inv (K : AdelicBasicFacts) {F : G k (J + 1) → ℂ} (hF : ∀ x ∈ KO u (J + 1), IsUnipotentFromRow J x → ∀ y, F (y * finitePlaceEmbedding u x) = F y) (g : G k (J + 1))
    (b : Fin J → u.adicCompletion k) (H : GL (Fin J) (u.adicCompletion k)) {t : Fin J → u.adicCompletion k} (ht : ∀ a, ‖t a‖ ≤ 1) :
    A F g (b + H.val *ᵥ t) H = A F g b H := by
  unfold A
  have e := prod K.mat b t H 1
  rw [mul_one, map_one, mul_one] at e
  rw [← e, map_mul, ← mul_assoc]
  exact hF _ (k1_col K.bas K.mat 1 ht).1 (fun a b _ hab => uni_col K.mat J t a b hab) _

theorem twice (K : AdelicBasicFacts) [Fintype (Fin J → 𝓞 k ⧸ u.asIdeal)] {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {i j : ℕ} (hi : i ≤ J) (hj : j ≤ J)
    (F : G k (J + 1) → ℂ) (g : G k (J + 1)) :
    IwahoriHeckeOperator₇ u ϖ i (IwahoriHeckeOperator₇ u ϖ j F) g = ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ h ∈ (orb_fin K hϖ hi).toFinset, ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal,
      ∑ h' ∈ (orb_fin K hϖ hj).toFinset, A F g (lf u c + h.out.val *ᵥ lf u c') (h.out * h'.out) := by
  rw [mirabolicHecke_eq_sum K hϖ hi]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h _ => ?_
  show IwahoriHeckeOperator₇ u ϖ j F _ = _
  rw [mirabolicHecke_eq_sum K hϖ hj]
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun h' _ => ?_
  unfold A
  rw [mul_assoc, ← map_mul, prod K.mat]

theorem orbit_rep_integral (K : AdelicBasicFacts) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) (i : ℕ)
    {h : GL (Fin J) (u.adicCompletion k) ⧸ KO u J} (hh : h ∈ MulAction.orbit (KO u J) ((blockScalarDiagonal i ϖ : GL (Fin J) _) : _ ⧸ KO u J)) :
    In h.out.val ∧ In (ϖ.val • (h.out⁻¹).val) ∧ h.out.val * (ϖ.val • (h.out⁻¹).val) = ϖ.val • 1 := by
  obtain ⟨a1, a2⟩ := orb K.bas K.cmp K.q1 hϖ i hh
  refine ⟨a1, fun a b => ?_, ?_⟩
  · have h0 : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    calc _ ≤ ‖ϖ.val‖ * ‖ϖ.val‖⁻¹ := mul_le_mul_of_nonneg_left (a2 a b) h0.le
      _ = 1 := mul_inv_cancel₀ h0.ne'
  · rw [Matrix.mul_smul]; congr 1; exact h.out.mul_inv

theorem twice2 (K : AdelicBasicFacts) [Fintype (Fin J → 𝓞 k ⧸ u.asIdeal)] {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {i j : ℕ} (hi : i ≤ J) (hj : j ≤ J)
    {F : G k (J + 1) → ℂ} (hF : ∀ x ∈ KO u (J + 1), IsUnipotentFromRow J x → ∀ y, F (y * finitePlaceEmbedding u x) = F y) (g : G k (J + 1)) :
    IwahoriHeckeOperator₇ u ϖ i (IwahoriHeckeOperator₇ u ϖ j F) g = ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ h ∈ (orb_fin K hϖ hi).toFinset,
      ∑ h' ∈ (orb_fin K hϖ hj).toFinset, A F g (lf u c + ϖ.val • lf u c') (h.out * h'.out) := by
  rw [twice K hϖ hi hj, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun h _ => Finset.sum_comm]
  have e : ∀ h ∈ (orb_fin K hϖ hi).toFinset, ∀ h' ∈ (orb_fin K hϖ hj).toFinset,
      ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal, A F g (lf u c + h.out.val *ᵥ lf u c') (h.out * h'.out)
      = ∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ c' : Fin J → 𝓞 k ⧸ u.asIdeal, A F g (lf u c + ϖ.val • lf u c') (h.out * h'.out) := by
    intro h hh h' hh'
    obtain ⟨a1, a2, a3⟩ := orbit_rep_integral K hϖ i ((orb_fin K hϖ hi).mem_toFinset.1 hh)
    obtain ⟨b1, b2, b3⟩ := orbit_rep_integral K hϖ j ((orb_fin K hϖ hj).mem_toFinset.1 hh')
    refine claim K hϖ a1 a2 a3 (fun b => A F g b (h.out * h'.out)) fun b s hs => ?_
    have e2 : (ϖ.val • h.out.val) *ᵥ s = (h.out * h'.out).val *ᵥ ((ϖ.val • (h'.out⁻¹).val) *ᵥ s) := by
      rw [Matrix.mulVec_mulVec, Units.val_mul, Matrix.mul_assoc, b3, Matrix.mul_smul, Matrix.mul_one]
    show A F g (b + (ϖ.val • h.out.val) *ᵥ s) (h.out * h'.out) = _
    rw [e2]
    exact A_inv K hF g b _ (vin K.bas b2 hs)
  rw [Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun h' hh' => e h hh h' hh']
  rw [Finset.sum_congr rfl fun h _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun h _ => Finset.sum_comm]
  rw [Finset.sum_comm]

theorem double_orbit_sum_eq_hecke_hecke (K : AdelicBasicFacts) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {i j : ℕ} (hi : i ≤ J) (hj : j ≤ J)
    (F : G k (J + 1) → ℂ) (g : G k (J + 1)) (b : Fin J → u.adicCompletion k) :
    ∑ h ∈ (orb_fin K hϖ hi).toFinset, ∑ h' ∈ (orb_fin K hϖ hj).toFinset, A F g b (h.out * h'.out)
      = hecke u (blockScalarDiagonal i ϖ) (hecke u (blockScalarDiagonal j ϖ) fun y : G k J => F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J b) * uh y)) 1 := by
  unfold hecke
  rw [finsum_mem_eq_finite_toFinset_sum _ (orb_fin K hϖ hi)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ (orb_fin K hϖ hj)]
  refine Finset.sum_congr rfl fun h' _ => ?_
  unfold A
  rw [one_mul, ← map_mul]
  show _ = F (g * finitePlaceEmbedding u (RankinSelbergDefinitions.col J b) * uh (finitePlaceEmbedding u (h.out * h'.out)))
  rw [adelicBlockEmbed_localEmbed K.cmp, map_mul, mul_assoc]

theorem main : AdelicBasicFactsHold → MirabolicHeckeCommute := by
  intro K k _ _ u J ϖ i j F hϖ hi hj hF
  have : Finite (𝓞 k ⧸ u.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ u.ne_bot
  have : Fintype (Fin J → 𝓞 k ⧸ u.asIdeal) := Fintype.ofFinite _
  funext g
  rw [twice2 K hϖ hi hj hF, twice2 K hϖ hj hi hF]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [double_orbit_sum_eq_hecke_hecke K hϖ hi hj, double_orbit_sum_eq_hecke_hecke K hϖ hj hi]
  refine congrFun ((K.hcm k J u ϖ i _ hϖ hi fun x hx y => ?_).2.2 j hj) 1
  show F (_ * uh (y * finitePlaceEmbedding u x)) = _
  rw [map_mul, adelicBlockEmbed_localEmbed K.cmp, ← mul_assoc]
  exact hF _ (k1_up K.mat 1 hx).1 ((((K.mat _ (J + 1)).up J J.le_succ x).2.1 J le_rfl).2 ((K.mat _ J).z0 x).2.2.2.2.1) _

end GeneralLinearForms.Proofs₂.WhittakerGrowthCommutation

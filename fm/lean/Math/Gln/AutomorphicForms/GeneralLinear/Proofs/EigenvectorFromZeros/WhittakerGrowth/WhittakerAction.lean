import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.LocalSum
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerGrowthAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.HeckeWhittakerAction (one CosetExponent T chi localChar_eq_one_of_integer exists_localChar_div_uniformizer_ne_one superdiagSum_finEmbed)

variable {k : Type} [Field k] [NumberField k] {J : ℕ}

theorem wt {Q : ℂ} (hQ : Q ≠ 0) {i : ℕ} (hi : i ≤ J) (I : Finset (Fin J)) (hI : I.card = i) (l : Fin J → ℤ) :
    (Q ^ 2) ^ J * ((Q ^ 2) ^ CosetExponent I) * Q ^ (twoRhoPairing l + ∑ j, l j) =
      (Q ^ 2) ^ (J - i) * Q ^ (i * (J + 1 - i)) * Q ^ (twoRhoPairing (l + one I) + ∑ j, (l + one I) j) := by
  have e := GeneralLinearForms.Proofs₂.ShintaniRecursionProof.comb I
  rw [hI] at e
  have e2 : ∑ j, (l + one I) j = ∑ j, l j + i := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    congr 1
    simp [hI]
  rw [e2, GeneralLinearForms.Proofs₂.ShintaniRecursionProof.twoRho_add₅]
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  simp only [← zpow_natCast]
  rw [← _root_.zpow_add₀ hQ, ← _root_.zpow_add₀ hQ, ← _root_.zpow_add₀ hQ, ← _root_.zpow_add₀ hQ]
  congr 1
  push_cast [Nat.cast_sub hi, Nat.cast_sub (hi.trans J.le_succ)]
  linear_combination e

theorem orb_fin (hcos : St_cos) (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (hϖ : Unif u ϖ) (i : ℕ) (hi : i ≤ J) :
    (MulAction.orbit (KO u J) ((blockScalarDiagonal i ϖ : GL (Fin J) _) : _ ⧸ KO u J)).Finite := by
  obtain ⟨U, -, hbij⟩ := hcos k u J i ϖ hϖ hi
  refine Set.Finite.of_surjOn _ hbij.surjOn ?_
  refine (Finset.finite_toSet ((Finset.univ : Finset (Finset (Fin J))) ×ˢ Finset.univ.biUnion U)).subset fun x hx => ?_
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, true_and, Finset.mem_biUnion]
  exact ⟨x.1, hx.2⟩

theorem exists_finsupp_act_eq_Tp (hcos : St_cos) (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (hϖ : Unif u ϖ) (i : ℕ) (hi : i ≤ J) :
    ∃ μ : G k (J + 1) →₀ ℂ, ∀ Φ : G k (J + 1) → ℂ, act μ Φ = IwahoriHeckeOperator₇ u ϖ i Φ := by
  have hfin := orb_fin hcos u ϖ hϖ i hi
  have : Finite (𝓞 k ⧸ u.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ u.ne_bot
  have := Fintype.ofFinite (Fin J → 𝓞 k ⧸ u.asIdeal)
  refine ⟨∑ c : Fin J → 𝓞 k ⧸ u.asIdeal, ∑ h ∈ hfin.toFinset, Finsupp.single (finitePlaceEmbedding u (col J (lf u c) * up J.le_succ h.out)) 1, fun Φ => ?_⟩
  funext g
  unfold act IwahoriHeckeOperator₇
  rw [finsum_eq_sum_of_fintype, ← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finsupp.sum_single_index (by simp), one_mul]

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → ShintaniRecursionMirabolic := by
  intro K hC hL k _ _ _ u J c ϖ F y hun hϖ hF hinv hP hy
  have B := K.bas k
  have C := K.cmp k (J + 1)
  obtain ⟨D, hD⟩ := K.dif k
  have hc : ‖pv u (algebraMap k (Ad k) c)‖ = ‖pv u D.val‖ := hun.2 D hD u (by simp)
  have hq := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.q_pos K u
  have cm : ∀ x, finitePlaceEmbedding u x * y = y * finitePlaceEmbedding u x := by
    obtain ⟨g0, -, e, cm, -, -⟩ := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.split K u y
    rw [hy, map_one, mul_one] at e
    rw [e]; exact cm
  have hW : ∀ n g, Uni n → co c 0 F (y * finitePlaceEmbedding u (n * g)) = chi u B K.psi c (sup 0 n) * co c 0 F (y * finitePlaceEmbedding u g) := by
    intro n g hn
    rw [map_mul, ← mul_assoc, ← cm, mul_assoc, ((hC k _ c F _ hF hinv 0 (Nat.zero_le _)).2.2.1) _ _
      ((((K.mat (Ad k) (J + 1)).z0 _).2.2.1).1 (GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.unipotent_localEmbed u n hn)), superdiagSum_finEmbed u B]
    rfl
  have hPw : ∀ x ∈ KO u (J + 1), IsUnipotentFromRow J x → ∀ g, co c 0 F (y * finitePlaceEmbedding u (g * x)) = co c 0 F (y * finitePlaceEmbedding u g) := by
    intro x hx hx' g
    rw [map_mul, ← mul_assoc, ← (K.co1 k _ c).rt 0 F (finitePlaceEmbedding u x)]
    congr 1
    funext z; exact hP x hx hx' z
  refine ⟨fun l hl => ?_, fun l hl h0 i hi => ?_⟩
  · unfold NormalizedWhittakerSequence
    rw [whittaker_eq_zero_of_not_antitone_nonneg (chi u B K.psi c) (fun g => co c 0 F (y * finitePlaceEmbedding u g)) hϖ (exists_localChar_div_uniformizer_ne_one B K.psi ((K.q1 k).1 u) hD hc hϖ) hW hPw l hl, zero_mul]
  · obtain ⟨μ, hμ⟩ := exists_finsupp_act_eq_Tp K.cos u ϖ hϖ i hi
    have e1 : co c 0 (IwahoriHeckeOperator₇ u ϖ i F) = IwahoriHeckeOperator₇ u ϖ i (co c 0 F) := by rw [← hμ, hL k _ c 0 μ F hF, hμ]
    have e2 := locS (chi u B K.psi c) (fun g => co c 0 F (y * finitePlaceEmbedding u g)) K hϖ (localChar_eq_one_of_integer B K.psi hD hc) hW hPw i hi l hl h0
    have e3 : IwahoriHeckeOperator₇ u ϖ i (co c 0 F) (y * finitePlaceEmbedding u (up J.le_succ (dg fun j => ϖ ^ l j))) =
        (q u : ℂ) ^ J * ∑ I ∈ Finset.powersetCard i Finset.univ, ((q u : ℝ) : ℂ) ^ CosetExponent I *
          co c 0 F (y * finitePlaceEmbedding u (up J.le_succ (T ϖ (l + one I)))) := by
      refine Eq.trans ?_ e2
      unfold IwahoriHeckeOperator₇
      simp only [mul_assoc, ← map_mul]
    set Q : ℂ := ((√(q u) : ℝ) : ℂ) with hQ
    have hQ0 : Q ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'
    have hQ2 : ((q u : ℝ) : ℂ) = Q ^ 2 := by rw [hQ, ← Complex.ofReal_pow, Real.sq_sqrt hq.le]
    unfold NormalizedWhittakerSequence nt
    rw [e1, e3, hQ2, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I hI => ?_
    have e4 := wt hQ0 hi I (Finset.mem_powersetCard.1 hI).2 l
    show (Q ^ 2) ^ J * ((Q ^ 2) ^ CosetExponent I * co c 0 F (y * finitePlaceEmbedding u (up J.le_succ (T ϖ (l + one I))))) * Q ^ (twoRhoPairing l + ∑ j, l j) =
      (Q ^ 2) ^ (J - i) * Q ^ (i * (J + 1 - i)) * (co c 0 F (y * finitePlaceEmbedding u (up J.le_succ (T ϖ (l + one I)))) *
        Q ^ (twoRhoPairing (l + one I) + ∑ j, (l + one I) j))
    linear_combination (co c 0 F (y * finitePlaceEmbedding u (up J.le_succ (T ϖ (l + one I))))) * e4

end GeneralLinearForms.Proofs₂.WhittakerGrowthAction

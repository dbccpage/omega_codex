import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Weights.CommutingWords

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter Polynomial C
open ProPGrothendieck.SurfaceGroupOuterActions.B (matrixBaseChangeAlgHom)
open scoped Classical
theorem exists_integerEigenvalue_projection {K V : Type} [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V) : ∃ P : Module.End K V, ∀ z, ∀ v ∈ T.maxGenEigenspace z, P v = intIndicator z • v := by
  obtain ⟨A, a, c⟩ := (T.independent_maxGenEigenspace.disjoint_biSup_biSup (disjoint_compl_right (a := {z : K | ∃ k : ℤ, z = k}))).exists_isCompl
  refine ⟨A.projection _ c, fun z v g => ?_⟩
  unfold intIndicator
  split_ifs with i
  · rw [one_smul, Submodule.projection_apply_of_mem_left c (a ((le_biSup T.maxGenEigenspace i) g))]
  · rw [zero_smul, (Submodule.projection_apply_eq_zero_iff c).2 ((le_biSup T.maxGenEigenspace i) g)]
theorem exists_commute_matrix_ev_kbC (an : LogarithmConvergenceBounds₂) (li : WordsAreLogarithmCombinations₂) {p : ℕ} [Fact p.Prime] {X : Fr p} {Θ : Fam p X.E} (ct : ∀ q, ∀ e ∈ X.G, Commute (X.j q) e) (nt : IsNaturalTensorDerivation X.χ 1 Θ) (rg : IsRigidFamily₃ Θ) {N : Subgroup X.Q} {c d : ℕ} (oN : IsOpen (N : Set X.Q))
    {ρ} {φ : Fin d → X.Q → ℚ_[p]} (tf : TransformsBy₂ ρ φ) (ind : LinearIndependent ℚ_[p] φ) (pl : ∀ x, IsKilledByIteratedDifferences N c (cb φ x)) {P} (g : IsFunctionalCalculus intIndicator (Θ _ ρ) P) (w : WordCombination X) :
    ∃ M, Commute M P ∧ ∀ x, ev w (kbC φ x) = kbC φ (M *ᵥ x) := by
  have ce := LinearMap.isClosedEmbedding_of_injective (ker_combination_eq_bot_of_linearIndependent₂ ind)
  have ex : ∀ {M M'}, (∀ x y, kbC φ (matrixBaseChangeAlgHom M *ᵥ x) y = kbC φ (matrixBaseChangeAlgHom M' *ᵥ x) y) → M = M' := fun h => ce.injective (funext fun x => funext (h x))
  have lim : ∀ (M : ℕ → _) (F : _ → X.F), (∀ x y, Tendsto (fun k => kbC φ (matrixBaseChangeAlgHom (M k) *ᵥ x) y) atTop (nhds (F x y))) → ∃ L, (∀ x, kbC φ (matrixBaseChangeAlgHom L *ᵥ x) = F x) ∧ Tendsto M atTop (nhds L) := fun M F h => by
    have t : Tendsto (kbP φ ∘ M) atTop (nhds F) := tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 (h x)
    obtain ⟨L, rfl⟩ := ce.isClosed_range.mem_of_tendsto t (.of_forall fun k => ⟨_, rfl⟩)
    exact ⟨L, fun _ => rfl, ce.isInducing.tendsto_nhds_iff.2 t⟩
  have lim1 : ∀ M : ℕ → _, (∀ x y, Tendsto (fun k => kbC φ (matrixBaseChangeAlgHom (M k) *ᵥ x) y) atTop (nhds (kbC φ x y))) → Tendsto M atTop (nhds 1) := fun M h => by
    obtain ⟨L, a, b⟩ := lim M _ h
    rwa [← show L = 1 from ex fun x y => by simp [a]]
  have hρ : ∀ e x y, kbC φ (matrixBaseChangeAlgHom (ρ e) *ᵥ x) y = kbC φ x (X.κ e⁻¹ y) := fun e x y => by rw [combination_matrixBaseChange_mulVec₂]; simp only [← (tf.2 _).2]; rfl
  have ms : ∀ x, kbC φ x ∈ evS X := fun x => mem_evS_of_unipotent an oN (pl x)
  choose l hl tl using fun e => lim (fun k => ((p : ℚ_[p]) ^ k)⁻¹ • (ρ (e ^ p ^ k)⁻¹ - 1)) (fun x => ActionLogarithm₂ e (kbC φ x)) fun x y => (ev_lim an e (ms x) y).congr fun k => by
    simp only [map_smul, map_sub, map_one, smul_mulVec, sub_mulVec, LinearMap.map_smul_of_tower, Pi.smul_apply, Pi.sub_apply, hρ, one_mulVec, inv_inv]
    simp [Algebra.smul_def]
  have t1 : ∀ e, Tendsto (fun k => ρ (e ^ p ^ k)) atTop (nhds 1) := fun e => lim1 _ fun x y => by simpa only [hρ, inv_pow] using tendsto_action_pow_prime_pow₂ an e⁻¹ (ms x) y
  have hj : ∀ e ∈ X.G, ∀ q, ρ (X.j q) * l e * ρ (X.j q)⁻¹ = l e := fun e g q => tendsto_nhds_unique (((tl e).const_mul _).mul_const _) ((tl e).congr fun k => by
    simp [mul_sub, sub_mul, ← map_mul, ((ct q e g).pow_right _).inv_right.eq])
  have hw : ∀ u x, wd u (kbC φ x) = kbC φ (matrixBaseChangeAlgHom (kbW l u) *ᵥ x) := fun u => by
    induction u with
    | ih1 e => exact fun x => (hl e x).symm
    | ih2 u v a b => exact fun x => show wd v (wd u _) - wd u (wd v _) = kbC φ (matrixBaseChangeAlgHom (_ * _ - _ * _) *ᵥ x) by simp only [a, b, map_mul, map_sub, ← mulVec_mulVec, sub_mulVec]
  have key := commute_word_of_commute_commutators l _ (fun u g => by
    obtain ⟨z, e⟩ := li p X N c u oN g
    refine Set.mem_of_eq_of_mem (y := z.sum fun u r => r • l u) (ex fun x y => ?_) (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, u.2, rfl⟩))
    rw [← hw, e (kbC φ x) (pl x)]
    simp [Finsupp.sum, sum_mulVec, smul_mulVec, hl]) (commute_kbB_commutator_projection nt rg ρ tf.1 (fun e m => ex fun x y => by simp [hρ, show X.κ e = 1 from m]) l hj tl t1 g)
  exact ⟨∑ u ∈ w.support, w u • matrixBaseChangeAlgHom (kbW l u.1), .sum_left _ _ _ fun u _ => (key u.1 u.2).smul_left (w u), fun x => by simp [ev, Finsupp.sum, hw, sum_mulVec, smul_mulVec]⟩
theorem weightCommutation_of_AN_LI_DC_OP : LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → StableNormalLevels → FamilyOperatorExists → IntegralWeightProjector := by
  intro an li dc op p _ X Θ T ct nt rg ot
  obtain ⟨T', ot', -⟩ := op p X 1 Θ nt
  obtain ⟨P, hP⟩ := exists_integerEigenvalue_projection T'
  refine ⟨P, fun O c f o h => ?_⟩
  obtain ⟨N, le, oN, -, sN, -⟩ := dc p X O o
  obtain ⟨d, ρ, φ, tf, ind, sp, pl⟩ := ((an p X).2 N c oN).2.2
  replace pl := pl sN
  have o1 : ∀ x, T (kbC φ x) = kbC φ (Θ _ ρ *ᵥ x) := ot _ ρ φ tf
  have o3 : ∀ x, T' (kbC φ x) = kbC φ (Θ _ ρ *ᵥ x) := ot' _ ρ φ tf
  have o4 : ∀ (z : ℂ_[p]) (k : ℕ) x, (fun h => T h - z • h)^[k] (kbC φ x) = kbC φ (aeval (Θ _ ρ) ((Polynomial.X - C z) ^ k) *ᵥ x) ∧
      ((T' - z • 1) ^ k) (kbC φ x) = kbC φ (aeval (Θ _ ρ) ((Polynomial.X - C z) ^ k) *ᵥ x) := fun z k x => by
    induction k with
    | zero => simp
    | succ k i =>
      rw [Function.iterate_succ_apply', pow_succ', pow_succ', Module.End.mul_apply, i.1, i.2, map_mul, ← mulVec_mulVec]
      generalize aeval (Θ _ ρ) ((Polynomial.X - C z) ^ k) *ᵥ x = y
      simp [o1, o3, Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec]
  obtain ⟨x, rfl⟩ := sp f (unipotent_mono h le le_rfl)
  refine ⟨fun z k e => ?_, fun w => ?_⟩
  · rw [hP z (cb φ x) ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, (o4 z k x).2.trans ((o4 z k x).1.symm.trans e)⟩), intIndicator, ite_smul, one_smul, zero_smul]
  obtain ⟨t, -, g⟩ := exists_polynomial_isFunctionalCalculus intIndicator (Θ _ ρ).charpoly_monic.ne_zero
  replace g := g _ _ (aeval_self_charpoly _)
  have o5 : ∀ x, P (kbC φ x) = kbC φ (aeval (Θ _ ρ) t *ᵥ x) := genEigenvector_induction_add (Θ _ ρ) _ (fun z v a => by
    rw [g z v a, map_smul, hP z _ ((Module.End.mem_maxGenEigenspace _ _ _).2 (a.imp fun k e => by rw [(o4 z k v).2, e, map_zero]))]) fun a b u v => by simp only [mulVec_add, map_add, u, v]
  obtain ⟨M, m, o2⟩ := exists_commute_matrix_ev_kbC an li ct nt rg oN tf ind pl g w
  show ev w (P (kbC φ x)) = P (ev w (kbC φ x))
  rw [o5, o2, o2, o5, mulVec_mulVec, mulVec_mulVec, m.eq]
end ProPGrothendieck.SurfaceGroupOuterActions.K

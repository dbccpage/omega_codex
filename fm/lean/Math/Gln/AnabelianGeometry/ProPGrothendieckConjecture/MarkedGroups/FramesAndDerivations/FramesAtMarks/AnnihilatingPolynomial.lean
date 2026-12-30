import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.DualOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Polynomial
theorem aeval_sub_eval_smul_mem₂ {K W : Type} [Field K] [AddCommGroup W] [Module K W] (a : Module.End K W) {S S' : Submodule K W} {m : K} (l : S' ≤ S) (h : ∀ w ∈ S, a w - m • w ∈ S') (P : K[X]) {w} (u : w ∈ S) :
    aeval a P w - P.eval m • w ∈ S' := by
  have k : ∀ n : ℕ, (a ^ n) w - m ^ n • w ∈ S' := fun n => by
    induction n with
    | zero => simp
    | succ n i =>
      convert add_mem (h _ (sub_add_cancel ((a ^ n) w) (m ^ n • w) ▸ add_mem (l i) (S.smul_mem _ u))) (S'.smul_mem m i) using 1
      rw [pow_succ', Module.End.mul_apply, pow_succ']
      module
  rw [aeval_endomorphism, eval_eq_sum, Polynomial.sum, Polynomial.sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  exact sum_mem fun n _ => by rw [mul_smul, ← smul_sub]; exact S'.smul_mem _ (k n)
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
def wordEvalLinearMap (f : X.F) : WordCombination X →ₗ[ℚ_[p]] X.F := Finsupp.linearCombination _ fun u => wd u.1 f
theorem eval_eq_wordEvalLinearMap (w : WordCombination X) (f) : ev w f = wordEvalLinearMap f w := rfl
theorem mem_evalDomain_of_polynomial {c} {f : X.F} (h : IsKilledByIteratedDifferences ⊤ c f) : f ∈ evS X := mem_evS_of_unipotent unipotent_an_holds isOpen_univ h
theorem evOp_eu (e : X.E →₀ ℚ_[p]) : EvOp (eu e) := ev_sum (evOp_log_action unipotent_an_holds) e
variable (X) in
def wordsOfOrderAtLeast (m : ℕ) : Submodule ℚ_[p] (WordCombination X) where
  carrier := {w | ∀ j f, IsKilledByIteratedDifferences ⊤ (m + j) f → IsKilledByIteratedDifferences ⊤ j (ev w f)}
  zero_mem' j f _ := by rw [eval_eq_wordEvalLinearMap, map_zero]; exact (evP ⊤ j).zero_mem
  add_mem' a b j f h := by rw [eval_eq_wordEvalLinearMap, map_add]; exact (evP ⊤ j).add_mem (a j f h) (b j f h)
  smul_mem' r _ a j f h := by rw [eval_eq_wordEvalLinearMap, map_smul]; exact (evP ⊤ j).smul_of_tower_mem r (a j f h)
theorem mem_wordsOfOrderAtLeast_zero (w : WordCombination X) : w ∈ wordsOfOrderAtLeast X 0 := fun j f h => (ev_ev unipotent_an_holds w).pl ⊤ _ _ isOpen_univ (by rwa [zero_add] at h)
theorem wordsOfOrderAtLeast_succ_le (m : ℕ) : wordsOfOrderAtLeast X (m + 1) ≤ wordsOfOrderAtLeast X m := fun _ a j f h => a j f (unipotent_mono h le_rfl (by omega))
theorem ev_eq_zero_of_level_one {w : WordCombination X} {c f} (h : IsKilledByIteratedDifferences ⊤ c f) (o : IsKilledByIteratedDifferences ⊤ 1 (ev w f)) : ev w f = 0 := funext fun y => (eq_apply_one_of_level_one o y).trans (evOp_apply_one_eq_zero unipotent_an_holds (ev_ev unipotent_an_holds w) h)
theorem mem_wordsOfOrderAtLeast_of_symbol {w : WordCombination X} {m δ} (s : HasOrderWithLeadingTerm w m δ) (d : ∀ i, δ i ∈ freeAlgebraHomogeneousPart X (m + 1)) : w ∈ wordsOfOrderAtLeast X m := by
  rintro (_ | j) f h
  · exact Pl_top_zero_iff_eq_zero.2 (ev_eq_zero_of_level_one h (word_lowers_level_and_dual_derivation unipotent_an_holds s d (k := 0) (unipotent_mono h le_rfl (by omega))).1)
  · exact (word_lowers_level_and_dual_derivation unipotent_an_holds s d h).1
theorem symbol_of_sub_mem_wordsOfOrderAtLeast {w v : WordCombination X} {m δ} (s : HasOrderWithLeadingTerm w m δ) (o : v - w ∈ wordsOfOrderAtLeast X (m + 1)) : HasOrderWithLeadingTerm v m δ := fun f h i => by
  have := ev_eq_zero_of_level_one h (o 1 f h)
  rw [eval_eq_wordEvalLinearMap, map_sub, sub_eq_zero] at this
  rw [← s f h i, eval_eq_wordEvalLinearMap, this, eval_eq_wordEvalLinearMap]
theorem sub_smul_mem_wordsOfOrderAtLeast_succ {e : X.E →₀ ℚ_[p]} (he : ∀ f, IsKilledByIteratedDifferences ⊤ 2 f → f 1 = 0 → eu e f = f) {w a : WordCombination X} (ha : ∀ c f, IsKilledByIteratedDifferences ⊤ c f → ev a f = ev w (eu e f) - eu e (ev w f)) {m : ℕ} (h : w ∈ wordsOfOrderAtLeast X m) :
    a - (m : ℚ_[p]) • w ∈ wordsOfOrderAtLeast X (m + 1) := fun j f b => by
  have t := evOp_eu e
  have eu1 : ∀ {k f}, IsKilledByIteratedDifferences ⊤ (k + 1) f → IsKilledByIteratedDifferences ⊤ k (eu e f - (k : ℂ_[p]) • f) := unipotent_euler_sub_smul unipotent_an_holds t (fun a => (((unipotent_k0_holds p X).2.2.2.1 e).2.2.1 _ (mem_evalDomain_of_polynomial (unipotent_const a))).2.2.1 (.const a)) he
  obtain ⟨T, hT⟩ := (ev_ev unipotent_an_holds w).lin
  have b' : IsKilledByIteratedDifferences ⊤ (m + j + 1) f := by rwa [add_right_comm]
  convert show IsKilledByIteratedDifferences ⊤ j _ from (evP ⊤ j).sub_mem (h j _ (eu1 b')) (eu1 (h (j + 1) f b')) using 1
  rw [eval_eq_wordEvalLinearMap, map_sub, map_smul, ← eval_eq_wordEvalLinearMap, ← eval_eq_wordEvalLinearMap, ha _ f b, hT _ (mem_evalDomain_of_polynomial (eu1 b')), map_sub, map_smul, ← hT _ (mem_evalDomain_of_polynomial b), ← hT _ (t.mem (mem_evalDomain_of_polynomial b)), Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℂ_[p]]
  push_cast; module
section
variable {W : Type} [AddCommGroup W] [Module ℚ_[p] W] (T : W →ₗ[ℚ_[p]] WordCombination X) (a : Module.End ℚ_[p] W) {e : X.E →₀ ℚ_[p]} (he : ∀ f, IsKilledByIteratedDifferences ⊤ 2 f → f 1 = 0 → eu e f = f)
  (ha : ∀ w c f, IsKilledByIteratedDifferences ⊤ c f → ev (T (a w)) f = ev (T w) (eu e f) - eu e (ev (T w) f))
include he ha
theorem symbol_inv_eval_smul_aeval {w m δ} (s : HasOrderWithLeadingTerm (T w) m δ) (d : ∀ i, δ i ∈ freeAlgebraHomogeneousPart X (m + 1)) {P : ℚ_[p][X]} (n : P.eval (m : ℚ_[p]) ≠ 0) : HasOrderWithLeadingTerm (T ((P.eval (m : ℚ_[p]))⁻¹ • aeval a P w)) m δ := symbol_of_sub_mem_wordsOfOrderAtLeast s (by
  have := aeval_sub_eval_smul_mem₂ a (S := (wordsOfOrderAtLeast X m).comap T) (S' := (wordsOfOrderAtLeast X (m + 1)).comap T) (m := m) (Submodule.comap_mono (wordsOfOrderAtLeast_succ_le m)) (fun w h => by
    rw [Submodule.mem_comap, map_sub, map_smul]; exact sub_smul_mem_wordsOfOrderAtLeast_succ he (ha w) h) P (mem_wordsOfOrderAtLeast_of_symbol s d)
  convert Submodule.smul_mem _ (P.eval (m : ℚ_[p]))⁻¹ (Submodule.mem_comap.1 this) using 1
  rw [← map_smul T, smul_sub, inv_smul_smul₀ n, map_sub])
theorem aeval_prod_X_sub_C_mem_wordsOfOrderAtLeast (w) (m : ℕ) : T (aeval a (∏ k ∈ Finset.range m, (Polynomial.X - C (k : ℚ_[p]))) w) ∈ wordsOfOrderAtLeast X m := by
  induction m with
  | zero => exact mem_wordsOfOrderAtLeast_zero _
  | succ m i =>
    convert sub_smul_mem_wordsOfOrderAtLeast_succ he (ha _) i using 1
    rw [Finset.prod_range_succ_comm, map_mul, Module.End.mul_apply]
    simp [Algebra.algebraMap_eq_smul_one, -map_natCast]
end
theorem exists_end_ev_eq_commutator (e : X.E →₀ ℚ_[p]) : ∃ a : Module.End ℚ_[p] (WordCombination X), ∀ w f, HasGeometricDecay f → ev (a w) f = ev w (eu e f) - eu e (ev w f) := by
  choose v hv using fun u => k0_b6 unipotent_an_holds (X := X) (.single u 1) e
  obtain ⟨L, hL⟩ := (evOp_eu e).lin
  refine ⟨Finsupp.linearCombination _ v, fun w f h => ?_⟩
  rw [hL _ ((ev_ev unipotent_an_holds w).mem h)]
  refine LinearMap.congr_fun (f := wordEvalLinearMap f ∘ₗ Finsupp.linearCombination _ v) (g := wordEvalLinearMap (eu e f) - L.restrictScalars ℚ_[p] ∘ₗ wordEvalLinearMap f) (Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_) w
  have := hv u f h
  rw [hL _ ((ev_ev unipotent_an_holds _).mem h)] at this
  simpa [← eval_eq_wordEvalLinearMap] using this
theorem exists_polynomial_ev_aeval_eq_zero {e : X.E →₀ ℚ_[p]} {a : Module.End ℚ_[p] (WordCombination X)} (ha : ∀ w f, HasGeometricDecay f → ev (a w) f = ev w (eu e f) - eu e (ev w f)) (c : ℕ) :
    ∃ P : ℚ_[p][X], P ≠ 0 ∧ ∀ w f, IsKilledByIteratedDifferences ⊤ c f → ev (aeval a P w) f = 0 := by
  obtain ⟨d, φ, hφ⟩ := exists_rational_spanning_evP (X := X) unipotent_an_holds c
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ_[p] ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[p] ℂ_[p]).injective)
  have mj : ∀ j, IsKilledByIteratedDifferences ⊤ c fun q => algebraMap ℚ_[p] ℂ_[p] (φ j q) := fun j => hφ.ge (Submodule.subset_span ⟨j, rfl⟩)
  let Ψ : WordCombination X →ₗ[ℚ_[p]] Fin d → Submodule.span ℚ_[p] (Set.range φ) := LinearMap.pi fun j => (π.compLeft X.Q ∘ₗ wordEvalLinearMap fun q => algebraMap ℚ_[p] ℂ_[p] (φ j q)).codRestrict _ fun w => by
    obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hφ.le ((ev_ev unipotent_an_holds w).pl ⊤ _ _ isOpen_univ (mj j)))
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => π (x i), funext fun q => ?_⟩
    rw [LinearMap.comp_apply, ← eval_eq_wordEvalLinearMap, ← hx]
    simp only [LinearMap.compLeft_apply, Function.comp, Finset.sum_apply, Pi.smul_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, smul_eq_mul, mul_comm (x i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have k : ∀ w, w ∈ LinearMap.ker Ψ ↔ ∀ f, IsKilledByIteratedDifferences ⊤ c f → ev w f = 0 := fun w => by
    obtain ⟨L, hL⟩ := (ev_ev unipotent_an_holds w).lin
    refine ⟨fun h f b => ?_, fun h => funext fun j => Subtype.ext ?_⟩
    · rw [hL _ (mem_evalDomain_of_polynomial b)]
      refine LinearMap.eqOn_span (g := 0) ?_ (hφ.le b)
      rintro _ ⟨j, rfl⟩
      rw [← hL _ (mem_evalDomain_of_polynomial (mj j))]
      funext q
      obtain ⟨r, hr⟩ := (((unipotent_k0_holds p X).2.2.1 w).2.2.1 _ (mem_evalDomain_of_polynomial (mj j))).2.2.2 (fun q => ⟨_, rfl⟩) q
      have : π (ev w (fun q => algebraMap ℚ_[p] ℂ_[p] (φ j q)) q) = 0 := congrFun (congrArg Subtype.val (congrFun h j)) q
      rw [← hr, show π (algebraMap _ _ r) = r from LinearMap.congr_fun hπ r] at this
      rw [← hr, this, map_zero]; rfl
    · exact (congrArg (π.compLeft X.Q) (h _ (mj j))).trans (map_zero _)
  have : FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (Set.range φ)) := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have : FiniteDimensional ℚ_[p] (WordCombination X ⧸ LinearMap.ker Ψ) := Ψ.quotKerEquivRange.symm.finiteDimensional
  let b : Module.End ℚ_[p] (WordCombination X ⧸ LinearMap.ker Ψ) := (LinearMap.ker Ψ).mapQ _ a fun w h => (k _).2 fun f u => by
    rw [ha w f (mem_evalDomain_of_polynomial u), (k w).1 h f u, (k w).1 h _ ((evOp_eu e).pl ⊤ _ _ isOpen_univ u), k0_zero (evOp_eu e), sub_self]
  have s : ∀ (n : ℕ) w, (LinearMap.ker Ψ).mkQ ((a ^ n) w) = (b ^ n) ((LinearMap.ker Ψ).mkQ w) := fun n w => by
    induction n with
    | zero => rfl
    | succ n i => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← i]; rfl
  refine ⟨b.charpoly, b.charpoly_monic.ne_zero, fun w => (k _).1 ((Submodule.Quotient.mk_eq_zero _).1 ?_)⟩
  have := LinearMap.congr_fun b.aeval_self_charpoly ((LinearMap.ker Ψ).mkQ w)
  rw [aeval_endomorphism] at this ⊢
  rw [← Submodule.mkQ_apply]
  simpa only [Polynomial.sum, map_sum, map_smul, s, LinearMap.zero_apply] using this
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y

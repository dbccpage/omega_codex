import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ThickFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.BorderedRegularity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.IdentityTheorem
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.ScalarCommutant

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type}
theorem word_apply_one_eq_zero (w : FreeMagma X.E) (f : X.F) : wd w f 1 = 0 := by
  induction w generalizing f with
  | ih1 e => exact Tendsto.limUnder_eq (by simp)
  | ih2 u v a b => exact show wd v (wd u f) 1 - wd u (wd v f) 1 = 0 by rw [a, b, sub_self]
theorem Ig_of_Ih {w : FreeMagma X.E} (h : HasTwoGeometricLetters w) : HasGeometricLetter₂ w := by
  induction w with
  | ih1 e => exact h.elim
  | ih2 u v a b => exact h.elim (fun o => .inl o.1) (Or.imp a b)
theorem ev_eq_zero_of_Sy_of_Pl (an : LogarithmConvergenceBounds₂) (dc : StableNormalLevels) {w : WordCombination X} {c : ℕ} (h : HasOrderWithLeadingTerm w c 0) {f} (m : IsKilledByIteratedDifferences ⊤ (c + 2) f) (q) : ev w f q = 0 := by
  obtain ⟨N, -, -, -, -, e, d⟩ := dc p X ⊤ isOpen_univ
  obtain rfl := e rfl
  refine mem_closed_subgroup_of_frame_generators ⟨⟨⟨{q | ∀ f, IsKilledByIteratedDifferences ⊤ (c + 2) f → ev w f q = 0}, fun a b f m => ?_⟩, fun f _ => by simp [ev, Finsupp.sum, word_apply_one_eq_zero]⟩,
    fun a f m => by rw [← ev_ev_inv]; exact a _ (d _ f m).2.1⟩ ?_ (fun i f m => by simpa using h f m i) q f m
  · obtain ⟨k, u, v, s, t⟩ := (d _ f m).2.2
    rw [(ev_ev an w).co (fun k => ⟨mem_evS_of_unipotent an isOpen_univ (s k).1, mem_evS_of_unipotent an isOpen_univ (s k).2⟩) (mem_evS_of_unipotent an isOpen_univ m) t]
    exact Finset.sum_eq_zero fun k _ => by rw [a _ (s k).1, b _ (s k).2]; simp
  · show IsClosed {q | ∀ f, IsKilledByIteratedDifferences ⊤ (c + 2) f → ev w f q = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun m => isClosed_eq ((ev_ev an w).pl ⊤ _ f isOpen_univ m).1 continuous_const
theorem exists_ev_classFunction_eq_zero_of_not_Rk (an : LogarithmConvergenceBounds₂) (li : WordsAreLogarithmCombinations₂) (dc : StableNormalLevels) {x : X.Q} {j : ℕ} (h : ∀ c, ¬ HasOrbitRank₂ x c j) : ∃ i, ∀ w : WordCombination X, HasOrderWithLeadingTerm w i 0 → ∀ c f, IsKilledByIteratedDifferences ⊤ c f → (∀ y z, f (y * z) = f (z * y)) → ev w f x = 0 := by
  induction j with
  | zero => exact (h 0 ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩).elim
  | succ j ih =>
    by_cases o : ∀ c, ¬ HasOrbitRank₂ x c j
    · exact ih o
    obtain ⟨i, u, f, a, b⟩ : ∃ c, HasOrbitRank₂ x c j := by simpa using o
    refine ⟨i, fun w s c g m k => ?_⟩
    have m1 := unipotent_mono m le_rfl (Nat.le_add_right c i)
    have m2 := fun k => unipotent_mono (a k).1 le_rfl (Nat.le_add_left i c)
    obtain ⟨r, e⟩ := B.bordered_det_of_det_ne_zero (fun (u : X.G) f => ActionLogarithm₂ u.1 f x) u f b g fun v => not_not.1 fun q => h (c + i) ⟨_, _, Fin.cases ⟨m1, k⟩ fun k => ⟨m2 k, (a k).2⟩, q⟩
    have e' : ∀ v, HasTwoGeometricLetters v → wd v g x = ∑ k, r k * wd v (f k) x := fun v o => by
      obtain ⟨y, t⟩ := li p X ⊤ (c + i) v isOpen_univ (Ig_of_Ih o)
      simp only [t _ m1, t _ (m2 _), Finsupp.sum, Finset.sum_apply, Pi.smul_apply, e, Finset.smul_sum, Finset.mul_sum, mul_smul_comm]
      exact Finset.sum_comm
    refine .trans (b := ∑ k, r k * ev w (f k) x) ?_ (Finset.sum_eq_zero fun k _ => by rw [ev_eq_zero_of_Sy_of_Pl an dc s (unipotent_mono (a k).1 le_rfl (by omega)), mul_zero])
    simp only [ev, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, e' _ (Subtype.prop _), Finset.smul_sum, Finset.mul_sum, mul_smul_comm]
    exact Finset.sum_comm
variable [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)}
theorem Pl_matrix_coeff_of_degree_lt (f : IsIntegralFamily₂ ρ) (o : ∀ q k l, (ρ q - 1) k l 0 = 0) (c : ℕ) : ∀ (I : σ →₀ ℕ) k l, I.degree < c → IsKilledByIteratedDifferences ⊤ c fun q => ρ q k l I := by
  classical
  induction c with
  | zero => exact fun _ _ _ h => (Nat.not_lt_zero _ h).elim
  | succ c ih =>
    refine fun I k l h => ⟨(f k l I).1, fun s u _ => ?_⟩
    obtain rfl | ⟨s, x, rfl⟩ := s.eq_nil_or_concat'
    · simp at u
    rw [iteratedDifference_concat_eq_sub, show ((fun y => ρ (x * y) k l I) - fun q => ρ q k l I) = ∑ j : n × Finset.HasAntidiagonal.antidiagonal I, (ρ x - 1) k j.1 j.2.1.1 • fun q => ρ q j.1 l j.2.1.2 from
      funext fun y => .trans (b := ((ρ x - 1) * ρ y) k l I) (by rw [sub_mul, one_mul, ← map_mul]; rfl) ((kf_co _ _ I).trans (by rw [Finset.sum_apply]; rfl))]
    refine ((evP ⊤ c).sum_mem fun j _ => ?_).2 s (by simpa using u) fun _ _ => trivial
    by_cases z : j.2.1.1 = 0
    · rw [z, o, zero_smul]; exact zero_mem _
    refine (evP ⊤ c).smul_mem _ (ih _ _ _ ?_)
    have := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 j.2.2)
    have := mt (Finsupp.degree_eq_zero_iff _).1 z
    rw [map_add] at *
    omega
omit [DecidableEq n] in
theorem trace_coeff_eq_sum_diag_coeff (A : Matrix n n (PS p σ)) (I) : A.trace I = ∑ k, A k k I := map_sum (MvPowerSeries.coeff I) _ _
theorem hasSum_trace_coeff_mul_monomial (an : LogarithmConvergenceBounds₂) (rp : FamiliesFromGenerators₂) [Finite σ] [Nonempty n] (f : IsIntegralFamily₂ ρ) {t r} (m : IsSpecialisationAt ρ t r) (w y) :
    HasSum (fun I : σ →₀ ℕ => (cw (ev w) ρ y).trace I * I.prod fun i m => t i ^ m) ((cw (ev w) r y).trace 0) := by
  simp only [trace_coeff_eq_sum_diag_coeff, Finset.sum_mul]
  exact hasSum_sum fun k _ => (idS_cw_of_analytic_bounds m.1 (hasAnalyticCoeffBounds_rep rp f) (idS_rep_entries rp f m) (ev_ev an w) y k k).2
theorem GK_of_AN_LI_RP_K0_DC : LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → FamiliesFromGenerators₂ → K0 → StableNormalLevels → BoundedOrbitDichotomy := fun an li rp _ dc p _ X y => or_iff_not_imp_left.2 fun h => by
  obtain ⟨j, h⟩ := not_forall.1 h
  obtain ⟨i, h⟩ := exists_ev_classFunction_eq_zero_of_not_Rk an li dc (not_exists.1 h)
  refine ⟨i, fun σ n _ _ _ ρ w f s => ?_⟩
  cases isEmpty_or_nonempty n
  · exact Fintype.sum_empty _
  have z : ∀ k l, (1 : Matrix n n (PS p Empty)) k l 0 = (1 : Matrix n n ℂ_[p]) k l := fun k l => sub_eq_zero.1 ((constCoeff_sub_one_apply 1 k l).symm.trans (by rw [sub_self]; rfl))
  obtain ⟨U, u⟩ := exists_thickening_of_isIntegralFamily rp (ρ := (1 : X.Q →* Matrix n n (PS p Empty))) fun k l I => ⟨continuous_const, fun q => by
    rw [constCoeff_sub_one_apply, Subsingleton.elim I 0, MonoidHom.one_apply, z, one_apply]; split_ifs <;> simp⟩
  have b : ∀ I, (cw (ev w) U y).trace I = 0 := fun I => by
    obtain ⟨L, e⟩ := (ev_ev an w).lin
    have a : (fun q => (U q).trace I) = ∑ k, fun q => U q k k I := funext fun q => by rw [trace_coeff_eq_sum_diag_coeff, Finset.sum_apply]
    have m : IsKilledByIteratedDifferences ⊤ (I.degree + 1) fun q => (U q).trace I := a ▸ (evP ⊤ _).sum_mem fun k _ => Pl_matrix_coeff_of_degree_lt u.1 (fun q k l => by
      rw [constCoeff_sub_one_apply, ← Finsupp.mapDomain_zero (f := Sum.inl), ← u.2.1, MonoidHom.one_apply, z, sub_self]) _ I k k (by omega)
    refine .trans ?_ (h w s _ _ m fun y z => by rw [map_mul, map_mul, trace_mul_comm])
    rw [e _ (mem_evS_of_unipotent an isOpen_univ m), a, map_sum, Finset.sum_apply, trace_coeff_eq_sum_diag_coeff]
    exact Finset.sum_congr rfl fun k _ => congrFun (e _ ((integralFamily_mem_evM rp u.1).1 k k I)) y
  refine B.eq_zero_of_polydiscEval_eq_zero_near ((B.mem_openPolydiscSubalgebra _).1 (sum_mem fun k _ => (B.mem_openPolydiscSubalgebra _).2 (((hasAnalyticCoeffBounds_rep rp f k k).op (ev_ev an w)).gw y))) (t := 0) (by simp) one_pos fun t c => ?_
  obtain ⟨r, m, g⟩ := (rp.2 p X σ n ρ f).2.2.2.2.2 t fun i => (c i).2
  obtain ⟨t', m'⟩ := exists_isSpecialisationAt_of_thickening rp u g
  exact (hasSum_trace_coeff_mul_monomial an rp f m w y).tsum_eq.trans ((hasSum_trace_coeff_mul_monomial an rp u.1 m' w y).unique (by simpa only [b, zero_mul] using hasSum_zero))
end ProPGrothendieck.SurfaceGroupOuterActions.K

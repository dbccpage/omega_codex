import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.StableLattice
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.InnerDerivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter MvPowerSeries
theorem bordered_det_of_det_ne_zero {K U F : Type} [Field K] {j : ℕ} (B : U → F → K) (u : Fin j → U) (f : Fin j → F) (h : (of fun i k => B (u i) (f k)).det ≠ 0) (g : F)
    (hg : ∀ v, (of fun i k : Fin (j + 1) => B (Fin.cons (α := fun _ => U) v u i) (Fin.cons (α := fun _ => F) g f k)).det = 0) : ∃ a : Fin j → K, ∀ v, B v g = ∑ k, a k * B v (f k) := by
  have iu := (isUnit_iff_isUnit_det _).2 (Ne.isUnit h)
  obtain ⟨a, ha⟩ := mulVec_surjective_iff_isUnit.2 iu fun i => B (u i) g
  refine ⟨a, fun v => ?_⟩
  obtain ⟨w, w0, e⟩ := exists_mulVec_eq_zero_iff.2 (hg v)
  have z : (fun k => w k.succ) = -w 0 • a := mulVec_injective_iff_isUnit.2 iu (funext fun i => by
    have := congrFun e i.succ
    rw [mulVec_smul, ha]
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, of_apply, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination this)
  have z' : ∀ k, w k.succ = -w 0 * a k := congrFun z
  have n : w 0 ≠ 0 := fun o => w0 (funext (Fin.cases o fun k => by rw [z', o]; simp))
  have := congrFun e 0
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, of_apply, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, z'] at this
  refine mul_left_cancel₀ n ?_
  rw [Finset.mul_sum, mul_comm, eq_neg_of_add_eq_zero_left this, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type}
theorem go_one (w : FreeMagma X.E) (f : X.F) : wd w f 1 = 0 := by
  induction w generalizing f with
  | ih1 e => exact Tendsto.limUnder_eq (by simp)
  | ih2 u v a b => exact show wd v (wd u f) 1 - wd u (wd v f) 1 = 0 by rw [a, b, sub_self]
theorem hasGeometricLetter_of_hasGeometricBracket {w : FreeMagma X.E} (h : HasGeometricBracket w) : HasGeometricLetter w := by
  induction w with
  | ih1 e => exact h.elim
  | ih2 u v a b => exact h.elim (fun o => .inl o.1) (Or.imp a b)
theorem ev_eq_zero_of_symbol_zero (an : LogarithmConvergenceBounds) (dc : StableLevelsAndProductFunctions) {w : GeometricWordSpace X} {c : ℕ} (h : HasLeadingTerm₃ w c 0) {f} (m : IsKilledByAugmentationPower ⊤ (c + 2) f) (q) : ev w f q = 0 := by
  obtain ⟨N, -, -, -, -, e, d⟩ := dc p X ⊤ isOpen_univ
  obtain rfl := e rfl
  refine mem_of_isClosed_of_generators_mem₄ ⟨⟨⟨{q | ∀ f, IsKilledByAugmentationPower ⊤ (c + 2) f → ev w f q = 0}, fun a b f m => ?_⟩, fun f _ => by simp [ev, Finsupp.sum, go_one]⟩,
    fun a f m => by rw [← ev_ev_inv]; exact a _ (d _ f m).2.1⟩ ?_ (fun i f m => by simpa using h f m i) q f m
  · obtain ⟨k, u, v, s, t⟩ := (d _ f m).2.2
    rw [(ev_ev an w).co (fun k => ⟨mem_evS_of_polynomialOnSubgroup an isOpen_univ (s k).1, mem_evS_of_polynomialOnSubgroup an isOpen_univ (s k).2⟩) (mem_evS_of_polynomialOnSubgroup an isOpen_univ m) t]
    exact Finset.sum_eq_zero fun k _ => by rw [a _ (s k).1, b _ (s k).2]; simp
  · show IsClosed {q | ∀ f, IsKilledByAugmentationPower ⊤ (c + 2) f → ev w f q = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun m => isClosed_eq ((ev_ev an w).pl ⊤ _ f isOpen_univ m).1 continuous_const
theorem go_kill (an : LogarithmConvergenceBounds) (li : WordsAreLogarithmCombinations) (dc : StableLevelsAndProductFunctions) {x : X.Q} {j : ℕ} (h : ∀ c, ¬ HasOrbitRank x c j) : ∃ i, ∀ w : GeometricWordSpace X, HasLeadingTerm₃ w i 0 → ∀ c f, IsKilledByAugmentationPower ⊤ c f → (∀ y z, f (y * z) = f (z * y)) → ev w f x = 0 := by
  induction j with
  | zero => exact (h 0 ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩).elim
  | succ j ih =>
    by_cases o : ∀ c, ¬ HasOrbitRank x c j
    · exact ih o
    obtain ⟨i, u, f, a, b⟩ : ∃ c, HasOrbitRank x c j := by simpa using o
    refine ⟨i, fun w s c g m k => ?_⟩
    have m1 := polynomialOnSubgroup_mono m le_rfl (Nat.le_add_right c i)
    have m2 := fun k => polynomialOnSubgroup_mono (a k).1 le_rfl (Nat.le_add_left i c)
    obtain ⟨r, e⟩ := bordered_det_of_det_ne_zero (fun (u : X.G) f => ActionLogarithm u.1 f x) u f b g fun v => not_not.1 fun q => h (c + i) ⟨_, _, Fin.cases ⟨m1, k⟩ fun k => ⟨m2 k, (a k).2⟩, q⟩
    have e' : ∀ v, HasGeometricBracket v → wd v g x = ∑ k, r k * wd v (f k) x := fun v o => by
      obtain ⟨y, t⟩ := li p X ⊤ (c + i) v isOpen_univ (hasGeometricLetter_of_hasGeometricBracket o)
      simp only [t _ m1, t _ (m2 _), Finsupp.sum, Finset.sum_apply, Pi.smul_apply, e, Finset.smul_sum, Finset.mul_sum, mul_smul_comm]
      exact Finset.sum_comm
    refine .trans (b := ∑ k, r k * ev w (f k) x) ?_ (Finset.sum_eq_zero fun k _ => by rw [ev_eq_zero_of_symbol_zero an dc s (polynomialOnSubgroup_mono (a k).1 le_rfl (by omega)), mul_zero])
    simp only [ev, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, e' _ (Subtype.prop _), Finset.smul_sum, Finset.mul_sum, mul_smul_comm]
    exact Finset.sum_comm
def degreeEulerOperator : PS p σ →+ PS p σ where
  toFun f I := (I.degree : ℂ_[p]) * f I
  map_zero' := funext fun _ => mul_zero _
  map_add' _ _ := funext fun _ => mul_add _ _ _
theorem go_mul (f g : PS p σ) : degreeEulerOperator (f * g) = degreeEulerOperator f * g + f * degreeEulerOperator g := MvPowerSeries.ext fun I => by
  classical
  have e : ∀ I (f : PS p σ), coeff I (degreeEulerOperator f) = (I.degree : ℂ_[p]) * coeff I f := fun _ _ => rfl
  simp only [map_add, coeff_mul, e, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x m => by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add, Nat.cast_add]; ring
theorem go_cst {f : PS p σ} (h : degreeEulerOperator f = 0) : f = C (constantCoeff f) := MvPowerSeries.ext fun I => by
  classical
  rw [coeff_C]
  split_ifs with o
  · rw [o]; rfl
  · exact (mul_eq_zero.1 (congrFun h I)).resolve_left (Nat.cast_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff _).1 o))
variable [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)}
theorem polynomial_coeff_of_degree_lt (f : IsIntegralResiduallyTrivial ρ) (o : ∀ q k l, (ρ q - 1) k l 0 = 0) (c : ℕ) : ∀ (I : σ →₀ ℕ) k l, I.degree < c → IsKilledByAugmentationPower ⊤ c fun q => ρ q k l I := by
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
theorem derivation_mul_inv_add_eq_zero {D} (h : De ρ D) (x : X.Q) : D x * ρ x⁻¹ + ρ x * D x⁻¹ = 0 := by
  rw [← h.2, mul_inv_cancel]
  simpa using h.2 1 1
variable (ρ) in
def goF (x : X.Q) : PS p σ := (ρ x).trace * (ρ x⁻¹).trace
theorem go_fam (an : LogarithmConvergenceBounds) (rp : FamiliesDerivationsFromGenerators) (dc : StableLevelsAndProductFunctions) [Finite σ] [Nonempty n] (f : IsIntegralResiduallyTrivial ρ) (o : ∀ q k l, (ρ q - 1) k l 0 = 0) {i : ℕ} (g : Gd ρ i) {x : X.Q}
    (h : ∀ w : GeometricWordSpace X, HasLeadingTerm₃ w i 0 → ∀ c f, IsKilledByAugmentationPower ⊤ c f → (∀ y z, f (y * z) = f (z * y)) → ev w f x = 0) : goF ρ x = C ((Fintype.card n : ℂ_[p]) ^ 2) := by
  obtain ⟨N, -, -, -, -, e, d⟩ := dc p X ⊤ isOpen_univ
  obtain rfl := e rfl
  have tc : ∀ (A : Matrix n n (PS p σ)) I, A.trace I = ∑ k, A k k I := fun A I => map_sum (coeff I) _ _
  have k : ∀ w : GeometricWordSpace X, HasLeadingTerm₃ w i 0 → (cw (ev w) ρ x).trace = 0 ∧ (cw (ev w) ρ x⁻¹).trace = 0 := fun w s => by
    obtain ⟨L, e⟩ := (ev_ev an w).lin
    have a : ∀ I, (fun q => (ρ q).trace I) = ∑ k, fun q => ρ q k k I := fun I => funext fun q => by rw [tc, Finset.sum_apply]
    have m : ∀ I : σ →₀ ℕ, IsKilledByAugmentationPower ⊤ (I.degree + 1) fun q => (ρ q).trace I := fun I => a I ▸ (evP ⊤ _).sum_mem fun k _ => polynomial_coeff_of_degree_lt f o _ I k k (by omega)
    have b : ∀ q I, (cw (ev w) ρ q).trace I = ev w (fun q => (ρ q).trace I) q := fun q I => by
      rw [e _ (mem_evS_of_polynomialOnSubgroup an isOpen_univ (m I)), a, map_sum, Finset.sum_apply, tc]
      exact Finset.sum_congr rfl fun k _ => congrFun (e _ ((rep_and_derivation_mem_evM rp f).1 k k I)) q
    refine ⟨funext fun I => (b _ I).trans (h w s _ _ (m I) fun y z => by rw [map_mul, map_mul, trace_mul_comm]), funext fun I => (b _ I).trans ?_⟩
    rw [← ev_ev_inv]
    exact h w s _ _ (d _ _ (m I)).2.1 fun y z => by rw [_root_.mul_inv_rev, _root_.mul_inv_rev, map_mul, map_mul, trace_mul_comm]
  have de : De ρ fun q => (ρ q).map degreeEulerOperator := ⟨fun k l I => (f k l I).1.const_mul _, fun x y => Matrix.ext fun k l => by
    simp only [map_mul, map_apply, mul_apply, Matrix.add_apply, map_sum, go_mul, Finset.sum_add_distrib]⟩
  obtain ⟨s, t, c, s0, cs, s', Z, s1, e⟩ := (g.2 _ de).2
  have k1 : ∀ q, q = x ∨ q = x⁻¹ → s' * (s * degreeEulerOperator (ρ q).trace - t q * (ρ q).trace) = 0 := fun q m => by
    have := congrArg trace (e q)
    rw [trace_smul, trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, trace_mul_comm, sub_self, Finsupp.sum, trace_sum, Finset.sum_eq_zero fun w u => by
      rw [trace_smul, show (cw (ev w) ρ q).trace = 0 from m.elim (· ▸ (k w (cs w u)).1) (· ▸ (k w (cs w u)).2), smul_zero], sub_zero, ← AddMonoidHom.map_trace] at this
    exact this
  have k2 : s' * (t x + t x⁻¹) = 0 := by
    have a := derivation_mul_inv_add_eq_zero (kf_in f Z).1 x
    have b : (c.sum fun w r => r • cw (ev w) ρ x) * ρ x⁻¹ + ρ x * (c.sum fun w r => r • cw (ev w) ρ x⁻¹) = 0 := by
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun w _ => by rw [smul_mul_assoc, mul_smul_comm, ← smul_add, derivation_mul_inv_add_eq_zero ((rp.2 p X σ n ρ f).2.1 w), smul_zero]
    have b' := derivation_mul_inv_add_eq_zero de x
    simp only [← e, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, ← map_mul, mul_inv_cancel, map_one] at a
    obtain ⟨j⟩ := ‹Nonempty n›
    replace a := congrFun (congrFun a j) j
    replace b := congrFun (congrFun b j) j
    replace b' := congrFun (congrFun b' j) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, Matrix.zero_apply] at a b b'
    linear_combination s' * s * b' - s' * b - a
  have t1 : ∀ q, constantCoeff (ρ q).trace = Fintype.card n := fun q => by
    rw [← sub_add_cancel (ρ q) 1, trace_add, map_add, trace_one, map_natCast, show constantCoeff (ρ q - 1).trace = 0 from (tc _ 0).trans (Finset.sum_eq_zero fun k _ => o q k k), zero_add]
  rw [go_cst (f := goF ρ x) (mul_left_cancel₀ (mul_ne_zero s1 s0) ?_), goF, map_mul, t1, t1, sq]
  rw [goF, go_mul]
  linear_combination (ρ x⁻¹).trace * k1 x (.inl rfl) + (ρ x).trace * k1 _ (.inr rfl) + (ρ x).trace * (ρ x⁻¹).trace * k2
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n]
theorem conj_symm_and_goF_eq {ρ ρ' : X.Q →* Matrix n n (PS p Empty)} (c : AreConjugateRepresentations ρ ρ') : AreConjugateRepresentations ρ' ρ ∧ ∀ x, goF ρ x = goF ρ' x := by
  obtain ⟨P, e⟩ := c
  have k : ∀ q, (ρ q).trace = (ρ' q).trace := fun q => by rw [(Units.eq_mul_inv_iff_mul_eq P).2 (e q), trace_mul_cycle, Units.inv_mul, one_mul]
  exact ⟨⟨P⁻¹, fun q => by rw [(Units.eq_mul_inv_iff_mul_eq P).2 (e q)]; simp [mul_assoc]⟩, fun x => by rw [goF, goF, k, k]⟩
theorem go_ev (ek : PowerSeriesEvaluationSubalgebra) [Finite σ] [Nonempty n] {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralResiduallyTrivial ρ) (x : X.Q) (N : ℂ_[p]) : (goF ρ x = C N → ∀ t ρ', IsSpecializationAt ρ t ρ' → constantCoeff (goF ρ' x) = N) ∧
    ∀ t ρ1, ∀ η > 0, IsSpecializationAt ρ t ρ1 → (∀ ρ', IsIntegralResiduallyTrivial ρ' → AreCloseRepresentations η ρ' ρ1 → constantCoeff (goF ρ' x) = N) → goF ρ x = C N := by
  obtain ⟨A, e, a, b⟩ := ek.1 p σ
  have m : ∀ q k l, ρ q k l ∈ A := fun q k l => (a _).2 fun r h h' => ⟨1, fun I => ((f k l I).2 q).1.trans (by
    rw [one_mul]; exact one_le_pow₀ ((one_le_inv₀ h').2 h.le))⟩
  have v : ∀ t ρ', IsSpecializationAt ρ t ρ' → ∀ q k l, e t ⟨_, m q k l⟩ = constantCoeff (ρ' q k l) := fun t ρ' h q k l => ((b t h.1).1 ⟨_, m q k l⟩).1.unique (h.2 q k l)
  obtain ⟨G, g1, g2⟩ : ∃ G : A, G.1 = goF ρ x - C N ∧ ∀ t ρ', IsSpecializationAt ρ t ρ' → e t G = constantCoeff (goF ρ' x) - N :=
    ⟨(∑ k, ⟨_, m x k k⟩) * (∑ k, ⟨_, m x⁻¹ k k⟩) - algebraMap _ _ N, by simp [goF, trace]; rfl, fun t ρ' h => by simp [goF, trace, v t ρ' h]⟩
  refine ⟨fun h t ρ' k => ?_, fun t ρ1 η h k u => by_contra fun o => ?_⟩
  · rw [← sub_eq_zero, ← g2 t ρ' k, show G = 0 from Subtype.ext (by rw [g1, h, sub_self]; rfl), map_zero]
  choose ε e0 he using fun j : X.I × n × n => ((b t k.1).1 ⟨_, m (X.z j.1) j.2.1 j.2.2⟩).2.1 η h
  obtain ⟨δ, d0, d⟩ := ((show ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < δ from self_mem_nhdsWithin).and
    (eventually_all.2 fun j => show ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ ∈ Set.Ioc 0 (ε j) from Ioc_mem_nhdsGT (e0 j))).exists
  obtain ⟨s, s1, s2⟩ := ((b t k.1).1 G).2.2 (fun z => o (sub_eq_zero.1 (by rw [← g1, z]; rfl))) δ d0
  obtain ⟨r, r1, r2⟩ := ek.2 p X σ n ρ f s fun i => (s1 i).2
  refine s2 (by
    rw [g2 s r r1, u r r2 fun i k' l => ?_, sub_self]
    have := he (i, k', l) s fun j => (s1 j).1.trans (d _).2
    rwa [v s r r1, v t ρ1 k] at this)
theorem go_reg (an : LogarithmConvergenceBounds) {x : X.Q} (h : x ≠ 1) : ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (_ : Nonempty n) (s : X.Q →* Matrix n n (PS p Empty)), IsIntegralResiduallyTrivial s ∧ (s x).trace = 0 ∧ (s x⁻¹).trace = 0 := by
  classical
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton (Set.mem_compl_singleton_iff.2 h.symm)
  have := Fintype.ofFinite (X.Q ⧸ N.toSubgroup)
  let r : X.Q →* Matrix (X.Q ⧸ N.toSubgroup) (X.Q ⧸ N.toSubgroup) ℂ_[p] :=
    ⟨⟨fun q => of fun k l => if k = q * l then 1 else 0, Matrix.ext fun k l => by simp [one_apply]⟩, fun a b => Matrix.ext fun k l => by simp [mul_apply, mul_assoc]⟩
  have c : ∀ k l, IsLocallyConstant fun q => r q k l := fun k l =>
    ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk (N := N.toSubgroup))).comp fun q => if k = q * l then (1 : ℂ_[p]) else 0
  obtain ⟨P, u⟩ := M.in_tr an r c
  let s : X.Q →* Matrix (X.Q ⧸ N.toSubgroup) (X.Q ⧸ N.toSubgroup) ℂ_[p] := ⟨⟨fun q => P⁻¹.1 * r q * P.1, by simp⟩, fun a b => by simp [mul_assoc]⟩
  have t : ∀ q ∉ N.toSubgroup, ((s q).map (C (σ := Empty))).trace = 0 := fun q m => by
    rw [← AddMonoidHom.map_trace, show (s q).trace = 0 from ?_, map_zero]
    refine (trace_mul_cycle _ _ _).trans ?_
    rw [Units.mul_inv, one_mul]
    exact Finset.sum_eq_zero fun k _ => if_neg fun e => m ((QuotientGroup.eq_one_iff q).1 (right_eq_mul.1 e))
  have xN : x ∉ N.toSubgroup := fun m => hN m rfl
  refine ⟨_, this, inferInstance, inferInstance, (C (σ := Empty)).mapMatrix.toMonoidHom.comp s, fun k l I => ?_, t _ xN, t _ (mt inv_mem_iff.1 xN)⟩
  obtain rfl : I = 0 := Subsingleton.elim _ _
  have e : ∀ A : Matrix (X.Q ⧸ N.toSubgroup) (X.Q ⧸ N.toSubgroup) ℂ_[p], (C (σ := Empty)).mapMatrix A k l 0 = A k l := fun A => constantCoeff_C (σ := Empty) _
  refine ⟨(((continuous_const.matrix_mul (continuous_matrix fun k l => (c k l).continuous)).matrix_mul continuous_const).matrix_elem k l).congr fun q => (e (s q)).symm, fun q => ⟨?_, ?_⟩⟩
  · refine (congrArg _ (e (s q))).trans_le ?_
    rw [← sub_add_cancel (s q) 1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (u q k l).le (by rw [one_apply]; split_ifs <;> simp))
  · have := e (s q - 1)
    rw [map_sub, map_one] at this
    exact (congrArg _ this).trans_lt (u q k l)
end
theorem go : LogarithmConvergenceBounds → WordsAreLogarithmCombinations → FamiliesDerivationsFromGenerators → RankAtLeastThreeRepresentation → IntegralFamilyIdentityPrinciple → FamilyThickening → TriangularFamily → PowerSeriesEvaluationSubalgebra → StableLevelsAndProductFunctions → UnboundedOrbitRank := by
  intro an li rp ar id th yf ek dc p _ X x h j
  by_contra! o
  obtain ⟨i, k⟩ := go_kill an li dc o
  obtain ⟨n, _, _, _, si, f, z, z'⟩ := go_reg an h
  obtain ⟨ρ0, t, ρ1, ρ2, a1, a2, a3, a4, a5, a6, -⟩ := yf p X _ n si f
  have n0 := Fintype.card_pos (α := n)
  have c : 3 ≤ Fintype.card (n ⊕ Option n) := by simp; omega
  obtain ⟨-, α, t', b1, b2, -, b3⟩ := ar p X _ ρ2 i c a3 a4
  obtain ⟨-, d, ρ, c1, c2, ⟨η, e0, c3⟩, c4⟩ := exists_good_thickening_through_conjugate rp ar id th c b1 b3 a3 a4 ⟨1, by simp⟩ i
  have F := go_fam an rp dc c1 (fun q k l => by
    have : constantCoeff (α q k l - (1 : Matrix _ _ _) k l) = 0 := b2 q k l
    show constantCoeff (ρ q k l - (1 : Matrix _ _ _) k l) = 0
    rw [map_sub, show constantCoeff (ρ q k l) = constantCoeff (α q k l) from ((c2 q k l 0).trans (by rw [Finsupp.mapDomain_zero]; rfl)).symm, ← this, map_sub, one_apply, one_apply]
    split_ifs <;> simp) c4 k
  obtain ⟨ε, e1, w⟩ := exists_nb_conj_of_conj rp a3 (conj_symm_and_goF_eq a5).1 e0
  have := congrArg constantCoeff ((go_ev ek a1 x _).2 t ρ1 ε e1 a2 fun r u v => by
    obtain ⟨r', d1, d2, d3⟩ := w r u v
    obtain ⟨s, d4⟩ := c3 r' d1 d2
    rw [(conj_symm_and_goF_eq d3).2]
    exact (go_ev ek c1 x _).1 F s r' d4)
  have e : ∀ q, (si q).trace = 0 → constantCoeff (ρ0 q).trace = Fintype.card (Option n) := fun q u => by
    rw [show constantCoeff (ρ0 q).trace = constantCoeff (fromBlocks (si q) 0 0 (1 : Matrix (Option n) (Option n) _)).trace by
      simp only [trace, map_sum]; exact Finset.sum_congr rfl fun k _ => a6 q k k, trace, Fintype.sum_sum_type]
    simpa [trace] using congrArg constantCoeff u
  rw [goF, map_mul, e _ z, e _ z', constantCoeff_C, Fintype.card_sum] at this
  norm_cast at this
  nlinarith
end ProPGrothendieck.SurfaceGroupOuterActions.B

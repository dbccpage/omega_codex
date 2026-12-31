import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.PowerSeries.CocycleBound

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions PowerSeries Filter Multiplicative
theorem p2_co {K : Type} [Field K] {g : K⟦X⟧} (h : constantCoeff g = 0) (f : K⟦X⟧) (n : ℕ) : coeff n (f.subst g) = ∑ d ∈ Finset.range (n + 1), coeff d f * coeff n (g ^ d) := by
  rw [coeff_subst' (.of_constantCoeff_zero' h), finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · rfl
  · intro d m
    by_contra u
    exact m (by beta_reduce; rw [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 h) d) n (by simpa using u), smul_zero])
theorem p2_fix {K : Type} [Field K] {g f : K⟦X⟧} (h : constantCoeff g = 0) (s : ∀ n, coeff 1 g ^ (n + 1) ≠ 1) (e : f.subst g = f) : f = C (coeff 0 f) := by
  obtain ⟨u, rfl⟩ := X_dvd_iff.2 h
  have k (n : ℕ) : coeff (n + 1) f = 0 := by
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    have := p2_co h f (n + 1)
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero fun d m => by rw [ih d (Finset.mem_range.1 m), zero_mul], mul_pow X u (n + 1), coeff_X_pow_mul'] at this
    have t := s n
    rw [coeff_succ_X_mul] at t
    simp [coeff_one] at this t
    by_contra z
    exact t (mul_left_cancel₀ z (this.symm.trans (mul_one _).symm))
  ext n
  cases n <;> simp [k, coeff_C]
theorem p2_end (la : LA) {p : ℕ} [Fact p.Prime] {s : ℕ} (s1 : 1 < s) {β : ℂ_[p]⟦X⟧} {k : ℂ_[p]} (bd : ∀ n, ‖coeff n β‖ ≤ 1)
    (r : (s : ℂ_[p]⟦X⟧) ^ 2 * X ^ 2 * β.subst ((1 + X) ^ s - 1 : ℂ_[p]⟦X⟧) = ((1 + X) ^ s - 1) ^ 2 * (C k * X ^ 2 + β)) : constantCoeff β = 0 := by
  have : CharZero ℂ_[p] := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  set g : ℂ_[p]⟦X⟧ := (1 + X) ^ s - 1 with hg
  have g0 : constantCoeff g = 0 := by simp [hg]
  have gs := HasSubst.of_constantCoeff_zero' g0
  have g1 : coeff 1 g = s := by simp [hg, coeff_one_pow, coeff_one]
  have gn : g ≠ 0 := fun z => by rw [z, map_zero] at g1; exact Nat.cast_ne_zero.2 (by omega) g1.symm
  let φ : ℂ_[p]⟦X⟧ →ₐ[ℂ_[p]] ℂ_[p]⟦X⟧ := substAlgHom gs
  have φe (y) : φ y = y.subst g := congrFun (coe_substAlgHom gs) y
  have φX : φ X = g := (φe _).trans (subst_X gs)
  rw [← φe] at r
  have t1 : (1 + X) * derivative (R := ℂ_[p]) (log ℂ_[p]) = 1 := by
    rw [deriv_log, mul_comm]; convert mk_one_mul_one_sub_eq_one ℂ_[p] |> congrArg (rescale (-1 : ℂ_[p])) using 1
    · rw [map_mul]; congr 1
      · ext n; simp
      · simp [rescale_neg_one_X]
    · simp
  have x1 : (1 + X : ℂ_[p]⟦X⟧) ≠ 0 := left_ne_zero_of_mul_eq_one t1
  have φt : φ (log ℂ_[p]) = s * log ℂ_[p] := derivative.ext (mul_left_cancel₀ x1 (by
    have := congrArg φ t1
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    rw [map_mul, map_add, map_one, φX] at this
    rw [φe, derivative_subst gs, ← φe, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, hg, map_sub, Derivation.leibniz_pow]
    rw [hg, hn] at this
    simp only [hn, map_add, Derivation.map_one_eq_zero, derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.succ_sub_one]
    rw [pow_succ] at this
    linear_combination (n.succ : ℂ_[p]⟦X⟧) * (this - t1))) (by rw [φe, map_mul, constantCoeff_log, mul_zero]; exact constantCoeff_subst_eq_zero g0 _ constantCoeff_log)
  obtain ⟨T, hT⟩ := X_dvd_iff.2 (constantCoeff_log (A := ℂ_[p]))
  have T0 : constantCoeff T = 1 := by simpa [hT] using coeff_one_log (A := ℂ_[p])
  have sn (n : ℕ) : (s : ℂ_[p]) ^ (n + 1) ≠ 1 := by exact_mod_cast (Nat.one_lt_pow n.succ_ne_zero s1).ne'
  have B : C (k / (s ^ 2 - 1)) * ((s : ℂ_[p]⟦X⟧) ^ 2 - 1) = C k := by
    rw [← map_natCast (C (R := ℂ_[p])), ← map_pow, ← map_one C, ← map_sub, ← map_mul, div_mul_cancel₀ _ (sub_ne_zero.2 (sn 1))]
  have φT : g * φ T = (s : ℂ_[p]⟦X⟧) * (X * T) := by rw [← φX, ← map_mul, ← hT, φt]
  have fx := p2_fix (f := T ^ 2 * β - C (k / (s ^ 2 - 1)) * log ℂ_[p] ^ 2) g0 (g1 ▸ sn) ((φe _).symm.trans (mul_left_cancel₀ (pow_ne_zero 2 gn) (by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, φt, show φ (C _) = C _ from φ.commutes _, hT]
    linear_combination φ β * (g * φ T + (s : ℂ_[p]⟦X⟧) * (X * T)) * φT + T ^ 2 * r - g ^ 2 * (X * T) ^ 2 * B)))
  have := la p (log ℂ_[p]) (log ℂ_[p] * β) (.X ^ 2) (.C (constantCoeff β) + .C (k / (s ^ 2 - 1)) * .X ^ 2) constantCoeff_log t1 (SurfaceGroupOuterActions.B.gw_mul₂
    (gw_of_norm_coeff_le_quadratic fun n => (bound_of_one_add_X_mul_derivative (c := 1) zero_le_one t1 (by simp) (fun n => by rw [coeff_one]; split_ifs <;> simp; positivity) n).trans (le_add_of_nonneg_right zero_le_one))
    (gw_of_norm_coeff_le_quadratic (c := 1) fun n => (bd n).trans (by simp))) (by simp) (by
      simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul, map_pow, T0, constantCoeff_log] at fx
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.coe_pow, Polynomial.coe_X, ← C_eq_algebraMap]
      rw [map_one, map_zero] at fx
      linear_combination X ^ 2 * fx + (log ℂ_[p] + X * T) * β * hT)
  simpa using this
variable {p : ℕ} [Fact p.Prime] {Q : Type} [TopologicalSpace Q]
def hasContinuousCoeffs (d : Q → ℂ_[p]⟦X⟧) : Prop := ∀ I, Continuous fun y => d y I
theorem hasContinuousCoeffs.mul {d : Q → ℂ_[p]⟦X⟧} (h : hasContinuousCoeffs d) (k : ℂ_[p]⟦X⟧) : hasContinuousCoeffs fun y => k * d y := SurfaceGroupOuterActions.M.mk_cm (a := fun _ => k) (fun _ => continuous_const) h
theorem hasContinuousCoeffs.sub {d e : Q → ℂ_[p]⟦X⟧} (h : hasContinuousCoeffs d) (k : hasContinuousCoeffs e) : hasContinuousCoeffs fun y => d y - e y := fun I => (h I).sub (k I)
theorem hasContinuousCoeffs.cmp {d : Q → ℂ_[p]⟦X⟧} (h : hasContinuousCoeffs d) {g : Q → Q} (k : Continuous g) : hasContinuousCoeffs fun y => d (g y) := fun I => (h I).comp k
theorem hasContinuousCoeffs.cl {d e : Q → ℂ_[p]⟦X⟧} (h : hasContinuousCoeffs d) (k : hasContinuousCoeffs e) : IsClosed {y | d y = e y} := SurfaceGroupOuterActions.M.mk_cl h k
variable [Group Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {a b : Fin 1 → Q}
theorem cocycle_proportional_coboundary_of_relator_eq_zero (hP : ProP p Q) (f : SurfaceActionLimitTower.F2 p a b) (ψ : Q →* ℂ_[p]⟦X⟧) (d : Q → ℂ_[p]⟦X⟧) (u : hasContinuousCoeffs ψ) (u' : hasContinuousCoeffs d) (v : ∀ y z, d (y * z) = d y + ψ y * d z) (w : ψ (b 0) = 1) (x : d (rel a b) = 0) :
    ∀ q, (ψ (a 0) - 1) * d q = d (a 0) * (ψ q - 1) := mem_of_isClosed_mul_mem_generators hP f {q | (ψ (a 0) - 1) * d q = d (a 0) * (ψ q - 1)} ((u'.mul (ψ (a 0) - 1)).cl ((u.sub (e := fun _ => 1) fun _ => continuous_const).mul (d (a 0)))) (by simp [show d 1 = 0 by simpa using v 1 1])
  (fun y i z j => by simp only [Set.mem_setOf_eq, v, map_mul] at i j ⊢; linear_combination i + ψ y * j) (mul_comm _ _) (by rw [cocycle_relator_eq a b ψ v, w] at x; simpa [w] using x)
theorem p2_main (la : LA) [T2Space Q]
    (hP : ProP p Q) (f : SurfaceActionLimitTower.F2 p a b) (G : Subgroup (MulAut Q)) (ch : Q →* ℂ_[p]⟦X⟧) (c : Q → ℂ_[p]⟦X⟧) (hG : ∀ e ∈ G, Continuous e ∧ e (rel a b) = rel a b) (op : HasOpenImageGenusOne p a b G)
    (t : ∀ I, (Continuous fun y => ch y I) ∧ Continuous fun y => c y I) (h1 : ch (a 0) = 1 + X) (h2 : ch (b 0) = 1) (h3 : c (a 0) = 0) (h4 : c (b 0) = 1) (h : ∀ y z, c (y * z) = c y + ch y * c z)
    (H : ∀ e ∈ G, Tr p e → ∃ k : ℂ_[p], c (e (a 0)) = k • X ^ 2) : False := by
  have hp := (Fact.out : p.Prime)
  have : CharZero ℂ_[p] := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  obtain ⟨l, m, e, cl, cm, ce, e1, ⟨l1, l2, m1, m2⟩, fm, mv⟩ := exists_acts_on_characters_by_congruent_matrix hP f
  obtain ⟨N, hN⟩ := mv G (fun g u => (hG g u).1) op
  clear mv op
  have ta : hasContinuousCoeffs ch := fun I => (t I).1
  have tb : hasContinuousCoeffs c := fun I => (t I).2
  have c1 : c 1 = 0 := by simpa using h 1 1
  have fa : ∀ q, ch q = ch (e (l q)) := mem_of_isClosed_mul_mem_generators hP f {q | ch q = ch (e (l q))} (ta.cl (ta.cmp (g := fun q => e (l q)) (ce.comp cl))) (by simp) (fun x u y v => by simp only [Set.mem_setOf_eq, map_mul]; exact congrArg₂ _ u v)
    (by simp [l1, e1]) (by simp [l2, h2])
  have co := cocycle_proportional_coboundary_of_relator_eq_zero hP f
  have cx : c (rel a b) = X := by rw [cocycle_relator_eq a b ch h, h1, h3, h4]; simp
  have kp (g : MulAut Q) (k : ∀ q, l (g q) = l q) (q) : ch (g q) = ch q := by rw [fa, k, ← fa]
  have un (g) (u : g ∈ G) (k : ∀ q, l (g q) = l q) (q) : X * (c (g q) - c q) = c (g (a 0)) * (ch q - 1) := by
    simpa [h1, h3] using co ch (fun q => c (g q) - c q) ta ((tb.cmp (hG g u).1).sub tb) (fun y z => by simp only [map_mul, h, kp g k]; ring) h2 (by simp [(hG g u).2]) q
  have ad (g g' : MulAut Q) (u : g ∈ G) (k : ∀ q, l (g q) = l q) (k' : ∀ q, l (g' q) = l q) : c (g (g' (a 0))) = c (g (a 0)) + c (g' (a 0)) := by
    have := un g u k (g' (a 0))
    rw [kp g' k', h1, add_sub_cancel_left, mul_comm, mul_left_inj' X_ne_zero] at this
    linear_combination this
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + p ^ (N + 1) := ⟨_, rfl⟩
  have d1 : (p : ℤ_[p]) ^ N ∣ s - 1 := ⟨p, by simp [hs, pow_succ]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ_[p], s * σ = 1 := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp [hs, pow_succ]))).exists_right_inv
  obtain ⟨u, mu, hu⟩ := hN 1 (p ^ N) 0 1 (by simp) (by simp) dvd_rfl (by simp) (by simp)
  obtain ⟨τ, mτ, hτ⟩ := hN s 0 0 σ (by simpa using hσ) d1 (by simp) (by simp) (by convert d1.mul_left (-σ) using 1; linear_combination hσ)
  simp only [one_mul, zero_mul, add_zero, zero_add] at hu hτ
  have lu (q) : l (u q) = l q := (hu q).1
  have hv (q) : l ((τ * u * τ⁻¹) q) = l q ∧ (m ((τ * u * τ⁻¹) q)).toAdd = σ ^ 2 * p ^ N * (l q).toAdd + (m q).toAdd := by
    obtain ⟨q, rfl⟩ := τ.surjective q
    simp only [MulAut.mul_apply, MulAut.inv_apply_self]
    exact ⟨toAdd.injective (by rw [(hτ _).1, (hτ _).1, lu]), by simp only [hτ, hu]; linear_combination (-σ * p ^ N * (l q).toAdd) * hσ⟩
  have mv : τ * u * τ⁻¹ ∈ G := mul_mem (mul_mem mτ mu) (inv_mem mτ)
  have vτ : (τ * u * τ⁻¹) (τ (a 0)) = τ (u (a 0)) := by simp
  generalize τ * u * τ⁻¹ = v at hv mv vτ
  have pw (n : ℕ) : (∀ q, l ((v ^ n) q) = l q ∧ (m ((v ^ n) q)).toAdd = n * (σ ^ 2 * p ^ N) * (l q).toAdd + (m q).toAdd) ∧ c ((v ^ n) (a 0)) = (n : ℂ_[p]⟦X⟧) * c (v (a 0)) := by
    induction n with
    | zero => simp [h3]
    | succ n ih =>
      simp only [pow_succ', MulAut.mul_apply, ad v _ mv (fun q => (hv q).1) fun q => (ih.1 q).1, hv, ih.1, ih.2]
      exact ⟨fun q => ⟨trivial, by push_cast; ring⟩, by push_cast; ring⟩
  have w1 (q) : l ((v ^ s ^ 2 * u⁻¹) q) = l q ∧ m ((v ^ s ^ 2 * u⁻¹) q) = m q := by
    obtain ⟨q, rfl⟩ := u.surjective q
    simp only [MulAut.mul_apply, MulAut.inv_apply_self, (pw _).1, lu]
    exact ⟨trivial, toAdd.injective (by rw [((pw _).1 q).2, (hu q).2, Nat.cast_pow]; linear_combination ((s * σ + 1) * p ^ N * (l q).toAdd) * hσ)⟩
  obtain ⟨k, hk⟩ := H _ (mul_mem (pow_mem mv (s ^ 2)) (inv_mem mu)) fun j cj q => toAdd.injective (by rw [fm j cj, fm j cj q, (w1 q).1, (w1 q).2])
  have r1 := ad _ u (mul_mem (pow_mem mv (s ^ 2)) (inv_mem mu)) (fun q => (w1 q).1) lu
  rw [show c ((v ^ s ^ 2 * u⁻¹) (a 0)) = C k * X ^ 2 from hk.trans (smul_eq_C_mul _ _), MulAut.mul_apply, MulAut.inv_apply_self, (pw _).2, Nat.cast_pow] at r1
  have s1 : 1 < s := by simp [hs, hp.pos]
  obtain ⟨g, hg⟩ : ∃ g : ℂ_[p]⟦X⟧, g = (1 + X) ^ s - 1 := ⟨_, rfl⟩
  have g0 : constantCoeff g = 0 := by simp [hg]
  have gs := HasSubst.of_constantCoeff_zero' g0
  have g1 : coeff 1 g = s := by simp [hg, coeff_one_pow, coeff_one]
  have gn : g ≠ 0 := fun z => by rw [z, map_zero] at g1; exact Nat.cast_ne_zero.2 (by omega) g1.symm
  obtain ⟨φ, φe⟩ : ∃ φ : ℂ_[p]⟦X⟧ →ₐ[ℂ_[p]] ℂ_[p]⟦X⟧, ∀ y, φ y = y.subst g := ⟨substAlgHom gs, congrFun (coe_substAlgHom gs)⟩
  have φX : φ X = g := (φe _).trans (subst_X gs)
  have φc (d : Q → ℂ_[p]⟦X⟧) (j : hasContinuousCoeffs d) : hasContinuousCoeffs fun y => φ (d y) := fun I => by
    rw [Finsupp.unique_single I]
    show Continuous fun y => coeff (I default) (φ (d y))
    simp only [φe, p2_co g0]
    exact continuous_finsetSum _ fun i _ => (j (.single () i)).mul continuous_const
  have τa : ch (τ (a 0)) - 1 = g := by rw [fa, show l (τ (a 0)) = ofAdd 1 ^ s from toAdd.injective (by simp [hτ, l1]), map_pow, map_pow, e1, h1, hg]
  have τb : ch (τ (b 0)) = 1 := by rw [fa, show l (τ (b 0)) = 1 from toAdd.injective (by simp [hτ, l2]), map_one, map_one]
  have ct := (hG τ mτ).1
  have τφ : ∀ q, φ (ch q) = ch (τ q) := mem_of_isClosed_mul_mem_generators hP f {q | φ (ch q) = ch (τ q)} ((φc _ ta).cl (ta.cmp ct)) (by simp) (fun x i y j => by simp only [Set.mem_setOf_eq, map_mul]; exact congrArg₂ _ i j)
    (by simp only [Set.mem_setOf_eq, h1, map_add, map_one, φX, ← τa]; ring) (by simp [h2, τb])
  have r2 := co (ch.comp τ.toMonoidHom) (fun q => g * c (τ q) - X * φ (c q)) (ta.cmp ct) (((tb.cmp ct).mul g).sub ((φc _ tb).mul X))
    (fun y z => by simp only [map_mul, map_add, h, τφ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]; ring) τb
    (by simp only [(hG τ mτ).2, cx, φX]; ring) (u (a 0))
  have r3 := un v mv (fun q => (hv q).1) (τ (a 0))
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, show ch (τ (u (a 0))) = ch (τ (a 0)) by rw [← τφ, kp u lu, τφ], τa, h3, map_zero] at r2
  rw [vτ, τa] at r3
  have b0 := mem_of_isClosed_mul_mem_generators hP f {q | constantCoeff (ch q) = 1 ∧ constantCoeff (c q) = zC p (m q).toAdd} ((isClosed_eq (f := fun q => constantCoeff (ch q)) (ta 0) continuous_const).inter
    (isClosed_eq (f := fun q => constantCoeff (c q)) (tb 0) (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp cm))) (by simp [c1])
    (fun x i y j => by simp only [Set.mem_setOf_eq, h, map_mul, map_add, toAdd_mul, one_mul, and_self, i.1, i.2, j.1, j.2]) (by simp [h1, h3, m1]) (by simp [h2, h4, m2]) (u (a 0))
  have := p2_end la s1 (k := k) (fun n => (norm_character_cocycle_coeff_le_one₂ hP f t h1 h2 h3 h4 h (u (a 0)) _).2) (by
    rw [← hg, ← φe]
    exact mul_left_cancel₀ gn (by linear_combination -(s : ℂ_[p]⟦X⟧) ^ 2 * X * r2 + (s : ℂ_[p]⟦X⟧) ^ 2 * g ^ 2 * r3 + g ^ 3 * r1))
  simp [b0.2, (hu _).2, l1, m1, hp.ne_zero] at this
theorem le_P2 : LA → P2 := fun la _ _ _ _ _ _ _ _ _ _ _ _ _ hP f _ _ => p2_main la hP f
end ProPGrothendieck.SurfaceGroupOuterActions.K.E

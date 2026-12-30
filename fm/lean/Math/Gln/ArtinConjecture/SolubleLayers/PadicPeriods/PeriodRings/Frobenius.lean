import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin PeriodModulesAndTowers PeriodModulesAndTowers.PeriodRingRegularity Ideal
namespace ArtinSoluble.P.DeRhamPeriods₂.Frob
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem ringHom_ext_bmax_integral {T : Type} [CommRing T] (h0 : ∀ x : T, p * x = 0 → x = 0)
    (h1 : ∀ x : T, (∀ n, (p : T) ^ n ∣ x) → x = 0) (f g : AmaxWithCoefficients p ℤ_[p] →+* T)
    (hb : ∀ a, f (aM p _ (iR p _ a)) = g (aM p _ (iR p _ a))) (z) : f z = g z := by
  have e1 : ∀ r, f (aM p _ r) = g (aM p _ r) := fun r => by
    obtain ⟨x, rfl⟩ := (BreuilKisin.BoundedProjections.iR_padicInt_bijective₂ (BreuilKisin.fn p)).2 r
    exact hb x
  have e2 : ∀ y, f (m0 p _ y) = g (m0 p _ y) := fun y => by
    obtain ⟨n, hn⟩ := M0_rep y
    obtain ⟨j, -, e⟩ := hn n le_rfl
    have := e1 j
    rw [← m0_a0, ← e] at this
    simp only [map_mul, map_pow, map_natCast] at this
    exact sub_eq_zero.1 (Reg.eq_zero_of_pow_mul_eq_zero₃ (a := (p : T)) (b := 1) ⟨h0, by simp⟩ n _ (by linear_combination this))
  refine sub_eq_zero.1 (h1 _ fun n => ?_)
  obtain ⟨y, c, hc⟩ := M_dense z n
  exact ⟨f c - g c, by simp [sub_eq_iff_eq_add'.1 hc, e2]; ring⟩
theorem bmax_integral_eq_zero_of_prime_mul_eq_zero (x : AmaxWithCoefficients p ℤ_[p]) (h : p * x = 0) : x = 0 := amax_p_pow_mul_cancel (n := 1) (by simpa using h)
theorem exists_frobenius_ringHom_acris : ∃ G : AmaxWithCoefficients p ℤ_[p] →+* Acris p, ∀ b, G (aM p _ (iR p _ b)) = aC (φA b) := by
  have := acris_isAdicComplete_span_p (p := p)
  let e : Ainf p ≃+* AinfWithCoefficients p ℤ_[p] := RingEquiv.ofBijective (iR p ℤ_[p]) (BreuilKisin.BoundedProjections.iR_padicInt_bijective₂ (BreuilKisin.fn p))
  let g0 : AinfWithCoefficients p ℤ_[p] →+* Acris p := (aC.comp φA : Ainf p →ₐ[ℤ_[p]] Acris p).toRingHom.comp e.symm.toRingHom
  have g1 : ∀ b, g0 (iR p _ b) = aC (φA b) := fun b => congrArg (fun z => aC (φA z)) (e.symm_apply_apply b)
  obtain ⟨G, Ga⟩ := ex_M acris_eq_zero_of_p_mul_eq_zero₂ g0 fun b hb => by rw [g1]; exact φJ hb
  exact ⟨G, fun b => by rw [Ga, g1]⟩
def psM : AmaxWithCoefficients p ℤ_[p] →+* Acris p := (exists_frobenius_ringHom_acris (p := p)).choose
theorem psM_ainf_eq_frobenius (b : Ainf p) : psM (aM p _ (iR p _ b)) = aC (φA b) := (exists_frobenius_ringHom_acris (p := p)).choose_spec b
theorem cM_ps (z) : cM p ℤ_[p] (psM z) = (mφ p ℤ_[p]).M z :=
  ringHom_ext_bmax_integral bmax_integral_eq_zero_of_prime_mul_eq_zero (fun _ => M_haus) ((cM p ℤ_[p]).comp psM) (mφ p ℤ_[p]).M (fun b => by
    simp only [RingHom.comp_apply]
    rw [psM_ainf_eq_frobenius, φM_i]
    exact cM_alg _) z
def psB : BmaxPlusWithCoefficients p ℤ_[p] →+* Bcris p :=
  IsLocalization.Away.lift (p : AmaxWithCoefficients p ℤ_[p]) (g := (cB (p := p) : Acris p →+* Bcris p).comp psM) (by rw [map_natCast]; exact isUnit_p_bcris)
theorem psB_mB_eq (z : AmaxWithCoefficients p ℤ_[p]) : psB (mB p _ z) = cB (psM z) := IsLocalization.Away.lift_eq _ _ _
theorem psB_ainf_eq_frobenius (b : Ainf p) : psB (iB ℤ_[p] b) = cB (aC (φA b)) := by rw [← psM_ainf_eq_frobenius, ← psB_mB_eq]; rfl
theorem isUnit_psB_t : IsUnit (psB (tB p ℤ_[p])) := by
  rw [((t_mu (A := ℤ_[p])).map psB).isUnit_iff]
  change IsUnit (psB (iB ℤ_[p] _))
  rw [psB_ainf_eq_frobenius]
  exact mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)
theorem βT_ps (x : BmaxPlusWithCoefficients p ℤ_[p]) : βT ℤ_[p] (psB x) = bT p _ (fB ℤ_[p] x) := by
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p]))
    (j := (βT ℤ_[p]).toRingHom.comp psB) (k := (bT p ℤ_[p]).comp (fB ℤ_[p])) (RingHom.ext fun z => ?_)) x
  change βT ℤ_[p] (psB (mB p _ z)) = bT p _ ((mφ p ℤ_[p]).B (mB p _ z))
  rw [psB_mB_eq, βT_c, cM_ps, Mor.B_alg]
end
end ArtinSoluble.P.DeRhamPeriods₂.Frob

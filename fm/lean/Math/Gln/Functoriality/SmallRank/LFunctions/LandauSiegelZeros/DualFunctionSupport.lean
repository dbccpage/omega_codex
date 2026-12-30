import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.LevelsAndExponents
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.Integrands
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.UnramifiedPrincipalSeries
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.L.DualFunctionSupport
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.WeilRepresentationPresentation BaseChangeAndInduction BaseChangeAndInduction.S3
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m r : ℕ} {χ ψ : AddChar (Fv F v) Circle}
theorem ser_lim {b : ℤ → ℂ} {Z : ℂ → ℂ} {N0 : ℤ} (h : ∀ N < N0, b N = 0)
    (s : ∀ᶠ s in lR, HasSum (fun N => b N * Xs v s ^ N) (Z s)) : Tendsto (fun s => Z s / Xs v s ^ N0) lR (𝓝 (b N0)) := by
  have m : ∀ N, b N ≠ 0 → N0 ≤ N := fun N e => not_lt.1 fun l => e (h N l)
  have s' : ∀ᶠ s in lR, HasSum (fun N => b N * Xs v s ^ (N - N0)) (Z s / Xs v s ^ N0) := s.mono fun s e => by
    simpa [zpow_sub₀ (residueCardNegPow_ne_zero s), mul_div_assoc] using e.div_const (Xs v s ^ N0)
  obtain ⟨s0, h0⟩ := s'.exists
  have x := (tendsto_Xs_nhdsNE_zero (v := v)).mono_right nhdsWithin_le_nhds
  have := tendsto_tsum_of_dominated_convergence (𝓕 := lR) (f := fun s N => b N * Xs v s ^ (N - N0)) (g := Pi.single N0 (b N0))
    h0.summable.norm (fun N => ?_) ?_
  · rw [tsum_pi_single] at this
    exact this.congr' (s'.mono fun s e => e.tsum_eq)
  · rcases lt_trichotomy N N0 with l | rfl | l
    · simp [l.ne, h N l]
    · simp
    · obtain ⟨j, e⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 l.le)
      have j0 : j ≠ 0 := by omega
      simpa [l.ne', e, j0] using (x.pow j).const_mul (b N)
  · filter_upwards [x.norm.eventually (ge_mem_nhds (by simpa using residueCardNegPow_ne_zero (v := v) s0 : ‖(0 : ℂ)‖ < ‖Xs v s0‖))] with s e N
    by_cases z : b N = 0
    · simp [z]
    · simp only [norm_mul, norm_zpow]
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_left₀ (sub_nonneg.2 (m N z)) (norm_nonneg _) e) (norm_nonneg _)
theorem frequently_sub_of_codiscrete {p : ℂ → Prop} (h : ∀ᶠ s in codiscrete ℂ, p s) (w : ℂ) : ∃ᶠ s in lR, p (w - s) := fun c => by
  obtain ⟨x, hx⟩ := ev_lR.1 c
  have a : ∀ᶠ t in 𝓝[≠] (w - (x + 1)), p t := by simpa [Filter.Eventually] using mem_codiscrete.1 h (w - (x + 1))
  have b : ∀ᶠ t in 𝓝 (w - (x + 1)), x < (w - t).re :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp)
  obtain ⟨t, p1, p2⟩ := (a.and (b.filter_mono nhdsWithin_le_nhds)).exists
  exact hx _ p2 (by simpa using p1)
theorem rat_lim (x : WeilDeligneTheory.Pt) (w : ℂ) (A : Multiset ℂ) : ∃ c ≠ 0, Tendsto (fun s => rat x A (w - s)) lR (𝓝 c) := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp [rat]⟩
  | cons z A ih =>
    obtain ⟨c, c0, h⟩ := ih
    have X := (tendsto_Xs_nhdsNE_zero (v := x.v)).mono_right nhdsWithin_le_nhds
    have n : ∀ t, 0 - Xs x.v t ≠ 0 := fun t => by simpa using residueCardNegPow_ne_zero t
    refine ⟨_, mul_ne_zero (div_ne_zero (n (w - z)) (n (w - z - 1))) c0,
      (((X.sub_const _).div (X.sub_const _) (n _)).mul h).congr fun s => ?_⟩
    have e : ∀ t u, u = s - t → Xs x.v s - Xs x.v t = Xs x.v s * (1 - (qv x.v : ℂ) ^ u) := fun t u e => by
      rw [mul_sub, mul_one, Xs, Xs, ← Complex.cpow_add _ _ qc0, e]; congr 2; ring
    simp only [rat, Multiset.map_cons, Multiset.prod_cons, Pi.div_apply]
    rw [e _ (z - (w - s)) (by ring), e _ (z - (w - s) + 1) (by ring), mul_div_mul_left _ _ (residueCardNegPow_ne_zero s)]
theorem fin_bd {x : WeilDeligneTheory.Pt} {g Z : ℂ → ℂ} {b : ℤ → ℂ} {B f : ℤ} {a w : ℂ} (a0 : a ≠ 0) (h : ∀ N < -B, b N = 0)
    (s : ∀ᶠ s in lR, HasSum (fun N => b N * Xs x.v s ^ N) (Z s)) (o : HasGammaExponent x g f) {p : ℂ → Prop}
    (hp : ∀ᶠ s in codiscrete ℂ, p s) (e : ∀ᶠ s in lR, p (w - s) → Z s = a * g (w - s)) : f ≤ B := by
  by_contra! l
  obtain ⟨A, C, C0, E⟩ := o
  obtain ⟨c, c0, hc⟩ := rat_lim x w A
  have t := ser_lim (N0 := -f) (fun N l' => h N (by omega)) s
  rw [h _ (by omega)] at t
  have := tendsto_nhds_unique_of_frequently_eq t (hc.const_mul (a * C * Xs x.v w ^ f))
    (((frequently_sub_of_codiscrete (hp.and E) w).and_eventually e).mono fun s q => by
      have := q.1.2
      beta_reduce at this ⊢
      rw [q.2 q.1.1, this, S1.cpow_neg_mul_eq_residueCardPow_zpow, sub_eq_add_neg w s, S1.residueCardPow_add, S1.Xs_neg_eq_inv, mul_zpow, _root_.inv_zpow']
      have := zpow_ne_zero (-f) (residueCardNegPow_ne_zero (v := x.v) s)
      field_simp)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero a0 C0) (zpow_ne_zero _ (residueCardNegPow_ne_zero _))) c0 this.symm
variable {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : V →ₗ[ℂ] ℂ} {L c : ℕ}
theorem dom {π : Representation ℂ (GG n v) V} (h : ∃ a, ‖a‖ ≤ qv v ^ ((c : ℤ) + 1) ∧ (ψ a : ℂ) ≠ 1) (hΛ : IsWhittakerFunctionalGL π ψ Λ) {x} (L0 : 0 < L)
    (hx : ∀ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) L, π κ x = x) {μ} (e : Λ (π (tμ n v μ) x) ≠ 0) (i j : Fin n) (l : j.val = i + 1) :
    μ j - (L + c : ℕ) ≤ μ i := by
  by_contra! b
  obtain ⟨a, a1, a2⟩ := h
  have ij : i < j := by show i.val < j.val; omega
  have := hΛ _ (GelfandKazhdan.unitriangular_transvection ij a) (π (tμ n v μ) x)
  rw [← pi_mul, Sph.tv_mul_torus_eq_torus_mul_tv, pi_mul, hx _ ((mem_principalCongruenceSubgroupGL_pos L0).2 fun s t => ?_), GelfandKazhdan.supA_tv_eq_ite_mul, if_pos l, one_mul] at this
  · exact a2 ((mul_eq_right₀ e).1 this.symm)
  rw [Matrix.sub_apply, WhittakerFunctionals.transvectionGL_val_apply, add_sub_cancel_left]
  split_ifs
  · rw [norm_mul, norm_unif_zpow, ← qn]
    refine (mul_le_mul_of_nonneg_left a1 (residueCard_zpow_pos _).le).trans ?_
    rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; exact residueCard_zpow_mono (by omega)
  · simpa using qp L
theorem fixed_of_equivariant_zero {π : Representation ℂ (GG n v) V} {ξ y} (E : Eqv π χ L ξ y) (z : ξ = 0) : ∀ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) L, π κ y = y :=
  fun κ a => by rw [E κ a, z]; simp [ph]
theorem support_dual_whittaker {π : Representation ℂ (GG (m + 1) v) V} (h : ∃ a, ‖a‖ ≤ qv v ^ ((c : ℤ) + 1) ∧ (ψ⁻¹ a : ℂ) ≠ 1) (w : IsWhittakerFunctionalGL π ψ Λ) {y}
    (L0 : 0 < L) (hy : ∀ κ ∈ PrincipalCongruenceSubgroupGL v _ L, π κ y = y) :
    WhittakerTypeLFactors.Sp ((L + c) * m) fun g : GG m v => Wf (tρ π) (tΛ π Λ) y (emb m.le_succ g) := fun μ k hk z i => by
  have E : Eqv π ψ L 0 y := fun κ a => by rw [hy κ a]; simp [ph]
  have h' := m.lt_succ_self
  have := chain (dom h (S3.whittakerFunctional_invTranspose w) L0 (fixed_of_equivariant_zero ((E.equivariant_tilde L0).conj (emb_K h'.le hk)) (by simp [S3.cj]))
    (by rw [← emb_t h'.le, ← pi_mul, ← map_mul]; exact z)) (m - i) (i.castLE h'.le) ⟨m, h'⟩ (by simp)
  have l : (L + c) * (m - i) ≤ (L + c) * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  simp only [MirabolicRankinSelberg.ext, lt_irrefl, dif_neg, not_false_eq_true, Fin.val_castLE, i.2, dif_pos, ← Nat.cast_mul] at this
  exact le_trans (by omega) this
theorem fixed_principalCongruenceSubgroup_of_eqv {π : Representation ℂ (GG n v) V} {N : ℕ} {a y} (C : Ch χ r)
    (E : Eqv (cd π (S3.dC n a (unif v ^ (N : ℤ)))) χ r (fM n _) y) : ∀ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) (r + r + n * N), π κ y = y := fun κ hκ => by
  have r0 := C.r0
  have e : S3.dC n a (unif v ^ (N : ℤ))⁻¹ = (S3.dC n a (unif v ^ (N : ℤ)))⁻¹ := by
    rw [S3.dC, S3.dC, ← diagonalGL_inv₃]; congr 1; funext i; exact _root_.inv_zpow _ _
  have k : S3.dC n a (unif v ^ (N : ℤ))⁻¹ * κ * (S3.dC n a (unif v ^ (N : ℤ))⁻¹)⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) (r + r) :=
    (mem_principalCongruenceSubgroupGL_pos (by omega)).2 fun i j => by
      have : (S3.dC n a (unif v ^ (N : ℤ))⁻¹ * κ * (S3.dC n a (unif v ^ (N : ℤ))⁻¹)⁻¹).val i j - (1 : Matrix _ _ _) i j =
          ((unif v ^ (N : ℤ))⁻¹ ^ ((i : ℤ) - j)).val * (κ.val - 1) i j := by
        rw [diagPow_conj_apply₂, Matrix.sub_apply]
        by_cases z : i = j
        · subst z; simp
        · simp [one_apply_ne z]
      rw [Matrix.sub_apply, this, norm_mul, ← _root_.zpow_neg, ← _root_.zpow_mul, norm_unif_zpow]
      refine (mul_le_mul_of_nonneg_left (hκ.1 i j) (residueCard_zpow_pos _).le).trans ?_
      rw [← qn, ← qn, ← zpow_add₀ (residueCard_ne_zero₄ v)]
      refine residueCard_zpow_mono ?_
      have : (i : ℤ) - j ≤ n := by have := i.2; omega
      have := mul_le_mul_of_nonneg_left this (Int.natCast_nonneg N)
      push_cast; linarith
  have := E _ (principalCongruenceSubgroupGL_anti (by omega) k)
  rw [ph, C.t (trace _) (norm_sum_le_of_le_local _ _ (mul_nonneg (qp r) (qp r)) fun i _ =>
      (norm_mul_entry_le_nonarchimedean zero_le_one (qp _) integralMatrix_shift k.1 i i).trans_eq (by rw [one_mul, pow_add])), conjRep_apply₃, e] at this
  simpa [mul_assoc] using this
variable {V' : Type} [AddCommGroup V'] [Module ℂ V'] {Λ' : V' →ₗ[ℂ] ℂ}
theorem one_or {π : Representation ℂ (GG (m + 1) v) V} {ρ : Representation ℂ (GG m v) V'} {ω ω' y y'} (C : Ch χ r)
    (H : IsHoweVector π χ r ω Λ y) (H' : IsHoweVector ρ χ⁻¹ r ω' Λ' y') (g : GG m v) : Λ (π (emb m.le_succ g) y) * Λ' (ρ g y') = 0 ∨
      Λ (π (emb m.le_succ g) y) * Λ' (ρ g y') = 1 ∧ ‖g.val.det‖ = 1 := by
  refine or_iff_not_imp_left.2 fun z => ?_
  obtain ⟨u, κ, a, b, rfl⟩ := supp C H.w H.e hess_f m m.lt_succ_self g (left_ne_zero_of_mul z)
  have q := whittaker_apply_unipotent_mul_congruence H'.w H'.e le_rfl C.r0 a b
  rw [emb_self, emb_self] at q
  have e : ph χ (fM _ _) (emb m.le_succ κ) = ph χ (fM _ _) κ := by
    simp only [ph, Matrix.mul_sub, trace_sub, tr_f, superdiagonalSum_one, emb_sup]
  refine ⟨?_, by rw [Units.val_mul, det_mul, a.det, one_mul, norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ _ b)]⟩
  rw [whittaker_apply_unipotent_mul_congruence H.w H.e _ C.r0 a b, q, H.one, H'.one, congruenceChar_inv, e, AddChar.inv_apply', Circle.coe_inv]
  have := congruenceChar_ne_zero (χ := χ) (ξ := fM _ _) κ
  have := Circle.coe_ne_zero (χ (supA u.val))
  field_simp
end CyclicBaseChange.L.DualFunctionSupport
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.L
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.WeilRepresentationPresentation BaseChangeAndInduction BaseChangeAndInduction.S3 DualFunctionSupport WeilDeligneTheory WeilDeligneTheory.F WithZero
theorem lvlL' : GammaExponentBoundedByLevel := fun m m0 => by
  refine ⟨m * (m * (3 + (m + 1) * 3)), fun x ψ π ρ k f g G G' L L' o => ?_⟩
  set c := cψ ψ with hc
  have c1 : nPsi x ψ ≤ c := Int.le_natAbs
  have c2 : -(c : ℤ) ≤ nPsi x ψ := by rw [hc, cψ]; omega
  obtain ⟨r, hr⟩ : ∃ r, r = k + c + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = r + r + nPsi x ψ := ⟨(r + r + nPsi x ψ).toNat, by omega⟩
  set γ := unif x.v ^ (N : ℤ) with hγ
  have od1 : od γ = N := by rw [hγ, completion_ord_zpow, LocalCoefficients.Loc.od_uniformizer, mul_one]
  have C := hasConductorTwoMul_of_order_eq (r := r) g (by omega) (od1.trans hN)
  have i : (ψ.mulShift (γ⁻¹).val)⁻¹ = ψ⁻¹.mulShift (γ⁻¹).val := AddChar.ext _ _ fun y => by
    simp only [AddChar.inv_apply', AddChar.mulShift_apply]
  obtain ⟨Λ, y, S, H⟩ := howeVector_of_level g G L (cc_spec G) C (by omega) (by omega) m
  obtain ⟨Λ', y', S', H'⟩ := howeVector_of_level (LocalCoefficients.Stab.good_inv g) G' L' (cc_spec G') (i ▸ C.inv) (by omega) (by omega) m
  have k1 : ∀ h, f0 π.π Λ ρ.π Λ' m.le_succ (y, y') (S3.dC m m γ * h * (S3.dC m m γ)⁻¹) =
      Λ (cd π.π (S3.dC (m + 1) m γ) (MirabolicRankinSelberg.emb m.le_succ h) y) * Λ' (cd ρ.π (S3.dC m m γ) h y') := fun h => by
    rw [conjRep_apply₃, conjRep_apply₃, ← emb_diagPow, ← map_inv, ← map_mul (MirabolicRankinSelberg.emb _), ← map_mul (MirabolicRankinSelberg.emb _)]; rfl
  obtain ⟨a, a0, ha⟩ := exists_Zt_eventually_const (convergent_f0 S S' m.lt_succ_self (y, y')) ⟨by simp [f0, Wf, H.one, H'.one], fun h => by
    obtain ⟨h, rfl⟩ : ∃ h', h = S3.dC m m γ * h' * (S3.dC m m γ)⁻¹ := ⟨(S3.dC m m γ)⁻¹ * h * S3.dC m m γ, by group⟩
    rw [k1]
    refine (one_or C H (i ▸ H') h).imp id fun z => ⟨z.1, ?_⟩
    rw [← GeneralLinearGroup.val_det_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact z.2⟩
    ((((m + 1 : ℕ) : ℂ) - m) / 2)
  obtain ⟨P, Pd, e, e', p1, p2, p3, p4⟩ := gam_spec S S' m0 (y, y')
  generalize hw : (((m + 1 : ℕ) : ℂ) - m) / 2 = w at ha p3
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := (p3 _ rfl).imp quot_iff.1 quot_iff.1
  have e1 := La.ext b1 ((isLaurentPolynomialIn_const a).mul (isLaurentPolynomialIn_eval P)) ((b2.and ha).mono fun s h => by rw [h.1, h.2]; rfl)
  obtain ⟨z, z1, z2⟩ := ClassFieldsTheory.H.psi_ne g
  have sp := support_dual_whittaker (c := c) ⟨z, ((LocalCoefficients.Loc.k _ _).2 z1).trans (residueCard_zpow_mono (by omega)), by
    rwa [AddChar.inv_apply', Circle.coe_inv, inv_ne_one]⟩ S.w (by omega) (fixed_principalCongruenceSubgroup_of_eqv C H.e)
  have sp' : WhittakerTypeLFactors.Sp _ (f0 (tρ π.π) (tΛ π.π Λ) (tρ ρ.π) (tΛ ρ.π Λ') m.le_succ (y, y')) :=
    fun μ κ a b => sp μ κ a (left_ne_zero_of_mul b)
  refine (fin_bd (w := 1 - w) (mul_ne_zero (pow_ne_zero m (MirabolicRankinSelberg.sgn_ne G')) a0) sp'.c
    (WhittakerTypeLFactors.eventually_hasSum_zetaIntegral (convergent_f0 S.tilde_whittakerData S'.tilde_whittakerData m.lt_succ_self (y, y'))) o (cod_poly (v := x.v) p1 0 1 one_ne_zero) ?_).trans ?_
  · filter_upwards [(S1.sh_lR w).eventually b4, (S1.sh_lR w).eventually (poly_ev (v := x.v) p2)] with s q1 q2 q3
    rw [← WhittakerTypeLFactors.zetaIntegral_shift, sub_self] at q1
    have t : 1 - (1 - w - s) = s + w := by ring
    have := p4 (1 - w - s) (t ▸ q2)
    rw [t, q1, e1] at this
    rw [zero_add, one_mul] at q3
    refine mul_right_cancel₀ (mul_ne_zero q2 q3) ?_
    simp only [Pi.mul_apply] at this
    linear_combination this
  · refine Int.ofNat_le.2 ?_
    have : N ≤ 3 * r := by omega
    rw [← hr, mul_assoc, mul_comm _ m, mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    have := Nat.mul_le_mul_left (m + 1) this
    have : c ≤ r := by omega
    nlinarith
theorem lvlL (ob : GammaExponentBasicProperties) : GammaExponentBoundedByLevel := lvlL'
end CyclicBaseChange.L
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.L.ConductorLevelBounds
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ} {l : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : V →ₗ[ℂ] ℂ} {π : Representation ℂ (GG n v) V}
theorem qv_inv_pow_eq_zpow_neg (k : ℕ) : (qv v)⁻¹ ^ k = qv v ^ (-(k : ℤ)) := by rw [inv_pow, _root_.zpow_neg, zpow_natCast]
theorem dom_l (h : Cond ψ c) (hΛ : IsWhittakerFunctionalGL π ψ Λ) {x} (hx : ∀ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) (l + 1), π κ x = x) {μ}
    (e : Λ (π (tμ n v μ) x) ≠ 0) (i j : Fin n) (hl : j.val = i + 1) : μ j - c - (l + 1) ≤ μ i := by
  by_contra! b
  obtain ⟨a, a1, a2⟩ := h.2
  have ij : i < j := by show i.val < j.val; omega
  have := hΛ _ (GelfandKazhdan.unitriangular_transvection ij a) (π (tμ n v μ) x)
  rw [← pi_mul, Sph.tv_mul_torus_eq_torus_mul_tv, pi_mul, hx _ ((mem_principalCongruenceSubgroupGL_pos l.succ_pos).2 fun s t => ?_), GelfandKazhdan.supA_tv_eq_ite_mul, if_pos hl, one_mul] at this
  · exact a2 (Circle.coe_eq_one.1 ((mul_eq_right₀ e).1 this.symm))
  rw [Matrix.sub_apply, WhittakerFunctionals.transvectionGL_val_apply, add_sub_cancel_left]
  split_ifs
  · rw [norm_mul, norm_unif_zpow, qv_inv_pow_eq_zpow_neg]
    refine (mul_le_mul_of_nonneg_left a1 (residueCard_zpow_pos _).le).trans ?_
    rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; exact residueCard_zpow_mono (by push_cast; omega)
  · simpa using pow_nonneg (residueCard_pos₃ v).le (l + 1)
def m0 (B : ℤ) : Fin n → ℤ := fun i => B * i
theorem kill_u (h : Cond ψ c) (hΛ : IsWhittakerFunctionalGL π ψ Λ) {u} (hu : UniT u) (hk : u ∈ PrincipalCongruenceSubgroupGL v (Fin n) (l + 1)) (ξ) :
    Λ (π (tμ n v (m0 (c + l + 1))) (π u ξ)) = Λ (π (tμ n v (m0 (c + l + 1))) ξ) := by
  have ht : tμ n v (m0 (c + l + 1)) = dg fun i => unif v ^ (m0 (n := n) (c + l + 1)) i := rfl
  rw [ht]
  generalize hs : (fun i => unif v ^ (m0 (n := n) (c + l + 1)) i) = s
  have e : dg s * u = dg s * u * (dg s)⁻¹ * dg s := by group
  rw [← pi_mul, e, pi_mul, hΛ _ (hu.conj_diagonalGL s)]
  have : ψ (supA (dg s * u * (dg s)⁻¹).val) = 1 := h.1 _ ?_
  · rw [this]; simp
  rw [superdiagonalSum_fin]
  refine norm_sum_le_of_le_local _ _ (residueCard_zpow_pos _).le fun i _ => norm_sum_le_of_le_local _ _ (residueCard_zpow_pos _).le fun j _ => ?_
  split_ifs with e
  · have ne : i ≠ j := fun e' => by rw [e'] at e; omega
    have h1 := hk.1 i j
    rw [Matrix.sub_apply, one_apply_ne ne, sub_zero, qv_inv_pow_eq_zpow_neg] at h1
    rw [diagonalGL_conj_val, ← hs, norm_mul, norm_mul, norm_unif_zpow, ← _root_.zpow_neg, norm_unif_zpow]
    have : qv v ^ (-(m0 (n := n) (c + l + 1) i)) * ‖u.val i j‖ * qv v ^ (- -(m0 (n := n) (c + l + 1) j)) ≤
        qv v ^ (-(m0 (n := n) (c + l + 1) i)) * qv v ^ (-((l + 1 : ℕ) : ℤ)) * qv v ^ (- -(m0 (n := n) (c + l + 1) j)) := by
      gcongr <;> exact (residueCard_zpow_pos _).le
    refine this.trans_eq ?_
    rw [← zpow_add₀ (residueCard_ne_zero₄ v), ← zpow_add₀ (residueCard_ne_zero₄ v)]
    congr 1
    simp only [m0, e]
    push_cast; ring
  · simp [zpow_nonneg (residueCard_pos₃ v).le]
theorem anti_of {f : Fin n → ℤ} (h : ∀ i j : Fin n, j.val = i + 1 → f j ≤ f i) : Antitone f := by
  obtain _ | n := n
  · exact fun a => a.elim0
  · exact Fin.antitone_iff_succ_le.2 fun i => h _ _ (by simp)
theorem exists_ne (hi : Irred π) (ne : Λ ≠ 0) {y} (y0 : y ≠ 0) : ∃ g, Λ (π g y) ≠ 0 := by
  by_contra! H
  let W : Submodule ℂ V :=
    { carrier := {ξ | ∀ g, Λ (π g ξ) = 0}
      add_mem' := fun a b g => by simp [a g, b g]
      zero_mem' := fun g => by simp
      smul_mem' := fun c x a g => by simp [a g] }
  rcases hi.2 W fun h ξ a g => by rw [← pi_mul]; exact a _ with e | e
  · exact y0 (by simpa [e] using (show y ∈ W from H))
  · exact ne (LinearMap.ext fun ξ => by
      have : ξ ∈ W := e ▸ Submodule.mem_top
      simpa using this 1)
theorem key (hs : Smooth π) (hi : Irred π) (h : Cond ψ c) (hΛ : IsWhittakerFunctionalGL π ψ Λ) (ne : Λ ≠ 0) {y} (y0 : y ≠ 0)
    (hy : ∀ g ∈ PrincipalCongruenceSubgroupGL v (Fin n) (l + 1), π g y = y) :
    ∃ e, (∀ g ∈ PrincipalCongruenceSubgroupGL v (Fin n) (l + 1), π g e = e) ∧ Λ (π (tμ n v (m0 (c + l + 1))) e) ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_ne hi ne y0
  obtain ⟨u, μ, κ, hκ, hu, rfl⟩ := iwasawa_GL g
  rw [mul_assoc, pi_mul, hΛ _ hu, pi_mul] at hg
  have hg := right_ne_zero_of_mul hg
  generalize hy1 : π κ y = y1 at hg
  have fx1 : ∀ g ∈ PrincipalCongruenceSubgroupGL v (Fin n) (l + 1), π g y1 = y1 := fun g a => by
    have := hy _ (principalCongruenceSubgroupGL_conj (inv_mem hκ) a)
    rw [inv_inv] at this
    rw [← hy1, ← pi_mul]
    nth_rw 2 [← this]
    rw [← pi_mul]; congr 2; group
  have dl := dom_l h hΛ fx1 hg
  let μ0 : Fin n → ℤ := m0 (c + l + 1)
  have an : Antitone (μ - μ0) := anti_of fun i j e => by
    have := dl i j e
    simp only [Pi.sub_apply, μ0, m0, e]
    push_cast; linarith
  let D := Jac.glD v (Fin n)
  obtain ⟨wt, hw⟩ := exists_strictAnti (Fin n)
  have tf := D.torus_apply_mem_fixed_inf (π := π) (μ := wt) (ν := μ - μ0) (m := l + 1) l.succ_pos trivial
    (fun p hp a b e => hp a b (by
      simp only [Pi.neg_apply] at e ⊢
      have : a < b := by by_contra! z; have := an z; omega
      have := hw this; omega)) (x := y1) fx1
  have eo := D.ej_sub_mem_cv_of_fixed_opposite hs l.succ_pos (μ := wt) trivial tf
  have kl : cv π (D.U wt ⊓ D.J (l + 1)) ≤ LinearMap.ker (Λ ∘ₗ π (tμ n v μ0)) := coinvariantsKer_le₂ fun a ha ξ => by
    have u : UniT a := (isUnitriangular_iff_radical hw).2 (mem_unipotentRadicalGL.1 ha.1)
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, map_sub]
    rw [kill_u h hΛ u ha.2, sub_self]
  refine ⟨Jac.ej hs (D.J_cpt (l + 1)) (π (D.t (μ - μ0)) y1), Jac.ej_mem_fx hs (D.J_cpt (l + 1)) _, ?_⟩
  have := kl eo
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, sub_eq_zero] at this
  change Λ (π (tμ n v μ0) _) ≠ 0
  rw [this]
  have tt : D.t (μ - μ0) = tμ n v (μ - μ0) := (D.φ_t (μ := μ - μ0) trivial).trans (Units.ext rfl)
  rw [tt, ← pi_mul, ← tμ_add, add_sub_cancel]
  exact hg
theorem conj_lev {B : ℤ} {k : ℕ} (hk : l + 1 + n * B.natAbs ≤ k + 1) {g} (hg : g ∈ PrincipalCongruenceSubgroupGL v (Fin n) (k + 1)) :
    (tμ n v (m0 B))⁻¹ * g * tμ n v (m0 B) ∈ PrincipalCongruenceSubgroupGL v (Fin n) (l + 1) := by
  have ht : (tμ n v (m0 B))⁻¹ = dg fun i => unif v ^ (-(m0 (n := n) B) i) := (tμ_neg _).symm
  rw [show tμ n v (m0 B) = (dg fun i => unif v ^ (-(m0 (n := n) B) i))⁻¹ by rw [← ht, inv_inv], inv_inv]
  refine (mem_principalCongruenceSubgroupGL_pos l.succ_pos).2 fun a b => ?_
  generalize hs : (fun i => unif v ^ (-(m0 (n := n) B) i)) = s
  have e1 : ((dg s * g * (dg s)⁻¹).val - 1) a b = (s a).val * (g.val - 1) a b * ((s b)⁻¹).val := by
    rw [Matrix.sub_apply, diagonalGL_conj_val, Matrix.sub_apply, mul_sub, sub_mul]
    congr 1
    by_cases z : a = b
    · subst z; simp
    · simp [one_apply_ne z]
  have h1 := hg.1 a b
  rw [qv_inv_pow_eq_zpow_neg] at h1
  rw [e1, ← hs, norm_mul, norm_mul, norm_unif_zpow, ← _root_.zpow_neg, norm_unif_zpow, qv_inv_pow_eq_zpow_neg]
  have : qv v ^ (- -(m0 (n := n) B a)) * ‖(g.val - 1) a b‖ * qv v ^ (- - -(m0 (n := n) B b)) ≤
      qv v ^ (- -(m0 (n := n) B a)) * qv v ^ (-((k + 1 : ℕ) : ℤ)) * qv v ^ (- - -(m0 (n := n) B b)) := by
    gcongr <;> exact (residueCard_zpow_pos _).le
  refine this.trans ?_
  rw [← zpow_add₀ (residueCard_ne_zero₄ v), ← zpow_add₀ (residueCard_ne_zero₄ v)]
  refine residueCard_zpow_mono ?_
  have hk' : ((l + 1 : ℕ) : ℤ) + n * |B| ≤ ((k + 1 : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hk
  have ab : |(a : ℤ) - b| ≤ n := abs_le.2 ⟨by have := b.2; omega, by have := a.2; omega⟩
  have b1 : B * ((a : ℤ) - b) ≤ n * |B| := by
    calc B * ((a : ℤ) - b) ≤ |B * ((a : ℤ) - b)| := le_abs_self _
      _ = |B| * |(a : ℤ) - b| := abs_mul _ _
      _ ≤ |B| * n := mul_le_mul_of_nonneg_left ab (abs_nonneg _)
      _ = n * |B| := mul_comm _ _
  simp only [m0]
  linarith
end CyclicBaseChange.L.ConductorLevelBounds
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.L.ConductorLevelBounds
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors BaseChangeAndInduction BaseChangeAndInduction.S1
open AutomorphicComparison (Rp GLv)
variable {x : WeilDeligneTheory.Pt} {ψ : AddChar x.K Circle}
theorem cond_n (g : WeilDeligneTheory.GoodPsi x ψ) : Cond ψ (WeilDeligneTheory.nPsi x ψ) :=
  ⟨fun y hy => ClassFieldsTheory.H.psi_one g ((LocalCoefficients.Loc.k _ _).1 hy), let ⟨y, a, b⟩ := ClassFieldsTheory.H.psi_ne g
    ⟨y, (LocalCoefficients.Loc.k _ _).2 a, fun e => b (by simp [e])⟩⟩
end CyclicBaseChange.L.ConductorLevelBounds
namespace CyclicBaseChange.L
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors BaseChangeAndInduction BaseChangeAndInduction.S1 ConductorLevelBounds
open AutomorphicComparison (Rp GLv)
theorem lvlA : WhittakerVectorOfBoundedLevel := fun n => ⟨n + 1, fun x ψ ρ l G g w ⟨y, y0, hy⟩ => by
  obtain ⟨Λ, S⟩ := MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic G.1 G.2 g w
  obtain ⟨e, a, b⟩ := key S.s S.i (cond_n G) S.w S.ne y0 fun p hp => hy p fun i j =>
    (LocalCoefficients.Loc.k _ _).1 ((hp.1 i j).trans_eq (by rw [qv_inv_pow_eq_zpow_neg]; push_cast; rfl))
  refine lvl_of S.w b a fun p hp => conj_lev ?_ hp
  have : (WeilDeligneTheory.nPsi x ψ + l + 1).natAbs ≤ cψ ψ + l + 1 := by unfold cψ; omega
  nlinarith⟩
theorem lvlN : LevelBoundedByGammaExponent := fun x ψ m ρ f G m0 g w h => by
  obtain _ | _ | k := m
  · omega
  · have := one gamLE G g h
    have c0 : (0 : ℤ) ≤ WeilDeligneTheory.cond x (LocalCoefficients.Loc.ch1 ρ) := by positivity
    obtain ⟨Λ, y, p, q, r⟩ := lvl_one (k := (f + ((0 + 1) * cψ ψ : ℕ)).toNat) g G (by unfold cψ; omega)
    exact ⟨by unfold cψ; omega, y, fun e => q (by simp [e]), r⟩
  · obtain ⟨a, Λ, y, p, q, r⟩ := big gamLE gamOps G (cond_n G) g w h
    have key : (-((k + 1 + 1 : ℕ) * cψ ψ : ℕ) : ℤ) ≤ WeilDeligneTheory.nPsi x ψ * (k + 2) := by
      unfold cψ
      push_cast
      nlinarith [neg_abs_le (WeilDeligneTheory.nPsi x ψ), abs_nonneg (WeilDeligneTheory.nPsi x ψ)]
    refine ⟨key.trans a, y, fun e => q (by simp [e]), fun u hu => r u (principalCongruenceSubgroupGL_anti (Nat.succ_le_succ (Int.toNat_le_toNat (by linarith))) (lvl_K hu))⟩
end CyclicBaseChange.L
end
end

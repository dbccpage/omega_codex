import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerType
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.WhittakerHeredity
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.CuspidalZetaIntegrals
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red (th du)
open AutomorphicRepresentationsGL.Lc (rx reidx_pi reindexGL_val₅ good_reidx)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k j : ℕ} {ψ : AddChar (Fv F v) Circle}
  {ρ ρ1 : Rp (GG n v)} {ρ' ρ1' : Rp (GG m v)} {P P' Pd P1 Pd1 : ℂ[X]} {ε ε1 : ℂ → ℂ}
theorem KillsJacquetPairings.symm {R} (h : KillsJacquetPairings ρ.π ρ'.π j R) : KillsJacquetPairings ρ'.π ρ.π j R := fun E _ _ B S a b c y y' =>
  h E B.flip S (fun w hw y y' => b w hw y' y) (fun w hw y y' => a w hw y' y) (fun y y' => c y' y) y' y
theorem nt_unif_eq_Xs (z : ℂ) : nt (unif v) z = Xs v z := by
  rw [nt_eq_zpow_of_norm_eq (k := -1) (by rw [norm_unif, _root_.zpow_neg_one]), _root_.zpow_neg_one, ← Complex.cpow_neg]; rfl
theorem lPolynomial_dvd_descentPolynomial_of_lt {Λ Λ'} (S : WhittakerTypeFunctional ρ.π ψ Λ) (S' : WhittakerTypeFunctional ρ'.π ψ⁻¹ Λ') (l : m < n) {R} (hR : ∀ j, 0 < j → j ≤ m → KillsJacquetPairings ρ.π ρ'.π j (R j))
    (L : LL ρ ρ' ψ P) : ∃ e, La v e ∧ ∀ s, (DescentPolynomial v R m).eval (Xs v ((n + m) / 2 - m - s)) = e s * P.eval (Xs v s) := by
  rw [LL, min_eq_right l.le, ← setOf_PsiJ_eq_FK_of_lt S.c S.c1 S.s l] at L
  obtain ⟨x0, a, U, a0, ha⟩ := core_lt S S' l (((n : ℂ) + m) / 2 - m) hR
  simp only [← nt_unif_eq_Xs (_ - _)]
  by_cases q : DescentPolynomial v R m = 0
  · exact ⟨_, isLaurentPolynomialIn_const 0, by simp [q]⟩
  refine gen_dvd L (isLaurentInNegPow_eval_and_ne_zero q _).1 ?_
  rintro _ ⟨W, hW, W', hW', rfl⟩
  obtain ⟨y, rfl⟩ := S.wh.1 hW
  obtain ⟨y', rfl⟩ := S'.wh.1 hW'
  rw [rankinSelbergIntegral_zero_eq_zetaIntegral _ l.le]
  exact rat' U (zetaIntegrals_satisfy_relations_unequal_rank S S' l _) ha (y, y')
theorem lPolynomial_dvd_descentPolynomial (w : HasWhittakerTypeFunctional ρ ψ) (w' : HasWhittakerTypeFunctional ρ' ψ) (hn : 0 < n) {R} (hR : ∀ j, 0 < j → j ≤ min n m → KillsJacquetPairings ρ.π ρ'.π j (R j))
    (L : LL ρ ρ' ψ P) : ∃ e, La v e ∧ ∀ s,
      (DescentPolynomial v R (min n m)).eval (Xs v ((n + m) / 2 - (min n m : ℕ) - s)) = e s * P.eval (Xs v s) := by
  obtain ⟨Λ, S⟩ := w
  obtain ⟨Λ', S'⟩ := w'
  rcases lt_trichotomy m n with l | rfl | l
  · rw [min_eq_right l.le] at *; exact lPolynomial_dvd_descentPolynomial_of_lt S S'.flip l hR L
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [LL] at L
    rw [min_self] at *
    rw [← setOf_PsiE_eq_FK] at L
    obtain ⟨x0, a, U, a0, ha, -⟩ := core_eq S S'.flip hR
    simp only [← nt_unif_eq_Xs (_ - _), show ((k.succ : ℂ) + k.succ) / 2 - k.succ = 0 by ring]
    by_cases q : DescentPolynomial v R k.succ = 0
    · exact ⟨_, isLaurentPolynomialIn_const 0, by simp [q]⟩
    refine gen_dvd L (isLaurentInNegPow_eval_and_ne_zero q _).1 ?_
    rintro _ ⟨W, hW, W', hW', Φ, hΦ, rfl⟩
    obtain ⟨y, rfl⟩ := S.wh.1 hW
    obtain ⟨y', rfl⟩ := S'.flip.wh.1 hW'
    rw [equalRank_integral_eq_quotientZetaIntegral y y' ⟨Φ, hΦ⟩]
    exact rat' U (zetaIntegrals_satisfy_relations_equal_rank S S'.flip) ha _
  · have := L.symm
    rw [min_eq_left l.le, add_comm] at *
    exact lPolynomial_dvd_descentPolynomial_of_lt S' S.flip l (fun j a b => (hR j a b).symm) this
theorem root (w : HasWhittakerTypeFunctional ρ ψ) (w' : HasWhittakerTypeFunctional ρ' ψ) (hn : 0 < n) (L : LL ρ ρ' ψ P) {s} (h : P.eval (Xs v s) = 0) :
    ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ j ≤ m ∧ ∃ a a', Xp ρ.π (om n j) a ∧ Xp ρ'.π (om m j) a' ∧
      a * a' = (qv v : ℂ) ^ (j * (s - (n + m) / 2 + j)) := by
  obtain ⟨R, -, a, b⟩ := ex_R w.choose_spec w'.choose_spec
  obtain ⟨e, -, he⟩ := lPolynomial_dvd_descentPolynomial w w' hn (fun j _ _ => a j) L
  obtain ⟨j, j0, l, r⟩ := exists_factor_root_of_QQ_root _ _ ((he s).trans (by rw [h, mul_zero]))
  obtain ⟨x, x', p, q, e⟩ := b _ _ r
  refine ⟨j, j0, by omega, by omega, x, x', p, q, ?_⟩
  rw [← e, Xs, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ qc0, ← Complex.cpow_nat_mul]; congr 1; generalize min n m = M; push_cast; ring
theorem smooth_thetaTwist (hs : Smooth ρ.π) : Smooth (th ρ).π := fun y => (hs y).preimage starGL_cont
theorem lPolynomial_of_lEpsilonFactors (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth ρ.π) (hs' : Smooth ρ'.π) (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) :
    LL ρ ρ' ψ P ∧ LL (th ρ) (th ρ') ψ Pd := ⟨(LF_iff_LL hc h1 hs hs').1 (Ld.lFactor_and_dual_lFactor_of_le L).1, LL_inv_character_iff.1
  ((LF_iff_LL (cont_inv hc) (inv_ne_one.2 h1) (smooth_thetaTwist hs) (smooth_thetaTwist hs')).1 (Ld.lFactor_and_dual_lFactor_of_le L).2)⟩
def IsUnequalRankIntegralPair (ρ : Rp (GG n v)) (ρ' : Rp (GG m v)) (ψ : AddChar (Fv F v) Circle) (Ψ Ψd : ℂ → ℂ) : Prop := m < n ∧ ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹,
  Ψ = PsiJ ψ 0 W W' ∧ Ψd = PsiJ ψ (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde W)) (tilde W')
def IsFunctionalEquationPair (ρ : Rp (GG n v)) (ρ' : Rp (GG m v)) (ψ : AddChar (Fv F v) Circle) (Ψ Ψd : ℂ → ℂ) : Prop := IsUnequalRankIntegralPair ρ ρ' ψ Ψ Ψd ∨ IsUnequalRankIntegralPair ρ' ρ ψ Ψ Ψd ∨
  ∃ h : m = n, ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh (h ▸ ρ' : Rp (GG n v)) ψ⁻¹, ∃ Φ ∈ SchwartzBruhatSpace n v,
    Ψ = PsiE W W' Φ ∧ Ψd = PsiE (tilde W) (tilde W') (hat ψ Φ)
def Sub (ρ1 ρ : Rp (GG n v)) (ψ : AddChar (Fv F v) Circle) : Prop := Wh ρ1 ψ ⊆ Wh ρ ψ ∧ Wh ρ1 ψ⁻¹ ⊆ Wh ρ ψ⁻¹
theorem Sub.rfl : Sub ρ ρ ψ := ⟨le_rfl, le_rfl⟩
theorem IsFunctionalEquationPair.mono {Ψ Ψd} (a : Sub ρ1 ρ ψ) (b : Sub ρ1' ρ' ψ) : IsFunctionalEquationPair ρ1 ρ1' ψ Ψ Ψd → IsFunctionalEquationPair ρ ρ' ψ Ψ Ψd := by
  rintro (⟨l, W, p, W', q, r⟩ | ⟨l, W, p, W', q, r⟩ | ⟨rfl, W, p, W', q, r⟩)
  · exact .inl ⟨l, W, a.1 p, W', b.2 q, r⟩
  · exact .inr (.inl ⟨l, W, b.1 p, W', a.2 q, r⟩)
  · exact .inr (.inr ⟨rfl, W, a.1 p, W', b.2 q, r⟩)
def HasLocalFunctionalEquation₃ (v : Pl F) (p : (ℂ → ℂ) → (ℂ → ℂ) → Prop) (P Pd : ℂ[X]) (η : ℂ → ℂ) : Prop := GeneratesLFactorIdeal v {Ψ | ∃ Ψd, p Ψ Ψd} P ∧
  ∀ Ψ Ψd, p Ψ Ψd → ∃ e e', Quot v P Ψ e ∧ Quot v Pd Ψd e' ∧ ∀ s, e' (1 - s) = η s * e s
theorem functionalEquation_of_lEpsilonFactorsOfLt (w : HasWhittakerTypeFunctional ρ ψ) (hm : m < n) (L : LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε) :
    HasLocalFunctionalEquation₃ v (IsUnequalRankIntegralPair ρ ρ' ψ) P Pd fun s => centralCharacterNegOne ρ' ^ (n - 1) * ε s := by
  obtain ⟨Λ, S⟩ := w
  refine ⟨by convert L.1 using 2; ext; simp [IsUnequalRankIntegralPair, hm], ?_⟩
  rintro _ _ ⟨-, W, hW, W', hW', rfl, rfl⟩
  obtain ⟨e, q⟩ := L.1.2.1 _ ⟨W, hW, W', hW', rfl⟩
  obtain ⟨y, rfl⟩ := S.wh.1 hW
  obtain ⟨z, hz⟩ := (lowerUnipotentIntegral_eq_whittaker S.tilde_whittakerType hm.le (show m + (n - m - 1) < n by omega) (tρ ρ.π (partialLongWeylElement₂ n m v) y)).1
  obtain ⟨e', q'⟩ := L.2.1.2.1 (PsiJ ψ (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde (Wf ρ.π Λ y))) (tilde W'))
    ⟨_, S.wh.2 ⟨((selfDualVolume₂ ψ ^ ((n - m - 1) * m) : ℝ) : ℂ) • z, rfl⟩, W', hW', by
    rw [tilde_Wf, tilde_Wf, rt_Wf_eq_Wf_apply, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm.le, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm.le]
    congr 1; funext g
    simp [hz, IJ_zero_eq_Wf, Wf]⟩
  exact ⟨e, e', q, q', L.2.2 _ hW _ hW' e e' q q'⟩
theorem functionalEquation_of_lEpsilonFactors (w : HasWhittakerTypeFunctional ρ ψ) (w' : HasWhittakerTypeFunctional ρ' ψ) (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : ∃ c ≠ 0, HasLocalFunctionalEquation₃ v (IsFunctionalEquationPair ρ ρ' ψ) P Pd fun s => c * ε s := by
  rcases L with ⟨l, L⟩ | ⟨l, L⟩ | ⟨rfl, L⟩
  · refine ⟨_, pow_ne_zero (n - 1) (sgn_ne w'.choose_spec), ?_⟩
    convert functionalEquation_of_lEpsilonFactorsOfLt w l L using 1; funext _ _; simp [IsFunctionalEquationPair, IsUnequalRankIntegralPair, l.not_gt, l.ne]
  · refine ⟨_, pow_ne_zero (m - 1) (sgn_ne w.choose_spec), ?_⟩
    convert functionalEquation_of_lEpsilonFactorsOfLt w' l L using 1; funext _ _; simp [IsFunctionalEquationPair, IsUnequalRankIntegralPair, l.not_gt, l.ne']
  · obtain ⟨c, h⟩ := exists_conductor ψ w.choose_spec.c w.choose_spec.c1
    refine ⟨_, pow_ne_zero (m - 1) (sgn_ne w'.choose_spec), by convert L.1 using 2; ext; simp [IsFunctionalEquationPair, IsUnequalRankIntegralPair], ?_⟩
    rintro _ _ (⟨l, -⟩ | ⟨l, -⟩ | ⟨_, W, hW, W', hW', Φ, hΦ, rfl, rfl⟩)
    · exact absurd l (lt_irrefl _)
    · exact absurd l (lt_irrefl _)
    obtain ⟨e, q⟩ := L.1.2.1 _ ⟨W, hW, W', hW', Φ, hΦ, rfl⟩
    obtain ⟨e', q'⟩ := L.2.1.2.1 _ ⟨W, hW, W', hW', hat ψ Φ, (((selfDualVolume₂ ψ ^ m : ℝ) : ℂ) • Cond.W h ⟨Φ, hΦ⟩).2, rfl⟩
    exact ⟨e, e', q, q', L.2.2 _ hW _ hW' _ hΦ e e' q q'⟩
theorem HasLocalFunctionalEquation₃.la {p η} (h : HasLocalFunctionalEquation₃ v p P Pd η) : La v η := by
  suffices La v (η * 1) by simpa using this
  exact Ja.span_quot h.1
    { carrier := {e | La v (η * e)}
      zero_mem' := by show La v _; rw [mul_zero]; exact isLaurentPolynomialIn_const 0
      add_mem' := fun a b => by simpa [mul_add] using IsLaurentPolynomialIn₂.add a b
      smul_mem' := fun c e a => by
        show La v _
        rw [mul_smul_comm]; exact (isLaurentPolynomialIn_const c).mul a } fun Ψ ⟨Ψd, m⟩ e q => by
    obtain ⟨e1, e', a, b, c⟩ := h.2 _ _ m
    show La v _
    rw [quot_uniq q a, show η * e1 = _ from funext fun s => (c s).symm]; exact (quot_iff.1 b).1.refl
theorem quot_x {Ψ e e1} (a : Quot v P Ψ e) (b : Quot v P1 Ψ e1) (s) : e s * P1.eval (Xs v s) = e1 s * P.eval (Xs v s) :=
  congrFun (La.ext ((quot_iff.1 a).1.mul (isLaurentPolynomialIn_eval P1)) ((quot_iff.1 b).1.mul (isLaurentPolynomialIn_eval P)) (by
    filter_upwards [(quot_iff.1 a).2, (quot_iff.1 b).2] with s p q
    show e s * _ = e1 s * _
    rw [p, q]; ring)) s
theorem HasLocalFunctionalEquation₃.cmp {p p1 η η1} (h : HasLocalFunctionalEquation₃ v p P Pd η) (h1 : HasLocalFunctionalEquation₃ v p1 P1 Pd1 η1) (le : ∀ a b, p1 a b → p a b) (s) :
    η s * P.eval (Xs v s) * Pd1.eval (Xs v (1 - s)) = η1 s * P1.eval (Xs v s) * Pd.eval (Xs v (1 - s)) := by
  have := Ja.span_quot h1.1 (LinearMap.ker ((η s * P.eval (Xs v s) * Pd1.eval (Xs v (1 - s)) -
    η1 s * P1.eval (Xs v s) * Pd.eval (Xs v (1 - s))) • LinearMap.proj s)) fun Ψ ⟨Ψd, m⟩ e q => by
    obtain ⟨e1, e1', a1, b1, c1⟩ := h1.2 _ _ m
    obtain ⟨e0, e0', a, b, c⟩ := h.2 _ _ (le _ _ m)
    have x := quot_x a a1 s
    have y := quot_x b b1 (1 - s)
    rw [c, c1] at y
    simp only [quot_uniq q a1, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    linear_combination P1.eval (Xs v s) * y - η s * Pd1.eval (Xs v (1 - s)) * x
  simpa [sub_eq_zero] using this
def gm (v : Pl F) (P Pd : ℂ[X]) (ε : ℂ → ℂ) (s : ℂ) : ℂ := ε s * P.eval (Xs v s) / Pd.eval (Xs v (1 - s))
theorem ev_refl (h : P.eval 0 = 1) : ∀ᶠ s in lR, P.eval (Xs v (1 - s)) ≠ 0 := (La.refl (isLaurentPolynomialIn_eval P)).ev fun z => by
  obtain ⟨s, hs⟩ := (poly_ev (v := v) (P := P) (by rintro rfl; simp at h)).exists
  exact hs (by simpa using congrFun z (1 - s))
theorem LE.one (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : P.eval 0 = 1 ∧ Pd.eval 0 = 1 := by
  rcases L with ⟨_, L⟩ | ⟨_, L⟩ | ⟨_, L⟩ <;> exact ⟨L.1.1, L.2.1.1⟩
theorem epsilon_laurent_of_lEpsilonFactors (w : HasWhittakerTypeFunctional ρ ψ) (w' : HasWhittakerTypeFunctional ρ' ψ) (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : La v ε := by
  obtain ⟨c, c0, h⟩ := functionalEquation_of_lEpsilonFactors w w' L
  convert (isLaurentPolynomialIn_const c⁻¹).mul h.la using 1; funext s; simp [c0]
theorem cmp (w : HasWhittakerTypeFunctional ρ ψ) (w' : HasWhittakerTypeFunctional ρ' ψ) (w1 : HasWhittakerTypeFunctional ρ1 ψ) (w1' : HasWhittakerTypeFunctional ρ1' ψ) (a : Sub ρ1 ρ ψ) (b : Sub ρ1' ρ' ψ)
    (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) (L1 : HasPairLAndEpsilonFactors ρ1 ρ1' ψ P1 Pd1 ε1) : ∃ c ≠ 0, ∀ᶠ s in lR, gm v P Pd ε s = c * gm v P1 Pd1 ε1 s := by
  obtain ⟨c, c0, h⟩ := functionalEquation_of_lEpsilonFactors w w' L
  obtain ⟨c1, c1', h1⟩ := functionalEquation_of_lEpsilonFactors w1 w1' L1
  refine ⟨c1 / c, div_ne_zero c1' c0, ?_⟩
  filter_upwards [ev_refl (v := v) (LE.one L).2, ev_refl (v := v) (LE.one L1).2] with s p q
  have := h.cmp h1 (fun _ _ => IsFunctionalEquationPair.mono a b) s
  simp only [gm]; field_simp; linear_combination this
theorem gamMul {I : Type} [Fintype I] {Q Qd η} (h : GamMul (I := I) v P Pd ε Q Qd η) (a : Pd.eval 0 = 1)
    (b : ∀ i, (Qd i).eval 0 = 1) : ∀ᶠ s in lR, gm v P Pd ε s = ∏ i, gm v (Q i) (Qd i) (η i) s := by
  filter_upwards [ev_refl (v := v) a, eventually_all.2 fun i => ev_refl (v := v) (b i)] with s p q
  simp only [gm, Finset.prod_div_distrib]
  exact (div_eq_div_iff p (Finset.prod_ne_zero_iff.2 fun i _ => q i)).2 (h s)
theorem sub_of (hc : Continuous ψ) (hs : Smooth ρ.π) {A} (hA : Jac.Inv ρ.π A) (T : A →ₗ[ℂ] ρ1.Y) (sur : Function.Surjective T)
    (e : ∀ g y, T (Jac.sub _ A hA g y) = ρ1.π g (T y)) : Sub ρ1 ρ ψ := by
  have : ∀ ψ : AddChar (Fv F v) Circle, Continuous ψ → Wh ρ1 ψ ⊆ Wh ρ ψ := by
    rintro ψ hc _ ⟨l, a, y, rfl⟩
    obtain ⟨y, rfl⟩ := sur y
    obtain ⟨Λ, b, c⟩ := exists_isWhittakerFunctionalGL_extension hc (Jac.smooth_sub hs hA) hs A.subtype Subtype.val_injective (fun _ _ => rfl) (l := l ∘ₗ T)
      fun u hu y => by simp [e, a u hu]
    exact ⟨Λ, b, y, funext fun g => by rw [← e]; exact (c _).symm⟩
  exact ⟨this _ hc, this _ (cont_inv hc)⟩
theorem exists_gen (w : HasWhittakerTypeFunctional ρ ψ) : ∃ g : Rp (GG n v), g.Good ∧ Generic g ψ ∧ Sub g ρ ψ := by
  obtain ⟨Λ, S⟩ := w
  let N : Submodule ℂ ρ.Y := ⨅ g, LinearMap.ker (Λ ∘ₗ ρ.π g)
  have mN : ∀ y, y ∈ N ↔ ∀ g, Λ (ρ.π g y) = 0 := fun y => by simp [N]
  have hN : Jac.Inv ρ.π N := fun g y h => (mN _).2 fun a => by rw [← pi_mul]; exact (mN _).1 h _
  have sq := Jac.smooth_quo S.s hN
  have ad : Admis (Jac.quo ρ.π N hN) := (Jac.glD v _).adm_iff.2 ⟨sq, fun m _ => by
    have := fd_adm S.a ((Jac.glD v _).J_open m)
    refine Module.Finite.of_surjective (N.mkQ.restrict (p := fx ρ.π ((Jac.glD v _).J m)) fun y h j hj =>
      congrArg N.mkQ (h j hj)) fun y => ?_
    obtain ⟨x, -, a, b⟩ := (Jac.eqOn_mkQ hN).fx S.s ((Jac.glD v _).J_cpt m) Jac.inv_top sq y.2 (by simp)
    exact ⟨⟨x, a⟩, Subtype.ext b⟩⟩
  obtain ⟨y1, h1⟩ := S.one
  obtain ⟨g, gg, T, e, inj, -⟩ := BernsteinZelevinskyTheory.sub_irr ad Jac.inv_top fun z => by
    have : N.mkQ y1 ∈ (⊥ : Submodule ℂ _) := z ▸ trivial
    simpa [h1] using (mN _).1 ((Submodule.Quotient.mk_eq_zero _).1 this) 1
  have le : N ≤ LinearMap.ker Λ := fun y h => by simpa using (mN _).1 h 1
  have : ∀ ψ : AddChar (Fv F v) Circle, Continuous ψ → Wh g ψ ⊆ Wh ρ ψ := by
    rintro ψ hc _ ⟨l, a, y, rfl⟩
    obtain ⟨L, b, c⟩ := exists_isWhittakerFunctionalGL_extension hc gg.1 sq T inj (fun g y => e g y trivial) a
    obtain ⟨x, hx⟩ := N.mkQ_surjective (T y)
    exact ⟨L ∘ₗ N.mkQ, fun u hu y => b u hu (N.mkQ y), x, funext fun a => by rw [← c, e a y trivial, ← hx]; rfl⟩
  refine ⟨g, gg, Ld.gen_iff.2 ⟨N.liftQ Λ le ∘ₗ T, fun z => ?_, fun u hu y => ?_⟩, this _ S.c, this _ (cont_inv S.c)⟩
  · obtain ⟨y, hy⟩ := @exists_ne _ gg.2.1 0
    obtain ⟨x, hx⟩ := N.mkQ_surjective (T y)
    refine hy (inj (hx.symm.trans (((Submodule.Quotient.mk_eq_zero _).2 ((mN _).2 fun a => ?_)).trans (map_zero T).symm)))
    have := LinearMap.congr_fun z (g.π a y)
    rwa [LinearMap.comp_apply, e a y trivial, ← hx] at this
  · obtain ⟨x, hx⟩ := N.mkQ_surjective (T y)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e u y trivial, ← hx]; exact S.w u hu x
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.WhittakerTypeLFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2
open MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red (th)
open Jac hiding act AA Gd
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m k : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
theorem exists_laurent_eq_mul_polynomial_eval {X : Type} {R : Rel v X} {x0 x : X} {Q : ℂ[X]} {Ψ : X → ℂ → ℂ} {c : ℂ}
    (U : ∀ (E : Type) [AddCommGroup E] [Module ℂ E] τ (B : X → E), Unr τ → Sat R τ B → B x0 = 0 → aeval (τ (unif v)) Q (B x) = 0)
    (h : SatisfiesLinearRelations R (fun t s => nt t (c - s)) Ψ) {a} (h0 : ∀ᶠ s in lR, Ψ x0 s = a) :
    ∃ e, La v e ∧ ∀ᶠ s in lR, e s = Ψ x s * Q.eval (nt (unif v) (c - s)) := by
  let S : Submodule ℂ (ℂ → ℂ) :=
    { carrier := {f | ∃ e, La v e ∧ ∀ᶠ s in lR, f s = e s}
      zero_mem' := ⟨_, isLaurentPolynomialIn_const 0, by simp⟩
      add_mem' := fun ⟨_, a1, a2⟩ ⟨_, b1, b2⟩ => ⟨_, a1.add b1, (a2.and b2).mono fun s c => by simp [c.1, c.2]⟩
      smul_mem' := fun c _ ⟨_, a1, a2⟩ => ⟨_, (isLaurentPolynomialIn_const c).mul a1, a2.mono fun s c => by simp [c]⟩ }
  let τ0 : Representation ℂ (Fv F v)ˣ (ℂ → ℂ) :=
    { toFun := fun t => Algebra.lmul ℂ _ fun s => nt t (c - s)
      map_one' := by ext f s; simp [nt]
      map_mul' := fun a b => by ext f s; simp [nt_map_mul, mul_assoc] }
  have i : Jac.Inv τ0 S := fun t _ ⟨_, a1, a2⟩ => ⟨_, (La_nt_sub t c).mul a1, a2.mono fun s c => by simp [τ0, c]⟩
  have := U _ (Jac.quo τ0 S i) (fun x => S.mkQ (Ψ x)) (fun t e => by
      refine LinearMap.ext fun z => ?_
      obtain ⟨f, rfl⟩ := S.mkQ_surjective z
      exact congrArg S.mkQ (funext fun s => by simp [τ0, nt_eq_one_of_norm_eq_one e]))
    (fun x1 x2 x3 a b t e => (Submodule.Quotient.eq S (y := a • Ψ x2 + b • τ0 t (Ψ x3))).2
      ⟨_, isLaurentPolynomialIn_const 0, (h _ _ _ _ _ _ e).mono fun s c => by simp [τ0, c, mul_assoc]⟩)
    ((Submodule.Quotient.mk_eq_zero S).2 ⟨_, isLaurentPolynomialIn_const a, h0⟩)
  rw [← map_aeval_of_intertwining S.mkQ (a := τ0 (unif v)) (fun _ => rfl)] at this
  obtain ⟨e, a1, a2⟩ := (Submodule.Quotient.mk_eq_zero S).1 this
  refine ⟨_, a1, a2.mono fun s c' => ?_⟩
  have := map_aeval_of_intertwining (LinearMap.proj s : (ℂ → ℂ) →ₗ[ℂ] ℂ) (a := τ0 (unif v))
    (b := algebraMap ℂ _ (nt (unif v) (c - s))) (fun _ => by simp [τ0]) Q (Ψ x)
  rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at this
  simp only [LinearMap.proj_apply, Module.algebraMap_end_apply, smul_eq_mul] at this
  rw [← c', this]; ring
theorem res2 {ρ : Representation ℂ (GG n v) V} {ρ' : Representation ℂ (GG m v) V'} (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') {y1'}
    (e' : Λ' y1' = 1) (k : ℕ) : ∀ (hn : k < n) (hm : k ≤ m), ∃ y0 : V,
      Gd (fun g : GG k v => Λ (ρ (emb hn.le g) y0) * Λ' (ρ' (emb hm g) y1')) ∧
      ∀ τ (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ), MirabolicDescentStep ψ ρ ρ' hn hm τ B → B y0 y1' = 0 → ∃ y, Λ y = 1 ∧ B y = 0 := by
  obtain ⟨c, h⟩ := exists_conductor ψ S.c S.c1
  induction k with
  | zero =>
    intro hn _
    obtain ⟨y, hy⟩ := S.one
    obtain ⟨y0, G, K⟩ := res_zero S S' hy e' hn
    exact ⟨y0, G, fun τ B s z => ⟨y, hy, LinearMap.ext fun y' => by simpa using K ℂ τ B s z y y'⟩⟩
  | succ k ih =>
    intro hn hm
    obtain ⟨y0, G, K⟩ := ih hn.le (Nat.le_of_succ_le hm)
    have s1 := smooth_comp S.s _ (emb_cont hn.le)
    have s2 := smooth_comp S'.s _ (emb_cont hm)
    obtain ⟨j, s⟩ := (eventually_isCommonLevel s1 s2 y0 y1').exists
    let X := XD_xk_of_smooth hn S.s
    have wh : ∀ y φ (g : GG (k + 1) v), Λ (ρ (emb hn.le g) (X.act h y φ)) = φ.1 (eA _ _ ᵥ* g.val) * Λ (ρ (emb hn.le g) y) :=
      fun y φ g => X.functional_act_eq_apply_mul h y _ (Λ ∘ₗ ρ (emb hn.le g)) _ fun u _ => by
        rw [LinearMap.comp_apply, ← pi_mul, embed_mul_columnUnipotent, pi_mul, S.w _ (uniT_xk _ _), supA_xk_eq_dotProduct, dotProduct_comm,
          dotProduct_mulVec, dotProduct_comm]; rfl
    refine ⟨X.act h y0 (bl (eA _ _) (-j)), by simpa only [wh] using isUnitDetIndicator_succ hn.le hm S.w S'.w s G, fun τ B T z => ?_⟩
    obtain ⟨D, fl, hD, I, H, T'⟩ := T.desc h S.s S'.s
    obtain ⟨y, a, b⟩ := K _ fl T' (by
      have := I j _ _ s _ fun x => norm_sub_le_of_bl_ne_zero
      rw [hD, z, schwartzBruhatIntegral_ballIndicator] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (qC _))
    obtain ⟨i, t⟩ := (eventually_isCommonLevel s1 s1 y y).exists
    refine ⟨X.act h y (bl (eA _ _) (-i)), by
      simpa [ballIndicator_apply, a, pow_nonneg (residueCard_pos₃ v).le] using wh y (bl (eA _ _) (-i)) 1, LinearMap.ext fun y' => ?_⟩
    obtain ⟨l, u, li⟩ := ((eventually_isCommonLevel s1 s2 y y').and (eventually_ge_atTop i)).exists
    rw [← hD]
    refine (Submodule.span_le (p := LinearMap.ker (D y y'))).2 ?_ (dec _ (l := -l) (bl_add_eq_of_norm_le _ (by omega)))
    rintro _ ⟨ξ, p, rfl⟩
    obtain ⟨κ, k1, rfl⟩ := trK t.1 (norm_sub_le_of_bl_ne_zero p)
    have kK := principalCongruenceSubgroupGL_le₄ _ k1
    have := H.e κ y y' (bl (eA _ _ ᵥ* κ.val) (-l))
    rw [H.u.det (norm_det_integralGLSubgroup kK), (t.2 κ k1).1, show opM κ (bl (eA _ _ ᵥ* κ.val) (-l)) = bl (eA _ _) (-l) from
      Subtype.ext (funext fun x => by rw [leviOperator_apply, ballIndicator_apply, ballIndicator_apply, ← sub_vecMul, norm_vecMul_K kK]),
      I l y _ ⟨u.1, fun g hg => ⟨(u.2 g hg).1, by
        rw [← pi_mul, show g * κ = κ * (κ⁻¹ * g * κ⁻¹⁻¹) by group, pi_mul, (u.2 _ (principalCongruenceSubgroupGL_conj (inv_mem kK) hg)).2]⟩⟩ _
        fun x => norm_sub_le_of_bl_ne_zero, b] at this
    simpa using this.symm
variable {ρ : Representation ℂ (GG (n + 1) v) V} {ρ' : Representation ℂ (GG (n + 1) v) V'}
theorem core_eq2 (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') {R} (hR : ∀ j, 0 < j → j ≤ n + 1 → KillsJacquetPairings ρ ρ' j (R j)) :
    ∃ x0 a, Un (EqualRankLinearRelation ρ ρ').r x0 (DescentPolynomial v R (n + 1)) ∧ a ≠ 0 ∧ (∀ᶠ s in lR, QuotientZetaIntegral 0 (fE ρ Λ ρ' Λ' x0) s = a) ∧ x0.2.2.1 0 = 0 ∧
      ∀ x : V × V' × SchwartzBruhatSpace (n + 1) v, x.2.2.1 0 = 0 → ∀ (E : Type) [AddCommGroup E] [Module ℂ E] τ (B : _ → E), Unr τ →
        Sat (EqualRankLinearRelation ρ ρ').r τ B → B x0 = 0 → aeval (τ (unif v)) ((DescentPolynomial v R n).comp (C (((qv v)⁻¹ : ℝ) : ℂ) * X)) (B x) = 0 := by
  obtain ⟨y1', e'⟩ := S'.one
  obtain ⟨y0, φ0, G, p0, K⟩ := res_top S.s S'.s S.w S'.w (hR _ n.succ_pos le_rfl)
    (res_all S S' e' n (fun j a b => hR j a (b.trans n.le_succ)) _ _)
  obtain ⟨a, a0, ha⟩ := exists_Zt_eventually_const (convergent_fE S S' (y0, y1', φ0)) G 0
  have U : ∀ (E : Type) [AddCommGroup E] [Module ℂ E] τ (B : _ → E), Unr τ → Sat (EqualRankLinearRelation ρ ρ').r τ B → B (y0, y1', φ0) = 0 →
      (∀ y y' φ, aeval (τ (unif v)) (DescentPolynomial v R (n + 1)) (B (y, y', φ)) = 0) ∧
        ∀ y y' φ, φ.1 0 = 0 → aeval (sc τ (unif v)) (DescentPolynomial v R n) (B (y, y', φ)) = 0 := fun E _ _ τ B u s z => by
    have l : ∀ x1 x2 x3 a b, EqualRankLinearRelation ρ ρ' x1 x2 x3 a b 1 → B x1 = a • B x2 + b • B x3 := fun x1 x2 x3 a b r => by
      simpa using s _ _ _ _ _ _ ⟨1, rfl, r⟩
    exact K E τ (mkL (fun y => mkL (fun y' => mkL (fun φ => B (y, y', φ))
      fun a b p q => l _ _ _ _ _ (.inl ⟨rfl, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩))
      fun a b p q => LinearMap.ext fun φ => l _ (_, _, φ) (_, _, φ) _ _ (.inl ⟨rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩))
      fun a b p q => LinearMap.ext₂ fun y' φ => l _ (_, y', φ) (_, y', φ) _ _ (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩))
      ⟨S.s, S'.s, u, fun g y y' φ => by
        simpa [mkL] using s _ (y, y', φ) (y, y', φ) _ _ _ ⟨g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩⟩ z
  refine ⟨_, a, fun E _ _ τ B u s z x => (U E τ B u s z).1 _ _ _, a0, ha, p0, fun x e E _ _ τ B u s z => ?_⟩
  simpa [aeval_comp, sc, norm_unif, Algebra.smul_def] using (U E τ B u s z).2 _ _ _ e
theorem exists_test_vectors_equal_rank (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') : ∃ (x : V × V' × SchwartzBruhatSpace (n + 1) v) (a : ℂ), a ≠ 0 ∧
    (∀ᶠ s in lR, QuotientZetaIntegral 0 (fE ρ Λ ρ' Λ' x) s = a) ∧ SchwartzBruhatIntegral x.2.2 ≠ 0 ∧ ∀ B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ,
      (∀ g y y', B (ρ g y) (ρ' g y') = B y y') → B x.1 x.2.1 = 0 → ∃ y ≠ 0, B y = 0 := by
  obtain ⟨y1', e'⟩ := S'.one
  obtain ⟨y0, G, K⟩ := res2 S S' e' n n.lt_succ_self n.le_succ
  obtain ⟨j, s⟩ := (eventually_isCommonLevel S.s S'.s y0 y1').exists
  have e : ρ.comp (emb le_rfl) = ρ := MonoidHom.ext fun g => by simp [emb_self]
  have e' : ρ'.comp (emb le_rfl) = ρ' := MonoidHom.ext fun g => by simp [emb_self]
  have := isUnitDetIndicator_succ le_rfl le_rfl S.w S'.w (j := j) (by rwa [e, e']) G
  simp only [emb_self] at this
  obtain ⟨a, a0, ha⟩ := exists_Zt_eventually_const (convergent_fE S S' (y0, y1', bl (eA _ _) (-j))) ((congrArg MirabolicRankinSelberg.Gd (funext fun g => mul_rotate _ _ _)).mp this) 0
  refine ⟨_, a, a0, ha, by rw [schwartzBruhatIntegral_ballIndicator]; exact qC _, fun B i z => (K 1 B ⟨fun _ _ => rfl, fun g y y' => i _ _ _,
    fun w hw => by simp [eq_one_of_Yk_of_le hw le_rfl], fun w hw => by simp [eq_one_of_Yk_of_le hw le_rfl], fun _ u y y' => i _ _ _⟩ z).imp
      fun y h => ⟨by rintro rfl; simp at h, h.2⟩⟩
structure NormalisedIntegralValues (ρ : Representation ℂ (GG (n + 1) v) V) (ρ' : Representation ℂ (GG (n + 1) v) V') (Λ Λ') (P : ℂ[X])
    (e : V × V' × SchwartzBruhatSpace (n + 1) v → ℂ → ℂ) : Prop where
  q : ∀ x, Quot v P (QuotientZetaIntegral 0 (fE ρ Λ ρ' Λ' x)) (e x)
  ne : ∀ s, ∃ x, e x s ≠ 0
def τs (v : Pl F) (z : ℂ) : (Fv F v)ˣ →* Module.End ℂ ℂ where
  toFun t := algebraMap ℂ _ (nt t z)
  map_one' := by simp [nt]
  map_mul' a b := by rw [nt_map_mul, map_mul]
theorem τs_unr (z) : Unr (τs v z) := fun t e => by simp [τs, nt_eq_one_of_norm_eq_one e]
theorem τs_ev (z) (Q : ℂ[X]) (w) : aeval (τs v z (unif v)) Q w = Q.eval (Xs v z) * w := by
  rw [show τs v z (unif v) = algebraMap ℂ _ (nt (unif v) z) from rfl, aeval_algebraMap_apply, coe_aeval_eq_eval,
    Module.algebraMap_end_apply, smul_eq_mul, nt_unif_eq_Xs]
variable {P Pd : ℂ[X]} {e : V × V' × SchwartzBruhatSpace (n + 1) v → ℂ → ℂ}
theorem NormalisedIntegralValues.sat (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') (E : NormalisedIntegralValues ρ ρ' Λ Λ' P e) (s) : Sat (EqualRankLinearRelation ρ ρ').r (τs v (0 - s)) fun x => e x s :=
  fun x1 x2 x3 a b t r => by
    beta_reduce; rw [rel_exact (La_nt_sub · 0) (zetaIntegrals_satisfy_relations_equal_rank S S') E.q r]; simp [τs]; ring
theorem ev_const {Ψ e a} (q : Quot v P Ψ e) (h : ∀ᶠ s in lR, Ψ s = a) (s) : e s = a * P.eval (Xs v s) :=
  congrFun (quot_uniq q (quot_iff.2 ⟨(isLaurentPolynomialIn_const a).mul (isLaurentPolynomialIn_eval P), h.mono fun s e => by simp [e]⟩)) s
theorem pairing {z} {D : V × V' × SchwartzBruhatSpace (n + 1) v → ℂ} (s : Sat (EqualRankLinearRelation ρ ρ').r (τs v z) D) (h : ∀ x, x.2.2.1 0 = 0 → D x = 0) :
    ∃ B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ, (∀ x, D x = x.2.2.1 0 * B x.1 x.2.1) ∧ ∀ g y y', B (ρ g y) (ρ' g y') = nd z g * B y y' := by
  have l : ∀ x1 x2 x3 a b, EqualRankLinearRelation ρ ρ' x1 x2 x3 a b 1 → D x1 = a • D x2 + b • D x3 := fun x1 x2 x3 a b r => by
    simpa using s _ _ _ _ _ _ ⟨1, rfl, r⟩
  have i0 : (ind (n + 1) v 0).1 0 = 1 := if_pos (norm_zero.le.trans (residueCard_zpow_pos _).le)
  have k : ∀ y y' φ, D (y, y', φ) = φ.1 0 * D (y, y', ind _ v 0) := fun y y' φ => by
    have := l _ (y, y', φ) (y, y', ind _ v 0) 1 (-φ.1 0) (.inl ⟨rfl, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩)
    rw [h _ (by show 1 * φ.1 0 + -φ.1 0 * (ind (n + 1) v 0).1 0 = 0; rw [i0]; ring)] at this
    simp only [smul_eq_mul] at this; linear_combination -this
  refine ⟨mkL (fun y => mkL (fun y' => D (y, y', ind _ v 0))
    fun a b p q => l _ (_, _, _) (_, _, _) _ _ (.inl ⟨rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩))
    fun a b p q => LinearMap.ext fun y' => l _ (_, y', _) (_, y', _) _ _ (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩), fun x => k _ _ _,
    fun g y y' => ?_⟩
  have := s _ (y, y', ind _ v 0) (y, y', ind _ v 0) _ _ _ ⟨g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  rw [k, leviOperator_apply, zero_vecMul, i0] at this
  simpa [mkL, τs, nd_eq_nt_det] using this
theorem le_ev {ρ ρ' : Rp (GG (n + 1) v)} {Λ Λ' ε} (S : WhittakerTypeFunctional ρ.π ψ Λ) (S' : WhittakerTypeFunctional ρ'.π ψ⁻¹ Λ') (h : Cond ψ c) (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε) :
    ∃ e e' : ρ.Y × ρ'.Y × SchwartzBruhatSpace (n + 1) v → ℂ → ℂ, ∃ η : ℂ → ℂ, NormalisedIntegralValues ρ.π ρ'.π Λ Λ' P e ∧ (∀ x, Quot v Pd (QuotientZetaIntegral 0 (fE (tρ ρ.π) (tΛ ρ.π Λ) (tρ ρ'.π) (tΛ ρ'.π Λ') x)) (e' x)) ∧
      (∀ s, η s ≠ 0) ∧ ∀ y y' φ s, e' (y, y', φ) (1 - s) = η s * e (y, y', InverseFourierOperator h φ) s := by
  have a : ∀ x : _ × _ × SchwartzBruhatSpace _ v, ∃ e, Quot v P (QuotientZetaIntegral 0 (fE ρ.π Λ ρ'.π Λ' x)) e := fun x =>
    L.1.2.1 _ ⟨_, S.wh.2 ⟨_, rfl⟩, _, S'.wh.2 ⟨_, rfl⟩, _, x.2.2.2, (equalRank_integral_eq_quotientZetaIntegral _ _ _).symm⟩
  have b : ∀ x : _ × _ × SchwartzBruhatSpace _ v, ∃ e, Quot v Pd (QuotientZetaIntegral 0 (fE (tρ ρ.π) (tΛ ρ.π Λ) (tρ ρ'.π) (tΛ ρ'.π Λ') x)) e := fun x =>
    L.2.1.2.1 _ ⟨_, S.wh.2 ⟨_, rfl⟩, _, S'.wh.2 ⟨_, rfl⟩, _, x.2.2.2, by rw [tilde_Wf, tilde_Wf]; exact (equalRank_integral_eq_quotientZetaIntegral _ _ _).symm⟩
  choose e he using a
  choose e' he' using b
  have d := Ja.selfDualVolume_pow_ne_zero S.c S.c1 (n + 1)
  refine ⟨e, e', fun s => centralCharacterNegOne ρ' ^ n * ε s / (selfDualVolume₂ ψ ^ (n + 1) : ℝ), ⟨he, fun s => ?_⟩, he', fun s =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (sgn_ne S')) ((Ja.mono_eq S.c S.c1 L).ne s)) d, fun y y' φ s => ?_⟩
  · by_contra! z
    simpa using Ja.span_quot L.1 (LinearMap.ker (LinearMap.proj s)) (by
      rintro _ ⟨W, hW, W', hW', Φ, hΦ, rfl⟩ f q
      obtain ⟨y, rfl⟩ := S.wh.1 hW
      obtain ⟨y', rfl⟩ := S'.wh.1 hW'
      rw [equalRank_integral_eq_quotientZetaIntegral y y' ⟨Φ, hΦ⟩] at q
      rw [quot_uniq q (he _)]; exact z _)
  · have q := he' (y, y', φ)
    have := L.2.2 _ (S.wh.2 ⟨y, rfl⟩) _ (S'.wh.2 ⟨y', rfl⟩) _ (InverseFourierOperator h φ).2 (e (y, y', InverseFourierOperator h φ)) (fun s => (selfDualVolume₂ ψ ^ (n + 1) : ℝ) * e' (y, y', φ) s)
      (by rw [equalRank_integral_eq_quotientZetaIntegral]; exact he _) (by
        rw [show hat ψ (InverseFourierOperator h φ).1 = (((selfDualVolume₂ ψ ^ (n + 1) : ℝ) : ℂ) • Cond.W h (InverseFourierOperator h φ)).1 from rfl, fourier_inverseFourierOperator, tilde_Wf, tilde_Wf, equalRank_integral_eq_quotientZetaIntegral,
          show fE (tρ ρ.π) (tΛ ρ.π Λ) (tρ ρ'.π) (tΛ ρ'.π Λ') (y, y', ((selfDualVolume₂ ψ ^ (n + 1) : ℝ) : ℂ) • φ) = fun g => ((selfDualVolume₂ ψ ^ (n + 1) : ℝ) : ℂ) *
            fE (tρ ρ.π) (tΛ ρ.π Λ) (tρ ρ'.π) (tΛ ρ'.π Λ') (y, y', φ) g from funext fun g => mul_left_comm _ _ _, zetaIntegral_const_mul₂]
        exact quot_iff.2 ⟨(isLaurentPolynomialIn_const _).mul (quot_iff.1 q).1, (quot_iff.1 q).2.mono fun s e => by rw [e, mul_assoc]⟩) s
    rw [div_mul_eq_mul_div, eq_div_iff d, mul_comm]; exact this
theorem JL_Wi_eq_apply_zero (h : Cond ψ c) (φ : SchwartzBruhatSpace k v) : SchwartzBruhatIntegral (InverseFourierOperator h φ) = φ.1 0 ∧ ((InverseFourierOperator h φ).1 0 = 0 → SchwartzBruhatIntegral φ = 0) := by
  have k1 : ∀ f : SchwartzBruhatSpace k v, (h.W f).1 0 = SchwartzBruhatIntegral f := fun f => by rw [h.W_apply]; simp [SchwartzBruhatIntegral]; rfl
  refine ⟨by rw [← k1, fourier_inverseFourierOperator], fun z => ?_⟩
  have := LinearMap.congr_fun (h.WW (n := k)) (InverseFourierOperator h φ)
  rw [← k1, ← fourier_inverseFourierOperator h φ, ← Module.End.mul_apply, this, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, leviOperator_apply,
    zero_vecMul, z, smul_zero]
theorem exc {ρ ρ' : Rp (GG (n + 1) v)} {Λ Λ' ε} (S : WhittakerTypeFunctional ρ.π ψ Λ) (S' : WhittakerTypeFunctional ρ'.π ψ⁻¹ Λ') (hi : Irred ρ.π) (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε)
    (z : ∀ x e, Quot v P (QuotientZetaIntegral 0 (fE ρ.π Λ ρ'.π Λ' x)) e → x.2.2.1 0 = 0 → e 0 = 0) : Pd.eval (Xs v 1) ≠ 0 := fun p => by
  obtain ⟨c, h⟩ := exists_conductor ψ S.c S.c1
  obtain ⟨e, e', η, E, q, n0, fe⟩ := le_ev S S' h L
  obtain ⟨B, a, b⟩ := pairing (E.sat S S' 0) fun x => z x _ (E.q x)
  simp only [sub_zero, normDetPow_zero, one_mul] at b
  obtain ⟨x, t, -, t1, t2, t3⟩ := exists_test_vectors_equal_rank S.tilde_whittakerType S'.tilde_whittakerType
  have := fe x.1 x.2.1 x.2.2 0
  rw [sub_zero, ev_const (q _) t1, p, mul_zero, a] at this
  obtain ⟨y, y0, hy⟩ := t3 B (fun g => b _) ((mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (n0 0))).resolve_left
    fun w => t2 ((JL_Wi_eq_apply_zero h _).2 w))
  obtain ⟨x', hx⟩ := E.ne 0
  refine hx ((a _).trans (mul_eq_zero_of_right _ ?_))
  rw [LinearMap.mem_ker.1 (((hi.2 (LinearMap.ker B) fun g y e => LinearMap.ext fun y' => by
    rw [← pi_inv' (π := ρ'.π) g y', b, LinearMap.mem_ker.1 e]; rfl).resolve_left fun e => y0 (e.le hy)).ge trivial)]; rfl
theorem pair_pole {ρ ρ' : Rp (GG (n + 1) v)} {Λ Λ' ε} (S : WhittakerTypeFunctional ρ.π ψ Λ) (S' : WhittakerTypeFunctional ρ'.π ψ⁻¹ Λ') (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε) {R a}
    (hR : ∀ j, 0 < j → j ≤ n + 1 → KillsJacquetPairings ρ.π ρ'.π j (R j)) (r1 : DescentPolynomial v R n = 1) (r2 : R (n + 1) = X - C a) {s} {B : ρ.Y →ₗ[ℂ] ρ'.Y →ₗ[ℂ] ℂ}
    (b : ∀ g y y', B (ρ.π g y) (ρ'.π g y') = nd (0 - s) g * B y y') {y1 y1'} (hx : B y1 y1' ≠ 0) : Pd.eval (Xs v (-s)) = 0 := by
  obtain ⟨c, h⟩ := exists_conductor ψ S.c S.c1
  obtain ⟨e, e', η, E, q, n0, fe⟩ := le_ev S S' h L
  obtain ⟨x0, t, U, t0, t1, -⟩ := core_eq S S' hR
  have hQ : ∀ w, (DescentPolynomial v R (n + 1)).eval w = w ^ (n + 1) - a := fun w => by simp [DescentPolynomial, MirabolicRankinSelberg.nxt, r1, r2]
  have k0 : Xs v (0 - s) ^ (n + 1) = a := by
    have := hR _ n.succ_pos le_rfl ℂ B (algebraMap ℂ _ (Xs v (0 - s) ^ (n + 1))) (fun w hw => by simp [rad_top hw])
      (fun w hw => by simp [rad_top hw]) (fun y y' => by
        rw [b, nd_eq_nt_det, nt_eq_zpow_of_norm_eq (k := -(n + 1 : ℕ)) (by rw [GeneralLinearGroup.val_det_apply, norm_det_tμ]; simp [om, Nat.lt_succ_iff, Fin.is_le]),
          Xs, Complex.cpow_neg, _root_.zpow_neg, zpow_natCast, inv_pow]; rfl) y1 y1'
    rw [r2] at this
    rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, sub_eq_zero] at this
    exact mul_right_cancel₀ hx this
  have k1 : (DescentPolynomial v R (n + 1)).eval (Xs v (0 - (s + 1))) ≠ 0 := fun w => by
    rw [hQ, ← k0, sub_eq_zero] at w
    have := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) n.succ_ne_zero).1 ((norm_pow _ _).symm.trans ((congrArg norm w).trans (norm_pow _ _)))
    simp [Xs, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), Real.rpow_right_inj (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne'] at this
  have sT : Sat (EqualRankLinearRelation ρ.π ρ'.π).r (τs v (0 - (s + 1))) fun x => SchwartzBruhatIntegral x.2.2 * B x.1 x.2.1 := by
    rintro _ ⟨y, y', φ⟩ ⟨w, w', χ⟩ a b _ ⟨g, rfl, ⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e, e'⟩ | ⟨rfl, e, e'⟩⟩ | ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e; simp; ring
    · simp only at e e'; simp [e, e']; ring
    · simp only at e e'; simp [e, e']; ring
    · have : nd (0 - (s + 1)) g = nd (0 - s) g * nd (-1) g := by rw [← normDetPow_add]; congr 1; ring
      simp only [b, show SchwartzBruhatIntegral (opM g χ) = _ from J_M g χ, τs, MonoidHom.coe_mk, OneHom.coe_mk, ← nd_eq_nt_det, this]
      simp [nd, show SchwartzBruhatIntegral χ = WeilRepresentationPresentation.J χ from rfl, Complex.cpow_neg_one]; ring
  have T0 : SchwartzBruhatIntegral x0.2.2 * B x0.1 x0.2.1 ≠ 0 := fun w => by
    have := U ℂ _ _ (τs_unr _) sT w (y1, y1', ind _ v 0)
    rw [τs_ev, mul_eq_zero, or_iff_right k1, mul_eq_zero, or_iff_right (by show WeilRepresentationPresentation.J _ ≠ 0; rw [J_ind]; exact qC _)] at this
    exact hx this
  obtain ⟨R', -, hR', -⟩ := ex_R S.tilde_whittakerType S'.tilde_whittakerType
  obtain ⟨x, t', -, t0', t1', w⟩ := core_eq S.tilde_whittakerType S'.tilde_whittakerType fun j _ _ => hR' j
  have := U ℂ _ (fun x => SchwartzBruhatIntegral x0.2.2 * B x0.1 x0.2.1 * e x (s + 1) - e x0 (s + 1) * (SchwartzBruhatIntegral x.2.2 * B x.1 x.2.1)) (τs_unr _)
    (fun x1 x2 x3 a b t r => by
      have p := E.sat S S' (s + 1) _ _ _ _ _ _ r
      have q := sT _ _ _ _ _ _ r
      simp only [τs, MonoidHom.coe_mk, OneHom.coe_mk, Module.algebraMap_end_apply, smul_eq_mul] at p q ⊢
      rw [p, q]; ring) (by ring) (x.1, x.2.1, InverseFourierOperator h x.2.2)
  rw [τs_ev, mul_eq_zero, or_iff_right k1, (JL_Wi_eq_apply_zero h _).1, w, zero_mul, mul_zero, sub_zero, mul_eq_zero, or_iff_right T0] at this
  have f := fe x.1 x.2.1 x.2.2 (s + 1)
  rw [this, mul_zero, ev_const (q _) t1', show 1 - (s + 1) = -s by ring] at f
  exact (mul_eq_zero.1 f).resolve_left t0'
theorem refl_pole {ρ ρ' : Rp (GG (n + 1) v)} {Λ Λ' ε} (S : WhittakerTypeFunctional ρ.π ψ Λ) (S' : WhittakerTypeFunctional ρ'.π ψ⁻¹ Λ') (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε) {R a}
    (hR : ∀ j, 0 < j → j ≤ n + 1 → KillsJacquetPairings ρ.π ρ'.π j (R j)) (r1 : DescentPolynomial v R n = 1) (r2 : R (n + 1) = X - C a) {s}
    (p : P.eval (Xs v s) = 0) : Pd.eval (Xs v (-s)) = 0 := by
  obtain ⟨c, h⟩ := exists_conductor ψ S.c S.c1
  obtain ⟨e, e', η, E, q, n0, fe⟩ := le_ev S S' h L
  obtain ⟨x0, t, U, t0, t1, -, U2⟩ := core_eq2 S S' hR
  have z : e x0 s = 0 := by rw [ev_const (E.q _) t1, p, mul_zero]
  obtain ⟨B, a1, b⟩ := pairing (E.sat S S' s) fun x w => by simpa [r1] using U2 x w ℂ _ _ (τs_unr _) (E.sat S S' s) z
  obtain ⟨x', hx⟩ := E.ne s
  exact pair_pole S S' L hR r1 r2 b (right_ne_zero_of_mul (a1 x' ▸ hx))
theorem exceptional_of_double_zero {ρ ρ' : Rp (GG (n + 1) v)} {Λ Λ'} (S : WhittakerTypeFunctional ρ.π ψ Λ) (S' : WhittakerTypeFunctional ρ'.π ψ⁻¹ Λ') {R}
    (hR : ∀ j, 0 < j → j ≤ n + 1 → KillsJacquetPairings ρ.π ρ'.π j (R j)) (h2 : (X - 1) ^ 2 ∣ P)
    (h1 : ¬ (X - 1) ^ 2 ∣ (DescentPolynomial v R n).comp (C (((qv v)⁻¹ : ℝ) : ℂ) * X)) (x e) (q : Quot v P (QuotientZetaIntegral 0 (fE ρ.π Λ ρ'.π Λ' x)) e)
    (w : x.2.2.1 0 = 0) : e 0 = 0 := by
  obtain ⟨x0, t, -, -, t1, -, U2⟩ := core_eq2 S S' hR
  obtain ⟨g, lg, hg⟩ := exists_laurent_eq_mul_polynomial_eval (U2 x w) (zetaIntegrals_satisfy_relations_equal_rank S S') t1
  obtain ⟨P1, rfl⟩ := h2
  set D := (DescentPolynomial v R n).comp (C (((qv v)⁻¹ : ℝ) : ℂ) * X)
  have lX : ∀ p : ℂ[X], La v fun s => p.eval (Xs v (0 - s)) := fun p => by
    simpa [Xs] using (isLaurentPolynomialIn_eval (x := fun s => (qv v : ℂ) ^ s) p).symm residueCard_cpow_mul_negPow
  have le := (quot_iff.1 q).1
  have k := congrFun (La.ext (le.mul (lX D)) (lg.mul (isLaurentPolynomialIn_eval ((X - 1) ^ 2 * P1))) (by
    filter_upwards [hg, (quot_iff.1 q).2] with s a b
    simp only [Pi.mul_apply, a, b, nt_unif_eq_Xs]; ring))
  have X0 : Xs v 0 = 1 := by simp [Xs]
  by_contra e0
  obtain ⟨D1, hD⟩ : X - C 1 ∣ D := dvd_iff_isRoot.2 (by simpa [X0, e0] using k 0)
  have k2 := congrFun (La.ext (le.mul (lX D1)) ((lg.mul (isLaurentPolynomialIn_eval (X ^ 2 * P1))).mul (lX (X - 1))) (by
    filter_upwards [(lX (X - 1)).ev fun z => by
      have := congrFun z 1
      simp [Xs, sub_eq_zero, (one_lt_residueCard₇ v).ne'] at this] with s a
    refine mul_left_cancel₀ a ?_
    have z : Xs v (0 - s) * Xs v s = 1 := by rw [Xs, zero_sub, neg_neg, residueCard_cpow_mul_negPow]
    have := k s
    simp only [hD, Pi.mul_apply, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C] at this ⊢
    linear_combination this - g s * P1.eval (Xs v s) * (Xs v (0 - s) * Xs v s + 1 - 2 * Xs v s) * z)) 0
  obtain ⟨D2, h⟩ : X - C 1 ∣ D1 := dvd_iff_isRoot.2 (by simpa [X0, e0] using k2)
  exact h1 ⟨D2, by rw [hD, h, C_1]; ring⟩
end LocalHarmonicAnalysis.WhittakerTypeLFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {a b : ℤ → ℂ} {Ψ Φ : ℂ → ℂ}
def Bd (a : ℤ → ℂ) : Prop := ∃ L, ∀ k < L, a k = 0
theorem Sh_app (a : ℤ → ℂ) (k) : Sh a k = a (k - 1) := rfl
def ForwardIndexShift : Module.End ℂ (ℤ → ℂ) := LinearMap.funLeft ℂ ℂ (· + 1)
theorem Si_apply (a : ℤ → ℂ) (k) : ForwardIndexShift a k = a (k + 1) := rfl
theorem Sh_pow (N : ℕ) (a : ℤ → ℂ) (k) : (Sh ^ N) a k = a (k - N) := by
  induction N generalizing k with
  | zero => simp
  | succ N ih => rw [pow_succ', Module.End.mul_apply, Sh_app, ih]; congr 1; push_cast; ring
theorem Bd.tf (h : Bd a) (a0 : a ≠ 0) {p : ℂ[X]} (e : aeval Sh p a = 0) : p = 0 := by
  by_contra p0
  obtain ⟨L, hL⟩ := h
  obtain ⟨k, k1, k2⟩ := Int.exists_least_of_bdd (P := fun k => a k ≠ 0) ⟨L, fun k h => not_lt.1 fun l => h (hL k l)⟩
    (Function.ne_iff.1 a0)
  have := congrFun e (k + p.natTrailingDegree)
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single p.natTrailingDegree] at this
  · simp only [LinearMap.smul_apply, Pi.smul_apply, Sh_pow, add_sub_cancel_right, smul_eq_mul, Pi.zero_apply] at this
    exact mul_ne_zero (trailingCoeff_nonzero_iff_nonzero.2 p0) k1 this
  · intro i _ e
    simp only [LinearMap.smul_apply, Pi.smul_apply, Sh_pow, smul_eq_mul]
    rcases lt_or_gt_of_ne e with l | l
    · rw [coeff_eq_zero_of_lt_natTrailingDegree l, zero_mul]
    · rw [not_not.1 (mt (k2 _) (by omega)), mul_zero]
  · exact fun c => (c (Finset.mem_range.2 (Nat.lt_succ_of_le (natTrailingDegree_le_natDegree p)))).elim
def IsLaurentSeriesSum (v : Pl F) (a : ℤ → ℂ) (Ψ : ℂ → ℂ) : Prop := Bd a ∧ ∀ᶠ s in lR, HasSum (fun k => a k * Xs v s ^ k) (Ψ s)
theorem IsLaurentSeriesSum.congr (h : IsLaurentSeriesSum v a Ψ) (e : ∀ᶠ s in lR, Ψ s = Φ s) : IsLaurentSeriesSum v a Φ := ⟨h.1, (h.2.and e).mono fun _ x => x.2 ▸ x.1⟩
theorem IsLaurentSeriesSum.add (h : IsLaurentSeriesSum v a Ψ) (h' : IsLaurentSeriesSum v b Φ) : IsLaurentSeriesSum v (a + b) (Ψ + Φ) :=
  ⟨let ⟨L, p⟩ := h.1; let ⟨L', q⟩ := h'.1; ⟨min L L', fun k l => by simp [p k (by omega), q k (by omega)]⟩,
    (h.2.and h'.2).mono fun s x => by simpa [add_mul] using x.1.add x.2⟩
theorem IsLaurentSeriesSum.smul (h : IsLaurentSeriesSum v a Ψ) (c : ℂ) : IsLaurentSeriesSum v (c • a) (c • Ψ) :=
  ⟨let ⟨L, p⟩ := h.1; ⟨L, fun k l => by simp [p k l]⟩, h.2.mono fun s x => by simpa [mul_assoc] using x.mul_left c⟩
theorem hs_Sh {x y : ℂ} (x0 : x ≠ 0) (h : HasSum (fun k => a k * x ^ k) y) : HasSum (fun k => Sh a k * x ^ k) (x * y) :=
  (Equiv.addRight (1 : ℤ)).hasSum_iff.1 (by
    simpa [Function.comp_def, Sh_app, zpow_add_one₀ x0, mul_comm x, mul_assoc] using h.mul_right x)
theorem hasSum_forwardIndexShift {x y : ℂ} (x0 : x ≠ 0) (h : HasSum (fun k => a k * x ^ k) y) : HasSum (fun k => ForwardIndexShift a k * x ^ k) (x⁻¹ * y) :=
  (Equiv.subRight (1 : ℤ)).hasSum_iff.1 (by
    simpa [Function.comp_def, Si_apply, zpow_sub_one₀ x0, mul_comm x⁻¹, mul_assoc] using h.mul_right x⁻¹)
theorem IsLaurentSeriesSum.sh (h : IsLaurentSeriesSum v a Ψ) : IsLaurentSeriesSum v (Sh a) fun s => Xs v s * Ψ s :=
  ⟨let ⟨L, p⟩ := h.1; ⟨L + 1, fun k l => p (k - 1) (by omega)⟩, h.2.mono fun s => hs_Sh (residueCardNegPow_ne_zero s)⟩
theorem IsLaurentSeriesSum.poly (h : IsLaurentSeriesSum v a Ψ) (p : ℂ[X]) : IsLaurentSeriesSum v (aeval Sh p a) fun s => p.eval (Xs v s) * Ψ s := by
  induction p using Polynomial.induction_on with
  | C c => simpa [Pi.smul_def] using h.smul c
  | add p q x y => simpa [add_mul, Pi.add_def] using x.add y
  | monomial k c ih => simpa [pow_succ', mul_left_comm, mul_assoc] using ih.sh
theorem IsLaurentSeriesSum.zero (h : IsLaurentSeriesSum v a 0) : a = 0 := by
  by_contra a0
  obtain ⟨⟨L, hL⟩, h⟩ := h
  obtain ⟨k, k1, k2⟩ := Int.exists_least_of_bdd (P := fun k => a k ≠ 0) ⟨L, fun k h => not_lt.1 fun l => h (hL k l)⟩
    (Function.ne_iff.1 a0)
  have hN : ∀ᶠ s in lR, HasSum (fun i : ℕ => a (k + i) * Xs v s ^ i) 0 := h.mono fun s e => by
    have inj : Function.Injective fun i : ℕ => k + i := fun i j e => by simpa using e
    have := ((inj.hasSum_iff fun j hj => by
      rw [not_not.1 (mt (k2 j) fun l => hj ⟨(j - k).toNat, by simp; omega⟩), zero_mul]).2 e).mul_left (Xs v s ^ k)⁻¹
    simpa [Function.comp_def, zpow_add₀ (residueCardNegPow_ne_zero (v := v) s), mul_left_comm _ (a _), zpow_ne_zero k (residueCardNegPow_ne_zero (v := v) s)] using this
  obtain ⟨s0, h0⟩ := hN.exists
  have sm := summable_norm_iff.2 ((summable_nat_add_iff 1).2 h0.summable)
  have lim : Tendsto (fun s => ‖Xs v s‖) lR (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_Xs_nhdsNE_zero.mono_right nhdsWithin_le_nhds)
  have p0 := norm_pos_iff.2 (residueCardNegPow_ne_zero (v := v) s0)
  refine (norm_pos_iff.2 k1).not_ge (ge_of_tendsto (x := lR) (by
    simpa only [zero_mul] using lim.mul_const (‖Xs v s0‖⁻¹ * ∑' i, ‖a (k + (i + 1 : ℕ)) * Xs v s0 ^ (i + 1)‖)) ?_)
  filter_upwards [hN, lim.eventually (gt_mem_nhds p0)] with s e l
  have := (hasSum_nat_add_iff' 1).2 e
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero, pow_zero, mul_one, zero_sub] at this
  rw [← norm_neg, ← this.tsum_eq, ← mul_assoc, ← tsum_mul_left]
  refine tsum_of_norm_bounded (sm.mul_left _).hasSum fun i => ?_
  simp only [norm_mul, norm_pow, pow_succ]
  have := pow_le_pow_left₀ (norm_nonneg _) l.le i
  calc _ ≤ ‖a (k + (i + 1 : ℕ))‖ * (‖Xs v s0‖ ^ i * ‖Xs v s‖) := by gcongr
    _ = _ := by field_simp
theorem IsLaurentSeriesSum.uniq (h : IsLaurentSeriesSum v a Ψ) (h' : IsLaurentSeriesSum v b Ψ) : a = b := by
  have := (h.add (h'.smul (-1))).congr (Φ := 0) (by simp)
  simpa [← sub_eq_add_neg, sub_eq_zero] using this.zero
def DualReflectionOnSeries (v : Pl F) : Module.End ℂ (ℤ → ℂ) where
  toFun c k := c (-k) * (qv v : ℂ) ^ k
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' _ _ := funext fun _ => mul_assoc _ _ _
theorem Rf_apply₂ (c : ℤ → ℂ) (k) : DualReflectionOnSeries v c k = c (-k) * (qv v : ℂ) ^ k := rfl
theorem residuePower_one_sub_mul (s : ℂ) : Xs v (1 - s) * (qv v * Xs v s) = 1 := by
  rw [Xs, Xs, neg_sub, Complex.cpow_sub _ _ qc0, Complex.cpow_one, Complex.cpow_neg]
  have := qc0 (v := v); have := residueCardNegPow_ne_zero (v := v) (-s); rw [Xs, neg_neg] at this; field_simp
theorem exists_series_of_laurent {e : ℂ → ℂ} (h : La v e) : ∃ c, IsLaurentSeriesSum v c e ∧ IsLaurentSeriesSum v (DualReflectionOnSeries v c) fun s => e (1 - s) := by
  suffices ∃ c : ℤ → ℂ, Bd c ∧ Bd (fun k => c (-k)) ∧ ∀ s, HasSum (fun k => c k * Xs v s ^ k) (e s) by
    obtain ⟨c, p, ⟨L, q⟩, r⟩ := this
    refine ⟨c, ⟨p, .of_forall r⟩, ⟨L, fun k l => by rw [Rf_apply₂, show c (-k) = 0 from q k l, zero_mul]⟩, .of_forall fun s => ?_⟩
    convert (Equiv.neg ℤ).hasSum_iff.2 (r (1 - s)) using 2 with k
    rw [Rf_apply₂, mul_assoc, ← mul_zpow, eq_inv_of_mul_eq_one_left (residuePower_one_sub_mul s), mul_zpow]; simp [mul_zpow, mul_comm]
  obtain ⟨p, N, h⟩ := h
  refine ⟨fun k => if 0 ≤ k + N then p.coeff (k + N).toNat else 0, ⟨-N, fun k l => if_neg (by omega)⟩,
    ⟨-p.natDegree, fun k l => by beta_reduce; rw [coeff_eq_zero_of_natDegree_lt (by omega), ite_self]⟩, fun s => ?_⟩
  have inj : Function.Injective fun i : ℕ => (i : ℤ) - N := fun i j e => by simpa using e
  refine (inj.hasSum_iff fun j hj => by beta_reduce; rw [if_neg fun l => hj ⟨(j + N).toNat, by simp; omega⟩, zero_mul]).1 ?_
  have x := residueCardNegPow_ne_zero (v := v) s
  have t : HasSum (fun i => p.coeff i * Xs v s ^ i) _ := hasSum_sum_of_ne_finset_zero (s := Finset.range (p.natDegree + 1))
    fun i hi => by rw [coeff_eq_zero_of_natDegree_lt (by simpa using hi), zero_mul]
  have := t.mul_right (Xs v s ^ N)⁻¹
  rw [← eval_eq_sum_range, ← h, mul_inv_cancel_right₀ (pow_ne_zero _ x)] at this
  simpa [Function.comp_def, zpow_sub₀ x, div_eq_mul_inv, mul_assoc] using this
theorem refl_poly (p : ℂ[X]) : ∃ (N : ℕ) (A : ℂ[X]), (∀ c, aeval Sh A (DualReflectionOnSeries v c) = (Sh ^ N) (DualReflectionOnSeries v (aeval Sh p c))) ∧
    ∀ s, A.eval (Xs v s) = Xs v s ^ N * p.eval (Xs v (1 - s)) := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨0, C c, by simp, by simp⟩
  | add p q x y =>
    obtain ⟨N, A, a, b⟩ := x; obtain ⟨N', A', a', b'⟩ := y
    refine ⟨N + N', X ^ N' * A + X ^ N * A', fun c => ?_, fun s => by simp [b, b']; ring⟩
    simp only [map_add, map_mul, map_pow, aeval_X, LinearMap.add_apply, Module.End.mul_apply, a, a']
    rw [← Module.End.mul_apply, ← Module.End.mul_apply (Sh ^ N), ← pow_add, ← pow_add, add_comm N']
  | monomial k c ih =>
    obtain ⟨N, A, a, b⟩ := ih
    refine ⟨N + 1, C (qv v : ℂ)⁻¹ * A, fun d => ?_, fun s => ?_⟩
    · have : ∀ d, Sh (DualReflectionOnSeries v (Sh d)) = (qv v : ℂ)⁻¹ • DualReflectionOnSeries v d := fun d => funext fun k => by
        simp only [Sh_app, Rf_apply₂, Pi.smul_apply, smul_eq_mul, zpow_sub_one₀ (qc0 (v := v))]; ring_nf
      rw [pow_succ' X, mul_left_comm, map_mul _ X, aeval_X, Module.End.mul_apply, pow_succ, Module.End.mul_apply, this, map_smul, ← a]
      simp
    · simp only [eval_mul, eval_C, b, eval_pow, eval_X, pow_succ]
      have := qc0 (v := v)
      field_simp
      linear_combination (-c * Xs v (1 - s) ^ k * Xs v s ^ N) * residuePower_one_sub_mul (v := v) s
theorem bridge {I : Type} {a b : I → ℤ → ℂ} {Ψ Ψd : I → ℂ → ℂ} {P Pd : ℂ[X]} {η : ℂ → ℂ} (ha : ∀ x, IsLaurentSeriesSum v (a x) (Ψ x))
    (hb : ∀ x, IsLaurentSeriesSum v (b x) (Ψd x)) (h : ∀ x, ∃ e e', Quot v P (Ψ x) e ∧ Quot v Pd (Ψd x) e' ∧ ∀ s, e' (1 - s) = η s * e s)
    (l : La v η) (η0 : η ≠ 0) (p : P.eval 0 = 1) (p' : Pd.eval 0 = 1) : ∃ A B : ℂ[X], A ≠ 0 ∧ B ≠ 0 ∧
      (∀ x, aeval Sh A (DualReflectionOnSeries v (b x)) = aeval Sh B (a x)) ∧
      ∀ s, A.eval (Xs v s) * η s * P.eval (Xs v s) = B.eval (Xs v s) * Pd.eval (Xs v (1 - s)) := by
  obtain ⟨N, A, h1, h2⟩ := refl_poly (v := v) Pd
  have l0 := l.ev η0
  obtain ⟨r, M, hr⟩ := l
  refine ⟨X ^ M * A, X ^ N * r * P, mul_ne_zero (pow_ne_zero _ X_ne_zero) fun z => ?_, mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) fun z => ?_) (by rintro rfl; simp at p), fun x => ?_, fun s => by
      simp only [eval_mul, eval_pow, eval_X, h2, ← hr]; ring⟩
  · obtain ⟨s, hs⟩ := (WhittakerTypeLFactors.ev_refl (v := v) p').exists
    exact mul_ne_zero (pow_ne_zero N (residueCardNegPow_ne_zero s)) hs ((h2 s).symm.trans (by simp [z]))
  · obtain ⟨s, hs⟩ := l0.exists
    exact mul_ne_zero hs (pow_ne_zero M (residueCardNegPow_ne_zero s)) ((hr s).trans (by simp [z]))
  obtain ⟨e, e', q, q', f⟩ := h x
  obtain ⟨c, c1, c2⟩ := exists_series_of_laurent (quot_iff.1 q').1
  obtain rfl := ((hb x).poly Pd).uniq (c1.congr ((quot_iff.1 q').2.mono fun s e => e.trans (mul_comm _ _)))
  rw [map_mul, Module.End.mul_apply, h1, show Sh ^ N = aeval Sh (X ^ N : ℂ[X]) by simp]
  refine ((c2.poly _).poly _).uniq (((ha x).poly _).congr ((quot_iff.1 q).2.mono fun s e => ?_))
  simp only [eval_mul, eval_pow, eval_X, ← hr, f, e]; ring
theorem Cv.sm {f : GG n v → ℂ} (h : Cv f) (c : ℂ) : IsLaurentSeriesSum v (Zs fun g => f g * nd (-c) g) (QuotientZetaIntegral c f) := by
  refine ⟨?_, ((h.int c).and (h.rt c)).mono fun s ⟨i, e⟩ => ?_⟩
  · obtain ⟨-, hN, L, _, _, -, h⟩ := h
    refine ⟨-(n * L), fun k l => (integral_congr_ae (.of_forall fun g => ?_)).trans (integral_zero _ _)⟩
    obtain ⟨u, μ, κ, hκ, hu, rfl⟩ := iwasawa_GL g
    refine ite_eq_right_iff.2 fun e => mul_eq_zero_of_left (by_contra fun z => ?_) _
    rw [mul_assoc, hN u hu] at z
    rw [valuationDet_mul, valuationDet_mul, vd_eq_zero_of_uniT hu, valuationDet_eq_zero_of_integral hκ, vd_torus_eq_sum, zero_add, add_zero] at e
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (h μ κ hκ).1 z i
    simp at this; omega
  have m : ∀ k, MeasurableSet (vd ⁻¹' {k} : Set (GG n v)) := fun k => (isLocallyConstant_valuationDet.isOpen_fiber k).measurableSet
  have := hasSum_integral_iUnion m (fun i j e => Disjoint.preimage _ (by simpa)) i.integrableOn
  rw [show ⋃ k, (vd ⁻¹' {k} : Set (GG n v)) = Set.univ from Set.eq_univ_of_forall fun g => Set.mem_iUnion.2 ⟨_, rfl⟩,
    Measure.restrict_univ, ← e] at this
  refine this.congr_fun fun k => ?_
  rw [Zs, ← integral_mul_const, ← integral_indicator (m k)]
  congr 1; funext g
  by_cases p : vd g = k
  · rw [if_pos p, Set.indicator_of_mem (show g ∈ vd ⁻¹' {k} from p), sub_eq_neg_add, normDetPow_add, mul_assoc, nd_eq_nt_det g s,
      nt_eq_zpow_of_norm_eq (k := -k) (by rw [GeneralLinearGroup.val_det_apply, norm_det_eq_zpow_neg_detValuation, p]), Xs, Complex.cpow_neg, _root_.inv_zpow']
  · rw [if_neg p, Set.indicator_of_notMem (show g ∉ vd ⁻¹' {k} from p), zero_mul]
end LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m j : ℕ} {ψ : AddChar (Fv F v) Circle}
theorem map_starGL_mN : (mN n v).map starGL = mN n v := by
  have c : Continuous (starGL : GG n v → _) := continuous_starGL
  let e : IntegralGLSubgroup v (Fin n) ≃ₜ* IntegralGLSubgroup v (Fin n) :=
    { toFun := fun k => ⟨starGL k, starGL_mem_integralGLSubgroup.2 k.2⟩, invFun := fun k => ⟨starGL k, starGL_mem_integralGLSubgroup.2 k.2⟩
      left_inv := fun k => Subtype.ext (starGL_starGL _), right_inv := fun k => Subtype.ext (starGL_starGL _)
      map_mul' := fun a b => Subtype.ext (starGL_mul _ _)
      continuous_toFun := (c.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (c.comp continuous_subtype_val).subtype_mk _ }
  have := e.isHaarMeasure_map (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ)
  have : IsProbabilityMeasure ((normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).map e) := inferInstance
  have k := Measure.isHaarMeasure_eq_of_isProbabilityMeasure ((normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).map e) (normalizedHaar _ Set.univ)
  ext s hs
  let φ : GG n v → ENNReal := s.indicator 1
  have mφ : Measurable φ := measurable_one.indicator hs
  rw [Measure.map_apply c.measurable hs, ← lintegral_indicator_one (c.measurable hs), ← lintegral_indicator_one hs]
  refine (lm (fun g => φ (starGL g)) (mφ.comp c.measurable)).trans (Eq.trans ?_ (lm φ mφ).symm)
  rw [← (Function.Involutive.toPerm (fun (μ : Fin n → ℤ) i => -μ i.rev) fun μ => by simp).tsum_eq]
  refine tsum_congr fun μ => congrArg₂ _ ?_ ?_
  · rw [auxiliarySquare, auxiliarySquare, ← Equiv.sum_comp Fin.revPerm]
    congr 4; refine Finset.sum_congr rfl fun i _ => ?_
    have := i.2
    simp only [Function.Involutive.coe_toPerm, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    rw [show ((n - (i + 1) : ℕ) : ℤ) = n - (i + 1) by omega]; ring
  · conv_rhs => rw [← k, lintegral_map (f := fun k : IntegralGLSubgroup v (Fin n) => φ (tμ n v μ * k.1)) (g := e) (mφ.comp (mt μ))
      e.continuous.measurable]
    simp only [starGL_mul, starGL_tμ, Function.Involutive.coe_toPerm, Fin.rev_rev, neg_neg]; rfl
theorem vd_Jn_mul_invT (h : GG n v) : vd (Jn n _ * invTranspose h) = -vd h := by
  rw [valuationDet_mul, valuationDet_eq_zero_of_integral Jn_mem_integralGL, zero_add, ← valuationDet_inv]; exact vd_eq_of_det_eq (det_transpose _)
theorem Rf_Zs_eq_Zs_comp_invT {f : GG n v → ℂ} (c : Continuous f) (i : ∀ u, UniT u → ∀ g, f (u * g) = f g) :
    DualReflectionOnSeries v (Zs f) = Zs fun h => f (Jn n _ * invTranspose h) * nd (-1) h := funext fun k => by
  have c' := cut_cont c isLocallyConstant_valuationDet (-k)
  rw [Rf_apply₂, Zs, Zs, ← int_inv c' (fun u hu g => by rw [valuationDet_mul, vd_eq_zero_of_uniT hu, zero_add, i u hu]) (Jn n _)]
  conv_lhs => rw [← map_starGL_mN, integral_map (f := fun y => if vd (y * Jn n _) = -k then f (y * Jn n _) else 0)
    continuous_starGL.measurable.aemeasurable (c'.comp (continuous_mul_const _)).aestronglyMeasurable, ← integral_mul_const]
  congr 1; funext h
  rw [← Ja.antidiagonal_mul_inverseTranspose, vd_Jn_mul_invT]
  by_cases p : vd h = k
  · rw [if_pos (by rw [p]), if_pos p, nd, norm_det_eq_zpow_neg_detValuation, p, Complex.cpow_neg_one]; simp
  · rw [if_neg (by simpa using p), if_neg p, zero_mul]
theorem tilde_eq_antidiagonal_mul_inverseTranspose (W : GG n v → ℂ) (g) : tilde W g = W (Jn n _ * invTranspose g) := by
  rw [tilde, toGL_eq (M := (g⁻¹).valᵀ) (g := invTranspose g) rfl]
theorem involution_involution₅ (h : GG n v) : Jn n _ * invTranspose (Jn n _ * invTranspose h) = h := by
  rw [inverseTranspose_mul₃, WhittakerTypeLFactors.inverseTranspose_antidiagonal_eq_self, ← mul_assoc, Jn_mul_self_eq_one, one_mul]; rfl
theorem nd_Jn_mul_invT (z : ℂ) (h : GG n v) : nd z (Jn n _ * invTranspose h) = nd (-z) h := by
  rw [normDetPow_mul, normDetPow_of_mem_integralGL _ Jn_mem_integralGL, one_mul, nd_invT_eq_nd_neg]
theorem w_val (hm : m ≤ n) (a b : Fin n) : (partialLongWeylElement₂ n m v).val a b = if (MirabolicRankinSelberg.sg hm a).val = b then 1 else 0 := by
  rw [weylElement_eq_inv_tailReversal hm, ← mul_one (permGL _ _)⁻¹, permGL_inv_mul]; simp [one_apply, Fin.ext_iff]
theorem w_sq (hm : m ≤ n) : partialLongWeylElement₂ n m v * partialLongWeylElement₂ n m v = 1 := Units.ext (Matrix.ext fun a b => by
  have := a.2; have := b.2
  nth_rewrite 1 [weylElement_eq_inv_tailReversal hm]
  rw [permGL_inv_mul, w_val hm]
  simp only [tailReversal_val, Units.val_one, one_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega)
theorem inverseTranspose_weylElement (hm : m ≤ n) : invTranspose (partialLongWeylElement₂ n m v) = partialLongWeylElement₂ n m v := Units.ext (Matrix.ext fun a b => by
  have := a.2; have := b.2
  show ((partialLongWeylElement₂ n m v)⁻¹).val b a = _
  rw [inv_eq_of_mul_eq_one_left (w_sq hm), w_val hm, w_val hm]
  simp only [tailReversal_val]; split_ifs <;> first | rfl | omega)
theorem J_emb (hm : m ≤ n) : Jn n _ * emb hm (Jn m _) = om _ n m * partialLongWeylElement₂ n m v := Units.ext (Matrix.ext fun a b => by
  obtain ⟨a, rfl⟩ := (sh n m).surjective a
  have := a.2; have := b.2
  rw [Units.val_mul (om _ _ _), cyclicShift_mul_apply, Units.val_mul, mul_apply, Finset.sum_eq_single (sh n m a).rev
    (fun i _ e => by rw [Jn_val, if_neg e, zero_mul]) (by simp), Jn_val, if_pos rfl, one_mul, emb_val, upperLeftEmbedMatrix_apply, w_val hm]
  simp only [Jn_val, one_apply, Fin.ext_iff, Fin.val_rev, sh_val hm, tailReversal_val]
  split_ifs <;> first | rfl | omega)
def eZ (v : Pl F) (j m : ℕ) : LocalRectangularArray v j m ≃ₜ+ LocalRectangularArray v m j where
  toFun x a b := -x b.rev a
  invFun x a b := -x b a.rev
  left_inv x := by funext a b; simp
  right_inv x := by funext a b; simp
  map_add' x y := by funext a b; simp [add_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem RJ_eq_integral_tilde (hm : m ≤ n) (hj : m + j ≤ n) (W : GG n v → ℂ) (h : GG m v) : PartialUnipotentIntegral j W h =
    ∫ x, tilde W (emb hm (Jn m _ * invTranspose h) * lw hm (of x) * partialLongWeylElement₂ n m v) ∂mM v j m := by
  rw [PartialUnipotentIntegral, (int_eqv (mM v j m) (eZ v j m) (by
    rw [show eZ v j m ⁻¹' MatrixNormBall v m j 0 = MatrixNormBall v j m 0 from Set.ext fun x =>
      (⟨fun h a b => by simpa using h b a.rev, fun h a b => by simpa using h b.rev a⟩ :
        (∀ (a : Fin m) (b : Fin j), ‖-x b.rev a‖ ≤ qv v ^ (0 : ℤ)) ↔ ∀ a b, ‖x a b‖ ≤ qv v ^ (0 : ℤ)), isAddHaarMeasure_and_matrixNormBall_zero.2]) _).1]
  congr 1; funext x
  have e : partialLongWeylElement₂ n m v * invTranspose (lw hm (of x)) * (partialLongWeylElement₂ n m v)⁻¹ = uu n 0 (n - j) (of (eZ v j m x)) := Units.ext (Matrix.ext fun a b => by
    have := a.2; have := b.2
    rw [w_conj hm, blockUnipotent_val₂ (by omega), Matrix.add_apply, ← bm, placedBlock_apply,
      show (invTranspose (lw hm (of x))).val _ _ = (1 + lM n (-of x)) (MirabolicRankinSelberg.sg hm b) (MirabolicRankinSelberg.sg hm a) from rfl, Matrix.add_apply, lowerBlockMatrix_apply]
    congr 1
    · simp only [one_apply, EmbeddingLike.apply_eq_iff_eq, eq_comm]
    · by_cases p : a.val < m ∧ n - j ≤ b.val
      · refine (dif_pos (by simp only [tailReversal_val]; split_ifs <;> omega)).trans (Eq.trans ?_ (dif_pos (by omega)).symm)
        show -x _ _ = -x _ _
        congr 2 <;> apply Fin.ext <;> simp only [tailReversal_val, Fin.val_rev] <;> split_ifs <;> omega
      · refine (dif_neg (by simp only [tailReversal_val]; split_ifs <;> omega)).trans (Eq.symm ?_)
        exact dif_neg (by omega))
  rw [tilde_eq_antidiagonal_mul_inverseTranspose, inverseTranspose_mul₃, inverseTranspose_mul₃, inverseTranspose_embed, inverseTranspose_mul₃, WhittakerTypeLFactors.inverseTranspose_antidiagonal_eq_self, inverseTranspose_weylElement hm, map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    J_emb hm, mul_assoc (om _ _ _) (partialLongWeylElement₂ n m v), w_emb, ← e, inv_eq_of_mul_eq_one_left (w_sq hm), ← emb_eq_eb_zero hm]
  simp only [mul_assoc]; rfl
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
theorem Sm_aS_PsiJ {ρ : Representation ℂ (GG n v) V} {ρ' : Representation ℂ (GG m v) V'} (S : WhittakerTypeLFactors.WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeLFactors.WhittakerTypeFunctional ρ' ψ⁻¹ Λ')
    (hm : m < n) (y y') : IsLaurentSeriesSum v (aS ψ 0 (Wf ρ Λ y) (Wf ρ' Λ' y')) (PsiJ ψ 0 (Wf ρ Λ y) (Wf ρ' Λ' y')) := by
  rw [psi_zero_eq_quotientZetaIntegral ψ hm.le]
  convert Cv.sm (WhittakerTypeLFactors.convergent_f0 S S' hm (y, y')) _ using 1
  refine congrArg Zs (funext fun g => ?_)
  rw [f0, ← IJ_zero_eq_Wf hm.le, LeftSideUnipotentIntegral, LowerUnipotentIntegral]
  simp only [emb_eq_eb_zero, lw_eq_uu]; simp
theorem exists_Rf_eq_bS_and_Sm_PsiJ {ρ : Representation ℂ (GG n v) V} {ρ' : Representation ℂ (GG m v) V'} (S : WhittakerTypeLFactors.WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeLFactors.WhittakerTypeFunctional ρ' ψ⁻¹ Λ')
    (hm : m < n) (hj : m + j < n) (y y') : ∃ c, DualReflectionOnSeries v c = bS ψ j (Wf ρ Λ y) (Wf ρ' Λ' y') ∧
      IsLaurentSeriesSum v c (PsiJ ψ j (rt (partialLongWeylElement₂ n m v) (tilde (Wf ρ Λ y))) (tilde (Wf ρ' Λ' y'))) := by
  obtain ⟨z, hz⟩ := (WhittakerTypeLFactors.lowerUnipotentIntegral_eq_whittaker S.tilde_whittakerType hm.le hj (tρ ρ (partialLongWeylElement₂ n m v) y)).1
  have cv := WhittakerTypeLFactors.convergent_f0 S.tilde_whittakerType S'.tilde_whittakerType hm (((selfDualVolume₂ ψ ^ (j * m) : ℝ) : ℂ) • z, y')
  have e : (fun g => ((selfDualVolume₂ ψ ^ (j * m) : ℝ) : ℂ) * LowerUnipotentIntegral j (tρ ρ) (tΛ ρ Λ) hm.le (tρ ρ (partialLongWeylElement₂ n m v) y) g * Wf (tρ ρ') (tΛ ρ' Λ') y' g) =
      f0 (tρ ρ) (tΛ ρ Λ) (tρ ρ') (tΛ ρ' Λ') hm.le (((selfDualVolume₂ ψ ^ (j * m) : ℝ) : ℂ) • z, y') := funext fun g => by
    simp only [hz, f0, Wf, map_smul, smul_eq_mul]
  rw [tilde_Wf, tilde_Wf, rt_Wf_eq_Wf_apply, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm.le, e]
  refine ⟨_, ?_, Cv.sm cv _⟩
  rw [Rf_Zs_eq_Zs_comp_invT (f := fun g => _ * nd _ g) (cv.1.mul (continuous_normDetPow _)) fun u hu g => by
    rw [cv.2.1 u hu, normDetPow_mul, show nd _ u = 1 by simp [nd, hu.det], one_mul], ← e, bS]
  congr 1; funext h
  beta_reduce
  rw [nd_Jn_mul_invT, neg_neg, mul_assoc, ← normDetPow_add, ← tilde_Wf (ρ := ρ'), tilde_eq_antidiagonal_mul_inverseTranspose, involution_involution₅, RJ_eq_integral_tilde hm.le hj.le, tilde_Wf, LowerUnipotentIntegral]
  simp only [Wf, pi_mul, sub_eq_add_neg]
variable {ρ : Representation ℂ (GG (n + 1) v) V} {ρ' : Representation ℂ (GG (n + 1) v) V'}
theorem Sm_aE_PsiE (S : WhittakerTypeLFactors.WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeLFactors.WhittakerTypeFunctional ρ' ψ⁻¹ Λ') (y y') (φ : SchwartzBruhatSpace (n + 1) v) :
    IsLaurentSeriesSum v (aE (Wf ρ Λ y) (Wf ρ' Λ' y') φ.1) (PsiE (Wf ρ Λ y) (Wf ρ' Λ' y') φ.1) := by
  rw [equalRank_integral_eq_quotientZetaIntegral]
  convert Cv.sm (WhittakerTypeLFactors.convergent_fE S S' (y, y', φ)) 0 using 1
  exact congrArg Zs (funext fun g => by simp [fE, normDetPow_zero])
theorem exists_Rf_eq_bE_and_Sm_PsiE (S : WhittakerTypeLFactors.WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeLFactors.WhittakerTypeFunctional ρ' ψ⁻¹ Λ') (y y') (φ : SchwartzBruhatSpace (n + 1) v) : ∃ c,
    DualReflectionOnSeries v c = bE ψ (Wf ρ Λ y) (Wf ρ' Λ' y') φ.1 ∧ IsLaurentSeriesSum v c (PsiE (tilde (Wf ρ Λ y)) (tilde (Wf ρ' Λ' y')) (hat ψ φ.1)) := by
  obtain ⟨c, h⟩ := exists_conductor ψ S.c S.c1
  let φ' := ((selfDualVolume₂ ψ ^ (n + 1) : ℝ) : ℂ) • Cond.W h φ
  have cv := WhittakerTypeLFactors.convergent_fE S.tilde_whittakerType S'.tilde_whittakerType (y, y', φ')
  rw [tilde_Wf, tilde_Wf, show hat ψ φ.1 = φ'.1 from rfl, equalRank_integral_eq_quotientZetaIntegral]
  refine ⟨_, ?_, Cv.sm cv _⟩
  simp only [neg_zero, normDetPow_zero, mul_one]
  rw [Rf_Zs_eq_Zs_comp_invT cv.1 cv.2.1, bE]
  congr 1; funext g
  rw [fE, ← tilde_Wf (ρ := ρ'), ← tilde_Wf (ρ := ρ), tilde_eq_antidiagonal_mul_inverseTranspose, tilde_eq_antidiagonal_mul_inverseTranspose, involution_involution₅, Units.val_mul, ← vecMul_vecMul,
    show eA (n + 1) _ ᵥ* (Jn (n + 1) (Fv F v)).val = e1 (n + 1) v from funext fun i => by
      rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, Jn_val, Fin.rev_last]; exact if_congr Fin.ext_iff rfl rfl,
    show e1 (n + 1) v ᵥ* (invTranspose g).val = (g⁻¹).val *ᵥ e1 (n + 1) v from vecMul_transpose _ _]; rfl
end LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {ψ : AddChar (Fv F v) Circle}
  {ρ ρ0 : Rp (GG n v)} {τ τ0 : Rp (GG m v)} {A B A' B' P Pd : ℂ[X]} {ε : ℂ → ℂ} {a b : ℤ → ℂ}
variable (ψ ρ τ) in
def PP (a b : ℤ → ℂ) (Ψ Ψd : ℂ → ℂ) : Prop := (m < n ∧ ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh τ ψ⁻¹, a = aS ψ 0 W W' ∧
    b = bS ψ (n - m - 1) W W' ∧ Ψ = PsiJ ψ 0 W W' ∧ Ψd = PsiJ ψ (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde W)) (tilde W')) ∨
  ∃ h : m = n, ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh (h ▸ τ : Rp (GG n v)) ψ⁻¹, ∃ φ ∈ SchwartzBruhatSpace n v, a = aE W W' φ ∧ b = bE ψ W W' φ ∧
    Ψ = PsiE W W' φ ∧ Ψd = PsiE (tilde W) (tilde W') (hat ψ φ)
theorem functionalEquation_iff_aeval (h : m ≤ n) : FormalFunctionalEquation ψ ρ τ A B ↔ ∀ a b Ψ Ψd, PP ψ ρ τ a b Ψ Ψd → aeval Sh A b = aeval Sh B a := by
  constructor
  · rintro (⟨l, f⟩ | ⟨rfl, f⟩) _ _ _ _ (⟨l', W, p, W', q, rfl, rfl, -⟩ | ⟨e, W, p, W', q, φ, r, rfl, rfl, -⟩)
    exacts [f W p W' q, absurd e l.ne, absurd l' (lt_irrefl _), f W p W' q φ r]
  · intro f
    rcases h.lt_or_eq with l | rfl
    · exact .inl ⟨l, fun W p W' q => f _ _ _ _ (.inl ⟨l, W, p, W', q, rfl, rfl, rfl, rfl⟩)⟩
    · exact .inr ⟨rfl, fun W p W' q φ r => f _ _ _ _ (.inr ⟨rfl, W, p, W', q, φ, r, rfl, rfl, rfl, rfl⟩)⟩
theorem RankinSelbergFunctionalEquation₄.le (h : FormalFunctionalEquation ψ ρ τ A B) : m ≤ n := h.elim (·.1.le) (·.1.le)
theorem RankinSelbergFunctionalEquation₄.mono (s : Wh ρ0 ψ ⊆ Wh ρ ψ) (s' : Wh τ0 ψ⁻¹ ⊆ Wh τ ψ⁻¹) : FormalFunctionalEquation ψ ρ τ A B → FormalFunctionalEquation ψ ρ0 τ0 A B := by
  rintro (⟨l, f⟩ | ⟨rfl, f⟩)
  exacts [.inl ⟨l, fun W p W' q => f W (s p) W' (s' q)⟩, .inr ⟨rfl, fun W p W' q => f W (s p) W' (s' q)⟩]
theorem Sm_and_exists_Rf_of_PP (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (w' : WhittakerTypeLFactors.HasWhittakerTypeFunctional τ ψ) (m0 : 0 < m) {Ψ Ψd} (h : PP ψ ρ τ a b Ψ Ψd) :
    IsLaurentSeriesSum v a Ψ ∧ ∃ c, DualReflectionOnSeries v c = b ∧ IsLaurentSeriesSum v c Ψd := by
  obtain ⟨Λ, S⟩ := w
  obtain ⟨Λ', S'⟩ := w'.flip
  rcases h with ⟨l, W, p, W', q, rfl, rfl, rfl, rfl⟩ | ⟨rfl, W, p, W', q, φ, r, rfl, rfl, rfl, rfl⟩ <;>
    obtain ⟨y, rfl⟩ := S.wh.1 p <;> obtain ⟨y', rfl⟩ := S'.wh.1 q
  · exact ⟨Sm_aS_PsiJ S S' l y y', exists_Rf_eq_bS_and_Sm_PsiJ S S' l (by omega) y y'⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
    exact ⟨Sm_aE_PsiE S S' y y' ⟨φ, r⟩, exists_Rf_eq_bE_and_Sm_PsiE S S' y y' ⟨φ, r⟩⟩
theorem FE_PP_of_LE (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (h : m ≤ n) (L : HasPairLAndEpsilonFactors ρ τ ψ P Pd ε) :
    WhittakerTypeLFactors.HasLocalFunctionalEquation₃ v (fun Ψ Ψd => ∃ a b, PP ψ ρ τ a b Ψ Ψd) P Pd fun s => centralCharacterNegOne τ ^ (n - 1) * ε s := by
  rcases L with ⟨l, L⟩ | ⟨l, L⟩ | ⟨rfl, L⟩
  · convert WhittakerTypeLFactors.functionalEquation_of_lEpsilonFactorsOfLt w l L using 1; funext _ _
    exact propext ⟨by
      rintro ⟨_, _, ⟨_, W, p, W', q, -, -, r⟩ | ⟨e, -⟩⟩
      exacts [⟨l, W, p, W', q, r⟩, absurd e l.ne], fun ⟨_, W, p, W', q, r⟩ => ⟨_, _, .inl ⟨l, W, p, W', q, rfl, rfl, r⟩⟩⟩
  · omega
  · obtain ⟨c, h⟩ := exists_conductor ψ w.choose_spec.c w.choose_spec.c1
    refine ⟨?_, ?_⟩
    · convert L.1 using 2; ext
      exact ⟨by
        rintro ⟨_, _, _, ⟨l, -⟩ | ⟨_, W, p, W', q, φ, r, -, -, e, -⟩⟩
        exacts [absurd l (lt_irrefl _), ⟨W, p, W', q, φ, r, e⟩],
        fun ⟨W, p, W', q, φ, r, e⟩ => ⟨_, _, _, .inr ⟨rfl, W, p, W', q, φ, r, rfl, rfl, e, rfl⟩⟩⟩
    rintro _ _ ⟨_, _, ⟨l, -⟩ | ⟨_, W, hW, W', hW', Φ, hΦ, -, -, rfl, rfl⟩⟩
    · exact absurd l (lt_irrefl _)
    obtain ⟨e, q⟩ := L.1.2.1 _ ⟨W, hW, W', hW', Φ, hΦ, rfl⟩
    obtain ⟨e', q'⟩ := L.2.1.2.1 _ ⟨W, hW, W', hW', hat ψ Φ, (((selfDualVolume₂ ψ ^ m : ℝ) : ℂ) • Cond.W h ⟨Φ, hΦ⟩).2, rfl⟩
    exact ⟨e, e', q, q', L.2.2 _ hW _ hW' _ hΦ e e' q q'⟩
theorem le_ne (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (w' : WhittakerTypeLFactors.HasWhittakerTypeFunctional τ ψ) (n0 : 0 < n) (m0 : 0 < m) (L : HasPairLAndEpsilonFactors ρ τ ψ P Pd ε) : ε ≠ 0 := by
  have hc := w.choose_spec.c
  have h1 := w.choose_spec.c1
  obtain ⟨g, g1, g2, g3⟩ := WhittakerTypeLFactors.exists_gen w
  obtain ⟨g', g1', g2', g3'⟩ := WhittakerTypeLFactors.exists_gen w'
  obtain ⟨P1, Pd1, ε1, L1⟩ := exists_LE g g' ψ n0 m0 g1 g1' hc h1 g2 g2'
  obtain ⟨c, c0, h⟩ := WhittakerTypeLFactors.cmp w w' (WhittakerTypeLFactors.wt_good hc h1 g1 g2) (WhittakerTypeLFactors.wt_good hc h1 g1' g2') g3 g3' L L1
  rintro rfl
  obtain ⟨s, p, q, r⟩ := (h.and ((WhittakerTypeLFactors.ev_refl (v := v) (WhittakerTypeLFactors.LE.one L1).2).and (poly_ev (v := v) (P := P1) (by
    have := (WhittakerTypeLFactors.LE.one L1).1; rintro rfl; simp at this)))).exists
  simp [WhittakerTypeLFactors.gm, c0, q, r, (Ja.mono_LE g1 g1' hc h1 g2 g2' L1).ne] at p
theorem seriesFunctionalEquation_of_lEpsilonFactors (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (w' : WhittakerTypeLFactors.HasWhittakerTypeFunctional τ ψ) (m0 : 0 < m) (h : m ≤ n) (L : HasPairLAndEpsilonFactors ρ τ ψ P Pd ε) : ∃ A B : ℂ[X], A ≠ 0 ∧ B ≠ 0 ∧
    FormalFunctionalEquation ψ ρ τ A B ∧ ∀ s, A.eval (Xs v s) * (centralCharacterNegOne τ ^ (n - 1) * ε s) * P.eval (Xs v s) = B.eval (Xs v s) * Pd.eval (Xs v (1 - s)) := by
  have f := FE_PP_of_LE w h L
  choose c c1 c2 using fun x : {x : (ℤ → ℂ) × (ℤ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ) // PP ψ ρ τ x.1 x.2.1 x.2.2.1 x.2.2.2} =>
    (Sm_and_exists_Rf_of_PP w w' m0 x.2).2
  obtain ⟨A, B, a, b, d, e⟩ := bridge (fun x => (Sm_and_exists_Rf_of_PP w w' m0 x.2).1) c2 (fun x => f.2 _ _ ⟨_, _, x.2⟩) f.la
    (fun z => le_ne w w' (m0.trans_le h) m0 L (funext fun s => (mul_eq_zero.1 (congrFun z s)).resolve_left
      (pow_ne_zero _ (WhittakerTypeLFactors.sgn_ne w'.choose_spec)))) (WhittakerTypeLFactors.LE.one L).1 (WhittakerTypeLFactors.LE.one L).2
  exact ⟨A, B, a, b, (functionalEquation_iff_aeval h).2 fun a b Ψ Ψd p => (congrArg _ (c1 ⟨(a, b, Ψ, Ψd), p⟩)).symm.trans
    (d ⟨(a, b, Ψ, Ψd), p⟩), e⟩
theorem exists_functionalEquation_whittakerType (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (w' : WhittakerTypeLFactors.HasWhittakerTypeFunctional τ ψ) (m0 : 0 < m) (h : m ≤ n) : ∃ A B : ℂ[X], A ≠ 0 ∧ B ≠ 0 ∧ FormalFunctionalEquation ψ ρ τ A B :=
  let ⟨_, _, _, L⟩ := WhittakerTypeLFactors.exists_LE (m0.trans_le h) m0 w w'
  let ⟨A, B, a, b, c, _⟩ := seriesFunctionalEquation_of_lEpsilonFactors w w' m0 h L; ⟨A, B, a, b, c⟩
theorem a_ne (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (w' : WhittakerTypeLFactors.HasWhittakerTypeFunctional τ ψ) (m0 : 0 < m) (h : m ≤ n) : ∃ a b Ψ Ψd, PP ψ ρ τ a b Ψ Ψd ∧ Bd a ∧ a ≠ 0 := by
  obtain ⟨P, Pd, ε, L⟩ := WhittakerTypeLFactors.exists_LE (m0.trans_le h) m0 w w'
  by_contra! c
  refine one_ne_zero (Ja.span_quot (FE_PP_of_LE w h L).1 ⊥ fun Ψ ⟨Ψd, a, b, p⟩ e q => ?_ : (1 : ℂ → ℂ) = 0)
  have s := (Sm_and_exists_Rf_of_PP w w' m0 p).1
  refine (quot_iff.1 q).1.zero (((quot_iff.1 q).2.and s.2).mono fun s ⟨x, y⟩ => ?_).frequently
  simp only [c _ _ _ _ p (Sm_and_exists_Rf_of_PP w w' m0 p).1.1, Pi.zero_apply, zero_mul] at y
  rw [x, y.unique hasSum_zero, zero_mul]
theorem functionalEquation_ratio_unique (w : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ) (w' : WhittakerTypeLFactors.HasWhittakerTypeFunctional τ ψ) (m0 : 0 < m) (f : FormalFunctionalEquation ψ ρ τ A B) (f' : FormalFunctionalEquation ψ ρ τ A' B') : A' * B = A * B' := by
  obtain ⟨a, b, Ψ, Ψd, p, q, r⟩ := a_ne w w' m0 (RankinSelbergFunctionalEquation₄.le f)
  refine sub_eq_zero.1 (q.tf r ?_)
  rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    ← (functionalEquation_iff_aeval (RankinSelbergFunctionalEquation₄.le f)).1 f _ _ _ _ p, ← (functionalEquation_iff_aeval (RankinSelbergFunctionalEquation₄.le f)).1 f' _ _ _ _ p, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul,
    Module.End.mul_apply, sub_self]
variable (hc : Continuous ψ) (h1 : ψ ≠ 1)
include hc h1
theorem isOfWhittakerType_of_irreducibleGeneric (h : IsIrreducibleGeneric ψ ρ) : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ ψ := WhittakerTypeLFactors.wt_good hc h1 h.2.1 h.2.2
theorem wt_of (h : IsOfWhittakerType ψ ρ) : ∃ ρ' : Rp (GG n v), WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ' ψ ∧ Wh ρ ψ ⊆ Wh ρ' ψ := by
  obtain ⟨ha, hf, Λ, l0, w, u⟩ := h
  let N : Submodule ℂ ρ.Y := ⨅ g, LinearMap.ker (Λ ∘ₗ ρ.π g)
  have mN : ∀ y, y ∈ N ↔ ∀ g, Λ (ρ.π g y) = 0 := fun y => by simp [N]
  have hN : Jac.Inv ρ.π N := fun g y h => (mN _).2 fun a => by rw [← pi_mul]; exact (mN _).1 h _
  let L := N.liftQ Λ fun y h => by simpa using (mN y).1 h 1
  let D := Jac.glD v (Fin n)
  have ad : Admis (Jac.quo ρ.π N hN) := D.admissible_of_subquotient ha ⟨⊤, N.mkQ, Jac.inv_top, by simp, Jac.eqOn_mkQ hN⟩
  refine ⟨⟨_, Jac.quo ρ.π N hN⟩, ⟨L, hc, h1, ad, fun a b y => ?_, fun e => l0 (LinearMap.ext fun y => LinearMap.congr_fun e (N.mkQ y)),
    fun l hl => ?_, fun μ => ?_, ?_⟩, ?_⟩
  · obtain ⟨y, rfl⟩ := N.mkQ_surjective y; exact w a b y
  · obtain ⟨c, e⟩ := u (l ∘ₗ N.mkQ) fun a b y => hl a b (N.mkQ y)
    exact ⟨c, LinearMap.ext fun y => by obtain ⟨y, rfl⟩ := N.mkQ_surjective y; exact LinearMap.congr_fun e y⟩
  · obtain ⟨Q, a, b⟩ := cen_poly (D.jac_adm ad (μ := μ) trivial) (D.jac_fg trivial ad.1 (BernsteinZelevinskyTheory.fg_quo hf hN))
      (z := ⟨D.t μ, D.t_L trivial μ⟩) fun g => Subtype.ext (D.t_comm trivial g.2)
    refine ⟨Q, a.ne_zero, fun y => (Submodule.Quotient.mk_eq_zero _).1 ?_⟩
    rw [← glDatum_torus_eq₂]
    exact (map_aeval_of_intertwining (Submodule.mkQ _) (b := D.jac _ μ ⟨_, D.t_L trivial μ⟩) (fun _ => rfl) Q y).trans (by rw [b]; rfl)
  · obtain ⟨c, e⟩ := u (Λ ∘ₗ ρ.π (GeneralLinearGroup.scalar _ (-1))) fun a b y => by
      rw [LinearMap.comp_apply, ← pi_mul, GeneralLinearGroup.scalar_commute, pi_mul, w a b]; rfl
    refine ⟨c, LinearMap.ext fun y => ?_⟩
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    refine (Submodule.Quotient.eq N (y := c • y)).2 ((mN _).2 fun g => ?_)
    rw [map_sub, map_sub, ← pi_mul, ← GeneralLinearGroup.scalar_commute, pi_mul, map_smul, map_smul, sub_eq_zero]
    exact LinearMap.congr_fun e _
  · rintro _ ⟨l, hl, y, rfl⟩
    obtain ⟨c, rfl⟩ := u l hl
    exact ⟨c • L, fun a b y => by
      obtain ⟨y, rfl⟩ := N.mkQ_surjective y
      exact (congrArg (c * ·) (w a b y)).trans (mul_left_comm _ _ _), N.mkQ y, rfl⟩
theorem exists_functionalEquation_of_lt (w : IsOfWhittakerType ψ ρ) (g : IsIrreducibleGeneric ψ τ) (h : m < n) : ∃ A B : ℂ[X], A ≠ 0 ∧ B ≠ 0 ∧ FormalFunctionalEquation ψ ρ τ A B :=
  let ⟨_, w', s⟩ := wt_of hc h1 w
  let ⟨A, B, a, b, c⟩ := exists_functionalEquation_whittakerType w' (isOfWhittakerType_of_irreducibleGeneric hc h1 g) g.1 h.le; ⟨A, B, a, b, RankinSelbergFunctionalEquation₄.mono s le_rfl c⟩
theorem exists_functionalEquation_irreducibleGeneric (w : IsIrreducibleGeneric ψ ρ) (g : IsIrreducibleGeneric ψ τ) (h : m ≤ n) : ∃ A B : ℂ[X], A ≠ 0 ∧ B ≠ 0 ∧ FormalFunctionalEquation ψ ρ τ A B :=
  exists_functionalEquation_whittakerType (isOfWhittakerType_of_irreducibleGeneric hc h1 w) (isOfWhittakerType_of_irreducibleGeneric hc h1 g) g.1 h
theorem gm_ex (w : IsIrreducibleGeneric ψ ρ) (g : IsIrreducibleGeneric ψ τ) (h : m ≤ n) : ∃ γ, IsRationalGammaFactor ψ ρ τ γ :=
  let ⟨A, B, a, b, c⟩ := exists_functionalEquation_irreducibleGeneric hc h1 w g h; ⟨_, A, B, a, b, c, rfl⟩
theorem gm_uniq (w : IsIrreducibleGeneric ψ ρ) (g : IsIrreducibleGeneric ψ τ) {γ γ'} : IsRationalGammaFactor ψ ρ τ γ → IsRationalGammaFactor ψ ρ τ γ' → γ = γ' := by
  rintro ⟨A, B, a, -, f, rfl⟩ ⟨A', B', a', -, f', rfl⟩
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero a) (RatFunc.algebraMap_ne_zero a'), mul_assoc, mul_assoc, ← map_mul, ← map_mul,
    mul_comm B, mul_comm B', functionalEquation_ratio_unique (isOfWhittakerType_of_irreducibleGeneric hc h1 w) (isOfWhittakerType_of_irreducibleGeneric hc h1 g) g.1 f f']
end LocalHarmonicAnalysis.RankinSelbergGammaFactors.X
end
end

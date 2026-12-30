import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.UOperatorEigenvalues
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.IntegralConductor

open NumberField Filter RamanujanSelberg Matrix Complex
open scoped Classical

namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top

theorem tied [AdeleTopologyProperties ℚ] (t : AdelicTransferComparison.Transfers) (ad : AdelicEigenformExists) (lb : LevelBound ℚ) {N : ℕ} {χ : DirichletCharacter ℂ N} {l φ} (h : IsMaassCuspFormGammaZero (n := 1) χ l φ) :
    ∃ f β S, Tied χ l φ f β ∧ Par f S β ∧ Has ⟨1, fun _ => f, 0⟩ β ∧ ∀ (p : ℕ) v, q v = p → (EpsilonFactors₂.epsilonExponentAndRootNumber v f).1 ≤ N.factorization p := by
  obtain ⟨ψ, β, cu, inf, sat, fx, U⟩ := ad N χ l φ h
  have hN := h.2.1.2.1
  have o := analytic t
  have B := adelic_analysis_basis_statement ℚ
  have bs := EpsilonFactors₂.base_of (G.ur (o.ramanujan ℚ).1) (o.riemann ℚ).2.1
  choose π hp hq using s_ClassicalHecke_St_q3a.2.1
  have pe : ∀ {p : ℕ} {v}, q v = p → π v = p := fun e => Nat.cast_injective (R := ℝ) ((hq _).symm.trans e)
  obtain ⟨S, hS⟩ := s_ClassicalMaassForms_St_fS N hN
  let f : Form ℚ := ⟨2, two_pos, ψ, cu⟩
  have par : Par f S β := fun v hv => (sat _ v (hq v) fun d => hv ((hS v).1.2 ((s_ClassicalHecke_St_q3a.2.2 v _ (hp v) (hq v) N).2 d))).1.1
  have ev := S.eventually_cofinite_notMem.mono par
  have e : Eigen f := ev.mono fun _ h => ⟨_, h⟩
  have has : Has ⟨1, fun _ => f, 0⟩ β := ⟨fun _ => rfl, ev.mono fun w h => ⟨fun _ => β w, fun _ => h, by simp⟩⟩
  have bd : ∀ (p : ℕ) v, q v = p → (EpsilonFactors₂.epsilonExponentAndRootNumber v f).1 ≤ N.factorization p := fun p v x => by
    obtain rfl := pe x
    by_cases d : π v ∣ N
    · refine lb 1 ψ cu v N _ e ((hp v).factorization_pos_of_dvd hN d) (((B.nrm v _).2.1 _).2 ?_) (fx v)
      obtain ⟨⟨ϖ, a, b⟩, -, c, -⟩ := s_ClassicalHecke_St_q3 v _ (hp v) x
      have := (c (ordCompl[π v] N : ℕ)).2.2 (mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_ordCompl (hp v) hN))
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N (π v), Nat.cast_mul, norm_mul, ← Int.cast_natCast (ordCompl[π v] N), this, mul_one, Nat.cast_pow, norm_pow, ← a, ((B.nrm v _).2.1 1).1 b]
      simp
    · obtain ⟨δ, D, -⟩ := (EpsilonFactors₂.s_eps ℚ bs).dif
      rw [(EpsilonFactors₂.iwahoriConstants_holds ℚ bs (EpsilonFactors₂.s_eps ℚ bs)).2.1 f v _ δ e (sat _ v x d).1.1 D]
      exact Nat.cast_nonneg _
  refine ⟨f, β, S, ⟨rfl, inf, fun p v x d => (sat p v x d).1, fun p v x d => (sat p v x d).2, fun p v c x d u => eigenU bs.2.1 f S β v c rfl par (fun s hs => fx v _ ?_ ?_) (U p v c x d u),
    fun μ Q ε x => ?_⟩, par, has, bd⟩
  · have n : ‖s.val‖ = 1 := by simpa using ((B.nrm v s.val).2.1 0).1 hs
    exact ((adelicAnalysis_aux_three_holds ℚ 2).ko v _).2 fun a b => by fin_cases a <;> fin_cases b <;> simp [blockScalarDiagonal, n]
  · intro b
    fin_cases b <;> simp [blockScalarDiagonal]
  · obtain ⟨R, A, P⟩ := (all_number_fields_of_transfers t).1.2.2.2
    obtain ⟨a, h1, -, h2⟩ := integral t ℚ R P.parameters.1 _ _ has
    refine ⟨_, h2 μ Q ε x, ?_⟩
    have n : ∀ v : Pl ℚ, Ideal.absNorm v.asIdeal = π v := fun v => (pe rfl).symm
    rw [discr_rat, Int.natAbs_one, one_pow, one_mul]
    refine Finset.prod_dvd_of_isRelPrime (fun v _ w _ ne => Nat.coprime_iff_isRelPrime.1 (Nat.Coprime.pow _ _ ?_)) fun v _ => ?_
    · rw [n, n]
      exact (Nat.coprime_primes (hp v) (hp w)).2 fun z => ne (Proofs₂.EigenvaluesFromEigenform.uniq s_ClassicalHecke_St_q3 _ (hp w) w v (hq w) (z ▸ hq v))
    · beta_reduce
      rw [n, (hp v).pow_dvd_iff_le_factorization hN]
      have := h1 v
      have := bd _ v (hq v)
      simp only [EpsilonFactors₂.cond, Fin.sum_univ_one] at *
      omega

theorem atLevel (t : AdelicTransferComparison.Transfers) (ad : AdelicEigenformExists) (lb : ∀ [AdeleTopologyProperties ℚ], LevelBound ℚ) (ra : RootsOfArtin ℚ) (de : St_det) (ev : St_even) :
    MaassAtLevel ∧ ∀ (R : Family) (A : Twisted.ArchFamily), Parametric R A → QuarterAtLevel R A := by
  have := s_Ra_adelesLocallyCompact ℚ
  refine ⟨fun N χ l φ h => have ⟨f, β, _, x, _⟩ := tied t ad lb h; ⟨f, β, x⟩, fun R A P N χ l φ h hΔ => ?_⟩
  obtain ⟨f, β, S, T, par, has, bd⟩ := tied t ad lb h
  have := P.artinType ℚ f S β par fun τ => by
    have := T.inf τ
    rwa [(P.quarter 1 N χ l φ h (by convert hΔ using 1; norm_num)).1, show 1 + 1 = f.n from T.rank.symm] at this
  rw [T.rank] at this
  obtain ⟨r, hr⟩ := this
  have hN := h.2.1.2.1
  have po := S.eventually_cofinite_notMem.mono fun v hv => hr.2.2.1 v _ (par v hv)
  obtain ⟨S', hS⟩ := s_ClassicalMaassForms_St_fS N hN
  have d := de N χ r β hN hr.1 (po.and (S'.eventually_cofinite_notMem.mono fun v hv => by
    obtain ⟨p, hp, x⟩ := s_ClassicalHecke_St_q3a.2.1 v
    obtain rfl : Ideal.absNorm v.asIdeal = p := Nat.cast_injective (R := ℝ) x
    exact (T.sat _ v x fun d => hv ((hS v).1.2 ((s_ClassicalHecke_St_q3a.2.2 v _ hp x N).2 d))).2))
  refine ⟨f, β, r, T, hr, d.1, d.2 (ev N χ l φ h), fun p s v x => ?_, fun p v c x y u => (T.level p v c x y u).imp_right (ra 2 r β hr.1 po v c)⟩
  obtain ⟨p', hp, y⟩ := s_ClassicalHecke_St_q3a.2.1 v
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp p.2).1 ((s_ClassicalHecke_St_q3a.2.2 v _ hp y p).1 (EpsilonFactors₂.CondK.mem_place x))
  rw [← ((all_number_fields_of_transfers t).2.exponent R ℚ P.parameters.1 _ _ has p s v x).2, EpsilonFactors₂.cond, Fin.sum_univ_one]
  exact_mod_cast bd _ v y

end GeneralLinearForms.MainTheorems₃.MaassForms₂

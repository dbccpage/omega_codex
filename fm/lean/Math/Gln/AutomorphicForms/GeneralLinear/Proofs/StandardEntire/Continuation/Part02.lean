import Gln.AutomorphicForms.GeneralLinear.StandardLFunctions.Continuation
import Gln.AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.ConstantForm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

namespace GeneralLinearForms.Proofs₂.StandardContinuationSecondPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WeightedTestVectors GeneralLinearForms.StandardEntire GeneralLinearForms.Proofs₂.PairIntegralUnequalRank GeneralLinearForms.Proofs₂.TestVectorConstantForm

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem exists_continuation_of_hasAllGauges (hm : St_mat) (h1 : St_co1) (h2 : St_co2) (h4 : CoefficientFourierRelation) (h3 : St_con3) {n : ℕ} (h : 1 < n) (c : k) (hc : c ≠ 0)
    (w : AdelicBoundedContinuous k n) (hw : IsCuspidalFunction₂ w) (κ : ℝ) (N : ℕ) (hκ : κ ≤ N) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ g : G k 1, ‖co c 1 w (up h.le g)‖ ≤ C * Real.exp (N * lnd g))
    (A' : ℕ → G k 1 → ℂ) (hA : ∀ g, A' 0 g = co c 0 w (up h.le g)) (hG : HasAllGauges A') (s₀ : ℂ) :
    ∃ K', Cont (A' 0) κ s₀ 0 K' := by
  obtain ⟨C3, hC3⟩ := h3 k 1 one_pos
  have hA' : A' 0 = fun g => co c 0 w (up h.le g) := funext hA
  have tow : Tow A' := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp h0 => by omega⟩
    · obtain rfl : p = 0 := by omega
      rw [hA']
      exact ((co_cont h1 c 0 w).comp (GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_up h.le)).measurable
    · obtain rfl : p = 0 := by omega
      intro γ g hγ
      have z := (hm k 1).z0 γ
      have : γ = 1 := z.2.2.2.1.1 (z.2.2.1.1 (z.1.2 hγ))
      rw [this, map_one, one_mul]
    · obtain rfl : p = 0 := by omega
      intro y g hy
      have : y = 1 := ((hm (Ad k) 1).z0 y).2.2.2.1.1 hy
      rw [this, one_mul]
  have rel : Rel 1 le_rfl (fun g : G k 1 => co c 1 w (up h.le g)) (A' 0) := by
    intro g hs
    have e : ∀ ξ : NonzeroVector k 1, A' 0 (rat (up le_rfl (rep ξ.1)) * g) = co c 0 w (rat (up h.le (rep ξ.1)) * up h.le g) := by
      intro ξ
      rw [hA, (hm k 1).reductionTheoryField1.1, map_mul, up_rat hm]
    simp only [e] at hs ⊢
    exact (h4 k n c w hc hw).1 1 h one_pos (up h.le g) hs
  refine ⟨C3 * C, hC3 A' (fun g => co c 1 w (up h.le g)) _ C s₀ tow hG rel
    ((co_cont h1 c 1 w).comp (GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_up h.le)).measurable ?_ hC fun g hg => ?_⟩
  · intro γ g hγ
    show co c 1 w (up h.le (rat γ * g)) = co c 1 w (up h.le g)
    rw [map_mul, up_rat hm, (h2 k n c w hw.1 1).1 (up h.le γ) _ ((((hm k n).up 1 h.le γ).2.1 1 le_rfl).2 hγ)]
  · refine (hb g).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
    nlinarith

theorem shiftJ {H : G k 1 → ℂ} {κ : ℝ} {s₀ : ℂ} {K' : ℝ} (N : ℕ) (hc : Cont H (κ + N) s₀ 0 K') :
    ∃ (J : ℂ → ℂ) (P : ℂ), DifferentiableOn ℂ J {s | -(N : ℝ) < s.re} ∧
      ∀ s : ℂ, κ + 1 < s.re → ∫ g in {g | lnd g < 0}, H g * exp ((s - κ) * lnd g) ∂qm k 1 0 = J s + P / (s - s₀) := by
  obtain ⟨J, hJ, -, -, hE⟩ := hc
  refine ⟨fun s => J (s + N), 0, ?_, fun s hs => ?_⟩
  · refine hJ.comp (by fun_prop) fun s hs => ?_
    simp only [Set.mem_ofPred_eq, add_re, natCast_re] at hs ⊢
    linarith
  · have := hE (s + N) (by simp only [add_re, natCast_re, Nat.cast_one]; linarith)
    have e : s + (N : ℂ) - ((κ + N : ℝ) : ℂ) = s - κ := by push_cast; ring
    rw [e] at this
    simp only [zero_div] at this ⊢
    exact this

theorem main : TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_dif → AdelicAnalysis.TrivialExtensionDatumExists → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientFourierRelation → MirabolicExpansion.St_base → RankinSelbergIntegrals.ExistsPreparedData → RankinSelbergIntegrals.RankinSelbergAuxiliaryStatement → RankinSelbergIntegrals.St_con3 → RankinSelbergIntegrals.PairIntegrandLocalFactors → StandardTestFamilyExists → St_c3 := by
  intro hpl hdif hdat hm h1 h2 h4 hbase hprep hfit h3 hLocP hfamN k _ _ _ f S a ε hn hpar hε
  obtain ⟨X, hι, hc, -⟩ := hdat k
  obtain ⟨D, hD⟩ := hdif k
  have hc0 : X.c ≠ 0 := by rw [hc]; exact one_ne_zero
  obtain ⟨t', -, ht'⟩ := (hbase k f.n X.c D (S : Set (Pl k)) hc0 hD).1
  have hB : Base X.c D (S : Set (Pl k)) t' := ht' _ subset_rfl fun v a1 a2 => absurd a1 a2
  have hB1 : Base 1 D (S : Set (Pl k)) t' := hc ▸ hB
  obtain ⟨η, M₁, φ, hP, hW, hprod⟩ := hprep k k X f S a X.c D t' hc0 hD (parUp hpar) (by rw [placesOver_self_unequalRankBounds]; exact hB)
  obtain ⟨_, hF⟩ := hfit k k X D M₁ 1 S one_pos hP.md
  obtain ⟨M, hM, -⟩ := hF S subset_rfl
  obtain ⟨ε', M₀, K, e, A, w, hε', hfam, hwhi, hw, hdec, hE⟩ := hfamN k 1 f.n hn X η S a M₁ φ t' D ε 1 M one_pos hε hι hD hP hM hB
  have hA0 : A 0 (dg (t' ∘ Fin.castLE hn.le)) ≠ 0 := by
    have := hfam.low 1 (near_one _ hε'.le _)
    rw [mul_one] at this
    intro h0
    rw [h0, norm_zero] at this
    have : 0 < ‖co X.c 0 φ (dg t')‖ := norm_pos_iff.2 hW
    linarith
  have top : co (-1) 0 (constantOneGLOne k) = constantOneGLOne k := (h1 k 1 (-1)).top 0 (constantOneGLOne k) (by omega)
  have hloc := hLocP k 1 f.n hn.le X η 1 1 S a (fun _ => {1}) (t' ∘ Fin.castLE hn.le) t' D (fun _ => 1) (A 0) (constantOneGLOne k) one_pos
    hι hD hwhi (in_constantOneGLOne hpl _) hB (base_res hn.le hB1)
    (fun v hv => ⟨fun t j _ => by simp, hprod v (by rw [placesOver_self_unequalRankBounds]; exact hv), by simp⟩) hA0 (by rw [top]; simp [constantOneGLOne_apply])
  have e1 : (fun g : G k 1 => A 0 g * (co (-1) 0 (constantOneGLOne k) g * (1 : (Ad k)ˣ →* ℂ) (GeneralLinearGroup.det g))) = A 0 := by
    funext g; rw [top]; simp [constantOneGLOne_apply]
  have e2 : (fun (v : Pl k) (Y : ℂ) => eulerFactorPolynomial (ten (a v) {1}) (1 * Y)) = fun v => eulerFactorPolynomial (a v) := by
    funext v Y; rw [ten_singleton_one, one_mul]
  rw [e1, e2, Nat.cast_one] at hloc
  refine ⟨t' ∘ Fin.castLE hn.le, ε', M, M ^ e, M₀, K, co X.c 0 φ (dg t'), 1, A, hε', hW, one_re, pow_modulus hM.md e, hfam, ?_,
    hloc, fun N => ?_⟩
  · have : A 0 = fun g => co X.c 0 w (up hn.le g) := by
      funext g; rw [hE 0 one_pos g]
    rw [this]
    exact ((co_cont h1 X.c 0 w).comp (GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_up hn.le)).measurable
  · obtain ⟨C, hC, hb⟩ := hdec (f.n + N)
    obtain ⟨K', hK⟩ := exists_continuation_of_hasAllGauges hm h1 h2 h4 h3 hn X.c hc0 w hw ((((f.n : ℝ) - 1) / 2) + N) (f.n + N)
      (by push_cast; have : (0 : ℝ) ≤ f.n := Nat.cast_nonneg _; linarith) C hC hb A (fun g => (hE 0 one_pos g).symm) hfam.gall 1
    exact shiftJ N hK

end GeneralLinearForms.Proofs₂.StandardContinuationSecondPart

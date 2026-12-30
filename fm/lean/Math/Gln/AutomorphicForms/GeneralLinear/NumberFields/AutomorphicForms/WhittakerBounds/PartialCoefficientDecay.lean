import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.RootExchangePatterns

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n q : ℕ}

theorem avg_le {ι : Type} [Fintype ι] {F : (ι → Ad k) → ℂ} {K : ℝ≥0∞} (h : ∀ x, ‖F x‖ₑ ≤ K) : ‖avg F‖ₑ ≤ K := by
  have := (adelicAnalysis_average_holds k ι).prob
  exact (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono h).trans_eq (by simp))

theorem row (hq : n ≤ q) {u : G k (m + 1)} (hu : IsIdentityOutsideRows n q u) (V : AdelicBoundedContinuous k (m + 1) →L[ℂ] AdelicBoundedContinuous k (m + 1)) (h1 : ∀ φ, ‖V φ‖ ≤ ‖φ‖) (h2 : ∀ y φ g, V (RightTranslationOperator₂ y φ) g = V φ (g * y))
    (h3 : ∀ φ : AdelicBoundedContinuous k (m + 1), IsInvariantRationalUnipotentFromRow (m + 1) φ → IsPatternInvariant (lo n (q + 1)) (V φ)) : ∃ B, Row n q B ∧ ∀ φ g, B φ g = Lo (lo n q) (V φ) (u * g) := by
  obtain ⟨L, l1, l2⟩ := op (fun x => el (maskedMatrix (lo n q) x) * u) (fun _ => 1) ((continuous_el_mask ab_lo).mul continuous_const) continuous_const (by simp)
  have e : ∀ φ g, L.comp V φ g = Lo (lo n q) (V φ) (u * g) := fun φ g => (l2 _ g).trans (by simp only [Lo, mul_one, mul_assoc]; rfl)
  exact ⟨L.comp V, ⟨fun φ => (l1 _).trans (h1 φ), fun y φ g => by simp only [e, Lo, h2, mul_assoc], fun φ a ξ g => by rw [e, e, lo_per (V φ).continuous hq (h3 φ a) hu]⟩, e⟩

theorem all (H : St_lie k) (H' : SobolevNormRules k) (hn : 0 < n) (h : n ≤ m) (d : ℕ) : ∀ q, n ≤ q → q + d = m → ∀ N, IsModulus₂ Set.univ N → ∃ N', IsModulus₂ Set.univ N' ∧ ∀ i, ∃ r C,
    ∀ u : G k (m + 1), IsIdentityOutsideRows n q u → Bd h (fun φ g => Lo (lo n q) (co 1 q φ) (u * g)) N N' d i r C := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  have C1 := s_Rw_St_co1 k (m + 1) 1
  induction d with
  | zero =>
    rintro q hq rfl N hN
    refine ⟨_, modulus_mul_different_inv hD hN, fun i => ⟨0 + i * n, 2 ^ (i * n), fun u hu => ?_⟩⟩
    have iv : ∀ φ : AdelicBoundedContinuous k (q + 1), IsInvariantRationalUnipotentFromRow (q + 1) φ → IsPatternInvariant (lo n (q + 1)) φ := fun φ a => isPatternInvariant_of_invariant a ab_lo fun _ _ e => e.2.1
    obtain ⟨B, R, e⟩ := row hq hu (.id ℂ _) (fun _ => le_rfl) (fun _ _ _ => rfl) iv
    have := top H hD hN hn h R (fun φ c g => by
      simp only [e]
      exact (lo_succ φ.continuous hq (iv φ c.1) hu g).trans (lo_top φ.continuous c hn (by omega) _)) i
    intro t A φ c b g
    simpa only [e, C1.top q _ le_rfl, Nat.cast_zero, ContinuousLinearMap.id_apply] using this t A φ c b g
  | succ d ih =>
    intro q hq hd N hN
    have M1 := modulus_mul_different_inv hD hN
    have md : ∀ N N' : (Ad k)ˣ, IsModulus₂ Set.univ N → IsModulus₂ Set.univ N' → IsModulus₂ Set.univ (N * N') := fun N N' a b =>
      ⟨by rw [Units.val_mul, map_mul, a.1, b.1, one_mul], IntegrabilityTorusMajorant.isIntegralAdele_mul a.2.1 b.2.1, fun v hv => absurd trivial hv⟩
    obtain ⟨N', hN', ih⟩ := ih (q + 1) (by omega) (by omega) _ (md _ _ (md _ _ hN M1) M1)
    refine ⟨N', hN', fun i => ?_⟩
    obtain ⟨r, C, ih⟩ := ih i
    obtain ⟨r', K, hK⟩ := down H H' hD hN hn h hq (by omega) r
    refine ⟨r', K * C, fun u hu => ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a : Fin (m + 1), a.val = q := ⟨⟨q, by omega⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin (m + 1), b.val = a + 1 := ⟨⟨a + 1, by omega⟩, rfl⟩
    obtain ⟨W, w1, w2⟩ := C1.clm (a + 1)
    have w3 : ∀ φ : AdelicBoundedContinuous k (m + 1), IsInvariantRationalUnipotentFromRow (m + 1) φ → IsInvariantRationalUnipotentFromRow (a + 1) (W φ) := fun φ c => w2 φ ▸ (s_Rw_St_co2 k _ 1 φ c _).1
    obtain ⟨L, l1, l2⟩ := op (fun x => (el (maskedMatrix (vv n a) x) : G k (m + 1))) _ (continuous_el_mask isSquareZeroPattern_vv) (psi_cont (ra (Pi.single (a, b) 1))) fun x => by simp [(adelic_analysis_additive_character k).2.1]
    have e : ∀ φ, ⇑(L.comp W φ) = LowerColumnMean n a b (W φ) := fun φ => funext (l2 _)
    have iv : ∀ φ : AdelicBoundedContinuous k (m + 1), IsInvariantRationalUnipotentFromRow (m + 1) φ → IsPatternInvariant (lo n (a + 1)) (L.comp W φ) := fun φ c =>
      e φ ▸ iv_Vv_of_row_lt (w3 φ c) (fun _ _ _ => by unfold vv lo; omega) fun _ _ e => e.2.1
    obtain ⟨B, R, eB⟩ := row hq hu (L.comp W) (fun φ => (l1 _).trans ((W.le_of_opNorm_le w1 φ).trans_eq (one_mul _))) (fun y φ g => by
      have : ∀ g, W (RightTranslationOperator₂ y φ) g = W φ (g * y) := fun g => by rw [w2, w2]; exact C1.rt _ φ y g
      simp only [e, LowerColumnMean, this, mul_assoc]) iv
    have mv : ∀ φ : AdelicBoundedContinuous k (m + 1), IsInvariantRationalUnipotentFromRow (m + 1) φ → ∀ (z : Fin n → Ad k) g, B φ (el (cl (a + 1) z) * g) =
        avg fun x => L.comp W φ (el (cl (a + 1) z) * (el (maskedMatrix (lo n a) x) * (u * g))) := fun φ c z g => by
      simp only [eB, e, Lo, ← mul_assoc _ u, Vv_mul_el_cl_comm (W φ).continuous hq (w3 φ c) ((isIdentityOutsideRows_onePlus_mask _).mul hu)]
    have := hK B ⟨R, fun φ c ξ g => ?_, fun φ c x z g => ?_⟩ N' d i C fun t A φ c b' g => ?_
    · intro t A φ c b' g
      refine le_of_eq_of_le (congrArg _ ?_) (by simpa only [Nat.cast_add, Nat.cast_one] using this t A φ c b' g)
      have s := C1.step (a + 1) φ a.val.succ_pos (by omega)
      rw [Nat.add_sub_cancel, ← w2] at s
      simp only [mv φ c.1.1, Lo, s, step_succ_eq_avg_Vv (W φ).continuous hq hb (w3 φ c.1.1), ← e]
      exact (adelicAnalysis_average_holds k _).swap _ _ ((L.comp W φ).continuous.comp (((cl_cont (hq.trans a.val.le_succ)).comp continuous_snd).mul
        (((continuous_el_mask ab_lo).comp continuous_fst).mul continuous_const)))
    · rw [mv φ c, eB, e]
      refine congrArg avg (funext fun x => ?_)
      exact (congrArg (fun Z => LowerColumnMean n a b (W φ) (el Z * _)) (cl_map (algebraMap k (Ad k)) _ ξ)).symm.trans
        (iv_Vv_of_row_lt (w3 φ c) (fun _ _ _ => by unfold vv; omega) (fun _ _ => by omega) _ (supported_columnMatrix _ ξ) _)
    · simp only [eB, e, Lo, ← avg_mul, ← mul_assoc _ u, Vv_el_rw_el_cl_heisenberg (W φ).continuous hq hb (w3 φ c) ((isIdentityOutsideRows_onePlus_mask _).mul hu)]
    · simp only [eB]
      rw [lo_succ (L.comp W φ).continuous hq (iv φ c.1.1) hu, e, Lo]
      unfold LowerColumnMean cf
      rw [(adelicAnalysis_average_holds k _).swap _ _ (((W φ).continuous.comp (((continuous_el_mask isSquareZeroPattern_vv).comp continuous_snd).mul (((continuous_el_mask ab_lo).comp continuous_fst).mul continuous_const))).mul
        ((psi_cont _).comp continuous_snd))]
      refine avg_le fun y => ?_
      rw [L_c69.avg_mul_const, enorm_mul, ← ofReal_norm (conj _), RCLike.norm_conj, (adelic_analysis_additive_character k).2.1, ENNReal.ofReal_one, mul_one]
      refine le_of_eq_of_le (congrArg _ (congrArg avg (funext fun x => ?_))) (ih _ ((hq_el_of_row_bounds isSquareZeroPattern_vv (supported_mask (vv n a) y) fun _ _ => by unfold vv; omega).mul
        (HasEntriesSupportedIn.mono hu fun _ _ => by omega)) t A φ c b' g)
      beta_reduce
      rw [w2, ← mul_assoc, onePlus_comm (E := fun i j => vv n a i j ∨ lo n (a + 1) i j) (fun _ _ _ => by unfold vv lo; omega) ((supported_mask _ y).mono fun _ _ => .inl)
        ((supported_mask _ x).mono fun _ _ => .inr), mul_assoc, mul_assoc]
end RootExchange₄

theorem s_decay (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_lie k → SobolevNormRules k → St_decay k := by
  intro H H' m n h N hn hN
  obtain ⟨N', hN', e⟩ := RootExchange₄.all H H' hn h (m - n) n le_rfl (by omega) N hN
  refine ⟨N', hN', fun i => ?_⟩
  obtain ⟨r, C, e⟩ := e i
  refine ⟨r, C, fun t A φ c b g => ?_⟩
  have z : ∀ x, (RootExchange₄.maskedMatrix (RootExchange₄.lo n n) x : Matrix _ _ (Ad k)) = (0 : Matrix (Fin (m + 1)) _ _) := fun x => Matrix.ext fun a b => RootExchange₄.supported_mask _ x a b (by unfold RootExchange₄.lo; omega)
  simpa only [RootExchange₄.Lo, z, RootExchange₄.onePlus_zero, one_mul, L_c69.avg_const adelicAnalysis_average_holds, Nat.cast_sub h] using e 1 (fun _ _ _ => by simp) t A φ c b g

end GeneralLinearForms.Growth

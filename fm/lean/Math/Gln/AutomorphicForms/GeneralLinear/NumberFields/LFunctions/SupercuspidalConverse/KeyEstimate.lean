import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.KeyLemma
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LocalTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top Steinberg.Base Steinberg.Key
open scoped Matrix.Norms.Operator

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m j : ℕ} {D : Data k n} {w : Pl k} {ν : G k m →₀ ℂ}
lemma indexedOperator_zero (φ : G k m → ℂ) : D.LL 0 φ = φ := by
  unfold Data.LL
  induction D.L.toList with
  | nil => rfl
  | cons v l ih => exact ih
lemma off_on {S : Finset (Pl k)} {y : G k m} (h : IsTrivialOffPlaces S y) : off S y = 1 :=
  (adelicAnalysis_aux_three_holds k m).ext _ _ (by rw [infiniteComponent_off, h.1, map_one]) fun v => by
    rw [localComponent_off, map_one]; split_ifs with e; exacts [rfl, h.2 v e]
lemma rt_act_of_free (fr : Free D w) (dl : DeltaMultipleProperties w j ν) {τ φ} (h : D.RightConditionsAtPlaces τ φ) : D.RightConditionsAtPlaces τ (act ν φ) := by
  have s {v} (e : v ≠ w) : ∀ y ∈ ν.support, gv v y = 1 := fun y hy => by
    obtain ⟨x, -, rfl⟩ := dl.on y hy
    exact ((adelicAnalysis_aux_three_holds k m).jF w x).2.2 v e
  refine ⟨fun u x g e => Loc.act_rt' (s fr.2.2.2.symm) (fun g => h.1 u x g e) g, fun v hv => Loc.act_fix (s fun e => fr.2.1 (e ▸ hv)) (h.2.1 v hv),
    Loc.act_fix (s fr.2.2.1.symm) h.2.2.1, fun v a b c d => ?_⟩
  by_cases e : v = w
  · subst e; exact dl.fix _ (h.2.2.2 v a b c d)
  · exact Loc.act_fix (s e) (h.2.2.2 v a b c d)
end

theorem s_key (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (base : St_base k) (same : St_same k) (op : Converse.St_op k) (bump : St_bump k) (point : St_point k)
    (line : St_line k) (hs : St_ser k) (hc : ConvolutionProperties k) (hh : St_ht k) (braid : St_braid k) : Converse.St_key k := by
  intro n hn
  obtain ⟨s, hP⟩ := point n hn
  refine ⟨s, fun m h ev m4 => ?_⟩
  obtain ⟨ε₀, p0, Cp, pp, hP⟩ := hP m h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds p0)] with ε (hε : ε ≤ ε₀) D w j ν X₀ X fr dl hyp ef eF c hc0 σ
  obtain ⟨η, η1, η2, η3⟩ := exists_eta
  obtain ⟨Ω, hB⟩ := base n m h D ε X₀
  obtain ⟨ct, C, hS⟩ := same n m h D ε X
  obtain ⟨Co, hO⟩ := op n hn m h D w j ν ε X.κ η c (σ + (m + 3) / 2) ev m4 fr dl hyp X.kern η1 η2 hc0
  have oΩ : IsCompact Ω := (hB 1 one_ne_zero norm_one.le).1.2.2.1
  obtain ⟨Cb, hb⟩ := bump n m D X.M ε X.β Ω X.loc.lev.1 X.beta oΩ
  obtain ⟨Cs, hΘ⟩ := hs.bound m Ω
  obtain ⟨a, ha⟩ := hc.act m X.μ
  have zf : ∫⁻ x, ‖X.ζ x‖ₑ ∂.haar ≠ ⊤ := (int_of X.zeta.1 X.zeta.2.1).2.ne
  obtain ⟨K, K0, hK⟩ := arith Cp Co (Cs * 1 ^ 2) Cb pp.le a _ ENNReal.coe_ne_top zf
  have C0 : 0 < C := by nlinarith [(hS 0).1, norm_nonneg (ct 0)]
  refine ⟨Cp + Real.exp ε * C + C * K, by positivity, fun g t τ r g0 r1 th τ1 hτ hr => ?_⟩
  have τ0 : τ ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega)] at hτ
    exact (Real.exp_pos _).not_ge hτ
  obtain ⟨d, f1, fK, fR, fU, fO⟩ := hB τ τ0 τ1
  obtain ⟨b, B, b1, b2, b3, b4, b5, b6⟩ := hb τ τ0 τ1
  obtain ⟨S1, S2⟩ := (hS 0).2 τ τ0 τ1 η (-lnd g) η1.continuous η2 η3
  have ex : act (X.Λ 0) (X.f τ) = act ν (X₀.f τ) := by
    obtain ⟨_, hB'⟩ := base n m h D ε X
    rw [← (X.loc.lay 0 τ _ (hB' τ τ0 τ1).2.2.2.1).1, indexedOperator_zero]
    funext y
    simp only [ConverseChoices.f, eF, ef, act, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun z hz => ?_
    obtain ⟨x, -, rfl⟩ := dl.on z hz
    rw [map_mul, off_on (on_jFin D.S fr.1 x), mul_one, mul_assoc]
  rw [ex] at S1 S2
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one] at S1
  have kn := cpt_near X.kern η1.continuous η2 (-lnd g)
  obtain ⟨⟨Ω', dA⟩, eA⟩ := ser_T hs hc X kn d ν
  obtain ⟨x1, x2, x3, x4, x5, -⟩ := vec hs hc (fun v => braid v m ev m4) X.zeta d fR fU fO
  have nΘ := (hΘ 0 _ 1 d f1).2.trans (mul_le_mul_right (measure_mono (t := Ω ∩ {x | gv D.u x ∈ Steinberg.K0 D.u m τ}) fun x e => ⟨e.1, fK x e.1 e.2⟩) _)
  have fin : Arcs.n2 (ser 0 m (X₀.f τ)) ≠ ⊤ := fun e => by
    rw [e, ENNReal.top_pow two_ne_zero] at nΘ
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono Set.inter_subset_left).trans_lt oΩ.measure_lt_top)).not_ge nΘ
  have O := hO (-lnd g) (by linarith) τ _ τ1 (by convert hτ using 2; ring) x1 (x2.trans_lt (ENNReal.mul_lt_top zf.lt_top fin.lt_top)) x3 x4 x5
  have L2 := rt_act_of_free fr dl x4
  have a2 : Arcs.Aut (opS D.S _ _) := automorphic_convolution hc (aut_act hc x1 ν) kn.1 (cont_off D.S).fun_inv
  obtain ⟨a3, n3⟩ := (ha _ a2.1).2.2 a2
  have fx := X.loc.lev.2 τ (opS D.S (near η (-lnd g) X.κ) _) (rightCondition_of_isRightEquivariant D (fun v hv x c e => e.cv _ _ fun y =>
    (comm_off D.S subset_rfl (on_jFin D.S hv x) y).symm.inv_left) L2)
  have l1 : (1 : ℝ) ≤ D.ℓ := by exact_mod_cast le_trans (by norm_num) D.big.1
  have l2 : (1 : ℝ) ≤ (D.ℓ : ℝ) ^ (Module.finrank ℚ k * t / m : ℝ) := Real.one_le_rpow l1 (by positivity)
  have P := hP D.u τ b _ B r g b1 b2 b3 (fun x e => ⟨⟨(b4 x e).1.1.trans hε, (b4 x e).1.2⟩, (b4 x e).2⟩) a3 r1 (lt_of_le_of_lt (by
    gcongr
    exact le_trans (by nlinarith [mul_pos (Real.exp_pos ε) C0, mul_nonneg C0.le K0]) (le_mul_of_one_le_right (by positivity) l2)) hr) th
  rw [(b6 _ a3.1 fx).trans eA, line n m h D.u τ _ r Ω' _ 0 n.zero_le dA (support_centralIntegral hh (by omega) X.zeta S1) r1 (lt_of_le_of_lt (by
    rw [max_eq_left C0.le]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact le_trans (by nlinarith [mul_nonneg C0.le K0]) (le_mul_of_one_le_right (by positivity) l2)) hr) g th, ser_same h X.zeta (by nlinarith [X.small.1, X.small.2]) g S2] at P
  have H1 : 1 ≤ Grand.Cusp.height g ^ s := one_le_pow₀ (le_max_left _ _)
  have W := hK _ _ _ _ _ _ _ _ ((norm_nonneg _).trans (b2 1)) H1 (by positivity) P (n3.trans (mul_le_mul_right (O.trans (mul_le_mul_right x2 _)) _)) nΘ b5
  rw [norm_mul] at W
  rw [ConverseChoices.V, ConverseSeries, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have e2 : Real.exp (σ * lnd g) = Real.exp ((n / 2 - (m + 1) : ℝ) * lnd g) * Real.exp ((m - n - 1 : ℝ) * lnd g / 2) * Real.exp (-(σ + (m + 3) / 2) * -lnd g) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have W2 := (le_mul_of_one_le_left (norm_nonneg _) (hS 0).1).trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left W C0.le))
  refine (mul_le_mul_of_nonneg_left W2 (Real.exp_pos _).le).trans (le_trans (b := C * K * Grand.Cusp.height g ^ s *
    Real.exp (σ * lnd g)) (le_of_eq (by rw [e2]; ring)) ?_)
  gcongr
  · nlinarith [mul_pos (Real.exp_pos ε) C0]
  · exact le_add_of_nonneg_left (by positivity)

end GeneralLinearForms.Converse

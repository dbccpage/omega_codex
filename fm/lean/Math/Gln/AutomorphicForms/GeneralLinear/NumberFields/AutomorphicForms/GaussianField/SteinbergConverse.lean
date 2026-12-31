import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.SteinbergTestClasses

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top
namespace U
section
open Base Loc
open RamanujanBound.Change.Spectral (L2 Rep right cusp)
open scoped Matrix.Norms.Operator InnerProductSpace
open Op in
theorem s_op (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (hb : St_braid k) (hn : St_norm k) (hA : St_supA k) (hB : St_supB k) : St_op k := by
  intro n n1 m h D ε κ η c σ he hm H K sm cs c0
  have B v := hb v m he hm
  have m2 : 2 ≤ m := by omega
  obtain ⟨M₀, hM₀, lev⟩ := ex_lev D m2 B
  obtain ⟨a, a0, ha⟩ := hA n n1 m h D ε κ η K sm cs
  obtain ⟨b, b0, hb'⟩ := hB n n1 m h D ε κ η M₀ c (2 * σ + (1 - m) / 2) H K sm cs hM₀ c0
  refine ⟨a * (D.L.card * (2 * m)) + √(b * a), fun x x0 τ t φ τ1 τ2 au fin cen rt un od => ?_⟩
  have τ0 : τ ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega)] at τ2
    exact (Real.exp_pos _).not_ge τ2
  obtain ⟨M, hM, deep⟩ := ex_deep (m := m) (by omega) τ0 M₀
  have ob {ψ} (q : Q0 D τ ψ) (l : Lev (↑D.S)ᶜ M ψ) : MatrixCoefficientCondition M (Ann D.S (Q0 D τ)) ψ := ⟨deep ψ (lev τ ψ q.2) l, fun μ e => e.2 ψ q⟩
  obtain ⟨w, hw⟩ := ex_rep au fin
  have hH := isCuspidalLevelRelationVector_of_rep hw (mem_cusp hw (JacquetLanglandsSteinberg.isCusp au.1.1 au.1.2 (converseParameterLists_cu_holds k m D.u₀ D.δ D.ϖ φ D.typ.1 D.typ.2 au.1.1 (fun γ g _ => au.2 γ g) rt.1)))
    (ob ⟨cen, rt⟩ ((adelicAnalysis_aux_three_holds k m).lev _ M φ au.1.1 fun v hv y g e => fix_on {v} φ ⟨inf_one e, by simpa using e.2.1⟩
      (fun u hu g => by rw [Finset.mem_singleton.1 hu]; exact un v hv _ (e.2.2 v).1 g) g))
  obtain ⟨bc, y, z, rp, hy, hz, kill, ny, nz⟩ := ex_lim he hm hb D (fun ψ o v hv => ⟨(q0_of m2 o.2).2.2.1 v hv, fun i =>
    (parahoricMean_preserves_condition_and_level (B v) hv i (q0_of m2 o.2) fun y g e => o.1 y g ⟨e.1, fun _ c => (c trivial).elim, e.2.2⟩).elim ob⟩) hw hH au.1 od t
  obtain ⟨k1, k2, k3⟩ := near_continuous_compactSupport_biInvariant K sm.continuous cs x
  obtain ⟨T, hT, bd⟩ := hn m (by omega) D.S _ k1 k2 k3 fun y e => (K.supp y (right_ne_zero_of_mul e)).2.2.1
  have p : 0 < a * Real.exp ((1 - m) / 2 * x) := by positivity
  have b1 := bd M _ _ _ hM (fun μ e => e.1) p p (fun α ψ f l => ha x x0 α ψ f.1 (fun v => unr hM f.2.1) l) z hz
  have b2 := bd M (Ann D.S (Q1 D τ)) (b * Real.exp (-(2 * σ + (1 - m) / 2) * x)) _ hM (fun μ e => e.1) (by positivity) p
    (fun α ψ f l => ⟨?_, (ha x x0 α ψ f.1 (fun v => unr hM f.2.1) l).2⟩) y
    (isCuspidalLevelRelationVector_iff.2 ⟨hy.1, fun u => ⟨((isCuspidalLevelRelationVector_iff.1 hy).2 u).1, fun μ e => e.2 _ ⟨q0_of m2 ((isCuspidalLevelRelationVector_iff.1 hy).2 u).2, kill u⟩⟩⟩)
  · rw [Real.sqrt_mul_self p.le] at b1
    have e : √(b * Real.exp (-(2 * σ + (1 - m) / 2) * x) * (a * Real.exp ((1 - m) / 2 * x))) = √(b * a) * Real.exp (-σ * x) := by
      rw [mul_mul_mul_comm, Real.sqrt_mul (by positivity), ← Real.exp_add, ← Real.exp_half]; congr 2; ring
    rw [e] at b2
    rw [Arcs.n2, Arcs.n2, (hT _ _ bc rp).enorm, hw.enorm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [map_add]
    refine (norm_add_le_of_le (b2.trans (mul_le_mul_of_nonneg_left ny (by positivity))) (b1.trans (mul_le_mul_of_nonneg_left nz p.le))).trans ?_
    have : 0 ≤ (a * (D.L.card * (2 * m)) * Real.exp (-σ * x) + √(b * a) * (Real.exp ((1 - m) / 2 * x) * (D.ℓ : ℝ) ^ (-t / 4 : ℝ))) * ‖w‖ := by positivity
    linarith
  · by_cases e : ψ = 0
    · intro g; simp only [e, opD, cv, Pi.zero_apply, mul_zero, integral_zero, norm_zero]; positivity
    have q := q1_of m2 B f.2.2
    exact hb' x x0 τ α ψ τ1 τ2 ⟨τ, ψ, f.1, e, q, fun v => unr hM f.2.1⟩ f.1 (lev τ ψ q.1.2) l
end

section
open GeneralLinearForms.AdelicAnalysis (ra)
open scoped Matrix.Norms.Operator
open Base Key
theorem s_key (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (base : St_base k) (same : St_same k) (op : St_op k) (bump : St_bump k) (point : St_point k)
    (line : St_line k) (hs : St_ser k) (hc : ConvolutionProperties k) (hh : St_ht k) (braid : St_braid k) : St_key k := by
  intro n hn
  obtain ⟨s, hP⟩ := point n hn
  refine ⟨s, fun m h ev m4 => ?_⟩
  obtain ⟨ε₀, p0, Cp, pp, hP⟩ := hP m h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds p0)] with ε (hε : ε ≤ ε₀) D X hyp c hc0 σ
  obtain ⟨η, η1, η2, η3⟩ := exists_eta
  obtain ⟨Ω, hB⟩ := base n m h D ε X
  obtain ⟨ct, C, hS⟩ := same n m h D ε X
  obtain ⟨Co, hO⟩ := op n hn m h D ε X.κ η c (σ + (m + 3) / 2) ev m4 hyp X.kern η1 η2 hc0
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
  obtain ⟨S1, S2⟩ := (hS t).2 τ τ0 τ1 η (-lnd g) η1.continuous η2 η3
  have kn := cpt_near X.kern η1.continuous η2 (-lnd g)
  obtain ⟨⟨Ω', dA⟩, eA⟩ := ser_T hs hc X kn d (X.Λ t)
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := vec hs hc (fun v => braid v m ev m4) X.zeta d fR fU fO
  have nΘ := (hΘ 0 _ 1 d f1).2.trans (mul_le_mul_right (measure_mono (t := Ω ∩ {x | gv D.u x ∈ Steinberg.K0 D.u m τ}) fun x e => ⟨e.1, fK x e.1 e.2⟩) _)
  have fin : Arcs.n2 (ser 0 m (X.f τ)) ≠ ⊤ := fun e => by
    rw [e, ENNReal.top_pow two_ne_zero] at nΘ
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono Set.inter_subset_left).trans_lt oΩ.measure_lt_top)).not_ge nΘ
  have O := hO (-lnd g) (by linarith) τ t _ τ1 (by convert hτ using 2; ring) x1 (x2.trans_lt (ENNReal.mul_lt_top zf.lt_top fin.lt_top)) x3 x4 x5 x6
  obtain ⟨L1, L2⟩ := X.loc.lay t τ _ x4
  rw [L1] at O
  have a2 : Arcs.Aut (opS D.S _ _) := automorphic_convolution hc (aut_act hc x1 (X.Λ t)) kn.1 (cont_off D.S).fun_inv
  obtain ⟨a3, n3⟩ := (ha _ a2.1).2.2 a2
  have fx := X.loc.lev.2 τ (opS D.S (near η (-lnd g) X.κ) _) (rightCondition_of_isRightEquivariant D (fun v hv x c e => e.cv _ _ fun y =>
    (comm_off D.S subset_rfl (on_jFin D.S hv x) y).symm.inv_left) L2)
  have l1 : (1 : ℝ) ≤ D.ℓ := by exact_mod_cast le_trans (by norm_num) D.big.1
  have l2 : (1 : ℝ) ≤ (D.ℓ : ℝ) ^ (Module.finrank ℚ k * t / m : ℝ) := Real.one_le_rpow l1 (by positivity)
  have P := hP D.u τ b _ B r g b1 b2 b3 (fun x e => ⟨⟨(b4 x e).1.1.trans hε, (b4 x e).1.2⟩, (b4 x e).2⟩) a3 r1 (lt_of_le_of_lt (by
    gcongr
    exact le_trans (by nlinarith [mul_pos (Real.exp_pos ε) C0, mul_nonneg C0.le K0]) (le_mul_of_one_le_right (by positivity) l2)) hr) th
  rw [(b6 _ a3.1 fx).trans eA, line n m h D.u τ _ r Ω' _ 0 n.zero_le dA (support_centralIntegral hh (by omega) X.zeta S1) r1 (lt_of_le_of_lt (by
    rw [max_eq_left (by positivity), ← mul_assoc]
    gcongr
    nlinarith [mul_nonneg C0.le K0]) hr) g th, ser_same h X.zeta (by nlinarith [X.small.1, X.small.2]) g S2] at P
  have H1 : 1 ≤ Grand.Cusp.height g ^ s := one_le_pow₀ (le_max_left _ _)
  have W := hK _ _ _ _ _ _ _ _ ((norm_nonneg _).trans (b2 1)) H1 (by positivity) P (n3.trans (mul_le_mul_right (O.trans (mul_le_mul_right x2 _)) _)) nΘ b5
  rw [norm_mul] at W
  rw [ConverseChoices.V, ConverseSeries, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have e1 : Real.exp (-2 * lnd g) = Real.exp ((n / 2 - (m + 1) : ℝ) * lnd g) * Real.exp ((m - n - 1 : ℝ) * lnd g / 2) * Real.exp ((1 - m) / 2 * -lnd g) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (σ * lnd g) = Real.exp ((n / 2 - (m + 1) : ℝ) * lnd g) * Real.exp ((m - n - 1 : ℝ) * lnd g / 2) * Real.exp (-(σ + (m + 3) / 2) * -lnd g) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have W2 := (le_mul_of_one_le_left (norm_nonneg _) (hS t).1).trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left W C0.le))
  refine (mul_le_mul_of_nonneg_left W2 (Real.exp_pos _).le).trans (le_trans (b := C * K * Grand.Cusp.height g ^ s *
    (Real.exp (-2 * lnd g) * (D.ℓ : ℝ) ^ (-t / 4 : ℝ) + Real.exp (σ * lnd g))) (le_of_eq (by rw [e1, e2]; ring)) ?_)
  gcongr
  nlinarith [mul_pos (Real.exp_pos ε) C0]
end

theorem s_thick (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (ht : St_ht k) (kern : St_kern k) (loc : St_loc k) (seed : St_seed k) (zeta : St_zeta k)
    (whit : SteinbergWhittaker k) (hV : St_V k) (key : St_key k) : ConverseThickness k := by
  intro n hn
  obtain ⟨s, key⟩ := key n hn
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (256 * Module.finrank ℚ k * n ^ 3 * (s + 4) + n + 2) := ⟨_, rfl⟩
  have h : n + 1 < m := by omega
  have ev : Even m := hm ▸ even_two_mul _
  refine ⟨m, h, fun D hD => ?_⟩
  have sm : ∀ᶠ ε : ℝ in 𝓝[>] 0, (m + 2) * ε ≤ 1 / 4 := mem_nhdsWithin_of_mem_nhds
    (((by fun_prop : Continuous fun ε : ℝ => (m + 2) * ε).tendsto' 0 0 (by simp)).eventually (eventually_le_nhds (by norm_num)))
  obtain ⟨ε, ⟨key, ⟨β, hβ⟩, f, hf⟩, sm, pos⟩ := (((key m h ev (by omega)).and (seed m)).and (sm.and self_mem_nhdsWithin)).exists
  obtain ⟨κ, hκ⟩ := kern n hn m h D ε pos
  obtain ⟨F, μ, Λ, M, hl⟩ := loc n m D ev (by omega)
  obtain ⟨ζ, hζ⟩ := zeta ε pos
  let X : ConverseChoices D h ε := ⟨κ, β, f, ζ, F, μ, Λ, M, ⟨pos, sm⟩, hκ, hl, hβ, hf, hζ⟩
  obtain ⟨v1, v2, v3⟩ := hV n m h D.S D.sys ε ζ X.E (whit n m h D ε X) hζ
  refine ⟨X.V, ⟨hn, fun v hv => ⟨by simp [Data.sys], fun z hz => ?_⟩⟩, v1, v2, v3, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    simp [D.norm, hv]
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have d0 : 0 < dl n := by unfold dl; positivity
  have d1 : dl n ≤ 1 := by unfold dl; rw [div_le_one (by positivity)]; nlinarith
  obtain ⟨C, C0, hC⟩ := key D X hD (dl n / 8) (by positivity) (s + 2)
  obtain ⟨C₁, B, hB⟩ := v1.2.2.2
  obtain ⟨_, -, he⟩ := ht.main n hn
  have q1 : 1 < q D.u := lt_of_lt_of_le one_lt_two ((numberFieldPlaces_residueCard_holds k).1 D.u)
  have l1 : (1 : ℝ) < D.ℓ := by exact_mod_cast lt_of_lt_of_le (by norm_num) D.big.1
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨x₀, x0, hx⟩ := ParameterChoice.pick (d := Module.finrank ℚ k) (s := s) (Real.log C) n1 d0 d1 (by positivity) (by positivity) m0 (Real.log_pos q1) (Real.log_pos l1) (by
    rw [dl, div_div, div_le_div_iff₀ m0 (by positivity), hm]; push_cast; nlinarith)
  obtain ⟨ϖ, hϖ⟩ := D.u.valuedAdicCompletion_surjective k (WithZero.exp (-1 : ℤ))
  have nϖ : ‖ϖ‖ = Real.exp (-Real.log (q D.u)) := by
    rw [(((adelic_analysis_basis_statement k).nrm D.u ϖ).2.1 1).1 hϖ, Real.exp_neg, Real.exp_log (by linarith)]; simp
  refine ⟨max (2 * C) (|C₁| * Real.exp ((|B| + 2) * x₀)), fun g g0 hg => ?_⟩
  rcases le_total x₀ (-lnd g) with c | c
  · obtain ⟨j, t, a1, a2, a3⟩ := hx _ c
    have nτ : ‖ϖ ^ j‖ = Real.exp (-(j * Real.log (q D.u))) := by rw [norm_pow, nϖ, ← Real.exp_nat_mul]; simp
    have r0 : lnd g / n ≤ (1 - dl n / 4) * lnd g / n ∧ (1 - dl n / 4) * lnd g / n ≤ 0 :=
      ⟨div_le_div_of_nonneg_right (by nlinarith) (by linarith), div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)⟩
    have hh : Grand.Cusp.height g ≤ Real.exp (-lnd g) :=
      (he g 1 one_ne_zero).2.2.2.2.2.2 g0 fun ξ => (Real.exp_le_exp.2 r0.1).trans (hg ξ)
    have h0 : 0 ≤ Grand.Cusp.height g := zero_le_one.trans (le_max_left _ _)
    refine (hC g t (ϖ ^ j) _ g0 (Real.exp_le_one_iff.2 r0.2) hg ?_ ?_ ?_).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · rw [nτ]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg j.cast_nonneg (Real.log_pos q1).le))
    · rw [nτ, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith)
    · rw [nτ, Real.rpow_def_of_pos (by linarith), ← Real.exp_log C0, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_lt_exp.2 (by simpa [sub_eq_add_neg] using a3)
    · rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
      have b : Real.exp (-2 * lnd g + Real.log D.ℓ * (-t / 4)) ≤ Real.exp ((s + 2) * lnd g) := Real.exp_le_exp.2 (by linarith)
      calc _ ≤ C * Real.exp (-lnd g) ^ s * (Real.exp ((s + 2) * lnd g) + Real.exp ((s + 2) * lnd g)) := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul, show 2 * lnd g = s * -lnd g + (s + 2) * lnd g by ring, Real.exp_add]; ring
  · refine (hB g).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    nlinarith [le_abs_self B, abs_nonneg B]

theorem converse (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_converse k := by
  intro n hn
  obtain ⟨m, hm, H⟩ := s_thick k (s_ht k) (s_kern k (steinbergHeckeEigenfunction_holds k)) (s_loc k (s_braid k) (steinbergTwistSinglePlace_holds k) (steinbergKirillov_holds k)) (s_seed k) (s_zeta k) (steinbergWhittaker_of_cv_ser k (convolutionProperties_holds k) (s_ser k))
    (s_V k (s_ser k) (convolutionProperties_holds k)) (s_key k (s_base k) (s_same k (s_ht k)) (s_op k (s_braid k) (s_norm k) (first_supremum_bound k) (s_supB k)) (s_bump k) (s_point k)
      (s_line k (s_ht k)) (s_ser k) (convolutionProperties_holds k) (s_ht k) (s_braid k)) n hn
  refine ⟨m, hm, fun D hD => ?_⟩
  obtain ⟨V, hV⟩ := H D hD
  obtain ⟨Y, hY⟩ := s_langlands k n _ (s_limit k (s_ht k) (s_ready k (s_fac k)) n _ _ V hV)
  exact (Descent.was k).ofI (Descent.fl k) Y _ hY
    (((Descent.degs k).inf.and_eventually D.S.eventually_cofinite_notMem).mono fun v h => (hV.unit.2 v h.2).2)

end U
end GeneralLinearForms.Steinberg

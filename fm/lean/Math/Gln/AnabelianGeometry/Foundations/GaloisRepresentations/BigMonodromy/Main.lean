import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.TwistedSums
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.GroupTheorem
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.SingleConstituent
noncomputable section
open Classical MvPolynomial Filter Topology
namespace PadicSections.G.FunctionFieldLanglands
open HE TestFunctionExceptionalSet TestFunctionFixedPoints TestFunctionIndependence TestFunctionOrthogonality ComplexPowerSumRoots FrobeniusMeanData BaseChangeForAll MonodromyRankBound MonodromyRootsOfUnity ArtinSchreierMonodromy LocalSystemNormalization VariableExtension DualExistence ContinuousUnramifiedFunctions TraceMoments TwistedSums LocalSystemEquidistribution FrobeniusDegreeDensity FrobeniusElementExistence₄
theorem bigMonodromy_of_hypotheses (hDi : EquidistributionPlaceCorrespondence) (hp : Pts) (hPu : Pull) (hL : Lin) (hN : Nrm) (hAr : TeichmullerTraceCharacters) (hRP : RPush) (hMe : Mean) (hCh : Cheb) (hR1 : WeightZeroRankOne) (hRs : Rst) (hX : ConjugateInductionRestriction) (hO : OrthogonalityOnCurve)
    (hAv : HAv) (hMr : MergeForAll) (hDu : ProductFormulaTraceTheory.DualityForAllSystems) (hDs : EquidistributionDescent) (hMo : CompactMatrixGroups.TestFunctionMomentBound) (hSe : CompactMatrixGroups.SemisimpleOfExactInvariants) (h8 : CompactMatrixGroups.C8) (h7 : CompactMatrixGroups.C7u) (h9 : CompactMatrixGroups.C9) (hB : CompactMatrixGroups.BigG) : TestCharactersExist := by
  intro l _ ka K _ _ _ C _ S j N M b R h hl hR
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq ((C.p ^ C.f : ℕ) : PadicAlgCl l) two_pos
  have hA := hAv l ka K C S j sq h hl hsq
  obtain ⟨N', o, T, X, o1, o2, x1, x2, x3⟩ := LocalSystemNormalization.norm hO h hl hDs hX hA (hMr l ka K C S j sq h hl hsq) R hR
  choose W w1 w2 w3 using fun i => (hX l ka K C S h hl (T i)).2.1
  have wX : ∀ i n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, (W i).tr n z = ∑ a : Fin (T i).c, (X ⟨i, a⟩).tr n z := fun i n hn z hz => by
    rw [w3 i n hn z hz, Finset.sum_range]
    exact Finset.sum_congr rfl fun a _ => congrArg _ ((x1 ⟨i, a⟩).2.2 n hn z hz).symm
  have wP : ∀ i, (W i).Pure := fun i => ind_pure hA (fun io n z hz a ha => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ev_zero'] at ha
    · exact (x1 ⟨i, ⟨0, (T i).hc⟩⟩).1.2 io n z hz a (by rwa [(x1 _).2.2 n hn z hz, th_zero])) (w1 i) (w3 i)
  set c₀ := ∏ i, (T i).c
  have c1 : 1 ≤ c₀ := Finset.one_le_prod' fun i _ => (T i).hc
  have c2 : ∀ i, (T i).c ∣ c₀ := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨k₀, k1, k2⟩ := ((eventually_ge_atTop 12).and (eventually_all.2 fun i => Nat.eventually_pow_lt_factorial_sub (((T i).c * (c₀ * b + 12)) ^ 2) 0)).exists
  obtain ⟨S', D, u, v, a₀, ta, tv, ⟨χ, u₀, hχ, rfl⟩, hS, hS', hc, a0, t1, t2, t4, -, t5, t6, t7, t8⟩ := testFunctionsExplicitTrace_holds l ka K C S j N' (4 * k₀) W h hl
  have h' := admissibleChart_mono h hS hS'
  have hA' := hAv l ka K C S' j sq h' hl hsq
  have hM' := hMr l ka K C S' j sq h' hl hsq
  obtain ⟨ψ, χ₁, hψ⟩ := ps_ex h
  obtain ⟨kb, _, _, _, jk, hj⟩ : ∃ (kb : Type) (_ : Field kb) (_ : Algebra ka kb) (_ : IsAlgClosure ka kb) (jk : kb →ₐ[ka] Cl K), ∀ n, 1 ≤ n → ∀ x, Fx C n x → ∃ y, jk y = x :=
    ⟨algebraicClosure ka (Cl K), inferInstance, inferInstance, inferInstance, (algebraicClosure ka (Cl K)).val, fun n hn x hx => ⟨⟨x, mem_algebraicClosure_iff.2
      ⟨_, FiniteField.X_pow_card_pow_sub_X_ne_zero ka (Nat.mul_pos (f_pos h) hn).ne' h.1.one_lt, by simpa [sub_eq_zero, Fx] using hx⟩⟩, rfl⟩⟩
  have hb : Base ka kb l := base h hl
  have rP : ∀ {R : Sys C l S}, R.Pure → (rs R hS).Pure := fun hR io n z hz => hR io n z (mem_XQ_of_subset hS hz)
  choose a' n' L l1 l2 using fun i => rrs h' hl hψ hχ u u₀ v hc hp hN hL hPu hDi hAr hRP hA' jk hj j (rs (W i) hS) (w1 i) (rP (wP i)) ⊥
  obtain ⟨a, a1, na, -⟩ := (hp ka kb l (ParameterSpaceRing ka D) hb inferInstance).1 (Ideal.Quotient.mk _ a₀ * ∏ i, a' i)
    (mul_ne_zero (fun e => a0 (Ideal.mem_bot.1 (Ideal.Quotient.eq_zero_iff_mem.1 e))) (Finset.prod_ne_zero_iff.2 fun i _ => (n' i).1))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have ha : a ≠ 0 := fun e => na.1 (by rw [e, map_zero])
  have za : ∀ z : ParameterSpaceRing ka D →ₐ[ka] kb, z (Ideal.Quotient.mk _ a) ≠ 0 → z (Ideal.Quotient.mk _ a₀) ≠ 0 ∧ ∀ i, z (a' i) ≠ 0 := fun z hz =>
    ⟨ne_zero_of_dvd_ne_zero hz (map_dvd z ((dvd_mul_right _ _).trans a1)),
      fun i => ne_zero_of_dvd_ne_zero hz (map_dvd z (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).trans a1))⟩
  have hD : Algebra.trdeg ka (ParameterSpaceRing ka D) = D := by rw [(AlgEquiv.quotientBot ka _).trdeg_eq]; simp
  obtain ⟨io⟩ := padicAlgClEmbedsComplex_holds l inferInstance
  let Sm : Sys C l S → ℕ → (ParameterSpaceRing ka D →ₐ[ka] kb) → PadicAlgCl l := fun Y n z => ∑ᶠ x ∈ RationalChartPoints C S' n, Y.tr n x * ta.tr n x * j (ψ (Tr C (C.f * n) (TestFunctionValue u v (jk ∘ co z) x)))
  have sW : ∀ i n, 1 ≤ n → ∀ z, Sm (W i) n z = ∑ a : Fin (T i).c, Sm (X ⟨i, a⟩) n z := fun i n hn z => by
    simp only [Sm, finsum_mem_eq_finite_toFinset_sum _ (hA'.1 n hn).1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x hx => by rw [wX i n hn x (mem_XQ_of_subset hS ((Set.Finite.mem_toFinset _).1 hx)), Finset.sum_mul, Finset.sum_mul]
  have wd : ∀ {n : ℕ} (e : Fin n → Fin N') (_ : Function.Injective e) (c : ℕ) (_ : 1 ≤ c) (_ : ∀ i, (T (e i)).c ∣ c) (k : ℕ) (_ : k ≤ k₀) (ω : Fin k → Fin n),
      Tendsto (fun m => (∑ z ∈ fs ka kb (Ideal.Quotient.mk ⊥ a) (c * (m + 1)), ∏ t, (io (Sm (W (e (ω t))) (c * (m + 1)) z) * star (io (Sm (W (e (ω t))) (c * (m + 1)) z)) / ConstantFieldCardinality₂ C (c * (m + 1)))) /
        (ConstantFieldCardinality₂ C (c * (m + 1)) : ℂ) ^ D) atTop (𝓝 (cnt (fun i => (T (e i)).c) ω)) := by
    intro n e he c d1 d2 k hk ω
    simp only [sW _ _ (Nat.mul_pos d1 (Nat.succ_pos _)), map_sum]
    refine MonodromyMomentTerm.word (c := fun i => (T (e i)).c) (V := fun _ => ParameterSpaceRing ka D →ₐ[ka] kb) (fun m => fs ka kb (Ideal.Quotient.mk ⊥ a) (c * (m + 1))) (fun m i z => io (Sm (X ⟨e i.1, i.2⟩) (c * (m + 1)) z))
      (fun m => ConstantFieldCardinality₂ C (c * (m + 1))) (fun m => (ConstantFieldCardinality₂ C (c * (m + 1)) : ℂ) ^ D) ω fun w w' => ?_
    refine tendsto_moment_card_perm hO h' hl hA' hM' t1 t2 t4 io hMo hψ hc t7 jk hj j (fun i : (i : Fin n) × Fin (T (e i)).c => rs (X ⟨e i.1, i.2⟩) hS) ⟨fun i => ⟨(x1 _).1.1, rP (x1 _).1.2⟩, ?_⟩ (fun e2 => ?_) d1
        (fun i => (x1 _).2.1.dvd.trans (d2 _)) ha (fun n i z => io (Sm (X ⟨e i.1, i.2⟩) n z)) (fun _ _ _ => rfl) (by omega) w w'
    · rintro ⟨i, x⟩ ⟨i', y⟩ e'
      have := x2 _ _ e'
      obtain rfl := he (congrArg Sigma.fst this)
      simpa using this
    · obtain ⟨s, g, g1, g2, g3, g4⟩ := t6 e2
      exact ⟨s, g, g1, g3, g4, fun i hh => (X _).unr s g1 g2 _ g3⟩
  obtain ⟨F, hF⟩ : ∃ F : FractionFieldGaloisGroup (ParameterSpaceRing ka D), Deg ka F 1 := by
    have := (wd Fin.elim0 (Function.injective_of_subsingleton _) 1 le_rfl (fun i => i.elim0) 0 (Nat.zero_le _) Fin.elim0).eventually_ne (b₂ := 0) (by simp [cnt, _root_.funext_iff])
    obtain ⟨m, hm⟩ := eventually_atTop.1 this
    have ex : ∀ m', m ≤ m' → ∃ g : FractionFieldGaloisGroup (ParameterSpaceRing ka D), Deg ka g (m' + 1) := fun m' e => by
      obtain ⟨z, hz, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.1 (hm m' e)).1
      rw [one_mul] at hz
      exact ⟨_, deg_of hp hb na (of_fs hz).1 (fr_spec hp hb na (of_fs hz))⟩
    obtain ⟨g, hg⟩ := ex m le_rfl
    obtain ⟨g', hg'⟩ := ex (m + 1) (by omega)
    exact ⟨g⁻¹ * g', fun x hx => by rw [AlgEquiv.mul_apply, hg' x hx, pow_succ, pow_mul, ← hg x hx, map_pow, pow_one]; exact congrArg (· ^ _) (g.symm_apply_apply x)⟩
  let Tf := fm ka kb (Ideal.Quotient.mk ⊥ a) io F D
  have : Tf.N.Normal := inferInstanceAs (G0 _).Normal
  have hMN : Tf.MeanEqIntertwinerTrace := mn hp hb na hMe hF hD
  have hq : ∀ n, (ConstantFieldCardinality₂ C n : ℂ) = (Nat.card ka : ℂ) ^ n := fun n => by rw [h.2.1, ConstantFieldCardinality₂, pow_mul]; simp
  have hq0 : 0 < Nat.card ka := h.2.1 ▸ pow_pos h.1.pos _
  have sg : ∀ i, ∃ (Y : LadicGaloisSystem l (ParameterSpaceRing ka D)) (γ : PadicAlgCl l) (J : _), (∀ io, (fm ka kb (Ideal.Quotient.mk ⊥ a) io F D).Good (ofS Y)) ∧ IsAlgebraic ℚ γ ∧ ‖io γ‖ ^ 2 = Nat.card ka ∧ J ^ (T i).c = 1 ∧
      G0 _ ≤ CommutingStabilizer (ofS Y) J ∧ IsOpen (CommutingStabilizer (ofS Y) J : Set (FractionFieldGaloisGroup (ParameterSpaceRing ka D))) ∧ (∃ ζ, IsPrimitiveRoot ζ (T i).c ∧ CommutesUpToScalar (ofS Y) J F ζ) ∧
      ∀ n, 1 ≤ n → ∀ z g, z (Ideal.Quotient.mk ⊥ a) ≠ 0 → Frb z n g → Sm (W i) n z = - (γ ^ n * (ofS Y g).trace) := by
    intro i
    have lt := fun t : Fin (L i).length => l1 i _ (List.get_mem _ t)
    have un : ∀ t, ((L i).get t).2.2.Unr kb ka (Ideal.Quotient.mk ⊥ a) := fun t z hz => (lt t).2.2.2.2.1 z ((za z hz).2 i)
    have gd : ∀ t io, (fm ka kb (Ideal.Quotient.mk ⊥ a) io F D).Good (ofS ((L i).get t).2.2) := fun t io =>
      good_ofSystem_of_pure_weight_zero hp hb na (un t) fun n hn z hz => (lt t).2.2.2.2.2 io n hn z ((za z hz).2 i)
    choose m hm using fun t : Fin (L i).length => Subring.mem_bot.1 ((L i).get t).1.2
    have fa : ∀ n, 1 ≤ n → ∀ z g, z (Ideal.Quotient.mk ⊥ a) ≠ 0 → Frb z n g → ∑ t, m t * ((L i).get t).2.1 ^ n * (ofS ((L i).get t).2.2 g).trace = Sm (W i) n z := by
      intro n hn z g hz hg
      refine Eq.trans ?_ ((l2 i n hn z ⟨(za z hz).2 i, rat hg⟩).symm.trans (finsum_mem_congr rfl fun x hx => ?_))
      · rw [← Fin.sum_univ_fun_getElem]
        exact Finset.sum_congr rfl fun t _ => by rw [hm, ← tr_eq_trace_ofSystem hp hb na (un t) hz hg]; rfl
      · rw [vl, map_mul, (t5 n hn x hx).1, mul_assoc]; rfl
    obtain ⟨t, J, s1, s2, s3, s4, s5, s6⟩ := SingleConstituent.single (T := Tf) (tp hb hF) hMN (hav hp hb na hF) (fun t => ⟨gd t io, simple_ofSystem (lt t).2.2.1⟩) m _ (fun t => (lt t).1) hq0 (T i).hc _ (fun _ _ => rfl) (by
      have av : ∀ n, 1 ≤ n → Tf.av n (fun g => Tf.io (∑ t, m t * ((L i).get t).2.1 ^ n * (ofS ((L i).get t).2.2 g).trace) * star (Tf.io (∑ t, m t * ((L i).get t).2.1 ^ n * (ofS ((L i).get t).2.2 g).trace))) =
          (((Nat.card ka : ℂ) ^ n) ^ D)⁻¹ * ∑ z ∈ fs ka kb (Ideal.Quotient.mk ⊥ a) n, io (Sm (W i) n z) * star (io (Sm (W i) n z)) := fun n hn => by
        rw [frobeniusMean_eq_inv_mul_sum, Finset.sum_congr rfl fun z hz => by rw [fa n hn z _ (of_fs hz).1 (fr_spec hp hb na (of_fs hz))]]; rfl
      refine fill (T i).hc (fun n hd => ?_) ?_
      · have hn : 1 ≤ n := Nat.pos_of_ne_zero fun e => hd (e ▸ dvd_zero _)
        rw [av n hn, if_neg hd, Finset.sum_eq_zero fun z _ => ?_]; · simp
        rw [show Sm (W i) n z = 0 from finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_]; · simp
        rw [wX i n hn x (mem_XQ_of_subset hS hx), Finset.sum_eq_zero fun a _ => ?_]; · simp
        rw [Sys.tr, ((hA.2.2.2.2 _).1 n hn x (mem_XQ_of_subset hS hx)).2 (by rwa [(x1 _).2.1])]; rfl
      · have := (wd (fun _ : Fin 1 => i) (Function.injective_of_subsingleton _) _ (T i).hc (fun _ => dvd_rfl) 1 (by omega) fun _ => 0).sub_const ((T i).c : ℂ)
        rw [MonodromyMomentTerm.cnt_one, sub_self] at this
        refine this.congr fun n => ?_
        rw [av ((T i).c * (n + 1)) (Nat.mul_pos (T i).hc n.succ_pos), if_pos (dvd_mul_right _ _), hq]
        simp only [Fin.prod_univ_one, ← Finset.sum_div]; ring)
    refine ⟨_, _, J, gd t, (lt t).2.1, s1, s2, s3, s4, s5, fun n hn z g hz hg => ?_⟩
    have hz' := (mem_PQ_iff_aeval_ne_zero h jk a z).1 ⟨hz, rat hg⟩
    obtain ⟨B, b1, b2⟩ := clean h' hl hA' t1 t2 t4 hψ.1 u hc j hn (jk ∘ co z) hz'.2 hDu hM' (rs (W i) hS) (w1 i) (rP (wP i)) io fun y hy s hs hb' => by
      obtain ⟨γ, g1, g2, g3, g4⟩ := t8 (jk ∘ co z) y (fun i => ⟨_, Nat.mul_pos (f_pos h) hn, hz'.2 i⟩) ((mem_PQ_iff_aeval_ne_zero h jk a₀ z).1 ⟨(za z hz).1, rat hg⟩).1 hy s hs hb'
      exact ⟨γ, g1, g2, g3, g4 i⟩
    rw [← fa n hn z g hz hg]
    exact s6 n g hn ((de_fm_iff_deg hF).2 (deg_of hp hb na hz hg)) ⟨n, hn, z, hz, hg⟩ B b1 fun k hk =>
      ⟨(fa _ (Nat.mul_pos hn hk) z _ hz (frobenius_pow₂ hg k)).trans (b2 k hk).1, by rw [h.2.1]; exact (b2 k hk).2⟩
  choose Y γ J y1 y2 y3 y4 y5 y6 y7 y8 using sg
  have : CompactSpace (FractionFieldGaloisGroup (ParameterSpaceRing ka D)) := absoluteGaloisCompact_holds _
  obtain ⟨Dd, U, d1, d2, d3⟩ := BigMonodromyGroup.grp h7 h8 h9 hB (G0 (ParameterSpaceRing ka D)) closed_G0 (ContinuousUnramifiedFunctions₂ ka kb l (Ideal.Quotient.mk ⊥ a)) (fun f hf => ⟨hf.1, hf.2.1⟩) (rk hp hb na hR1 hRs) (fun i => (T i).hc)
    (fun i => ofS (Y i)) (fun i => (y1 i io).1) J y4 y5 y6 F y7 (c₀ * b + 12) k₀ M (by omega) k1 (fun i => by rw [pow_mul]; exact k2 i)
    (fun k ω => ss hSe Tf hMN _ (good_wd Tf _ (fun i => y1 i io) ω)) fun k hk ω => dim_of Tf hMN _ (good_wd Tf _ (fun i => y1 i io) ω) c₀ _ c1 ((tendsto_add_atTop_iff_nat 1).1
      ((wd id Function.injective_id c₀ c1 c2 k hk ω).congr fun m => by
        rw [frobeniusMean_eq_inv_mul_sum, hq, div_eq_inv_mul]
        congr 1
        refine Finset.sum_congr rfl fun z hz => ?_
        show _ = io _ * star (io _)
        rw [tr_wd, map_prod, star_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        have e : (Nat.card ka : ℂ) = io (γ (ω t)) * star (io (γ (ω t))) := by rw [SingleConstituent.self (y3 _)]; simp
        rw [id, y8 _ (c₀ * (m + 1)) (Nat.mul_pos c1 m.succ_pos) z _ (of_fs hz).1 (fr_spec hp hb na (of_fs hz)), div_eq_iff (pow_ne_zero _ (Nat.cast_ne_zero.2 hq0.ne')), e]
        simp only [map_neg, map_mul, map_pow, star_neg, star_mul', star_pow, mul_pow]; ring))
  obtain ⟨n₀, hn₀⟩ := hCh ka kb l _ _ U hb na d2
  refine ⟨S', n₀ + c₀ + 1, hS, hS', fun e he hle => ?_⟩
  have cop : ∀ i, (T i).c.Coprime e := fun i => (Nat.coprime_of_lt_prime (Nat.ne_of_gt (T i).hc) ((Nat.le_of_dvd c1 (c2 i)).trans_lt (by omega)) he).symm
  obtain ⟨hh, h1, h2⟩ := d3 (F ^ e) fun i => by
    obtain ⟨ζ, z1, z2⟩ := y7 i
    exact ⟨_, z1.pow_of_coprime e (cop i).symm, z2.pow e⟩
  choose z z1 g z2 z3 using fun k => hn₀ e (hh k * F ^ e) (by omega) (by simpa using deg_mul (deg_zero.2 (h1 k)) (deg_pow hF e))
  obtain ⟨α, α1, α2⟩ := h2 g z3
  have zf := fun k => ((mem_PQ_iff_aeval_ne_zero h jk a (z k)).1 (z1 k)).2
  choose τ τ1 τ2 τ3 τ4 using fun k => test h' hl t1 t2 t4 hψ.1 u hc j he.pos (jk ∘ co (z k)) (zf k)
  choose be hbe using fun i k => root_ex j (T i).hc (ofS (Y i)) (g k) (fun io => (y1 i io).2 _ ⟨e, he.pos, z k, (z1 k).1, z2 k⟩) (α i k) (α1 i k)
  choose x4 κ sh κ1 κ2 using x3
  choose κ' hκ using fun i => mem_range_of_isAlgebraic_padicAlgCl j _ (((isAlgebraic_of_forall_embedding_norm_eq_one io _ (κ1 i)).mul (y2 (o i))).pow e)
  have κ0 : ∀ i, κ' i ≠ 0 := fun i e0 => by
    have := hκ i
    rw [e0, map_zero, eq_comm, pow_eq_zero_iff he.ne_zero, mul_eq_zero] at this
    rcases this with e1 | e1
    · simpa [e1] using κ1 i io
    · have := y3 (o i)
      rw [e1] at this
      exact hq0.ne' (by simpa using this.symm)
  refine ⟨τ, fun k n x => vl ψ χ u u₀ v (jk ∘ co (z k)) n (x 0), N', o, fun i => Units.mk0 _ (κ0 i), Dd, be, o1, o2,
    fun k => ⟨τ1 k, τ2 k, τ3 k, testFunction_value_representable h' hψ hχ u u₀ v hc _ (zf k), fun n hn hd x hx => by rw [τ4 k n hn hd x hx, (t5 n hn x hx).1, ← map_mul]; rfl⟩,
    fun i => lt_of_le_of_lt (by nlinarith) (d1 i), fun i k n hn e1 e2 => ?_, not_isOfFinOrder_prod_zpow j c1 c2 be α hbe fun u hu => α2 u (hu.trans (by push_cast; omega))⟩
  have e3 := (x4 i).trans e2
  have sf := shift h' hA' (rs (T (o i)) hS) (τ k) (by rw [τ1]; exact cop _) hn e3 ((τ1 k).dvd.trans e1)
  obtain ⟨m, rfl⟩ := (cop (o i)).symm.mul_dvd_of_dvd_of_dvd e1 e3
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun e => by simp [e] at hn
  have f1 := y8 (o i) _ hn (z k) _ (z1 k).1 (mul_assoc e _ m ▸ frobenius_pow₂ (z2 k) ((T (o i)).c * m))
  have f2 : ∀ a : Fin (T (o i)).c, Sm (X ⟨o i, a⟩) (e * (T (o i)).c * m) (z k) = _ := fun a => Eq.trans (finsum_mem_congr rfl fun x hx => by
    rw [τ4 k _ hn e1 x hx, mul_assoc, Sys.tr, (x1 _).2.2 _ hn x (mem_XQ_of_subset hS hx)]; rfl) (sf a)
  rw [sW _ _ hn, α1 _ k m hm, Finset.sum_congr rfl fun a _ => f2 a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm (γ _ ^ _), ← mul_neg] at f1
  have f3 := (sf (sh i)).trans (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.ne_of_gt (T (o i)).hc)) f1)
  rw [finsum_mem_congr rfl fun x hx => by rw [κ2 i _ hn e2 x (mem_XQ_of_subset hS hx), mul_assoc (κ i ^ _)], ← mul_finsum_mem]
  refine (congrArg (_ * ·) f3).trans ?_
  rw [mul_neg, ← mul_assoc, ← mul_pow, Finset.mul_sum, mul_assoc e, Nat.mul_div_cancel_left _ he.pos]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [map_pow, map_mul, Units.val_mk0, hκ, mul_pow (_ ^ e), ← pow_mul, pow_mul (j _), hbe]
end PadicSections.G.FunctionFieldLanglands

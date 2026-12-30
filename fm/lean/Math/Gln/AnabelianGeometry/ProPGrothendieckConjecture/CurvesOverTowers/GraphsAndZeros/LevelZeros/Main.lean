import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.LevelZeros.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainTheorems.GeometricIsomorphisms

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries Topology
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {e : X.Au → ℤ_[p]} {R : Subgroup (X.Au × X'.Au)}
theorem isSimpleZeroOffCusps_of_order_eq_one (lm : SimpleZerosLiftsValues) (p2 : p ≠ 2) {k} {d : Fin k → SheetWithZero 2 X} {μ} (h : HasZerosOfExactOrders A e d μ) {i} (m : μ i = 1) : IsSimpleZeroOffCusps A e (d i) := ((lm p X p2 A).1 e _).1 fun j => by
  obtain rfl := Subsingleton.elim j 0
  exact ⟨m ▸ (h i).1, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
theorem exists_isFormSeriesOnSheet_of_isPointOnSheet {d : SheetWithZero 2 X} (h : IsPointOnSheet A d) (k : A.IsPadicClass p e) : ∃ φ, IsFormSeriesOnSheet A e d φ := by
  obtain ⟨c, φ, l⟩ := h.2.2.2.2.2.1.2 e k
  obtain rfl := (l1_z X.ep l.2).1.2 fun s j q => t3_k k s (Subgroup.mem_sInf.2 fun H o => o.2.2 _ l.2.1.2.2.2.1.2.1.1.1 h.2.2.2.2.1 s j q)
  exact ⟨φ, l⟩
theorem matched_zeros_of_subgraph {R₁ : Subgroup (X.Au × X'.Au)} (l : R₁ ≤ R) (u : ∀ g ∈ R, g.1 ∈ A.J → g ∈ R₁) {e' k k' μ} {d : Fin k → _} {d' : Fin k' → _} (h : Gd' A A' e R e' d μ d') : Gd' A A' e R₁ e' d μ d' := by
  obtain ⟨a, b, c, f, g, i, j, h⟩ := h
  exact ⟨a, fun g m => b g (l m), c, f, g, i, j, fun i => ⟨(h i).1, fun n A₁ A₁' x x' y v z m => (h i).2 n A₁ A₁' x x' y ⟨v.1, v.2.1, fun g r j => v.2.2 g (u g r j) j⟩ z fun g r j => m g (u g r (v.1.1.1 j)) j⟩⟩
theorem exists_level_class_eq_prime_pow (sh : GraphClassPullbackUnique) (lh : MatchedZerosOnLevels) (p2 : p ≠ 2) {n e' k k' μ} {d : Fin k → _} {d' : Fin k' → _} (pv : A.Hh A' n R) (gd : Gd' A A' e R e' d μ d') (m : ℕ) :
    ∃ U U' R₁ e₁ e₁' s s', ∃ (k₁ k₁' : ℕ) (D : Fin k₁ → _) (f : Fin k₁ → _) (D' : Fin k₁' → _), A.IsCoveringWithSameCusps U ∧ A'.IsCoveringWithSameCusps U' ∧ U.Hh U' (n + 1) R₁ ∧ (∀ u, u ∈ U.J ↔ u ∈ A.J ∧ (p : ℤ_[p]) ^ (m + 1) ∣ e u) ∧ (∀ u, u ∈ U'.J ↔ u ∈ A'.J ∧ (p : ℤ_[p]) ^ (m + 1) ∣ e' u) ∧
      Gd' U U' e₁ R₁ e₁' D (μ ∘ f) D' ∧ (∀ i, LiesOverPoint₃ A (d (f i)) (D i)) ∧ (∀ i, ∃ i', LiesOverPoint₃ A' (d' i') (D' i)) ∧ Set.indicator U.J e = p ^ (m + 1) • e₁ ∧ Set.indicator U'.J e' = p ^ (m + 1) • e₁' ∧ s ∈ A.J ∧ s' ∈ A'.J ∧ e s = p ^ m ∧ e' s' = p ^ m ∧
      (∃ N ≠ 0, ∀ g ∈ R, ∃ h ∈ R₁, X'.res h.2 = X'.res g.2 ^ N) ∧ (∀ {x x'}, MatchAlongGraph A R (M := ℤ_[p]) x x' → MatchAlongGraph U R₁ (Set.indicator U.J x) (Set.indicator U'.J x')) ∧
      ∀ {x x'}, U.IsPadicClass p x → U'.IsPadicClass p x' → MatchAlongGraph U R₁ x x' → ∑ i ∈ Finset.range p, cj ℤ_[p] (s' ^ i) x' = 0 → ∑ i ∈ Finset.range p, cj ℤ_[p] (s ^ i) x = 0 := by
  have ⟨he, mt, on, k0, _, zf', _⟩ := gd
  have he' := (t3_z p2 (zf' ⟨0, k0.bot_lt⟩).1).1.2.2.1
  have jj g (u : g ∈ R) (j : g.1 ∈ A.J) : g.2 ∈ A'.J := ((pv.nm g u).2.2.1 (res_eq_one_of_mem_J j)).2
  have os (x) (x0 : x ≠ 0) : ∃ s ∈ A.J, e s = x := (on x).imp fun s q => ⟨by_contra fun u => x0 (q ▸ he.2.1 s u), q⟩
  obtain ⟨K, oK, zK⟩ := l1_op he' (m + 1)
  obtain ⟨U', le', eU'⟩ := (levelsRanksParameters_holds p X' p2 A').1 ⟨⟨⟨{u ∈ A'.J | (p : ℤ_[p]) ^ (m + 1) ∣ e' u}, fun a c => ⟨mul_mem a.1 c.1, he'.1 _ a.1 _ c.1 ▸ a.2.add c.2⟩⟩, one_mem _, map_one_eq_zero_of_hom he' ▸ dvd_zero _⟩, fun a => ⟨inv_mem a.1, vertexHom_map_inv he' a.1 ▸ a.2.neg_right⟩⟩
    (l1_up oK (fun s j => ⟨oK.1 j, Ideal.mem_span_singleton.1 ((PadicInt.ker_toZModPow _).le (zK s j))⟩) fun _ j => j.1)
  replace eU' u : u ∈ U'.J ↔ u ∈ A'.J ∧ (p : ℤ_[p]) ^ (m + 1) ∣ e' u := eU' ▸ Iff.rfl
  obtain ⟨U, R₁, lv, pv₁, lR, r1, S, fS, hS⟩ := (sh p X p2 A X' A' n R pv).2 U' le'
  have ⟨le, _, ju⟩ := lv
  have eU u : u ∈ U.J ↔ u ∈ A.J ∧ (p : ℤ_[p]) ^ (m + 1) ∣ e u := (and_iff_right_of_imp fun j => le.1.1 j).symm.trans (and_congr_right fun j => (pv.su.1 u j).elim fun s q => by rw [ju _ q j, eU', mt _ q j, and_iff_right (jj _ q j)])
  obtain ⟨j, e₁, e₁', k₁, k₁', D, f, D', q₁, q₁', g₁, y, y'⟩ := lh p X p2 A X' A' n R pv e e' k k' d μ d' gd U U' lv
  have ⟨h₁, _, o₁, _⟩ := g₁
  obtain rfl : j = m + 1 := by
    have v s (u : s ∈ U.J) : e s = p ^ j * e₁ s := (Set.indicator_of_mem u e).symm.trans ((congrFun q₁ s).trans (by simp))
    have E {a b} := pow_dvd_pow_iff (a := (p : ℤ_[p])) (m := a) (n := b) (NeZero.ne _) PadicInt.prime_p.not_unit
    obtain ⟨s, a, c⟩ := os _ (pow_ne_zero (m + 1) (NeZero.ne (p : ℤ_[p])))
    obtain ⟨u, z⟩ := o₁ 1
    have uj : u ∈ U.J := by_contra fun q => one_ne_zero (z ▸ h₁.2.1 u q)
    exact le_antisymm (E.1 ⟨_, c ▸ v s ((eU s).2 ⟨a, c ▸ dvd_rfl⟩)⟩) (E.1 (by simpa [v u uj, z] using ((eU u).1 uj).2))
  obtain ⟨s, sj, es⟩ := os _ (pow_ne_zero m (NeZero.ne (p : ℤ_[p])))
  obtain ⟨s', ss⟩ := pv.su.1 s sj
  obtain ⟨S', fS', hS'⟩ := pv.nr.1
  obtain ⟨t, ht, -⟩ := exists_transcendental_group_le_fixing_insert A
  obtain ⟨O, hO⟩ := (PP_singleton_nonempty ht 0).elim fun V v => (exists_openSubgroup_res_lift_stabilizer v.1 (fS.union fS')).imp fun _ h σ m => (h σ m).imp fun _ h => And.intro h.1 h.2.2
  refine ⟨U, U', R₁, e₁, e₁', s, s', k₁, k₁', D, f, D', le, le', pv₁, eU, eU', matched_zeros_of_subgraph lR r1 g₁, y, y', q₁, q₁', sj, jj _ ss sj, es, (mt _ ss sj).symm.trans es, ⟨_, (O.toSubgroup.relIndex ⊤).factorial_ne_zero, fun g u => ?_⟩,
    fun q g u j => by rw [Set.indicator_of_mem j, Set.indicator_of_mem ((ju g (lR u) (le.1.1 j)).1 j), q g (lR u) (le.1.1 j)], fun {x x'} h h' q a => funext fun u => ?_⟩
  · obtain ⟨a, a1, a2⟩ := hO _ (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (relIndex_ne_zero_of_isOpen_galois O.isOpen ⊤) (a := X.res g.1) trivial fun _ => Nat.dvd_factorial).1
    obtain ⟨a', c⟩ := hS' a (Fx_le_Fx_of_subset Set.subset_union_right a1) ⟨_, pow_mem u _, (map_pow _ _ _).trans a2.symm⟩
    exact ⟨_, hS a (Fx_le_Fx_of_subset Set.subset_union_left a1) a' c, by simpa [mul_inv_eq_one] using res_eq_one_of_mem_J ((pv.nm _ (mul_mem c (inv_mem (pow_mem u (O.toSubgroup.relIndex ⊤).factorial)))).2.2.1 (by simp [a2])).2⟩
  · have v g (u : g ∈ R) (a : g.1 ∈ A.J) : x g.1 = x' g.2 := (em (g.1 ∈ U.J)).elim (fun j => q g (r1 g u j) j) fun j => (h.2.1 _ j).trans (h'.2.1 _ fun c => j ((ju g u a).2 c)).symm
    have w i := (normalizes_inv (normalizes_of_mem_group (pow_mem sj i))).1 u
    rw [Finset.sum_apply]
    by_cases j : u ∈ A.J
    · obtain ⟨t, c⟩ := pv.su.1 u j
      exact (Finset.sum_congr rfl fun i _ => v _ (mul_mem (mul_mem (inv_mem (pow_mem ss i)) c) (pow_mem ss i)) ((w i).2 j)).trans ((Finset.sum_apply _ _ _).symm.trans (congrFun a t))
    · exact Finset.sum_eq_zero fun i _ => h.2.1 _ fun a => j ((w i).1 (le.1.1 a))
theorem t5_of (sh : GraphClassPullbackUnique) (lm : SimpleZerosLiftsValues) (lh : MatchedZerosOnLevels) (hr : GraphZeroSubnormalSubgroup) : T5 := by
  intro p _ X p2 A X' A' n R pv e e' k k' d μ d' gd io
  have ne := exponentNonzeroSubnormal_of_fixedUnitClasses fixedUnitClasses_holds mk_holds
  have nt := wildIndexProperty_holds
  have ⟨_, _, _, _, zm, zf', _⟩ := gd
  have mr {A A' n R} (pv : CurveWithCusps.Hh (X := X) (X' := X') A A' n R) b (h : A'.IsPadicClass p b) := (sh p X p2 A X' A' n R pv).1 _ _ b h (t3_k h)
  obtain ⟨⟨κ, b', -, sp⟩, -⟩ := smallTowerSecondLemma_holds p X' p2 A'
  have hb' i := (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
  replace sp x h := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp x).1 h)
  choose b hb mb using fun i => (mr pv _ (hb' i)).exists
  have ms (a : Fin κ → ℤ_[p]) {x} (h : A.IsPadicClass p x) (m : MatchAlongGraph A R x (∑ i, a i • b' i)) : ∑ i, a i • b i = x := (mr pv _ (integralClass_sum_smul hb' a)).unique ⟨integralClass_sum_smul hb a, fun g u j => by simp [mb _ g u j]⟩ ⟨h, m⟩
  have zo (i : {i // μ i = 1}) := isSimpleZeroOffCusps_of_order_eq_one lm p2 zm i.2
  choose G w w0 w2 cG az rG using fun i => t5_sd p2 valuesAtPointsOverPoint_holds (zo i) hb
  choose G' w' i0' w0' w2' cG' g0' az' iG' rG' using fun i => t4_sd p2 valuesAtPointsOverPoint_holds (zf' i).1 hb' sp (io i)
  by_contra no
  have this i j : ∃ N P, MvPolynomial.IsHomogeneous (R := ℚ_[p]) P N ∧ ‖MvPolynomial.aeval (coeff 0 ∘ G i) P‖ ≠ ‖MvPolynomial.aeval (coeff 0 ∘ G' j) P‖ := by
    by_contra! q
    obtain ⟨τ, u, u0, t⟩ := nt p p2 κ _ _ q
    have := (_root_.map_ne_zero (galoisExtendCompletion τ)).2 (w0 i)
    refine no ⟨i, j, τ, w' j * u / galoisExtendCompletion τ (w i), i.2, div_ne_zero (mul_ne_zero (w0' j) u0) this, fun x x' y y' m r r' => ?_⟩
    obtain ⟨a, rfl⟩ := sp x' (r'.elim fun _ m => m.1.2.2.1)
    obtain rfl := ms a (r.elim fun _ m => m.1.2.2.1) m
    rw [az i a y r, az' j a y' r', padicAbsGalois_smul_def, map_mul, map_sum, ← mul_assoc, div_mul_cancel₀ _ this, mul_assoc, Finset.mul_sum _ _ u]
    exact congrArg _ (Finset.sum_congr rfl fun s _ => by rw [map_mul, show galoisExtendCompletion τ (zC p (a s)) = zC p (a s) from padicAbsGalois_smul_algebraMap τ _, mul_left_comm]; exact congrArg _ (t s))
  choose N P ho nP using this
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (-p : ℂ_[p]) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  choose ϖ hϖ using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq (2 * p ^ (m + 1) * π) two_pos
  have T (u) : Tendsto (fun m => ϖ m / u) atTop (𝓝 0) := zero_div u ▸ (tendsto_zero_iff_norm_tendsto_zero.2 (by
    simpa [← hϖ, -norm_mul] using ((((tendsto_add_atTop_iff_nat 1).2 tendsto_prime_pow_zero).const_mul 2).mul_const π).norm.sqrt)).div_const u
  obtain ⟨m, ⟨⟨f1, f2⟩, t0⟩, t⟩ := ((((eventually_all.2 fun i => faithfulClassesNearZero_holds p X p2 A e _ pv.hy.1 (zo i)).and (eventually_all.2 fun i => faithfulClassesNearZero_holds p X' p2 A' e' _ pv.hy.2.1 (zf' i).1)).and (eventually_all.2 fun j =>
    t4_no ne p2 X'.ep X.ep (cG' j) (G' := 0) (fun _ => zero_mem _) (MvPolynomial.isHomogeneous_X _ (i0' j)) (by simpa using g0' j) (g0' j) (iG' j) (T (w' j)) (T 1))).and (eventually_all.2 fun i => eventually_all.2 fun j => (nP i j).lt_or_gt.elim
    (fun l => (t4_no ne p2 X'.ep X.ep (cG' j) (cG i) (ho i j) l (g0' j) (iG' j) (T (w' j)) (T (w i))).mono fun _ => Or.inl) fun l => (t5_b p2 X.ep X'.ep (cG i) (cG' j) (ho i j) l (T (w i)) (T (w' j))).mono fun _ => Or.inr)).exists
  have ϖ0 : ϖ m ≠ 0 := fun q => by simpa [q, NeZero.ne p, show π ≠ 0 from fun z => by simp [z, Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt, NeZero.ne p] at hπ] using hϖ m
  obtain ⟨U, U', R₁, e₁, e₁', s, s', k₁, k₁', D, f, D', le, le', pv₁, eU, eU', g₁, y, y', q₁, q₁', sj, sj', es, es', ⟨N₁, N0, pw⟩, mi, ft⟩ := exists_level_class_eq_prime_pow sh lh p2 pv gd m
  have ⟨_, _, _, k0, z, z', _⟩ := g₁
  obtain ⟨i₁, M, -, B, sn, ix, cm, H⟩ := hr p X p2 U X' U' _ R₁ pv₁ e₁ e₁' _ _ D _ D' g₁ ⟨0, k0.bot_lt⟩
  generalize (⟨0, _⟩ : Fin _) = j₁ at H
  obtain ⟨j, y'⟩ := y' j₁
  obtain ⟨a1', x', ε', a', f', n'⟩ := f2 j U' e₁' _ (ϖ m / w' j) π s' sj' le' eU' (z' j₁).1 y' es' hπ (by rw [← w2', ← hϖ, ← mul_pow, mul_div_cancel₀ _ (w0' j)])
  obtain ⟨φ', l', r'⟩ := rG' j U' e₁' _ _ _ le' (z' j₁).1 y' q₁' ϖ0
  obtain ⟨x, h, q⟩ := (mr pv₁ x' a'.2.2.1).exists
  obtain ⟨ε, a⟩ := exists_isFormSeriesOnSheet_of_isPointOnSheet (z i₁).1.1 h
  have K {φ} (l : ∀ i, IsFormSeriesOnSheet U (Set.indicator U.J (b i)) (D i₁) (φ i)) g u t (ι : Fin (t + 1) → Fin κ) := (congrArg (KummerExponentsMatch X.ζ X'.ζ _ _) (r' ε' t ι)).mp <|
    H g u t (Fin.cons x fun t => Set.indicator U.J (b (ι t))) (Fin.cons x' fun t => Set.indicator U'.J (b' (ι t))) (Fin.cons ε (φ ∘ ι)) _ (Fin.cases ⟨q, a, a'⟩ fun t => ⟨mi (mb (ι t)), l _, l' _⟩)
  have nz : C (ϖ m / w' j) * rescale (ϖ m / w' j) (mk (dv ε' (D' j₁).z)) ≠ 0 := fun q => n' (funext fun i => by simpa [ϖ0, w0' j] using congrArg (coeff i) q)
  have c0 := div_ne_zero (pow_ne_zero (m + 1) (NeZero.ne (p : ℂ_[p]))) ϖ0
  have E' := isSumOfExpSquareSeries_C_mul (a1' _ _ a' f') (ϖ m / w' j)
  have pb : ∃ e ≠ 0, ∀ γ ∈ R.map (X'.res.comp (MonoidHom.snd _ _)), γ ^ e ∈ B := ⟨_, mul_ne_zero N0 (Nat.factorial_ne_zero _), fun γ ⟨g, u, e⟩ => (pw g u).elim fun h v =>
    pow_mul γ _ _ ▸ (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd ix ⟨h, v.1, e ▸ v.2⟩ fun _ => Nat.dvd_factorial).1⟩
  have Z (c : ∀ g ∈ M, ∀ t (ι : Fin (t + 1) → Fin κ), KummerExponentsMatch X.ζ X'.ζ (X.res g.1, X'.res g.2) 0 (coeff t ((∏ t, C ((p : ℂ_[p]) ^ (m + 1) / ϖ m) * rescale (ϖ m / w' j) (G' j (ι t))) * (C (ϖ m / w' j) * rescale (ϖ m / w' j) (mk (dv ε' (D' j₁).z)))))) : False :=
    t0 j _ π _ 0 _ _ _ c0 hπ E' ⟨0, fun _ => tendsto_const_nhds, by ext; simp [coeff_mul]⟩ nz sn cm pb (by
      rintro _ ⟨g, u, rfl⟩; exact ⟨_, fun t ι => by rw [mul_zero, map_zero]; exact (c g u t ι).mono fun _ => Exists.imp fun _ => And.symm⟩)
  by_cases o : μ (f i₁) = 1
  · have z₁ := isSimpleZeroOffCusps_of_order_eq_one lm p2 z (i := i₁) o
    obtain ⟨φ, l, r⟩ := rG ⟨_, o⟩ U e₁ _ _ _ le z₁ (y i₁) q₁ ϖ0
    have E := isSumOfExpSquareSeries_C_mul ((f1 ⟨_, o⟩ U e₁ _ (ϖ m / w ⟨_, o⟩) π s sj le eU z₁ (y i₁) es hπ (by rw [← w2, ← hϖ, ← mul_pow, mul_div_cancel₀ _ (w0 _)])).1 _ _ a (ft h a'.2.2.1 q f')) (ϖ m / w ⟨_, o⟩)
    have K g u t ι := (congrArg (KummerExponentsMatch X.ζ X'.ζ _ · _) ((if_pos o).trans (r ε t ι))).mp (K l g u t ι)
    rcases t ⟨_, o⟩ j with t | t
    · exact t _ π _ _ _ _ _ c0 hπ E' E nz sn cm pb (by rintro _ ⟨g, u, rfl⟩; exact ⟨_, fun t ι => (K g u t ι).mono fun _ => Exists.imp fun _ => And.symm⟩)
    · exact Z fun g u => t _ π _ _ _ c0 hπ E E' (K g u)
  · choose φ l using fun i => exists_isFormSeriesOnSheet_of_isPointOnSheet (z i₁).1.1 (hom_indicator_of_le (hb i) le)
    exact Z fun g u t ι => (congrArg (KummerExponentsMatch X.ζ X'.ζ _ · _) (if_neg o)).mp (K l g u t ι)
end ProPGrothendieck.CurvesOverTowers

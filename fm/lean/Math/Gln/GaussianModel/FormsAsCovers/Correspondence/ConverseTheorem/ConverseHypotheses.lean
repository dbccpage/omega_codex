import Gln.GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.LocalTerms

namespace FormsAsCovers.Close.Converse

open Complex Filter NumberField ComplexConjugate AutomorphicGLn AutomorphicGLn.Statement AutomorphicGLn.Input
open Automorphic (IsChar Weil isChar_one)

variable {k G : Type} [Field k] [NumberField k] [Group G] [TopologicalSpace G] [MeasurableSpace G] (W : Weil k G) {d e N p j : ℕ} {f φ ψ : G → ℂ}
  {F : Forms k} {σ τ : F.Form}

def Matches (φ : G → ℂ) (α : Place k → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, ∀ j : ℕ, φ (W.Fr v ^ j) = ((α v).map (· ^ j)).sum

def Carries (α : Place k → Multiset ℂ) : Prop := ∃ d φ, IsChar d φ ∧ Matches W φ α

structure Separates (τ : F.Form) : Prop where
  rank : F.rank τ = 1
  normalised : F.IsNormalised τ
  apart : ∀ᶠ v in cofinite, ∀ j, F.seq τ (v, j) = F.seq τ (bar v, j) → bar v = v

theorem tendsto_below : Tendsto (below (k := k)) cofinite atTop :=
  Nat.cofinite_eq_atTop ▸ Tendsto.cofinite_of_finite_preimage_singleton fun p => (placesOver k p).finite_toSet.subset fun _ => mem_placesOver.2

theorem norm_bar₂ (v : Place k) : ResidueFieldSize (bar v) = ResidueFieldSize v := by
  unfold bar; split_ifs with h
  exacts [h.choose_spec.2, rfl]

theorem eventually_bar {P : Place k → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ v in cofinite, P (bar v) :=
  (tendsto_below.eventually (eventually_below h)).mono fun v h => h _ (congrArg Nat.minFac (norm_bar₂ v))

theorem Separates.tempered (s : Separates τ) (P : F.ImaginaryQuadraticCuspFormHypotheses) (r : F.IsRegular σ) :
    ∃ Λ, IsTempered (F.rank σ) (F.cond τ).absNorm (fun v => tensor (F.α σ v) ((F.α τ v).map conj)) Λ := by
  obtain ⟨β, h⟩ := P.rankinSelberg σ τ (by obtain ⟨m, -, e⟩ := r.arch; simp [Forms.IsNormalised, e]) s.normalised
  have le : P.θ σ + P.θ τ ≤ 0 := by grw [P.tempered σ r, P.θ_le τ, s.rank]; norm_num
  obtain ⟨μ, f, Λ, c, -, b⟩ := h.equation
  exact ⟨Λ, β, μ, f, c, fun m i => by linarith [b m i], fun v => ⟨by simp [h.card, s.rank], fun z m =>
    (h.bound v z m).trans (Real.rpow_le_one_of_one_le_of_nonpos (mod_cast (GaussianFoundations.Ideles.one_lt_pnorm v).le) le),
    fun n => h.unramified v fun d => n ((Nat.minFac_dvd _).trans (map_dvd Ideal.absNorm d))⟩⟩

variable [OpensMeasurableSpace G] [IsImaginaryQuadratic k]

theorem term_mul {M} (hp : p.Prime) (un : ¬p ∣ (discr k).natAbs) (h : IsChar d f) (c : IsChar e ψ) (i : IsChar N φ)
    (gram : ∀ a b, term W (![f, 1, ψ] a * star (![f, 1, ψ] b)) p j = induced (seq W (![f, 1, ψ] a * star (![f, 1, ψ] b))) p j)
    (apart : ∀ v, below v = p → ∀ i, seq W ψ (v, i) = seq W ψ (bar v, i) → bar v = v) (one : term W φ p j = induced M p j)
    (two : term W (ψ * φ) p j = induced (seq W ψ * M) p j) : term W (f * φ) p j = induced (seq W f * M) p j := by
  obtain ⟨w, n, m, sum, apart⟩ : ∃ (w : ℂ) (n m : Power k), (∀ M, induced M p j = w * (M n + M m)) ∧ (seq W ψ n = seq W ψ m → m = n) := by
    obtain ⟨v, m⟩ := Finset.nonempty_of_sum_ne_zero ((sum_placesOver k hp).trans_ne Module.finrank_pos.ne')
    obtain rfl := mem_placesOver.1 m
    exact ⟨_, _, _, fun M => (induced_below v un j).trans (boole_mul ..).symm, fun e => by rw [apart v rfl _ e]⟩
  obtain ⟨x, y, a, b⟩ : ∃ x y, seq W f n = x + y * seq W ψ n ∧ seq W f m = x + y * seq W ψ m := by
    by_cases e : seq W ψ n - seq W ψ m = 0
    · exact ⟨seq W f n, 0, by simp [apart (sub_eq_zero.1 e)]⟩
    exact ⟨_, (seq W f n - seq W f m) / (seq W ψ n - seq W ψ m), (sub_add_cancel ..).symm, by field_simp; ring⟩
  have := term_relation W (p := p) (j := j) (u := ![f, 1, ψ]) (d := ![d, 1, e]) (by simp [Fin.forall_fin_succ, h, c, isChar_one]) i ![-1, x, y] <| by
    simp only [gram, sum]
    simp only [seq] at a b
    simp [Fin.sum_univ_three, seq, a, b]; ring
  simp [Fin.sum_univ_three, one, two, sum] at this
  simp only [sum, Pi.mul_apply, a, b]
  linear_combination -this

variable {W} (pure : ∀ {d α}, SteinbergRankThree.Full.IsPure d α → Carries W α)
include pure

theorem exists_twists [NeZero d] (h : IsChar d f) (lt : d < N) : ∃ K, ∀ T : Twist k N, ∃ φ, IsChar N φ ∧ Matches W φ T.α ∧ W.poles (f * φ) = 0 ∧
    |W.scale (f * φ)| ≤ (d + 1) * (Real.log T.f + 4 * N * Real.log T.archConductor) + K ∧
    ∀ p, p.Prime → ∀ j, 0 < j → term W φ p j = induced (powerSums T.α) p j := by
  obtain ⟨C, scale⟩ := exists_scale_le W h (e := N) (by omega) (-4 * N ^ 2)
  obtain ⟨K, standard⟩ := fits_standard k N
  refine ⟨C + (d + 1) * (K + 2 * N), fun T => ?_⟩
  obtain ⟨n, φ, c, values⟩ := pure (α := T.α) ⟨(tendsto_below.eventually (eventually_not_dvd (conductor_pos T))).mono
    fun v h z m => (T.tempered v z m).2 h, T.galois⟩
  obtain rfl : N = n := by
    obtain ⟨v, e⟩ := values.exists
    obtain ⟨ρ, -, -, t⟩ := c
    simpa [← t, T.card_α] using (e 0).symm
  obtain ⟨_, x, fits, -, near⟩ := exists_fits W c
  obtain ⟨_, y, fits', -, near'⟩ := exists_fits W (c.mul c.star)
  obtain ⟨le, first⟩ := standard T fits (agree W c (values.mono fun _ e j => e j))
  obtain ⟨Λ, tempered, pole⟩ := T.dual
  obtain ⟨u, z, dual, ge, terms⟩ := fits_tempered tempered
  obtain ⟨simple, rfl, -⟩ := fits'.unique dual <| (agree W (M := powerSums T.α * star (powerSums T.α)) (c.mul c.star)
    (values.mono fun _ e j => congrArg (fun z => z * conj z) (e j))).trans <| (eventually_not_dvd (conductor_pos T)).mono fun p n hp j _ => by
      rw [terms p hp n, powerSums_tensor, powerSums_conj]
  rw [simple, pole] at fits'
  push_cast [IsImaginaryQuadratic.degree] at near near' ge
  refine ⟨φ, c, values, Multiset.eq_zero_of_forall_notMem fun t m => ?_, ?_, first⟩
  · have wave := (Automorphic.Conductor.matches_power W (-t)).1
    have pole := W.pole ((h.mul c).of_eq (Nat.sub_one_add_one (mul_ne_zero (NeZero.ne d) (by omega))).symm fun _ => rfl) m
    obtain ⟨r, -, mean, -⟩ := SteinbergRankThree.Full.Input.exists_mean (pole.mul wave)
    obtain ⟨_, r⟩ := SteinbergRankThree.Full.Input.reducible c (h.mul wave) (by simpa) fun zero =>
      r.cast_add_one_ne_zero ((mean.add (SteinbergRankThree.Full.Input.mean_const 1)).unique (by convert zero; ext; simp [exp_neg]; field_simp; ring))
    exact not_isChar_sub_two W (c.mul c.star) fits' r
  · grw [scale c (by linarith [abs_le.1 near']), show |W.conductor φ 10| ≤ |x| + 2 * N by grind, le]
    linarith

omit pure in
theorem eventually_terms (P : F.ImaginaryQuadraticCuspFormHypotheses) (s : Separates τ) (carries : Carries W (F.α τ)) (h : IsChar d f) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j, 0 < j →
    ∀ {σ N φ}, F.IsRegular σ → IsChar N φ → Matches W φ (F.α σ) → term W φ p j = induced (F.seq σ) p j →
      term W (f * φ) p j = induced (seq W f * F.seq σ) p j := by
  obtain ⟨e, ψ, c, values⟩ := carries
  replace values : ∀ᶠ v in cofinite, ∀ j, seq W (star ψ) (v, j) = conj (F.seq τ (v, j)) := values.mono fun _ e j => congrArg conj (e j)
  have u : ∀ a, IsChar (![d, 1, e] a) (![f, 1, star ψ] a) := by simp [Fin.forall_fin_succ, h, c.star, isChar_one]
  filter_upwards [eventually_not_dvd (Int.natAbs_pos.2 (discr_ne_zero k)), eventually_not_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (P.cond_ne τ))),
    eventually_below (values.and ((eventually_bar values).and s.apart)),
    eventually_all.2 fun a => eventually_all.2 fun b => agree W ((u a).mul (u b).star) (M := seq W _) (.of_forall fun _ _ => rfl)]
    with p un good large gram hp j pos σ N φ regular i same one
  refine term_mul W hp un h c.star i (fun a b => gram a b hp j pos) (fun v b n e => ?_) one ?_
  · obtain ⟨x, y, apart⟩ := large v b
    exact apart n (star_injective ((x n).symm.trans (e.trans (y n))))
  obtain ⟨t, _, fits, -, terms⟩ := fits_tempered (s.tempered P regular).choose_spec
  obtain ⟨_, _, fits', -⟩ := exists_fits W (c.star.mul i)
  rw [powerSums_tensor, powerSums_conj, mul_comm] at terms
  have a := agree W (M := star (F.seq τ) * F.seq σ) (c.star.mul i) ((values.and same).mono fun _ e j => congrArg₂ (· * ·) (e.1 j) (e.2 j))
  rw [(fits'.unique fits (a.trans ((eventually_not_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (P.cond_ne τ)))).mono
    fun p n hp j _ => (terms p hp n j).symm))).2.2 p hp j pos, terms p hp good]
  exact induced_congr hp (fun n b => congrArg (· * F.seq σ n) ((large n.1 b).1 n.2).symm) j

theorem isNice [NeZero d] (P : F.ImaginaryQuadraticCuspFormHypotheses) (s : Separates τ) (carries : Carries W (F.α τ)) (h : IsChar d f) : ∃ S, F.IsNice (seq W f) S := by
  obtain ⟨R, large⟩ := eventually_atTop.1 (eventually_terms P s carries h)
  refine ⟨.range R, 1 / 4, by norm_num, 6 * (d + 1), by positivity,
    (Nat.frequently_odd.and_eventually (eventually_gt_atTop d)).mono fun N ⟨odd, lt⟩ => ⟨odd, fun bad sub => ?_⟩⟩
  obtain ⟨K, twists⟩ := exists_twists pure h lt
  obtain ⟨c, continues⟩ := exists_continuation (d * (2 * N)) bad
  obtain ⟨b, b₁, b₂, b₃⟩ := ((eventually_ge_atTop (|c| * Real.exp (6 * K))).and <| (eventually_ge_atTop (3 * (d * (2 * N) : ℕ) : ℝ)).and <|
    eventually_ge_atTop (24 * (d + 1) * N + (600 * (d * (2 * N)) : ℕ) : ℝ)).exists
  refine ⟨b, ?_⟩
  rintro σ ⟨regular, rfl, -⟩
  obtain ⟨T, α, cond, arch⟩ := P.regular σ regular
  rw [← cond, show F.archConductor σ = T.archConductor by simp [Forms.archConductor, Twist.archConductor, arch, sq]]
  obtain ⟨φ, i, same, free, scale, terms⟩ := twists T
  rw [α] at same terms
  obtain ⟨Λ, done⟩ := W.completed (h.mul i)
  have bdd (n) : ‖(seq W f * F.seq σ) n‖ ≤ d * F.rank σ := norm_mul_le_of_le (h.norm_le _) (by rw [Forms.seq, ← α]; exact norm_twist_le T n)
  obtain ⟨L, eq, an, bound, fe⟩ := continues (induced (seq W f * F.seq σ)) (free ▸ done)
    (fun ξ => (W.norm_terms_le (h.mul i).norm_le ξ).trans_eq (by push_cast [IsImaginaryQuadratic.degree]; ring)) fun p hp j pos =>
    ⟨(norm_induced_le bdd hp j).trans_eq (by push_cast; ring), fun good => large p (by simpa using mt (@sub p) good) hp j pos regular i same (terms p hp j pos)⟩
  refine ⟨L, ⟨fun s l => (eq s l).trans (euler_eq bdd l).symm, an.mono fun s (l : _ ≤ s.re) => lt_of_lt_of_le (by norm_num) l, fun s l => ?_⟩,
    fe.symm, fun φ h₁ h₂ h₃ => (fe.transform φ h₁ h₂ h₃).imp_right fun h => h.trans (by gcongr)⟩
  have R := add_le_add (one_le_archConductor T).1 (abs_im_le_norm s)
  have one : 1 ≤ T.archConductor + ‖s‖ := by linarith [abs_nonneg s.im]
  have b₀ : 0 ≤ b := le_trans (by positivity) b₁
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right b₁ (by positivity)) (Real.rpow_le_rpow_of_exponent_le one b₃) (by positivity) (by positivity))
  rw [Real.rpow_add_natCast (by positivity), Real.rpow_def_of_pos (Nat.cast_pos.2 (conductor_pos T)), Real.rpow_def_of_pos (by positivity), ← mul_assoc _ _ (_ ^ _),
    mul_assoc |c|, mul_assoc |c|, ← Real.exp_add, ← Real.exp_add]
  refine (bound s (by linarith)).trans ?_
  gcongr ?_ * Real.exp ?_ * ?_ ^ _
  · exact le_abs_self c
  grw [scale, Real.log_le_log (one_pos.trans_le (one_le_archConductor T).1) (le_add_of_nonneg_right (norm_nonneg s))]
  linarith

end FormsAsCovers.Close.Converse

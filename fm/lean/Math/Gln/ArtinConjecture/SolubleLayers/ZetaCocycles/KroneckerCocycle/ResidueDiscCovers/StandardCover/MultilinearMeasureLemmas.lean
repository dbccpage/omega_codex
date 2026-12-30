import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.AdeleSplitting
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.RiemannSums
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.FourierTrigonometricPolynomials
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.AdeleSplitting
open C.Rec (Emb Unif)
open Ad (ev val)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]

section
variable {K A Y : Type} [Field K] [Fintype A] {T : A → Type}

theorem exists_points (g : A → Y → K) : ∃ (r : ℕ) (x : Fin r → Y) (b : Fin r → Y → K), ∀ i, ∑ q, g i (x q) • b q = g i := by
  obtain ⟨f, m, e, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (.range fun y i => g i y)
  choose x hx using m
  choose b hb using fun y => (Submodule.mem_span_range_iff_exists_fun K).1 (e.ge (Submodule.subset_span ⟨y, rfl⟩))
  exact ⟨_, x, fun q y => b y q, fun i => funext fun y => by simpa [← hx, mul_comm] using congrFun (hb y) i⟩

theorem exists_tensor (Θ : (Y → K) →ₗ[K] MultilinearMap K (fun a => T a → K) K) :
    ∃ ν : (Y × (∀ a, T a) → K) →ₗ[K] K, ∀ f (g : ∀ a, T a → K), ν (fun y => f y.1 * ∏ a, g a (y.2 a)) = Θ f g := by
  classical
  let i := Finsupp.linearCombination K fun (f : (Y → K) × ∀ a, T a → K) (y : Y × ∀ a, T a) => f.1 y.1 * ∏ a, f.2 a (y.2 a)
  let j := Finsupp.linearCombination K fun f : (Y → K) × ∀ a, T a → K => Θ f.1 f.2
  obtain ⟨ν, e⟩ := i.range_dualMap_eq_dualAnnihilator_ker.ge ((Submodule.mem_dualAnnihilator j).2 fun c (h : i c = 0) => by
    choose r x b hb using fun a => exists_points fun f : c.support => f.1.2 a
    have z (y : ∀ a, T a) : ∑ f ∈ c.support, c f • (∏ a, f.2 a (y a)) • f.1 = 0 := funext fun t => by
      simpa [i, Finsupp.linearCombination_apply, Finsupp.sum, mul_comm] using congrFun h (t, y)
    have (f) (m : f ∈ c.support) : Θ f.1 f.2 = ∑ q : ∀ a, Fin (r a), (∏ a, f.2 a (x a (q a))) • Θ f.1 fun a => b a (q a) := by
      refine (congrArg _ (funext fun a => hb a ⟨f, m⟩)).symm.trans ?_
      simp only [MultilinearMap.map_sum, MultilinearMap.map_smul_univ]
    simp only [j, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.sum_congr rfl fun f m => by rw [this f m, Finset.smul_sum], Finset.sum_comm]
    exact Finset.sum_eq_zero fun q _ => by simpa using congrArg (Θ · fun a => b a (q a)) (z fun a => x a (q a)))
  exact ⟨ν, fun f g => by simpa [i, j] using LinearMap.congr_fun e (.single (f, g) 1)⟩

theorem multi_sub (M : MultilinearMap ℂ_[p] (fun a => T a → ℂ_[p]) ℂ_[p]) (S : ∀ a, (T a → ℂ_[p]) → ℝ → Prop) {R C δ : ℝ}
    (h : ∀ (g : ∀ a, T a → ℂ_[p]) (s : A → ℝ), (∀ a, S a (g a) (s a)) → ‖M g‖ ≤ R * ∏ a, s a) (R0 : 0 ≤ R) (C0 : 0 ≤ C) (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    {g g' : ∀ a, T a → ℂ_[p]} (hg : ∀ a, S a (g a) C) (hd : ∀ a, S a (g' a - g a) (C * δ)) : ‖M g' - M g‖ ≤ R * δ * ∏ _ : A, C := by
  classical
  rw [← sub_add_cancel g' g, M.map_add_univ, Fintype.sum_eq_add_sum_compl ∅, Finset.piecewise_empty, add_sub_cancel_left]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun s hs =>
    (h _ (fun a => (if a ∈ s then δ else 1) * C) fun a => by by_cases m : a ∈ s <;> simp [m, hg, mul_comm δ, hd]).trans ?_
  rw [Finset.prod_mul_distrib, ← mul_assoc, Fintype.prod_ite_mem, Finset.prod_const]
  gcongr; exact pow_le_of_le_one d0 d1 (by simpa using hs)
end

variable {P Q : Set (Pl k)} {m : ℕ}

theorem box_idem {x y : n → Af k} {m : k} : y ∈ box .univ (idem Qᶜ • x) m ↔ y ∈ box Q 0 m ∧ y ∈ box Qᶜ x m := by
  simp only [Ad.mem_box, ← forall_and]
  exact forall₂_congr fun i w => by by_cases q : w ∈ Q <;> simp [q, Ad.val_eq, Ad.ev_idem]

theorem exists_partial (ι : ℂ →+* ℂ_[p]) (le : Q ⊆ Pᶜ) {y : n → Af k} (hy : y ∈ zeroAt Q) :
    ∃ T : AdelicDistribution k p n, ∀ x (m : ℕ), m ≠ 0 → T ((box Qᶜ x m).indicator 1) = ι (schwartz P (idem Qᶜ • x) m y) := by
  obtain ⟨T, hT⟩ := exists_fourier (n := n) P
  obtain ⟨μ, hμ⟩ := Katz.exists_linear (ι.toAddMonoidHom.comp ((Pi.evalAddMonoidHom _ y).comp T.toAddMonoidHom))
  replace hμ (x) (m : ℕ) (m0 : m ≠ 0) : μ ((box .univ x m).indicator 1) = ι (schwartz P x m y) := by rw [hμ, ← hT x m m0]; rfl
  refine ⟨μ ∘ₗ .mulLeft _ ((box Q 0 1).indicator 1), fun x m m0 => ?_⟩
  have mk : (m : k) ≠ 0 := by simpa
  rw [← hμ _ m m0, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← Set.inter_indicator_one, ← sub_eq_zero, ← map_sub, ← Set.indicator_sdiff]
  swap; · exact fun z h => (box_idem.1 h).imp_left fun h i w q => (h i w q).trans (by simpa using Ad.v_dvd (w := w) (one_dvd (m : 𝓞 k)))
  obtain ⟨ν, -, e⟩ := Katz.exists_dist (0 : AdelicDistribution k p n) (by simp)
  have cl := ((isClopen_box Q 0 one_ne_zero).inter (isClopen_box Qᶜ x mk)).diff (isClopen_box .univ (idem Qᶜ • x) mk)
  refine (e _ 0 μ (Ad.isCompact_inter Q x m (isCompact_box 0 1) cl.1 fun z h => ⟨h.1.2, ?_⟩) cl.2 fun ε pos => ?_).symm.trans
    (by rw [Set.indicator_zero', map_zero])
  · simpa using Ad.glue_mem.2 ⟨h.1.1, Ad.mem_box_self _ _⟩
  filter_upwards [eventually_ge_atTop m] with j l a ha
  rw [hμ a _ j.factorial_ne_zero, Ad.schwartz_zero fun h => ha.2 (box_idem.2 ⟨Ad.mem_box.2 fun i w q => ?_, ha.1.2⟩)]
  · simpa using pos.le
  simpa [Ad.val_eq, mem_zeroAt.1 hy i w q] using (Ad.mem_box.1 h i w (le q)).trans (Ad.v_dvd (Nat.cast_dvd_cast (Nat.dvd_factorial m0.pos l)))

theorem continuous_schwartz (x : n → Af k) (m0 : m ≠ 0) : Continuous fun y => ι (schwartz P x m y) :=
  ((isSchwartz_schwartz P x m0).2.2.const.comp ι).continuous

theorem schwartz_witt {X : CMTypeData k p} (h : Katz.Tamely X P) (m0 : m ≠ 0) (x y : n → Af k) : X.ι (schwartz (P \ X.conn) x m y) ∈ Witt p := by
  rw [schwartz, Set.indicator]; split_ifs; swap; · simp
  rw [map_mul, map_pow, ← mul_neg, Katz.idem_diff h.le]
  refine mul_mem (pow_mem ?_ _) (h.psi_mem _)
  obtain ⟨I, hI, e⟩ := Ad.exists_ideal (P \ X.conn) (m := m) (by simpa)
  obtain ⟨l, nd, le⟩ := h.small (m := m) (by simpa)
  have := Ideal.absNorm_dvd_absNorm_of_le (I.span_singleton_le_iff_mem.2 ((hI l).2 le))
  rw [Katz.absNorm_nat X, ← pow_mul] at this
  rw [show ∏ᶠ w ∈ P \ X.conn, FinitePlace.mk w (m : k) = _ from eq_inv_of_mul_eq_one_left e]
  simpa using WittRigidity.witt_inv fun d => nd (hp.out.dvd_of_dvd_pow (d.trans this))

theorem continuous_and_hasCompactSupport_ball (F : Fld k ι) (x) (m0 : m ≠ 0) : Continuous (F.ball x m) ∧ HasCompactSupport (F.ball x m) := by
  have := C.Rec.LF.ultra p F.K; have := C.Rec.LF.proper p F.K
  rw [Fld.ball, show {y | ‖y - F.j x‖ ≤ ‖(m : F.K)‖} = Metric.closedBall (F.j x) ‖(m : F.K)‖ from Set.ext fun _ => mem_closedBall_iff_norm.symm]
  exact ⟨(IsUltrametricDist.isClopen_closedBall _ (by simpa)).continuous_indicator continuous_const,
    .intro (isCompact_closedBall _ _) fun _ h => Set.indicator_of_notMem h _⟩

variable {X : CMTypeData k p} {F : J → Fld k X.ι} (h : Lists F X.conn) (tame : Katz.Tamely X P)
  {Θ : ((n → Af k) → ℂ_[p]) →ₗ[ℂ_[p]] MultilinearMap ℂ_[p] (fun a : n × J => (F a.2).K → ℂ_[p]) ℂ_[p]}
  (bound : ∀ (f : (n → Af k) → ℂ_[p]) (g : ∀ a : n × J, (F a.2).K → ℂ_[p]), Continuous f → (∀ a, Continuous (g a) ∧ HasCompactSupport (g a)) →
    ∀ (r : ℝ) (s : n × J → ℝ), (∀ y ∈ zeroAt X.conn, ‖f y‖ ≤ r) → (∀ a y, ‖g a y‖ ≤ s a) → ‖Θ f g‖ ≤ r * ∏ a, s a)
  {f : (n → Af k) → ℂ_[p]} {g : ∀ a : n × J, (F a.2).K → ℂ_[p]} (hf : Continuous f) (hg : ∀ a, Continuous (g a))
include h bound hf hg

variable (P) in
theorem exists_additive : ∃ ν : AdelicDistribution k p n, ∀ (B : Set _) x (m : ℕ) (c : n × J → Af k) (r : n × J → ℕ), m ≠ 0 → (∀ a, r a ≠ 0) →
    (∀ y, y ∈ B ↔ y ∈ box X.connᶜ x m ∧ ∀ a : n × J, ‖(F a.2).j (y a.1) - (F a.2).j (c a)‖ ≤ ‖(r a : (F a.2).K)‖) →
    ν (B.indicator 1) = Θ ((fun y => X.ι (schwartz (P \ X.conn) (idem X.connᶜ • x) m y)) * f) fun a => (F a.2).ball (c a) (r a) * g a := by
  classical
  choose T hT using fun y : n → Af k => exists_partial X.ι (P := P \ X.conn) (Q := X.conn) (fun _ a b => b.2 a) (idem_zeroAt y)
  choose v e j using glue (n := n) h
  obtain ⟨ν, hν⟩ := exists_tensor (Θ ∘ₗ LinearMap.mulRight _ f ∘ₗ LinearMap.pi T)
  refine ⟨ν ∘ₗ LinearMap.mulRight _ (fun y => ∏ a, g a (y.2 a)) ∘ₗ LinearMap.funLeft _ _ (uncurry v), fun B x m c r m0 r0 hB =>
    (congrArg ν (funext fun y => ?_)).trans ((hν ((box X.connᶜ x m).indicator 1) fun a => (F a.2).ball (c a) (r a) * g a).trans ?_)⟩
  · change (B.indicator 1 (v y.1 y.2) : ℂ_[p]) * _ = _
    simp only [Pi.mul_apply, Finset.prod_mul_distrib, ← mul_assoc, Fld.ball, Set.indicator_apply, Pi.one_apply, Fintype.prod_boole,
      ite_zero_mul_ite_zero, mul_one, hB, j, Ad.box_congr (P := X.connᶜ) (e y.1 y.2), Set.mem_setOf_eq]
  change Θ ((fun y => T y _) * f) _ = _
  simp only [hT _ x m m0]
  rw [← sub_eq_zero, ← MultilinearMap.sub_apply, ← map_sub, ← norm_le_zero_iff]
  have ok (a : n × J) := (continuous_and_hasCompactSupport_ball (F a.2) (c a) (r0 a)).imp (·.mul (hg a)) (·.mul_right (f' := g a))
  choose s hs using fun a => (ok a).1.bounded_above_of_compact_support (ok a).2
  refine (bound _ _ ((((continuous_schwartz _ m0).comp' (continuous_const_smul _)).mul hf).sub ((continuous_schwartz _ m0).mul hf)) ok 0 s
    (fun y hy => ?_) hs).trans (zero_mul _).le
  have : idem X.connᶜ • y = y := funext fun i => Ad.ev_ext fun w => by by_cases q : w ∈ X.conn <;> simp [Ad.ev_idem, q, mem_zeroAt.1 hy i w]
  simp [this]

include tame in
theorem small_box (loc : ∀ y y' : n → Af k, (∀ i, ∀ w ∉ P, ev w (y i) = ev w (y' i)) → f y = f y') {B : Set (n → Af k)} (hB : IsCompact B)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ x ∈ B,
    ‖Θ ((fun y => X.ι (schwartz (P \ X.conn) (idem X.connᶜ • x) j.factorial y)) * f) (fun a => (F a.2).ball (x a.1) j.factorial * g a) -
      (f x * ∏ a, g a ((F a.2).j (x a.1))) * Θ (fun y => X.ι (schwartz (P \ X.conn) (idem X.connᶜ • x) j.factorial y))
        fun a => (F a.2).ball (x a.1) j.factorial‖ ≤ ε := by
  classical
  have cg (a) : Continuous fun x : n → Af k => g a ((F a.2).j (x a.1)) := (hg a).comp ((continuous_j _).comp (continuous_apply _))
  obtain ⟨C, C0, hC⟩ := (hB.image (hf.prodMk (continuous_pi cg))).isBounded.exists_pos_norm_le
  simp only [Set.forall_mem_image, norm_prod_le_iff, pi_norm_le_iff_of_nonneg C0.le] at hC
  obtain ⟨δ, d0, d1, de⟩ := ((eventually_le_nhds one_pos).and ((Continuous.tendsto' (f := fun δ => C * δ * ∏ _ : n × J, C) (by fun_prop) 0 0
    (by simp)).eventually_le_const pos)).exists_gt
  have cd := mul_pos C0 d0
  filter_upwards [Katz.eventually_norm_sub_lt_on_box hB hf cd, eventually_all.2 fun a => Katz.eventually_norm_sub_lt_on_box hB (cg a) cd] with j uf ug x hx
  have m0 := j.factorial_ne_zero
  let S (a : n × J) (g : (F a.2).K → ℂ_[p]) (r : ℝ) := (Continuous g ∧ HasCompactSupport g) ∧ ∀ y, ‖g y‖ ≤ r
  have sg (a) (φ : ℂ_[p] → ℂ_[p]) (c : Continuous φ) {r} (r0 : 0 < r) (l : ∀ t, ‖t - g a ((F a.2).j (x a.1))‖ < C * δ → ‖φ t‖ ≤ r) :
      S a ((F a.2).ball (x a.1) j.factorial * fun y => φ (g a y)) r := by
    refine ⟨(continuous_and_hasCompactSupport_ball _ _ m0).imp (·.mul (c.comp (hg a))) (·.mul_right), fun y => ?_⟩
    rw [Pi.mul_apply, Fld.ball, Set.indicator]; split_ifs with m; swap; · simpa using r0.le
    obtain ⟨v, e, q⟩ := glue h x (update (fun a => (F a.2).j (x a.1)) a y)
    have := l _ (ug a x hx v ((box_iff h).2 ⟨(Ad.box_congr fun i w q => e i w q.2).2 (Ad.mem_box_self _ _), fun b _ => by
      rcases eq_or_ne b a with rfl | ne; exacts [by rwa [q, update_self], by simp [q, ne]]⟩))
    rw [q, update_self] at this; simpa
  have sf (φ : ℂ_[p] → ℂ_[p]) (c : Continuous φ) {r} (r0 : 0 < r) (l : ∀ t, ‖t - f x‖ < C * δ → ‖φ t‖ ≤ r)
      (g : ∀ a : n × J, (F a.2).K → ℂ_[p]) (s : n × J → ℝ) (hs : ∀ a, S a (g a) (s a)) :=
    bound _ g ((continuous_schwartz (ι := X.ι) (P := P \ X.conn) (idem X.connᶜ • x) m0).mul (c.comp' hf)) (fun a => (hs a).1) r s (fun y _ => by
      by_cases m : y ∈ box (P \ X.conn)ᶜ (idem X.connᶜ • x) j.factorial; swap; · simpa [Ad.schwartz_zero m] using r0.le
      refine (norm_mul_le_of_le (Witt.norm_le ⟨_, schwartz_witt tame m0 _ _⟩) (l _ ?_)).trans (one_mul r).le
      rw [loc y (idem P • x + idem Pᶜ • y) fun i w q => by simp [Ad.ev_idem, q]]
      refine uf x hx _ (Ad.glue_mem.2 ⟨Ad.mem_box_self _ _, Ad.mem_box.2 fun i w q => ?_⟩)
      simpa [Ad.val_eq, Ad.ev_idem, mt (@tame.le w) q] using Ad.mem_box.1 m i w fun h => q h.1) fun a => (hs a).2
  generalize (fun y => X.ι (schwartz (P \ X.conn) (idem X.connᶜ • x) j.factorial y)) = φ at sf ⊢
  have g0 (a) := sg a _ continuous_const C0 fun _ _ => (hC hx).2 a
  refine (ArtinSoluble.C.Rec.LF.norm_sub_le_max _ _ _).trans ((max_le (multi_sub (Θ (φ * f)) S (sf id continuous_id C0 fun t l => ?_) C0.le C0.le d0.le d1 g0 fun a => ?_) ?_).trans de)
  · rw [← sub_add_cancel t (f x)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (l.le.trans (mul_le_of_le_one_right C0.le d1)) (hC hx).1)
  · rw [← mul_sub]; exact sg a _ (continuous_sub_right _) cd fun _ => le_of_lt
  refine le_of_eq_of_le (congrArg _ ?_) (sf _ (continuous_sub_right _) cd (fun _ => le_of_lt) _ _ g0)
  rw [show (φ * fun y => f y - f x) = φ * f - f x • φ by ext; simp; ring, map_sub, map_smul, MultilinearMap.sub_apply, sub_right_inj, mul_assoc]
  exact congrArg (f x * ·) (((Θ φ).map_smul_univ _ _).symm.trans (congrArg _ (funext₂ fun _ _ => mul_comm _ _)))

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.AdeleSplitting

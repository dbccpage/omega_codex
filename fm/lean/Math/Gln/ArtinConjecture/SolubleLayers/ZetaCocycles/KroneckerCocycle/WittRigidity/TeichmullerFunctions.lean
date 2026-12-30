import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.PerfectRingDescent
noncomputable section
open NumberField Filter Topology Set
namespace ArtinSoluble.Z.K.WittRigidity
open CMTypeData.TowerAvatar
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n]
  {U : Set (n → Af k)} {F G : (n → Af k) → ℂ_[p]} {x t : n → Af k} {ϖ : ℂ_[p]} {r ε : ℝ} {T : ℕ → (n → Af k) → ℂ_[p]}

theorem lim_closed (h : ∀ ε > 0, ∃ G, X.IsLimit U G ∧ ∀ x ∈ U, ‖F x - G x‖ ≤ ε) : X.IsLimit U F := limit_iff.2 fun ε e =>
  let ⟨_, a, b⟩ := h ε e; (limit_iff.1 a ε e).imp fun _ c => ⟨c.1, fun x hx => ntr (b x hx) (c.2 x hx)⟩

variable (X) in
theorem dense_ι (c : ℂ_[p]) (e : 0 < ε) : ∃ a, ‖c - X.ι a‖ ≤ ε := by
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt c e
  obtain ⟨a, rfl⟩ := X.j.surjective y
  exact ⟨a, (dist_eq_norm _ _).ge.trans hy.le⟩

def lims (h : X.IsTube U) : Subalgebra ℂ_[p] ((n → Af k) → ℂ_[p]) where
  carrier := {F | X.IsLimit U F}
  add_mem' := CMTypeData.IsLimit.add
  mul_mem' := CMTypeData.IsLimit.mul
  algebraMap_mem' c := limit_iff.2 fun _ e => let ⟨a, l⟩ := dense_ι X c e; ⟨_, Alg.const h a, fun _ _ => l⟩

def algebraicFunctionRing (h : X.IsTube U) : Subring ((n → Af k) → ℂ_[p]) where
  carrier := {F | Alg X U F}
  add_mem' a b := (a.both b).1
  mul_mem' a b := (a.both b).2
  zero_mem' := by have := Alg.const h 0; rwa [map_zero] at this
  one_mem' := by have := Alg.const h 1; rwa [map_one] at this
  neg_mem' {F} a := show Alg X U (-F) by convert ((Alg.const h (-1)).both a).2; ext; simp

theorem etale_core : U ∩ zeroAt X.conn ⊆ X.core U := fun _ h => ⟨h.1, fun i w hw => h.2 i w hw.1⟩

theorem le_of_etale (h : X.IsTube U) (hF : X.IsLimit U F) (l : ∀ x ∈ U ∩ zeroAt X.conn, ‖F x‖ ≤ r) : ∀ x ∈ U, ‖F x‖ ≤ r :=
  fun x hx => h.norm_le ⟨x, hx⟩ hF inter_subset_left l x hx

theorem le_of_core (h : X.IsTube U) (hF : X.IsLimit U F) (l : ∀ x ∈ X.core U, ‖F x‖ ≤ r) : ∀ x ∈ U, ‖F x‖ ≤ r :=
  le_of_etale h hF fun x hx => l x (etale_core hx)

theorem to_core (h : X.IsLimit U F) : X.IsLimit (X.core U) F := limit_mono h inter_subset_left fun _ _ => rfl

theorem of_core (h : X.IsTube U) (hF : X.IsLimit (X.core U) F) :
    ∃ G, X.IsLimit U G ∧ EqOn F G (X.core U) ∧ ∀ r, (∀ x ∈ X.core U, ‖F x‖ ≤ r) → ∀ x ∈ U, ‖G x‖ ≤ r := by
  obtain ⟨G, hG, e⟩ := h.exists_extension (limit_mono hF etale_core fun _ _ => rfl)
  have e : EqOn F G (X.core U) := fun x hx => add_neg_eq_zero.1 (norm_le_zero_iff.1
    (h.norm_le ⟨x, hx.1⟩ (hF.add (to_core ((lims h).neg_mem hG))) etale_core (fun x hx => by simp [e hx]) x hx))
  exact ⟨G, hG, e, fun r l => le_of_core h hG fun x hx => e hx ▸ l x hx⟩

theorem mem_witt_of {c : ℂ_[p]} (h : ∀ ε > 0, ∃ w ∈ Witt p, ‖c - w‖ ≤ ε) : c ∈ Witt p :=
  witt_closed.closure_subset ((mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε e =>
    (h ε e).imp fun _ h => ⟨h.1, mem_closedBall_iff_norm'.2 h.2⟩)

theorem eq_of_le {a b : ℂ_[p]} (h : ∀ ε > 0, ‖a - b‖ ≤ ε) : a = b := eq_of_forall_dist_le (by simpa only [dist_eq_norm])

theorem Small.sharp (s : Small ϖ) {g : ℕ → ℂ_[p]} (h1 : ∀ r, ‖g r‖ ≤ 1) (h : ∀ r, ‖g (r + 1) ^ p - g r‖ ≤ ‖ϖ‖) :
    ∃ t : ℕ → ℂ_[p], (∀ r, t (r + 1) ^ p = t r) ∧ ∀ r j, ‖t r - g (r + j) ^ p ^ j‖ ≤ ‖ϖ‖ ^ (j + 1) := by
  have ev (r j : ℕ) : ∀ᶠ i in atTop, ‖g (r + i) ^ p ^ i - g (r + j) ^ p ^ j‖ ≤ ‖ϖ‖ ^ (j + 1) := by
    refine eventually_atTop.2 ⟨j, Nat.le_induction (by simp) fun i l ih => ntr ?_ ih⟩
    rw [pow_succ' p, pow_mul]
    exact (s.pow (h (r + i)) (h1 _) i).trans (pow_le_pow_of_le_one s.pos.le s.lt.le (by omega))
  have ex (r : ℕ) : ∃ t, Tendsto (fun i => g (r + i) ^ p ^ i) atTop (𝓝 t) := ⟨_, converges fun ε e =>
    let ⟨j, l⟩ := (s.tendsto.eventually_le_const e).exists; ⟨_, (ev r j).mono fun _ h => h.trans l⟩⟩
  choose t ht using ex
  refine ⟨t, fun r => tendsto_nhds_unique ((ht _).pow p) (((ht r).comp (tendsto_add_atTop_nat 1)).congr fun i => ?_),
    fun r j => le_of_tendsto ((ht r).sub_const _).norm (ev r j)⟩
  rw [← pow_mul, add_right_comm]; rfl

variable (X U T) in
structure Teich : Prop where
  pow : ∀ x r, T (r + 1) x ^ p = T r x
  approx : ∀ r, ∀ ε > 0, ∃ ϖ G, ‖ϖ‖ ≤ ε ∧ HasWittExpansion X U ϖ G ∧ Alg X U G ∧ ∀ x ∈ U, ‖T r x - G x‖ ≤ ε

theorem Teich.lim (h : Teich X U T) (r) : X.IsLimit U (T r) :=
  limit_iff.2 fun ε e => let ⟨_, G, _, _, h⟩ := h.approx r ε e; ⟨G, h⟩

theorem Teich.four (h : Teich X U T) (r) (hx : x ∈ U ∩ zeroAt X.conn) (ht : t ∈ zeroAt (X.connᶜ ∪ X.mixed)) (hU : X.IsTube U)
    (e : 0 < ε) : ∃ a ∈ Four ℤ (Witt p), ∀ j : ℕ, ‖T r (x + j • t) - a j‖ ≤ ε := by
  have M : Mult X (zmultiplesHom _ t) := by
    refine ⟨fun j i w hw => show j • t i w = 0 by rw [ht i w hw, zsmul_zero], fun m => ?_⟩
    obtain ⟨j, j0, z⟩ := (rep_pt X (pr X m t)).tor
    simp only [zmultiplesHom_apply, map_zsmul]
    exact (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨j, Nat.pos_of_ne_zero j0, ((rep_pt X _).nsmul j).unique (rep_zero.2 z)⟩).finite_zmultiples
  obtain ⟨ϖ, G, l, w, -, c⟩ := h.approx r ε e
  obtain ⟨a, ha, d⟩ := (w x hx _ _ M).near
  refine ⟨a, ha, fun j => ?_⟩
  rw [← natCast_zsmul]
  exact ntr (c _ (hU.add_mem hx.1 fun i w hw => M.mem j i w (.inl hw))) ((d j).trans l)

theorem Teich.sec (h : Teich X U T) (hU : X.IsTube U) (r) : T r ∈ X.sec (Witt p) U :=
  ⟨to_core (h.lim r), fun x hx => mem_witt_of fun ε e =>
    let ⟨a, ha, l⟩ := h.four r hx (t := 0) (fun _ _ _ => rfl) hU e; ⟨_, four_zero ha, by simpa using l 0⟩⟩

theorem Teich.le (h : Teich X U T) (hU : X.IsTube U) (r) : ∀ x ∈ U, ‖T r x‖ ≤ 1 :=
  le_of_etale hU (h.lim r) fun x hx => witt_le ((h.sec hU r).2 x hx)

theorem step (hU : X.IsTube U) : ∃ ϖ : ℂ_[p], Small ϖ ∧ ∀ F, ∀ r > 0, X.IsLimit U F → (∀ x ∈ U, ‖F x‖ ≤ r) →
    ∃ (m : ℕ) (c : Fin m → ℂ_[p]) (G : Fin m → _ → ℂ_[p]), (∀ i, ‖c i‖ ≤ r) ∧ (∀ x ∈ U, ‖F x - ∑ i, c i * G i x‖ ≤ r * ‖ϖ‖) ∧
      (∀ d : Fin m → ℂ, (∀ i, Per p (d i)) → ∃ T, Teich X U T ∧ ∀ x ∈ U, ‖∑ i, X.ι (d i) * G i x - T 0 x‖ ≤ ‖ϖ‖) ∧
      ∀ i, ∃ T, Teich X U T ∧ ∀ x ∈ U, ‖G i x - T 0 x‖ ≤ ‖ϖ‖ := by
  obtain ⟨ϖ, s, R, hR, sp⟩ := descent hU
  choose! alg wg le rt mem e using hR
  have key (G) (hG : G ∈ R) : ∃ T, Teich X U T ∧ ∀ x ∈ U, ‖G x - T 0 x‖ ≤ ‖ϖ‖ := by
    have m (r : ℕ) : rt^[r] G ∈ R := MapsTo.iterate mem r hG
    have ex (x) : ∃ t : ℕ → ℂ_[p], (∀ r, t (r + 1) ^ p = t r) ∧ (x ∈ U → ∀ r j, ‖t r - rt^[r + j] G x ^ p ^ j‖ ≤ ‖ϖ‖ ^ (j + 1)) := by
      by_cases hx : x ∈ U
      · exact (s.sharp (g := fun r => rt^[r] G x) (fun r => le _ (m r) x hx) fun r => by
          rw [Function.iterate_succ_apply']; exact e _ (m r) x hx).imp fun _ h => ⟨h.1, fun _ => h.2⟩
      · exact ⟨1, by simp [hx]⟩
    choose t t1 t2 using ex
    refine ⟨fun r x => t x r, ⟨t1, fun r ε e => ?_⟩, fun x hx => by simpa using norm_sub_le_symm₂ (t2 x hx 0 0)⟩
    obtain ⟨j, l⟩ := (s.tendsto.eventually_le_const e).exists
    exact ⟨ϖ ^ (j + 1), rt^[r + j] G ^ p ^ j, by simpa, fun x hx A _ h M => (wg _ (m _) x hx A h M).pow s j,
      (algebraicFunctionRing hU).pow_mem (alg _ (m _)) _, fun x hx => (t2 x hx r j).trans l⟩
  refine ⟨ϖ, s, fun F r r0 hF l => ?_⟩
  obtain ⟨F', hF', a⟩ := limit_iff.1 hF _ (mul_pos r0 s.pos)
  obtain ⟨m, c, G, hc, hG, b⟩ := sp F' r hF' fun x hx => nle ((norm_sub_le_symm₂ (a x hx)).trans (mul_le_of_le_one_right r0.le s.lt.le)) (l x hx)
  refine ⟨m, c, G, hc, fun x hx => ntr (a x hx) (b x hx), fun d hd => key _ (hG d hd), fun i => key _ ?_⟩
  simpa using hG (fun j => if j = i then 1 else 0) fun j => ⟨0, by simp [hp.out.ne_zero]⟩

theorem ev_le (h : r < 1) : ∀ᶠ ε in 𝓝[<] (1 : ℝ), r ≤ ε ∧ ε < 1 := Ico_mem_nhdsLT h

theorem teich (hU : X.IsTube U) (hF : X.IsLimit U F) (l : ∀ x ∈ U, ‖F x‖ ≤ 1) :
    ∃ T, Teich X U T ∧ ∃ ε < 1, ∀ x ∈ U, ‖F x - T 0 x‖ ≤ ε := by
  obtain ⟨ϖ, s, h⟩ := step hU
  obtain ⟨m, c, G, hc, a, b, g⟩ := h F 1 one_pos hF l
  choose d hd lt using fun i => exists_per' X (hc i)
  obtain ⟨T, hT, b⟩ := b d hd
  obtain ⟨ε, ⟨e1, e2⟩, e3⟩ := ((ev_le s.lt).and (eventually_all.2 fun i => ev_le (lt i))).exists
  refine ⟨T, hT, ε, e2, fun x hx => ntr ((a x hx).trans (by simpa)) (ntr ?_ ((b x hx).trans e1))⟩
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  exact padicComplex_norm_sum_le₂ (s.pos.le.trans e1) fun i => let ⟨T, hT, g⟩ := g i; nmul (e3 i).1 (nle ((g x hx).trans s.lt.le) (hT.le hU 0 x hx))

theorem span (hU : X.IsTube U) (hF : X.IsLimit U F) (l : ∀ x ∈ U, ‖F x‖ ≤ r) (e : 0 < ε) :
    ∃ (m : ℕ) (c : Fin m → ℂ_[p]) (T : Fin m → _), (∀ i, ‖c i‖ ≤ r ∧ Teich X U (T i)) ∧ ∀ x ∈ U, ‖F x - ∑ i, c i * T i 0 x‖ ≤ ε := by
  obtain r0 | r0 := le_or_gt r 0
  · exact ⟨0, 0, 0, by simp, fun x hx => by simpa using (l x hx).trans (r0.trans e.le)⟩
  obtain ⟨ϖ, s, h⟩ := step hU
  obtain ⟨j, hj⟩ : ∃ j : ℕ, r * ‖ϖ‖ ^ j ≤ ε := (exists_pow_lt_of_lt_one (div_pos e r0) s.lt).imp fun _ h => (le_div_iff₀' r0).1 h.le
  clear e
  induction j generalizing ε with
  | zero => exact ⟨0, 0, 0, by simp, fun x hx => by simpa using (l x hx).trans (by simpa using hj)⟩
  | succ j ih =>
    obtain ⟨m, c, T, hT, a⟩ := ih le_rfl
    obtain ⟨m', c', G, hc, b, -, g⟩ := h (F - ∑ i, c i • T i 0) _ (mul_pos r0 (pow_pos s.pos j))
      ((lims hU).sub_mem hF (sum_mem fun i _ => (lims hU).smul_mem ((hT i).2.lim 0) _)) (by simpa using a)
    choose T' hT' g using g
    rw [pow_succ, ← mul_assoc] at hj
    refine ⟨m + m', Fin.append c c', Fin.append T T', Fin.addCases (by simpa using hT) fun i => ?_, fun x hx => le_trans ?_ hj⟩
    swap
    · simpa [hT' i] using (hc i).trans (mul_le_of_le_one_right r0.le (pow_le_one₀ s.pos.le s.lt.le))
    refine norm_le_of_eq_of_le (padicComplex_norm_add_le₄ (b x hx) (padicComplex_norm_sum_le₂ (s := .univ) (by positivity) fun i => norm_mul_le_of_le (hc i) (g i x hx))) ?_
    simp [Fin.sum_univ_add, mul_sub, sub_add_eq_sub_sub]

theorem sum_eq_one (h : X.IsTube U) {R : Subring ℂ_[p]} (hR : R = Witt p ∨ R = ⊤) {d : ℕ} {a : Fin d → (n → Af k) → ℂ_[p]}
    (ha : ∀ i, a i ∈ X.sec R U) (h1 : ∀ x ∈ X.core U, (∀ i, ‖a i x‖ ≤ 1) ∧ ∃ i, ‖a i x‖ = 1) :
    ∃ t : Fin d → (n → Af k) → ℂ_[p], (∀ i, t i ∈ X.sec R U) ∧ ∀ x ∈ X.core U, (∀ i, ‖t i x‖ ≤ 1) ∧ ∑ i, t i x * a i x = 1 := by
  obtain ⟨wR, cR⟩ : Witt p ≤ R ∧ IsClosed (R : Set ℂ_[p]) := by
    obtain rfl | rfl := hR; exacts [⟨le_rfl, witt_closed⟩, ⟨le_top, isClosed_univ⟩]
  have s := small_p p
  choose b hb ab b1 using fun i => of_core h (ha i).1
  choose c hc bc using fun i => limit_iff.1 (hb i) _ s.pos
  have c1 (i x hx) := nle ((norm_sub_le_symm₂ (bc i x hx)).trans s.lt.le) (b1 i 1 (fun x hx => (h1 x hx).1 i) x hx)
  obtain ⟨t, ht, one⟩ := partition h hc c1 fun x hx => by
    obtain ⟨y, hy, e⟩ := exists_etale (X := X) x
    have hy := etale_core ⟨(e U h).1 hx, hy⟩
    exact (h1 y hy).2.imp fun i u =>
      ((e _ (unit_tube h (hc i) (c1 i))).2 ⟨hy.1, norm_eq_one_of_norm_sub_lt_one ((bc i y hy.1).trans_lt s.lt) (ab i hy ▸ u)⟩).2
  choose T hT δ lt tT using fun i => teich h (ht i).1.limit (ht i).2
  obtain ⟨ε, ⟨e1, e2⟩, e3⟩ := ((ev_le s.lt).and (eventually_all.2 fun i => ev_le (lt i))).exists
  obtain ⟨y, hy, ey⟩ : ∃ y ∈ lims h, ∀ x, y x = 1 - ∑ i, T i 0 x * b i x :=
    ⟨1 - ∑ i, T i 0 * b i, sub_mem (one_mem _) (sum_mem fun i _ => ((hT i).lim 0).mul (hb i)), by simp⟩
  have ly (x) (hx : x ∈ U) : ‖y x‖ ≤ ε := by
    rw [ey]; refine ntr ((one x hx).trans e1) ?_
    rw [← Finset.sum_sub_distrib]; refine padicComplex_norm_sum_le₂ (s.pos.le.trans e1) fun i => ?_
    refine norm_le_of_eq_of_le (padicComplex_norm_sub_le₂ (nmul ((tT i x hx).trans (e3 i).1) (c1 i x hx)) (nmul ((bc i x hx).trans e1) ((hT i).le h 0 x hx))) ?_; ring
  have u (x) (hx : x ∈ U) : ‖1 - y x‖ = 1 := norm_eq_one_of_norm_sub_lt_one (by simpa using (ly x hx).trans_lt e2) norm_one
  have ne (x hx) := norm_ne_zero_iff.1 ((u x hx).trans_ne one_ne_zero)
  have inv : X.IsLimit U fun x => (1 - y x)⁻¹ := lim_closed fun η e => by
    obtain ⟨j, l⟩ := exists_pow_lt_of_lt_one e e2
    refine ⟨∑ i ∈ .range j, y ^ i, (lims h).sum_mem fun i _ => pow_mem hy i, fun x hx => ?_⟩
    simp only [Finset.sum_apply, Pi.pow_apply]
    rw [← mul_one ‖_‖, ← u x hx, ← norm_mul, sub_mul, geom_sum_mul_neg, inv_mul_cancel₀ (ne x hx), sub_sub_cancel, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (ly x hx) j).trans l.le
  refine ⟨fun i x => (1 - y x)⁻¹ * T i 0 x, fun i => ⟨to_core (inv.mul ((hT i).lim 0)), fun x hx =>
    mul_mem ?_ (wR (((hT i).sec h 0).2 x hx))⟩, fun x hx => ⟨fun i => nmul (by simp [u x hx.1]) ((hT i).le h 0 x hx.1), ?_⟩⟩
  · rw [← tsum_geometric_of_norm_lt_one ((ly x hx.1).trans_lt e2), ey]
    exact tsum_mem cR (pow_mem (sub_mem (one_mem _) (sum_mem fun i _ =>
      mul_mem (wR (((hT i).sec h 0).2 x hx)) (ab i (etale_core hx) ▸ (ha i).2 x hx))))
  · simpa only [mul_assoc, ← Finset.mul_sum, ey, sub_sub_cancel, fun i => ab i hx] using inv_mul_cancel₀ (ne x hx.1)

variable (k) in
theorem exists_cyc (s : ℂ_[p] ≃+* ℂ_[p]) : ∃ (u : (Af k)ˣ) (l : Filter ℕ), l.NeBot ∧ Tendsto (fun e : ℕ => (e : Af k)) l (𝓝 u) ∧
    ∀ ζ, IsOfFinOrder ζ → ∀ᶠ e in l, s ζ = ζ ^ e := by
  have ex (j : ℕ) : ∃ (e : ℕ) (a b : ℤ), a * e + b * j.factorial = 1 ∧ ∀ ζ : ℂ_[p], ζ ^ j.factorial = 1 → s ζ = ζ ^ e := by
    have : NeZero j.factorial := ⟨j.factorial_ne_zero⟩
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] j.factorial
    obtain ⟨e, -, c, h⟩ := hz.isPrimitiveRoot_iff.1 (hz.map_of_injective s.injective)
    obtain ⟨a, b, c⟩ := c.isCoprime
    refine ⟨e, a, b, c, fun ζ hζ => ?_⟩
    obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hζ
    rw [map_pow, ← h, pow_right_comm]
  choose e a b one he using ex
  have bx {m : ℕ} {c : ℤ} (h : (m : ℤ) ∣ c) : (fun _ : Unit => (c : Af k)) ∈ box univ 0 (m : k) := fun _ w _ => by
    obtain ⟨d, rfl⟩ := h
    show Valued.v (((m * d : ℤ) : Af k) w - 0) ≤ _
    rw [sub_zero, ← map_intCast (algebraMap k (Af k)), val_alg, Int.cast_mul, map_mul, Int.cast_natCast]
    exact mul_le_of_le_one_right' (by simpa using w.valuation_le_one (K := k) (d : 𝓞 k))
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have cv (c : ℕ → ℤ) : ∃ u, Tendsto (fun j => (c j : Af k)) l (𝓝 u) := by
    obtain ⟨u, -, h⟩ := (isCompact_box (0 : Unit → Af k) (1 : ℕ)).ultrafilter_le_nhds' (l.map fun j _ => (c j : Af k))
      (univ_mem' (f := l.1) fun j => bx (one_dvd (c j)))
    exact ⟨u (), ((continuous_apply ()).tendsto u).comp h⟩
  have dv {m : ℕ} (h : m ≠ 0) : ∀ᶠ j : ℕ in l, m ∣ j.factorial := hl ((eventually_ge_atTop m).mono fun _ => Nat.dvd_factorial (Nat.pos_of_ne_zero h))
  obtain ⟨u, hu⟩ := cv fun j => e j
  obtain ⟨v, hv⟩ := cv a
  have z : Tendsto (fun j (_ : Unit) => ((b j * j.factorial : ℤ) : Af k)) l (𝓝 0) :=
    (hasBasis_box 0).tendsto_right_iff.2 fun m h => (dv h).mono fun j h => bx ((Int.natCast_dvd_natCast.2 h).mul_left _)
  have := (hv.mul hu).add (tendsto_pi_nhds.1 z ())
  simp only [← Int.cast_mul, ← Int.cast_add, one] at this
  have t2 : T2Space (Af k) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  exact ⟨.mkOfMulEqOne u v (by simpa [mul_comm] using tendsto_nhds_unique this tendsto_const_nhds), l.1.map e, inferInstance,
    tendsto_map'_iff.2 (hu.congr fun _ => Int.cast_natCast _),
    fun ζ h => eventually_map.2 ((dv h.orderOf_pos.ne').mono fun j d => he j ζ (orderOf_dvd_iff_pow_eq_one.1 d))⟩

theorem smul_zeroAt {S} (h : t ∈ zeroAt S) (u : Af k) : u • t ∈ zeroAt S := fun i w hw =>
  show u w * t i w = 0 by rw [h i w hw, mul_zero]

variable {s : ℂ_[p] ≃+* ℂ_[p]} (hs : ∀ x, ‖s x‖ = ‖x‖) {a b : ℕ} (hd : ∀ x, ‖x‖ ≤ 1 → ‖s x ^ p ^ b - x ^ p ^ a‖ < 1)
include hs hd

theorem four_conj {φ} (h : φ ∈ Four ℤ (Witt p)) {l : Filter ℕ} (hl : ∀ ζ, IsOfFinOrder ζ → ∀ᶠ e in l, s ζ = ζ ^ e) :
    (∀ t, ‖φ t‖ ≤ 1) ∧ ∀ᶠ e : ℕ in l, ‖s (φ (p ^ a : ℕ)) ^ p ^ b - φ (e * p ^ b : ℕ) ^ p ^ a‖ ≤ ‖(p : ℂ_[p])‖ := by
  refine four_ind h (fun c hc χ h => ⟨fun t => nmul (witt_le hc) (h t).norm_eq_one.le, ?_⟩)
    fun φ ψ ⟨f1, f2⟩ ⟨g1, g2⟩ => ⟨fun t => padicComplex_norm_add_le₄ (f1 t) (g1 t), ?_⟩
  · have q (j : ℕ) : χ j = χ 1 ^ j := by rw [← χ.map_nsmul_eq_pow, nsmul_one]
    filter_upwards [hl _ (h 1)] with e he
    refine norm_le_of_eq_of_le (nmul (witt_le_p (sub_mem (pow_mem (witt_map s hs hc) _) (pow_mem hc _)) (hd c (witt_le hc)))
      (npow (h 1).norm_eq_one.le (e * p ^ a * p ^ b))) ?_
    simp only [Pi.smul_apply, smul_eq_mul, q, map_mul, map_pow, he]; ring
  · filter_upwards [f2, g2] with e f2 g2
    rw [Pi.add_apply, map_add]
    refine ntr (frob_add ((hs _).trans_le (f1 _)) ((hs _).trans_le (g1 _)) b) (ntr ?_ (norm_sub_le_symm₂ (frob_add (f1 _) (g1 _) a)))
    rw [add_sub_add_comm]; exact padicComplex_norm_add_le₄ f2 g2

variable (X) in
theorem conj : ∃ c : (Af k)ˣ, ∀ {n : Type} [Fintype n] {U : Set (n → Af k)} {F}, X.IsTube U → X.IsLimit U F → ∃ F', X.IsLimit U F' ∧
    ∀ x ∈ U ∩ zeroAt X.conn, F' x = s (F x) ∧ ∀ t ∈ zeroAt (X.connᶜ ∪ X.mixed), F' (x + c.1 • t) = s (F (x + t)) := by
  obtain ⟨u, l, _, hu, hl⟩ := exists_cyc k s
  have un (a : ℕ) : IsUnit ((p ^ a : ℕ) : Af k) := by
    rw [← map_natCast (algebraMap k (Af k))]; exact (NeZero.ne ((p ^ a : ℕ) : k)).isUnit.map _
  obtain ⟨A, hA⟩ := un a
  obtain ⟨B, hB⟩ := un b
  refine ⟨u * B * A⁻¹, @fun n _ U F h hF => ?_⟩
  have sp := small_p p
  have mem {x t} (hx : x ∈ U ∩ zeroAt X.conn) (ht : t ∈ zeroAt (X.connᶜ ∪ X.mixed)) : x + t ∈ U := h.add_mem hx.1 fun i w hw => ht i w (.inl hw)
  have key {T x t} (hT : Teich X U T) (hx : x ∈ U ∩ zeroAt X.conn) (ht : t ∈ zeroAt (X.connᶜ ∪ X.mixed)) :
      s (T 0 (x + A.1 • t)) = T b (x + (u.1 * B) • t) ^ p ^ a := by
    have m (c : Af k) := mem hx (smul_zeroAt ht c)
    have one (r) : ‖s (T r (x + A.1 • t)) ^ p ^ b - T r (x + (u.1 * B) • t) ^ p ^ a‖ ≤ ‖(p : ℂ_[p])‖ := by
      obtain ⟨φ, hφ, c⟩ := hT.four r hx ht h sp.pos
      obtain ⟨le, ev⟩ := four_conj hs hd hφ hl
      have ct := (hT.lim r).continuousOn.comp_continuous (f := fun c : Af k => x + (c * B) • t)
        (continuous_const.add ((continuous_mul_const B.1).smul continuous_const)) fun c => m (c * B)
      refine le_of_tendsto ((((ct.tendsto _).comp hu).pow _).const_sub _).norm (ev.mono fun e he => ?_)
      simp only [Function.comp, hA, hB, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul]
      have le' (j) := nle ((c j).trans sp.lt.le) (le _)
      exact ntr ((C.Rec.LF.norm_pow_sub_le ((hs _).trans_le (le' _)) ((hs _).trans_le (le _)) _).trans (by rw [← map_sub, hs]; exact c _))
        (ntr he (norm_sub_le_symm₂ ((C.Rec.LF.norm_pow_sub_le (le' _) (le _) _).trans (c _))))
    have it (y) (r j : ℕ) : T (r + j) y ^ p ^ j = T r y := by
      induction j with
      | zero => simp
      | succ j ih => rwa [pow_succ', pow_mul, ← add_assoc, hT.pow]
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' sp.tendsto fun j => ?_))
    have := sp.pow (one (0 + b + j)) (npow (hT.le h _ _ (m _)) _) j
    rwa [pow_right_comm _ (p ^ a), it, pow_right_comm, ← map_pow, it, ← map_pow, it, zero_add] at this
  obtain ⟨r, hr⟩ := hF.bounded
  have ap (ε) (e : 0 < ε) : ∃ G, X.IsLimit U G ∧ ∀ x ∈ U ∩ zeroAt X.conn, ∀ t ∈ zeroAt (X.connᶜ ∪ X.mixed),
      ‖s (F (x + t)) - G (x + (u * B * A⁻¹).1 • t)‖ ≤ ε := by
    obtain ⟨m, c, T, hT, l⟩ := span h hF hr e
    refine ⟨∑ i, s (c i) • T i b ^ p ^ a, (lims h).sum_mem fun i _ => (lims h).smul_mem ((lims h).pow_mem ((hT i).2.lim b) _) _, fun x hx t ht => ?_⟩
    have q (i) := key (hT i).2 hx (smul_zeroAt ht A⁻¹.1)
    simp only [smul_smul, Units.mul_inv, one_smul] at q
    simpa [q] using (hs _).trans_le (l _ (mem hx ht))
  obtain ⟨F', hF', e⟩ := h.exists_extension (F := fun x => s (F x)) (lim_closed fun ε e =>
    (ap ε e).imp fun G hG => ⟨limit_mono hG.1 inter_subset_left fun _ _ => rfl, fun x hx => by simpa using hG.2 x hx 0 fun _ _ _ => rfl⟩)
  refine ⟨F', hF', fun x hx => ⟨(e hx).symm, fun t ht => eq_of_le fun ε e0 => ?_⟩⟩
  obtain ⟨G, hG, l⟩ := ap ε e0
  exact ntr (le_of_etale h ((lims h).sub_mem hF' hG) (fun x hx => by simpa [← e hx] using l x hx 0 fun _ _ _ => rfl) _
    (mem hx (smul_zeroAt ht _))) (norm_sub_le_symm₂ (l x hx t ht))

end ArtinSoluble.Z.K.WittRigidity

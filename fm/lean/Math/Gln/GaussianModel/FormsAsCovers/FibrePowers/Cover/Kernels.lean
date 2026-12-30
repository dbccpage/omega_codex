import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.RepresentationProfiles
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.RegularTwists

noncomputable section
namespace FormsAsCovers.Powers.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules LanglandsGroupTheory.Profiles MeasureTheory Filter Topology Set
open LanglandsGroupTheory (IsBump)
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {ρ : Zeros.URep Z} {ψ α : Z → ℝ} {A δ : ℝ}

theorem exists_thin {S : Set Z} {e k : ℕ} (o : IsOpen S) (real : ∀ t z, Z.real t * z ∈ S ↔ z ∈ S) (k0 : 0 < k)
    (ball : ((k : ℝ)⁻¹ / 4) ^ e ≤ (Zeros.haar Z).real {g | g.1 ∈ S}) :
    ∃ α : Z → ℝ, IsProfile α ∧ (4 * k) ^ (e + 2) * mass α = 1 ∧ (∀ z, α z ≤ (k : ℝ)⁻¹) ∧ ∀ z, α z ≠ 0 → Z.pos z ∈ Ioo 0 (k : ℝ)⁻¹ ∧ z ∈ S := by
  have p : (0 : ℝ) < (k : ℝ)⁻¹ := by positivity
  generalize hv : (Zeros.haar Z).real {g | g.1 ∈ S} = v at ball
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) ball
  set c : ℝ := k / ((4 * k) ^ (e + 2) * v) with hc
  have c0 : 0 ≤ c := by positivity
  have low : c ≤ (k : ℝ)⁻¹ := by
    have : (4 * k : ℝ) ^ e * ((k : ℝ)⁻¹ / 4) ^ e = 1 := by rw [← mul_pow]; field_simp; simp
    grw [hc, ← ball, pow_add, mul_right_comm, this]; field_simp; norm_num
  let α (z : Z) : ℝ := (Ioo 0 (k : ℝ)⁻¹).indicator (fun _ => c) (Z.pos z) * S.indicator 1 z
  have m : (4 * k) ^ (e + 2) * mass α = 1 := by
    have : ∫ g : Z.ker, S.indicator (1 : Z → ℝ) g ∂Zeros.haar Z = v :=
      hv ▸ integral_indicator_one (s := {g : Z.ker | g.1 ∈ S}) (o.preimage continuous_subtype_val).measurableSet
    rw [mass, Zeros.integral_pos_mul _ fun t z => by by_cases m : z ∈ S <;> simp [m, real], this, integral_indicator_const _ measurableSet_Ioo]
    simp only [Real.volume_real_Ioo, sub_zero, max_eq_left p.le, smul_eq_mul, hc]; field_simp
  refine ⟨α, ⟨fun z => ?_, .of_integral_ne_zero (right_ne_zero_of_mul_eq_one m), ?_⟩, m, fun z => ?_, fun z h =>
    ⟨mem_of_indicator_ne_zero (left_ne_zero_of_mul h), mem_of_indicator_ne_zero (s := S) (right_ne_zero_of_mul h)⟩⟩
  · simp only [α, indicator]; split_ifs <;> simp [c0]
  · exact .of_support_subset_isCompact (Z.isCompact_preimage_pos (isCompact_Icc (a := 0) (b := (k : ℝ)⁻¹))) fun z (h : _ * _ ≠ (0 : ℝ)) =>
      Ioo_subset_Icc_self (mem_of_indicator_ne_zero (left_ne_zero_of_mul h))
  · simp only [α, indicator]; split_ifs <;> simp [low]

theorem inf_cells (F : Factor C) (a : IsProfile α) (s : ∀ σ, α σ ≠ 0 → Z.pos σ ∈ Ioo 0 1) {z : ℕ → Z} (pos : ∀ j, Z.pos (z j) = j) (n : ℕ) :
    F.width * rk ((Finset.range n).inf fun j => C.tr (z j) (F.K α)) = max (F.width - n * mass α) 0 := by
  obtain ⟨φ, p, m, -, e⟩ : ∃ φ, IsProfile φ ∧ mass φ = n * mass α ∧ (∀ σ, φ σ ≠ 0 → Z.pos σ < n) ∧
      ((Finset.range n).inf fun j => C.tr (z j) (F.K α)) = F.K φ := by
    induction n with
    | zero => exact ⟨0, .zero, by simp, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨φ, p, m, l, e⟩ := ih
      have t σ (h : Z.shift (z n) α σ ≠ 0) : n < Z.pos σ ∧ Z.pos σ < n + 1 := by
        have := s _ h; rw [Z.pos_mul, Z.pos_inv, pos] at this; constructor <;> linarith [this.1, this.2]
      have sum : Z.shift (z n) α ⊔ φ = Z.shift (z n) α + φ := funext fun σ => by
        by_cases h : φ σ = 0
        · simp [h, (a.shift (z n)).nonneg σ]
        · have : Z.shift (z n) α σ = 0 := not_not.1 fun k => (t σ k).1.not_gt (l σ h)
          simp only [Pi.sup_apply, Pi.add_apply, this, zero_add, p.nonneg σ, sup_of_le_right]
      refine ⟨_, (a.shift (z n)).add p, by rw [mass_add (a.shift _) p, mass_shift, m]; push_cast; ring, fun σ h => ?_,
        by rw [Finset.range_add_one, Finset.inf_insert, e, F.tr_K a, ← F.K_sup (a.shift _) p, sum]⟩
      push_cast
      by_cases k : φ σ = 0
      · exact (t σ (by rwa [Pi.add_apply, k, add_zero] at h)).2
      · linarith [l σ k]
  rw [e, F.rk_K p, m]

variable [C.Wide]

theorem sections_follow (binomial : ∀ {a b}, 0 ≤ a → 0 ≤ b → C.box (a + b) a b = 0) (g : IsLetter ρ A ψ) (fin : C.Fin ψ) (G : Factor C) (wide : 1 ≤ G.width) :
    ∃ c ≥ 0, ∀ (F : Factor C) α δ, Disjoint G.sites F.sites → IsProfile α → (∀ z, α z ≤ δ) → (∀ z, α z ≠ 0 → Z.pos z ∈ Ioo 0 δ ∧ far ρ z ≤ δ) → ∀ u,
      exc (F.Γ (C.tr u (G.K ψ))) (C.tr u (G.K ψ) ⊔ F.K α) ≤ c * (1 + (Z.exp u)⁻¹) * δ * (1 - rk (F.K α)) := by
  have p := fin.isOpen.profile
  have A0 := g.nonneg
  refine ⟨(2 * A + 1) * volume.real (tsupport ψ), by positivity, fun F α δ d a low thin u => ?_⟩
  have δ0 := (a.nonneg 1).trans (low 1)
  have u0 := Z.exp_pos u
  set η := (2 * A + (Z.exp u)⁻¹) * δ with hη
  have η0 : 0 ≤ η := by positivity
  let χ (z : Z) := max (ψ z - η) 0
  have le : χ ≤ ψ := fun z => max_le (sub_le_self _ η0) (p.nonneg z)
  have q : IsProfile χ := .of_continuous ((g.bump.continuous.sub continuous_const).max continuous_const)
    (p.compact.comp_left (g := fun x => max (x - η) 0) (by simpa)) fun _ => le_max_right ..
  have fits : Fits C.box (Z.shift u ψ) (Z.shift u χ) α := fun σ ϑ => by
    by_cases h : α ϑ = 0
    · rw [h, mul_zero]; exact C.box_zero_right ..
    obtain k | k := le_total (ψ (σ * ϑ * u⁻¹) - η) 0
    · rw [show Z.shift u χ (σ * ϑ) = 0 from max_eq_right k]; exact C.box_zero_left ..
    obtain ⟨⟨t0, t⟩, small⟩ := thin ϑ h
    have lip := g.lipschitz σ ϑ u⁻¹
    grw [abs_of_pos t0, t.le, small] at lip
    have gain : 0 < (Z.exp u)⁻¹ * δ := mul_pos (inv_pos.2 u0) (t0.trans t)
    have late : Z.exp u ≤ Z.exp σ := Real.exp_le_exp.2 (by
      have := g.pos (z := σ * u⁻¹) (ne_of_gt (by linarith)); rw [Z.pos_mul, Z.pos_inv] at this; linarith)
    have b0 : 0 ≤ (Z.exp σ)⁻¹ * α ϑ := mul_nonneg (inv_pos.2 (Z.exp_pos σ)).le (a.nonneg ϑ)
    have b : (Z.exp σ)⁻¹ * α ϑ ≤ (Z.exp u)⁻¹ * δ := mul_le_mul (inv_anti₀ u0 late) (low ϑ) (a.nonneg ϑ) (by positivity)
    rw [show Z.shift u χ (σ * ϑ) = _ from max_eq_left k]
    exact le_antisymm ((C.isEven.anti (add_nonneg k b0) k b0 (by show _ ≤ ψ (σ * u⁻¹); linarith)).trans_eq (binomial k b0)) (C.isEven.nonneg (p.nonneg _) k b0)
  have box := Factor.triangle (F := G) (G := F) d (fin.shift u).1.isOpen (q.shift u) a fits .zero .zero
  simp only [Factor.K_zero, inf_top_eq, zero_add] at box
  have near : exc (G.K (Z.shift u χ)) (G.K (Z.shift u ψ)) ≤ η * volume.real (tsupport ψ) := by
    refine (le_mul_of_one_le_left (by simp) wide).trans ((G.width_mul_excess_kernel_le (q.shift u) (p.shift u)).trans ?_)
    rw [sup_eq_right.2 (show Z.shift u χ ≤ Z.shift u ψ from fun _ => le _), mass_shift, mass_shift, mass, mass, ← integral_sub p.integrable q.integrable,
      mul_comm, ← smul_eq_mul, ← integral_indicator_const _ (isClosed_tsupport ψ).measurableSet]
    refine integral_mono (p.integrable.sub q.integrable) ((integrableOn_const p.compact.isCompact.measure_ne_top).integrable_indicator (isClosed_tsupport ψ).measurableSet) fun z => ?_
    by_cases m : z ∈ tsupport ψ
    · simp only [indicator_of_mem m]; linarith [show ψ z - η ≤ χ z from le_max_left ..]
    · simp [m, image_eq_zero_of_notMem_tsupport m, q.nonneg z]
  have i φ : Indep (G.K φ) (F.K α) := On.indep (G.on_K _) (F.on_K _) d
  have sub := G.K_anti (q.shift u) (p.shift u) fun _ => le _
  have one := sub_nonneg.2 (rk_le_one (F.K α))
  rw [G.tr_K p]
  calc _ ≤ exc (G.K (Z.shift u χ) ⊔ F.K α) (G.K (Z.shift u ψ) ⊔ F.K α) := by grw [box]
    _ = exc (G.K (Z.shift u χ)) (G.K (Z.shift u ψ)) * (1 - rk (F.K α)) := by
      rw [exc, exc, sup_eq_left.2 (sup_le_sup_right sub _), sup_eq_left.2 sub, (i _).rk_sup, (i _).rk_sup]; ring
    _ ≤ _ := by
      gcongr ?_ * _
      have : 0 ≤ (2 * A * (Z.exp u)⁻¹ + 1) * δ * volume.real (tsupport ψ) := by positivity
      rw [hη] at near; linarith

omit [C.Wide] in
theorem shift_le_of_tr (G : Factor C) (b : IsBump ψ) (wide : mass ψ < G.width) {u : Z} (e : C.tr u (G.K ψ) = G.K ψ) : Z.shift u ψ ≤ ψ := by
  have p := b.profile
  have r := G.rk_K ((p.shift u).sup p)
  rw [G.K_sup (p.shift u) p, ← G.tr_K p, e, inf_idem, G.rk_K p, max_eq_left (sub_nonneg.2 wide.le)] at r
  have m : mass ψ = mass (Z.shift u ψ ⊔ ψ) := by grind
  exact le_sup_left.trans ((b.continuous.ae_eq_iff_eq volume ((b.continuous.comp (continuous_mul_const u⁻¹)).sup b.continuous)).1
    ((integral_eq_iff_of_ae_le p.integrable ((p.shift u).sup p).integrable (.of_forall fun _ => le_sup_right)).1 m)).ge

variable [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L}

theorem field_le_fieldOf (N : Integers.Cover Θ Z) {A : L.Sub Unit} (m : N.field A) (fin : Integers.FiniteHeight (N.act · A)) (h : ∀ u, N.act u A = A ↔ Z.pos u = 0) :
    Θ.field ≤ Integers.fieldOf (N.act · A) := by
  obtain ⟨q, r⟩ := Motives.GaloisCurveConstruction.exists_restricts N Θ.cover N.le
  have a : Θ.cover.field A := r.mem.2 ⟨m, fun u e => (h u).2 (by rw [← q.pos_hom, show q.hom u = 1 from e, Flow.pos_one])⟩
  have injective : Function.Injective (Θ.cover.act · A) := q.surjective.forall₂.2 fun u v (e : Θ.cover.act (q u) A = Θ.cover.act (q v) A) => by
    rw [r.act a, r.act a] at e
    have := (h (u * v⁻¹)).1 (by rw [N.act.mul_apply _ _ m, e, ← N.act.mul_apply _ _ m, mul_inv_cancel, N.act.one_apply m])
    rw [Z.pos_mul, Z.pos_inv, add_neg_eq_zero, ← q.pos_hom, ← q.pos_hom] at this
    exact this
  obtain ⟨θ, -, code⟩ := Θ.cover.exists_classes a injective
  obtain ⟨⟨⟨Ω, cl⟩, -, -⟩, three, -⟩ := Integers.fieldOfIntegers.2 L Θ
  refine (three.between (code a (fin.imp fun _ b => q.surjective.forall.2 fun u => by simpa only [← r.act a, Flow.exp, q.pos_hom] using b u)) ⟨1, fun n => ?_⟩ cl).1.trans
    (Integers.fieldOf_le.2 ⟨Integers.constants_le_fieldOf _, q.surjective.forall.2 fun u => (congrArg _ (r.act a u)).mpr (Integers.fieldOf_self (N.act · A) u)⟩)
  rw [Θ.cover.act.one_apply a] at n
  simpa [Z.pos_real] using (h (Z.real 1)).1 (N.act.const _ n)

theorem exists_solved {L' : Lin} [World L'] [Sheaves L'] [Places L'] {N : Integers.Cover Θ Z} (R : Integers.Realisation N L') : ∃ κ S, Cross.Solved R.curve.square κ S := by
  have := Zeros.riemann GaussianFoundations.Main.riemann
  obtain ⟨⟨C, box⟩, primes⟩ := Motives.GaloisCurveConstruction.arithmetic R
  obtain ⟨κ, k⟩ := Cross.exists_crosses R.curve.square
  refine ⟨κ, Cross.exists_solved k ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => ?_⟩⟩⟩
  simpa using (Cross.orbits_point (R.curve.place v) l).le_atom k (fun _ => l) l.pos q (Cross.weight_of_quadratic (C := R.curve.square) box _)

theorem exists_cells (N : Integers.Cover Θ Z) (dim : FiniteDim Z) {z : ℕ → Z} (pos : ∀ j, Z.pos (z j) = j) : ∃ A : ℕ → L.Sub Unit,
    (∀ i, N.field (A i) ∧ Integers.FiniteHeight (N.act · (A i))) ∧ N.field ≤ ⨆ i, Integers.fieldOf (N.act · (A i)) ∧ ∃ (e : ℕ) (c h : ℕ → ℝ), 0 ≤ c ∧ 0 ≤ h ∧
      ∀ k w : ℕ+, ∃ K : L.Sub Unit, N.field K ∧ ((4 * k) ^ e * w : ℕ) * (1 - rk K) = 1 ∧
        rk ((Finset.range ((4 * k) ^ e * w)).inf fun j => N.act (z j) K) = 0 ∧ ∀ i u, Indep (N.act u (A i)) K ∧ ∃ X, Neutral X ∧
          rk (A i) - h i * Z.exp u / w < rk X ∧ exc X (N.act u (A i) ⊔ K) < c i * (1 + (Z.exp u)⁻¹) * (k : ℝ)⁻¹ * (1 - rk K) := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := Integers.CoversAreCurves.out N
  obtain ⟨_, _, s⟩ := exists_solved R
  obtain ⟨τ, first, separate⟩ := exists_separating Z
  obtain ⟨_, M, letters⟩ := exists_letters Z
  choose ψ letter light using fun i => letters (τ i)
  have fin i : R.curve.square.Fin (ψ i) := (s.gives.of_test (letter i).test (letter i).bump.nonneg).1
  obtain ⟨G, wide⟩ := Square.exists_wide R.curve.square (M + 1)
  choose c c0 follow using fun i => sections_follow s.binomial (letter i) (fin i) G (by linarith [mass_nonneg (letter i).bump.profile, light i])
  obtain ⟨A, hA⟩ : ∃ A : ℕ → L'.Sub Unit, ∀ i, G.K (ψ i) = A i := ⟨_, fun _ => rfl⟩
  simp only [hA] at follow
  have tr (i u) : R.curve.tr u (A i) = G.K (Z.shift u (ψ i)) := hA i ▸ G.tr_K (letter i).bump.profile u
  have fixes (i u) : R.curve.tr u (A i) = A i ↔ Z.pos u = 0 ∧ (τ i).hom u = 1 :=
    ⟨fun e => (letter i).sees (shift_le_of_tr G (letter i).bump (by linarith [light i]) (hA i ▸ e)), fun h => by rw [tr, (letter i).shift_eq h.1 h.2, hA]⟩
  have on (i u) : On G.sites (R.curve.tr u (A i)) := tr i u ▸ G.on_K _
  have alg i : R.curve.Alg (A i) := hA i ▸ G.alg_K _
  have bdl i : Bdl (A i) := hA i ▸ G.bundle_kernel_of_finite (fin i)
  have high (i u) : Bdl (R.curve.tr u (A i)) ∧ ht (R.curve.tr u (A i)) = Z.exp u * ht (A i) := R.curve.square.ht_tr (alg i) (bdl i) u
  have cont i : Continuous fun u => R.curve.tr u (A i) := R.curve.square.continuous_tr (alg i)
  have := R.ext.neBot_copies R.keeps R.swaps
  obtain ⟨e₀, S, sets, ball, shrink⟩ := exists_sets dim τ
  choose C C1 shrink using shrink
  have thin (k : ℕ+) := exists_thin (sets k).1 (sets k).2 k.pos (ball k k.pos)
  generalize e₀ + 2 = e at thin
  have act : ∀ᶠ f : Copy L' L in R.ext.copies, ∀ i, (∀ u, f (R.curve.tr u (A i)) = N.act u (f (A i))) ∧ (∀ u, f.dom (R.curve.tr u (A i))) ∧ N.field (f (A i)) ∧ f.dom (A i) := by
    refine eventually_countable_forall.2 fun i => .and (eventually_closed ?_ (R.eventually_tr (alg i)))
      ((R.ext.eventually_forall_dom (cont i)).and (.and (R.alg_le_above (alg i)) (R.ext.eventually_dom _)))
    filter_upwards [R.ext.eventually_forall_dom (cont i), R.alg_le_above (alg i)] with f d m using isClosed_eq (f.emb.continuous d (cont i)) (N.act.continuous m)
  have cells (k w : ℕ+) : ∀ᶠ f : Copy L' L in R.ext.copies, ∃ K : L.Sub Unit, N.field K ∧ ((4 * k) ^ e * w : ℕ) * (1 - rk K) = 1 ∧
      rk ((Finset.range ((4 * k) ^ e * w)).inf fun j => N.act (z j) K) = 0 ∧ ∀ i u, Indep (N.act u (f (A i))) K ∧ ∃ X, Neutral X ∧
        rk (f (A i)) - (ht (A i) + 1) * Z.exp u / w < rk X ∧ exc X (N.act u (f (A i)) ⊔ K) < (c i * C i + 1) * (1 + (Z.exp u)⁻¹) * (k : ℝ)⁻¹ * (1 - rk K) := by
    obtain ⟨α, a, m, low, small⟩ := thin k
    obtain ⟨F, width, d⟩ := R.curve.square.exists_factor_eq G.countable w.pos
    have w1 : (1 : ℝ) ≤ w := mod_cast w.pos
    have k1 : (1 : ℝ) ≤ k := mod_cast k.pos
    have corank : ((4 * k) ^ e * w : ℕ) * (1 - rk (F.K α)) = 1 := by
      have := F.rk_K a
      rw [width, max_eq_left (by nlinarith [mass_nonneg a, one_le_pow₀ (by linarith : (1 : ℝ) ≤ 4 * k) (n := e)])] at this
      push_cast; linear_combination m - (4 * k : ℝ) ^ e * this
    have K0 : 0 < 1 - rk (F.K α) := pos_of_mul_pos_right (corank ▸ one_pos) (by positivity)
    have bot : rk ((Finset.range ((4 * k) ^ e * w)).inf fun j => R.curve.tr (z j) (F.K α)) = 0 := by
      have := inf_cells F a (fun σ h => ⟨(small σ h).1.1, (small σ h).1.2.trans_le (Nat.cast_inv_le_one _)⟩) pos ((4 * k) ^ e * w)
      push_cast at this
      rw [mul_right_comm, m, width, one_mul, sub_self, max_self] at this
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    let X (i v) := F.Γ (R.curve.tr v (A i))
    choose T count all using fun i => TopologicalSpace.countable_cover_nhds (f := fun v => {u | rk (A i) - (ht (A i) + 1) * Z.exp u / w < rk (X i v) ∧
        exc (X i v) (R.curve.tr u (A i) ⊔ F.K α) < (c i * C i + 1) * (1 + (Z.exp u)⁻¹) * (k : ℝ)⁻¹ * (1 - rk (F.K α))}) fun v => by
      have v0 := Z.exp_pos v
      have := cont i
      have le : (k : ℝ)⁻¹ ≤ C i * (k : ℝ)⁻¹ := le_mul_of_one_le_left (by positivity) (C1 i)
      have inv : Continuous fun u => (Z.exp u)⁻¹ := Z.continuous_exp.inv₀ fun u => (Z.exp_pos u).ne'
      refine ((isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by unfold exc; fun_prop) ((((inv.const_add _).const_mul _).mul_const _).mul_const _))).mem_nhds
        ⟨?_, (follow i F α _ d a (fun z => (low z).trans le) (fun z h => (small z h).imp (Ioo_subset_Ioo_right le ·) (shrink i k k.pos z)) v).trans_lt ?_⟩
      swap; · linarith [show 0 < (1 + (Z.exp v)⁻¹) * (k : ℝ)⁻¹ * (1 - rk (F.K α)) by positivity]
      have l := (le_h0_bot (high i v).1 le_rfl F.width).trans_eq (F.rk_Γ _ ⟨R.curve.square.alg_reg (R.curve.square.alg_tr v (alg i)), On.compl (on i v) d.symm⟩).symm
      rw [(high i v).2, width, R.curve.rk_tr] at l
      change _ ≤ _ * rk (X i v) at l
      rw [sub_lt_comm, lt_div_iff₀ (by positivity)]; linarith
    have algK : R.curve.Alg (F.K α) := F.alg_K α
    filter_upwards [act, R.alg_le_above algK, R.ext.eventually_dom (F.K α),
      eventually_countable_forall.2 fun j => (R.eventually_tr algK (z j)).and (R.ext.eventually_dom (R.curve.tr (z j) (F.K α))),
      eventually_countable_forall.2 fun i => (eventually_countable_ball (count i)).2 fun v _ => R.ext.eventually_dom (X i v)] with f act mem dK tr dX
    have keep {S} {Y : L'.Sub Unit} (y : f.dom Y) (o : On S Y) : On S (f Y) :=
      PartialFieldEmb.on (F := ⟨f.dom, f.closed, f.dom_perm⟩) ⟨f.emb, f.map_perm⟩ y o
    have inf (s : Finset ℕ) : f.dom (s.inf fun j => R.curve.tr (z j) (F.K α)) ∧
        f (s.inf fun j => R.curve.tr (z j) (F.K α)) = s.inf fun j => N.act (z j) (f (F.K α)) := by
      induction s using Finset.induction with
      | empty => simp
      | insert j s _ ih => simp only [Finset.inf_insert]; exact ⟨f.dom.inf (tr j).2 ih.1, (f.emb.map_inf (tr j).2 ih.1).trans (congrArg₂ _ (tr j).1 ih.2)⟩
    refine ⟨f (F.K α), mem, by rwa [f.emb.rk_eq dK], by rwa [← (inf _).2, f.emb.rk_eq (inf _).1], fun i u => ?_⟩
    obtain ⟨v, t, l⟩ := mem_iUnion₂.1 ((all i).ge (mem_univ u))
    obtain ⟨act, dom, -, dA⟩ := act i
    rw [← act]
    refine ⟨On.indep (keep (dom u) (on i u)) (keep dK (F.on_K α)) d, f (X i v), f.neutral (dX i v t) (R.curve.square.const_neutral (F.const_Γ _)), ?_⟩
    rwa [f.emb.rk_eq dK, f.emb.rk_eq dA, f.emb.rk_eq (dX i v t), ← f.emb.map_sup (dom u) dK, f.emb.exc_apply_apply (dX i v t) (f.dom.sup (dom u) dK)]
  obtain ⟨f, cells, act⟩ := ((eventually_countable_forall.2 fun k => eventually_countable_forall.2 (cells k)).and act).exists
  choose act dom m dA using act
  have finite i : Integers.FiniteHeight (N.act · (f (A i))) := ⟨ht (A i), fun u => by
    simp only [← act]; exact (f.ht_le (dom i u) (high i u).1).imp_right fun l => l.trans ((high i u).2.trans (mul_comm ..)).le⟩
  replace fixes (i u) : N.act u (f (A i)) = f (A i) ↔ Z.pos u = 0 ∧ (τ i).hom u = 1 := by
    rw [← act, ← dist_eq_zero, f.emb.dist_eq (dom i u) (dA i), dist_eq_zero, fixes]
  refine ⟨(f <| A ·), fun i => ⟨m i, finite i⟩, fun ι _ X x => ?_, e, _, _, fun i => add_nonneg (mul_nonneg (c0 i) (zero_le_one.trans (C1 i))) zero_le_one,
    fun i => add_nonneg (Degrees.ht_nonneg (bdl i)) zero_le_one, cells⟩
  have le := le_iSup fun i => Integers.fieldOf (N.act · (f (A i)))
  refine N.facts.intermediate ((field_le_fieldOf N (m 0) (finite 0) (by simp [fixes, first])).trans (le 0))
    (iSup_le fun i => Integers.fieldOf_le.2 ⟨N.act.constants_le, fun _ => N.act.mem _ (m i)⟩) x fun g h => ?_
  rw [Integers.Cover.galExt_apply, separate g (Z.mem_ker.1 g.2) fun i =>
    ((fixes i g).1 (by simpa [m] using h _ _ (le i (Integers.fieldOf_self _ 1)))).2, N.act.one_apply x]

end FormsAsCovers.Powers.Cover

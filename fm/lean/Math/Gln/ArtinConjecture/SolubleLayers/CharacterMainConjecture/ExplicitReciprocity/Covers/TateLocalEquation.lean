import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Schwartz
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.CoverLemmas
open Disc Cover LF
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

section disc
variable {X V : Type} {D : Disc p ι X} {f : ι → X → ℂ_[p]} {v : V → X} {Ψ : V → ℂ_[p]} {u w u' w' : X → ℂ_[p]}

theorem exists_mul_small (D : Disc p ι X) (α : M p ι) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ g ∈ D.int, (∀ x, D.rad x ≤ 1 / 2 → ‖g x‖ ≤ η) → ‖D.mul g α‖ ≤ δ := by
  have := eventually_cofinite.1 (α.tendsto.norm.eventually_le_const (u := δ) (by simpa))
  obtain ⟨L, hL⟩ := (this.image fun a => deg a.e).bddAbove
  obtain ⟨c, c0, hc⟩ := exists_pos_mul_lt hδ ‖α‖
  refine ⟨c * (1 / 2) ^ L, by positivity, fun g hg h => M.norm_le_iff.2 fun a => ?_⟩
  rw [← (Disc.hasSum_mul hg α a).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hδ.le fun b => ?_
  rw [norm_mul]
  by_cases hb : ‖α (a.add b)‖ ≤ δ
  · exact (mul_le_of_le_one_left (norm_nonneg _) ((Disc.norm_le_iff (mem_hol hg)).1 (mem_int.1 hg).2 b)).trans hb
  have h1 : deg b ≤ L := le_trans (Finset.sum_le_sum fun i _ =>
    Rat.cast_le.2 (le_add_of_nonneg_left (a := (b i : ℚ)) (b := a.e i) (a.pos i).le)) (hL ⟨_, hb, rfl⟩)
  have h2 := (norm_le_iff_on (mem_hol hg) (by norm_num) (by norm_num)).1 h b
  have h3 : ‖D.coeff g b‖ ≤ c := le_of_mul_le_mul_right (h2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1) c0.le)) (by positivity)
  rw [mul_comm]
  exact (mul_le_mul (M.norm_le_iff.1 le_rfl _) h3 (norm_nonneg _) (norm_nonneg _)).trans hc.le

theorem frac_comp {V' : Type} {s : V' → V} (hs : Function.Surjective s) :
    D.frac f (v ∘ s) (Ψ ∘ s) u w = D.frac f v Ψ u w := by
  have e (e : X → ℂ_[p]) : e ∘ v ∘ s = Ψ ∘ s ↔ e ∘ v = Ψ := hs.injective_comp_right.eq_iff (a := e ∘ v)
  unfold Disc.frac IsFrac
  simp only [e]

theorem smul_hol (c : ℂ_[p]) (h : u ∈ D.hol) : c • u ∈ D.hol := D.hol.mul_mem (const_mem (c := c) trivial) h

variable [TopologicalSpace V]

theorem zeros_smul (h : D.IsZeros f v) {c : ι → ℂ_[p]} (hc : ∀ i, c i ≠ 0) : D.IsZeros (fun i => c i • f i) v :=
  { h with
    mem := fun i => smul_hol _ (h.mem i)
    zero := by simp [h.zero]
    near := fun ρ hρ U hU t => h.near ρ hρ U hU fun i => by simpa [hc] using (t i).const_mul (c i)⁻¹ }

theorem frac_scale {c : ι → ℂ_[p]} {d : ℂ_[p]} (h : D.FractionHypotheses f v Ψ u w) (h' : D.FractionHypotheses (fun i => c i • f i) v Ψ u' w')
    (e : ∀ x, u' x * w x = (∏ i, c i) * (d * u x) * w' x) :
    D.frac (fun i => c i • f i) v Ψ u' w' = d • D.frac f v Ψ u w := by
  have : (fun i => c i • f i) = (Matrix.diagonal fun i (_ : X) => c i).mulVec f := by
    ext i x; simp [Matrix.mulVec_diagonal]
  rw [this] at h' ⊢
  rw [← Disc.mul_const (D := D), h.mul_frac (const_mem trivial)]
  refine Disc.FractionHypotheses.frac_congr (fun i j => ?_) { h with num := smul_hol d h.num } h' ?_
  · rw [Matrix.diagonal_apply]; split_ifs
    exacts [const_mem trivial, zero_mem _]
  · convert Submodule.zero_mem _
    ext x; simp [e]

theorem frac_cross {d : ℂ_[p]} (h : D.FractionHypotheses f v Ψ u w) (h' : D.FractionHypotheses f v Ψ u' w')
    (e : ∀ x, u' x * w x = d * u x * w' x) : D.frac f v Ψ u' w' = d • D.frac f v Ψ u w := by
  simpa using frac_scale (c := 1) (d := d) (u' := u') (w' := w') h (by simpa) (by simpa)

end disc

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  (G : Cover p K ι) (U : Unif p K) {a b : K} {c : ℂ_[p]}

theorem isAdic (ha : a ≠ 0) : G.D.IsAdic G.D (a • ·) := (G.smul_mor a).isAdic (G.smul_mor a⁻¹) (inv_smul_smul₀ ha)

theorem act_one : G.act 1 = 1 := by simp only [act, one_smul]; exact pull_id

theorem act_mul (ha : a ≠ 0) (hb : b ≠ 0) : G.act (a * b) = G.act a * G.act b := by
  simp only [act, mul_comm a, mul_smul]
  exact (isAdic G hb).pull_comp (isAdic G ha)

theorem norm_act (ha : a ≠ 0) (α : M p ι) : ‖G.act a α‖ = ‖α‖ := by
  refine le_antisymm ((isAdic G ha).norm_pull_le α) ?_
  have : ‖(G.act a⁻¹ * G.act a) α‖ ≤ ‖G.act a α‖ := (isAdic G (inv_ne_zero ha)).norm_pull_le _
  rwa [← act_mul G (inv_ne_zero ha) ha, inv_mul_cancel₀ ha, act_one] at this

theorem norm_sub_act [Nonempty ι] (a0 : a ≠ 0) (ha : ‖a‖ < 1) (hc : ‖c‖ ≤ 1) (α : M p ι) : ‖c • G.act a α - α‖ = ‖α‖ := by
  have sub {β γ : M p ι} {δ : ℝ} (h : ‖β‖ ≤ δ) (k : ‖γ‖ ≤ δ) : ‖β - γ‖ ≤ δ := by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by rwa [norm_neg]))
  have sm {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (β : M p ι) : ‖c • β‖ ≤ ‖β‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hc
  refine le_antisymm (sub ((sm hc _).trans (norm_act G a0 α).le) le_rfl) (le_of_forall_gt_imp_ge_of_dense fun δ hδ => ?_)
  have h1 (n : ℕ) : ‖c ^ n • G.act (a ^ n) α - α‖ ≤ δ := by
    induction n with
    | zero => simpa [act_one] using (norm_nonneg _).trans hδ.le
    | succ n ih =>
      convert sub (((sm hc _).trans (norm_act G a0 _).le).trans ih) ((norm_neg _).trans_le hδ.le) using 2
      rw [pow_succ' a, act_mul G a0 (pow_ne_zero _ a0), map_sub, map_smul]
      change _ • G.act a (G.act _ α) - _ = _
      module
  obtain ⟨η, η0, hη⟩ := exists_mul_small G.D α ((norm_nonneg _).trans_lt hδ)
  refine M.norm_le_iff.2 fun e => ?_
  obtain ⟨e, b, rfl⟩ : ∃ e' b : Pole p ι, e'.add b.e = e := by
    have p0 : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
    have h (i) : 0 < ppow p (-1) * e.e i := mul_pos (α := ℚ) (zpow_pos p0 _) (e.pos i)
    refine ⟨⟨_, h⟩, ⟨_, fun i => nsmul_pos (h i) (Nat.sub_ne_zero_of_lt hp.out.one_lt)⟩, ?_⟩
    ext i
    simp [Pole.add, ppow, show ∀ n : ℕ, ((n : PInvertedNaturals p) : ℚ) = n from fun _ => rfl, Nat.cast_sub hp.out.one_le]
    field_simp; ring
  have b0 (i) : (0 : ℝ) < (b.e i : ℚ) := Rat.cast_pos.2 (b.pos i)
  have d0 : 0 < deg b.e := Finset.sum_pos (fun i _ => b0 i) Finset.univ_nonempty
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x, G.D.rad x ≤ 1 / 2 → ‖G.D.mon b.e (a ^ n • x)‖ ≤ η := by
    obtain ⟨n, hn⟩ := G.contract a ha
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (Real.rpow_pos_of_pos η0 (deg b.e)⁻¹) one_half_lt_one
    refine ⟨n * k, fun x hx => ?_⟩
    have (k : ℕ) : G.D.rad (a ^ (n * k) • x) ≤ (1 / 2) ^ 2 ^ k := by
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        rw [Nat.mul_succ, add_comm, pow_add, mul_smul, pow_succ, pow_mul _ _ 2]
        exact (hn _).trans (pow_le_pow_left₀ (norm_nonneg _) ih 2)
    have := ((this k).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le)).trans hk.le
    refine le_trans ?_ ((Real.le_rpow_inv_iff_of_pos (norm_nonneg _) η0.le d0).1 this)
    rw [deg, Real.rpow_sum_of_nonneg (norm_nonneg _) fun i _ => (b0 i).le, mon, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_addChar]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_pi_norm (fun i => G.D.T _ i 1) i) (b0 i).le
  have h2 : G.D.mul (G.D.mon b.e) α e = α (e.add b.e) := by
    rw [← (Disc.hasSum_mul (mon_mem _) α e).tsum_eq, tsum_eq_single b.e] <;> simp +contextual [coeff_mon]
  rw [← h2]
  refine M.norm_le_iff.1 ?_ e
  have hg := (G.smul_mor (a ^ n)).int.comp_mem (mon_mem b.e)
  rw [← norm_act G (pow_ne_zero n a0), act, (isAdic G (pow_ne_zero n a0)).pull_mul (mon_mem _), ← act]
  obtain ⟨L, hL⟩ := G.D.exists_mulHom
  obtain c1 | c1 := hc.lt_or_eq
  · refine (Disc.norm_mul_le (mem_hol hg) (mem_int.1 hg).2 _).trans ?_
    rw [one_mul, norm_act G (pow_ne_zero n a0)]
    have := sub (le_max_left ‖c • G.act a α‖ δ) (hδ.le.trans (le_max_right _ _))
    rw [sub_sub_cancel, le_max_iff, norm_smul, norm_act G a0] at this
    have δ0 := (norm_nonneg _).trans_lt hδ
    exact this.elim (fun h => by nlinarith) id
  have h3 := (Disc.norm_mul_le (mem_hol hg) (mem_int.1 hg).2 _).trans ((one_mul _).trans_le (h1 n))
  have h4 := sub h3 ((norm_neg _).trans_le (hη _ hg hn))
  simp only [← hL ⟨_, hg⟩] at h4 ⊢
  simpa [norm_smul, c1] using h4

variable {G} {I : ι → Emb p K} {v : G.X} {Ψ Ψ' : K → ℂ_[p]} {k k' : Emb p K → ℤ}

theorem base_comp (a : K) (v : G.X) : (fun b : K => b • a • v) = (fun b : K => b • v) ∘ (a * ·) := by
  ext b; simp [smul_smul, mul_comm]

theorem base_smul (h : G.IsBase I v) (ha : a ≠ 0) : G.IsBase I (a • v) :=
  ⟨h.inj, base_comp a v ▸ h.zeros.comp (.mulLeft₀ a ha), fun τ hτ => by simp [G.q_smul, ha, h.ne τ hτ]⟩

theorem exists_smul {v' : G.X} (h : G.IsBase I v) (h' : G.IsBase I v') : ∃ a : K, a ≠ 0 ∧ v' = a • v := by
  obtain ⟨a, rfl⟩ := h.zeros.exists_eq (x := v') fun i => by simpa using h'.zeros.zero i 1
  exact ⟨a, fun h0 => zero_ne_one (h'.zeros.inj (by simp [h0])), rfl⟩

theorem toDisc (h : G.FractionHypotheses I v Ψ k) :
    G.D.FractionHypotheses (fun i => G.q (I i) ^ (k (I i)).toNat) (fun a : K => a • v) Ψ (∏ τ, G.q τ ^ (-k τ).toNat)
      (∏ τ ∈ (Finset.univ.image I)ᶜ, G.q τ ^ (k τ).toNat) := by
  refine ⟨h.base.zeros.pow fun i => by have := h.pos i; omega, h.schwartz.1, h.schwartz.2,
    prod_mem fun τ _ => pow_mem (mem_hol (G.q_mem τ)) _, prod_mem fun τ _ => pow_mem (mem_hol (G.q_mem τ)) _, fun a ha => ?_⟩
  rw [Finset.prod_apply, Finset.prod_ne_zero_iff]
  intro τ hτ
  have hτ : τ ∉ Set.range I := by simpa using hτ
  obtain h0 | h0 := h.origin
  · have : a ≠ 0 := fun e => ha (e ▸ h0)
    simp [G.q_smul, this, h.base.ne τ hτ]
  · simp [Int.toNat_of_nonpos (h0 τ hτ)]

theorem frac_add (h : G.FractionHypotheses I v Ψ k) (h' : G.FractionHypotheses I v Ψ' k) :
    G.frac I v (Ψ + Ψ') k = G.frac I v Ψ k + G.frac I v Ψ' k := (toDisc h).frac_add (toDisc h')

theorem frac_smul (h : G.FractionHypotheses I v Ψ k) (c : ℂ_[p]) : G.frac I v (c • Ψ) k = c • G.frac I v Ψ k := (toDisc h).frac_smul c

theorem frac_base (ha : a ≠ 0) : G.frac I (a • v) (fun x => Ψ (a * x)) k = G.frac I v Ψ k := by
  rw [Cover.frac, base_comp]; exact frac_comp (Ψ := Ψ) (mul_left_surjective₀ ha)

theorem fractionHypotheses_dilate (h : G.FractionHypotheses I v Ψ k) (ha : a ≠ 0) : G.FractionHypotheses I v (fun x => Ψ (a * x)) k :=
  ⟨h.base, isSchwartz_dilate h.schwartz ha, h.pos, by simpa only [mul_zero] using h.origin⟩

theorem act_frac (h : G.FractionHypotheses I v Ψ k) (ha : a ≠ 0) :
    G.act a (G.frac I v Ψ k) = (algChar k a)⁻¹ • G.frac I v (fun x => Ψ (a * x)) k := by
  have h0 := toDisc h
  have h1 := toDisc (fractionHypotheses_dilate h ha)
  have e : (fun i => (G.q (I i) ^ (k (I i)).toNat) ∘ (a • ·)) =
      fun i => I i a ^ (k (I i)).toNat • G.q (I i) ^ (k (I i)).toNat := by
    ext i x; simp [G.q_smul, mul_pow]
  have h2 := h0.pull_frac (v' := fun b : K => b • v) (s := (a * ·)) (isAdic G ha) (by ext; simp [mul_smul])
  rw [e] at h2
  refine (fun h3 => (h2 h3).trans (frac_scale h1 h3 fun x => ?_))
    ⟨zeros_smul h1.zeros (by simp [ha]), h1.smooth, h1.compact, (isAdic G ha).1.comp_mem h1.num,
      (isAdic G ha).1.comp_mem h1.den, fun b hb => by simpa only [Function.comp, mul_smul] using h0.ne _ hb⟩
  have : ∏ τ : Emb p K, τ a ^ (-k τ).toNat =
      (algChar k a)⁻¹ * ((∏ i, I i a ^ (k (I i)).toNat) * ∏ τ ∈ (Finset.univ.image I)ᶜ, τ a ^ (k τ).toNat) := by
    rw [← Finset.prod_image (f := fun τ : Emb p K => τ a ^ (k τ).toNat) h.base.inj.injOn, Finset.prod_mul_prod_compl,
      eq_inv_mul_iff_mul_eq₀ (algChar_ne k ha), algChar, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ((map_ne_zero τ).2 ha)]; congr 1; omega
  simp only [Function.comp, Finset.prod_apply, Pi.pow_apply, G.q_smul, mul_pow, Finset.prod_mul_distrib, this]
  ring

theorem frac_eq (h : G.FractionHypotheses I v Ψ k) {u w : G.X → ℂ_[p]} (m n : Emb p K → ℕ) (d : ℂ_[p])
    (h' : G.D.FractionHypotheses (fun i => G.q (I i) ^ (k' (I i)).toNat) (fun a : K => a • v) Ψ u w) (hk : ∀ i, k' (I i) = k (I i))
    (hm : ∀ i, m (I i) = 0) (e : ∀ τ ∉ Finset.univ.image I, n τ = k τ + m τ)
    (hu : ∀ x, u x = ∏ τ, G.q τ x ^ m τ) (hw : ∀ x, d * w x = ∏ τ ∈ (Finset.univ.image I)ᶜ, G.q τ x ^ n τ) :
    G.D.frac (fun i => G.q (I i) ^ (k' (I i)).toNat) (fun a : K => a • v) Ψ u w = d • G.frac I v Ψ k := by
  simp only [hk] at h' ⊢
  refine frac_cross (toDisc h) h' fun x => ?_
  have key (m : Emb p K → ℕ) (hm : ∀ i, m (I i) = 0) : ∏ τ, G.q τ x ^ m τ = ∏ τ ∈ (Finset.univ.image I)ᶜ, G.q τ x ^ m τ :=
    (Finset.prod_subset (Finset.subset_univ _) (by simp [hm])).symm
  simp only [Finset.prod_apply, Pi.pow_apply]
  rw [mul_right_comm, hw, hu, key m hm, key _ fun i => by have := h.pos i; omega]
  simp only [← Finset.prod_mul_distrib, ← pow_add]
  exact Finset.prod_congr rfl fun τ hτ => congrArg _ (by have := e τ (Finset.mem_compl.1 hτ); omega)

theorem mul_frac (h : G.FractionHypotheses I v Ψ k) {τ : Emb p K} (hτ : τ ∉ Set.range I) :
    G.D.mul (G.q τ) (G.frac I v Ψ k) = G.frac I v Ψ (k - Pi.single τ 1) := by
  have ne (i) : I i ≠ τ := fun e => hτ ⟨i, e⟩
  have h' : G.FractionHypotheses I v Ψ (k - Pi.single τ 1) := ⟨h.base, h.schwartz, by simpa [ne] using h.pos,
    h.origin.imp_right fun h σ hσ => by have := h σ hσ; simp only [Pi.sub_apply, Pi.single_apply]; split_ifs <;> omega⟩
  have h0 := toDisc h
  have hq := mem_hol (G.q_mem τ)
  refine (h0.mul_frac hq).trans ((frac_eq h' (fun σ => (if σ = τ then 1 else 0) + (-k σ).toNat) (fun σ => (k σ).toNat) 1
    { h0 with num := mul_mem hq h0.num } (by simp [ne]) (fun i => ?_) (fun σ _ => ?_) (fun x => ?_) (by simp)).trans (one_smul _ _))
  · have := h.pos i; simp only [if_neg (ne i)]; omega
  · simp only [Pi.sub_apply, Pi.single_apply]; split_ifs <;> omega
  · simp only [pow_add, Finset.prod_mul_distrib]; simp

theorem tendsto_frac (h : G.FractionHypotheses I v Ψ k) (h1 : ∀ a, Ψ a ≠ 0 → ‖a‖ = 1) :
    Tendsto (fun n : ℕ => (∏ τ ∈ (Finset.univ.image I)ᶜ, G.q τ v) ^ n.factorial •
      G.frac I v Ψ fun τ => if τ ∈ Finset.univ.image I then k τ else k τ + n.factorial) atTop (𝓝 (G.frac I v Ψ k)) := by
  set C := ∏ τ ∈ (Finset.univ.image I)ᶜ, G.q τ v with hC
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ hτ => h.base.ne τ (by simpa using hτ)
  let g := C⁻¹ • ∏ τ ∈ (Finset.univ.image I)ᶜ, G.q τ
  have hg : g ∈ G.D.hol := smul_hol _ (prod_mem fun τ _ => mem_hol (G.q_mem τ))
  have g1 (a : K) (ha : Ψ a ≠ 0) : ‖g (a • v)‖ = 1 := by
    simp [g, G.q_smul, Finset.prod_mul_distrib, ← hC, LF.norm_emb, h1 a ha, C0]
  have h0 := toDisc h
  refine (h0.tendsto_frac hg g1).congr fun n => ?_
  refine frac_eq ⟨h.base, h.schwartz, by simpa using h.pos, .inl (by simpa using h1 0)⟩ (fun σ => (-k σ).toNat)
    (fun σ => (k σ).toNat + n.factorial) _ ⟨h0.zeros, h0.smooth, h0.compact, h0.num, mul_mem h0.den (pow_mem hg _), fun a ha =>
      mul_ne_zero (h0.ne a ha) (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_of_eq_one (g1 a ha))))⟩
    (by simp) (fun i => by have := h.pos i; omega) (fun τ hτ => by rw [if_neg hτ]; omega) (by simp) fun x => ?_
  simp only [g, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply, pow_add,
    Finset.prod_mul_distrib, Finset.prod_pow]
  rw [mul_left_comm, ← mul_pow, mul_inv_cancel_left₀ C0]

variable {χ : K →*₀ ℂ_[p]}

variable (χ) in
theorem cls_dilate (h : G.FractionHypotheses I v Ψ k) (j : ℤ) : (G.cob U (χ U.π)).mkQ (G.frac I v Ψ k) =
    smooth χ k U.π ^ j • (G.cob U (χ U.π)).mkQ (G.frac I v (fun x => Ψ (U.π ^ j * x)) k) := by
  have η0 : smooth χ k U.π ≠ 0 := (map_ne_zero (smoothHom χ k)).2 U.ne
  have : Function.Periodic (fun j : ℤ =>
      smooth χ k U.π ^ j • (G.cob U (χ U.π)).mkQ (G.frac I v (fun x => Ψ (U.π ^ j * x)) k)) 1 := fun j => by
    simp only [zpow_add_one₀ η0, zpow_add_one₀ U.ne, mul_smul, mul_assoc]
    congr 1
    rw [← map_smul]
    refine (Submodule.Quotient.eq _).2 ⟨G.frac I v (fun x => Ψ (U.π ^ j * x)) k, ?_⟩
    simp [act_frac (fractionHypotheses_dilate h (zpow_ne_zero j U.ne)) U.ne, smooth, smul_smul, div_eq_mul_inv]
  simpa using (this.int_mul_eq j).symm

theorem fractionHypotheses_onUnits (h : G.IsBase I v) (hχ : HasIntegerWeights χ k) (hk : ∀ i, 1 ≤ k (I i)) :
    G.FractionHypotheses I v (onUnits (smooth χ k)) k := ⟨h, isSchwartz_onUnits₂ fun _ => smooth_eventually hχ, hk, .inl (by simp [onUnits])⟩

theorem frac_smul_base (h : G.IsBase I v) (hχ : HasIntegerWeights χ k) (hk : ∀ i, 1 ≤ k (I i)) (ha : a ≠ 0) :
    G.frac I (a • v) (onUnits (smooth χ k)) k - smooth χ k a • G.frac I v (onUnits (smooth χ k)) k ∈ G.cob U (χ U.π) := by
  have ok := fractionHypotheses_onUnits h hχ hk
  obtain ⟨j, hj⟩ := exists_zpow U.ne U.lt U.max ha
  have e := frac_base (I := I) (v := v) (k := k) (Ψ := fun x => onUnits (smooth χ k) (a⁻¹ * x)) ha
  simp only [inv_mul_cancel_left₀ ha] at e
  have η0 : smooth χ k U.π ≠ 0 := (map_ne_zero (smoothHom χ k)).2 U.ne
  have e' : (fun x => onUnits (smooth χ k) (a⁻¹ * (U.π ^ j * x))) =
      (smooth χ k a / smooth χ k U.π ^ j) • onUnits (smooth χ k) := by
    ext x
    have : ‖a⁻¹ * (U.π ^ j * x)‖ = ‖x‖ := by simp [← hj, ha]
    simp only [onUnits, this, Pi.smul_apply, show smooth χ k = smoothHom χ k from rfl]
    split_ifs <;> simp; ring
  rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, e, cls_dilate U χ (fractionHypotheses_dilate ok (inv_ne_zero ha)) j, e', frac_smul ok,
    ← map_smul, smul_smul, mul_div_cancel₀ _ (zpow_ne_zero _ η0)]
  rfl

theorem tate {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (z : P.Roots p) (η : K →*₀ ℂ_[p])
    (hη : ∀ a ≠ 0, ∀ᶠ x in 𝓝 a, η x = η a) (h1 : ∃ a ≠ 0, η a ≠ 1) (Z : (K → ℂ_[p]) → V)
    (add : ∀ {Ψ Φ}, IsSchwartz Ψ → IsSchwartz Φ → Z (Ψ + Φ) = Z Ψ + Z Φ)
    (smul : ∀ {Ψ}, IsSchwartz Ψ → ∀ c : ℂ_[p], Z (c • Ψ) = c • Z Ψ)
    (dil : ∀ {Ψ}, IsSchwartz Ψ → ∀ j : ℤ, Z Ψ = η U.π ^ j • Z fun x => Ψ (U.π ^ j * x)) :
    Z (fourier z (onUnits (⇑η)⁻¹)) = invGamma z U η • Z (onUnits η) := by
  have s0 := isSchwartz_onUnits₂ hη
  have s1 : IsSchwartz (onUnits (⇑η)⁻¹) := isSchwartz_onUnits₂ (by simpa using hη)
  have s2 := isSchwartz_fourier z s1
  have hs (j : ℤ) : shell z U η j = η U.π ^ j * fourier z (onUnits (⇑η)⁻¹) (U.π ^ j) := rfl
  have eqv (y u : K) (hu : ‖u‖ = 1) : fourier z (onUnits (⇑η)⁻¹) (y * u) = fourier z (onUnits (⇑η)⁻¹) y * (η u)⁻¹ := by
    have u0 : u ≠ 0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one hu)
    have := LF.haar_affine U (isSchwartz_locallyConstant_mul ((isLocallyConstant_psi z).comp_continuous (f := fun x => -(x * y)) (by fun_prop)) s1)
      (c := u) (j := 0) (by simpa) 0
    rw [zpow_zero, one_mul, mul_comm _ (onUnits _)] at this
    refine (eq_mul_inv_iff_mul_eq₀ ((map_ne_zero η).2 u0)).2 (.trans ?_ this)
    rw [mul_comm, fourier, ← smul_eq_mul, ← map_smul]
    congr 1; ext x
    simp only [Pi.smul_apply, Pi.mul_apply, Function.comp, add_zero, onUnits, norm_mul, hu, one_mul,
      show u * x * y = x * (y * u) by ring]
    split_ifs <;> simp [mul_assoc]
  have cst (y : K) (hy : ‖y‖ ≤ 1) : fourier z (onUnits (⇑η)⁻¹) y = haar p K (onUnits (⇑η)⁻¹) := by
    refine congrArg (haar p K) (funext fun x => ?_)
    unfold onUnits; split_ifs with hx
    · rw [LF.psi_eq_one z (by simpa [hx]), mul_one]
    · simp
  generalize fourier z (onUnits (⇑η)⁻¹) = Φ at *
  generalize haar p K (onUnits (⇑η)⁻¹) = c at *
  let F (j : ℤ) := Φ * ind p 0 (‖U.π‖ ^ j)
  have sF (j) : IsSchwartz (F j) := isSchwartz_locallyConstant_mul s2.1 (isSchwartz_indicator_ball _ (rad_pos U j))
  have step (j : ℤ) : Z (F j) = Z (F (j + 1)) + shell z U η j • Z (onUnits η) := by
    rw [dil (sF j) j, dil (sF _) j, hs, mul_smul, ← smul_add, ← smul s0,
      ← add (isSchwartz_dilate (sF _) (zpow_ne_zero _ U.ne)) (isSchwartz_smul _ s0)]
    congr 2; ext x
    simp only [F, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, ind_apply, norm_le_succ]
    simp only [sub_zero, norm_mul, norm_zpow, mul_le_iff_le_one_right (rad_pos U j),
      mul_lt_iff_lt_one_right (rad_pos U j), onUnits]
    obtain h | h | h := lt_trichotomy ‖x‖ 1
    exacts [by simp [h, h.le, h.ne], by simp [h, eqv], by simp [h.not_gt, h.not_ge, h.ne']]
  have base : Z (F 0) = (shell z U η 0 / (1 - η U.π)) • Z (onUnits η) := by
    by_cases e : η U.π = 1
    · obtain ⟨a, a0, ha⟩ := h1
      obtain ⟨j, hj⟩ := exists_zpow U.ne U.lt U.max a0
      have hu : ‖U.π ^ j / a‖ = 1 := by simp [← hj, a0]
      have := eqv 1 _ hu
      rw [one_mul, cst _ hu.le, cst 1 (by simp)] at this
      have c0 : c = 0 := by by_contra c0; simp [e, c0, ha] at this
      rw [← smul s0]
      congr 1; ext x
      simpa [F, ind_apply, e, c0] using cst x
    · have e' : (fun x => F 1 (U.π * x)) = F 0 := by
        ext x
        simp only [F, Pi.mul_apply, ind_apply, sub_zero, zpow_one, zpow_zero, norm_mul,
          mul_le_iff_le_one_right (norm_pos_iff.2 U.ne)]
        split_ifs with hx
        · rw [cst x hx, cst _ ((_root_.norm_mul_le _ _).trans (mul_le_one₀ U.lt.le (norm_nonneg _) hx))]
        · simp
      have := step 0
      rw [zero_add, dil (sF 1) 1, zpow_one, zpow_one, e'] at this
      rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ (sub_ne_zero.2 (Ne.symm e)), sub_smul, one_smul, sub_eq_iff_eq_add']
      exact this
  have key (n : ℕ) : Z (F (-n)) =
      (∑ j ∈ Finset.range n, shell z U η (-(j + 1)) + shell z U η 0 / (1 - η U.π)) • Z (onUnits η) := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      rw [Finset.sum_range_succ, add_right_comm, add_smul, ← ih, step]
      congr 3; omega
  obtain ⟨R, hR⟩ := s2.2.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R ((one_lt_inv₀ (norm_pos_iff.2 U.ne)).2 U.lt)
  have supp (x) (hx : Φ x ≠ 0) : ‖x‖ ≤ ‖U.π‖ ^ (-n : ℤ) := (hR x (subset_tsupport _ hx)).trans (by simpa using hn.le)
  rw [invGamma, finsum_eq_sum_of_support_subset (s := Finset.range n), ← key]
  · congr 1; ext x
    by_cases hx : Φ x = 0
    · simp [F, hx]
    · simp only [F, Pi.mul_apply, ind_apply, sub_zero, if_pos (supp x hx), mul_one]
  · intro j hj
    rw [Function.mem_support, hs] at hj
    have := supp _ (right_ne_zero_of_mul hj)
    rw [norm_zpow, zpow_le_zpow_iff_right_of_lt_one₀ (norm_pos_iff.2 U.ne) U.lt] at this
    exact Finset.mem_range.2 (by omega)

theorem frac_fourier (z : P.Roots p) (h : G.IsBase I v) (hχ : HasIntegerWeights χ k) (hk : ∀ τ, 1 ≤ k τ ↔ τ ∈ Set.range I)
    (h1 : ∃ a ≠ 0, smooth χ k a ≠ 1) :
    G.frac I v (fourier z (onUnits (smooth χ k)⁻¹)) k - invGamma z U (smooth χ k) • G.frac I v (onUnits (smooth χ k)) k ∈
      G.cob U (χ U.π) := by
  have ok {Ψ : K → ℂ_[p]} (s : IsSchwartz Ψ) : G.FractionHypotheses I v Ψ k :=
    ⟨h, s, fun i => (hk _).2 ⟨i, rfl⟩, .inr fun τ hτ => by rw [← hk] at hτ; omega⟩
  exact (Submodule.Quotient.eq _).1 (tate U z (smoothHom χ k) (fun _ => smooth_eventually hχ) h1
    (fun Ψ => (G.cob U (χ U.π)).mkQ (G.frac I v Ψ k)) (fun s t => by rw [frac_add (ok s) (ok t), map_add])
    (fun s c => by rw [frac_smul (ok s), map_smul]) fun s => cls_dilate U χ (ok s))

end ArtinSoluble.C.Rec.CoverLemmas

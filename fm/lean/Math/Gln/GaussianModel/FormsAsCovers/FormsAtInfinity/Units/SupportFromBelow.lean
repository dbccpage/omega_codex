import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Symmetry
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.AtomSlopes

noncomputable section

namespace FormsAsCovers.Infinity.Unit

open Set Filter Topology Real

variable {n : ℕ} {R ρ : ℝ} {x y : Point n}

abbrev Probe (n : ℕ) := Fin n × Fin n × Bool

theorem probe_ne_zero (j : Probe n) : probe n j ≠ 0 := fun e => by
  have := congrArg Zsqrtd.re (congrFun e j.1)
  simp only [probe, Pi.add_apply, Pi.single_apply] at this; split_ifs at this <;> simp_all

theorem dotProduct_atomVec_probe (a : Vec n) (j : Probe n) : a ⬝ᵥ atomVec (probe n j) = a j.1 + a j.2.1 * if j.2.2 then 1 else Complex.I := by
  have (i : Fin n) (z) : atomVec (Pi.single i z) = Pi.single i (z : ℂ) := by ext k; by_cases h : k = i <;> simp [atomVec, h]
  rw [probe, ← atomHom_apply, map_add]; split_ifs <;> simp [this, GaussianInt.toComplex_def]

theorem exists_herm (n : ℕ) : ∃ E : Probe n → Mat n, ∀ a, herm a = ∑ j, ‖a ⬝ᵥ atomVec (probe n j)‖ ^ 2 • E j := by
  let L : (Probe n → ℝ) →ₗ[ℝ] Mat n := ⟨⟨fun q i k => ⟨q (i, k, true) / 2 - (q (i, i, true) + q (k, k, true)) / 8, q (i, k, false) / 2 - (q (i, i, true) + q (k, k, true)) / 8⟩,
    fun _ _ => by ext; apply Complex.ext <;> simp <;> ring⟩, fun _ _ => by ext; apply Complex.ext <;> simp <;> ring⟩
  refine ⟨_, fun a => Eq.trans ?_ (L.pi_apply_eq_sum_univ _)⟩
  ext; apply Complex.ext <;> simp [L, herm, dotProduct_atomVec_probe, Complex.sq_norm, Complex.normSq_apply] <;> ring

def lam (j : Probe n) (y : Point n) : ℝ := logAtom (probe n j) y

def root (j : Probe n) (y : Point n) : ℝ := exp (lam j y / 16)

def bregmanDivergence (j : Probe n) (x y : Point n) : ℝ := root j y - root j x - root j x * (lam j y - lam j x) / 16

def off (j : Probe n) (x y : Point n) : Vec n := address y (probe n j) - address x (probe n j)

theorem off_eq (j) (x y : Point n) : off j x y = act (atomVec (probe n j)) (y.1 - x.1) := ((act _).map_sub _ _).symm

theorem le_bregmanDivergence (j) (x y : Point n) : (exp (lam j y / 32) - exp (lam j x / 32)) ^ 2 ≤ bregmanDivergence j x y ∧ ∀ x : Point n, root j x = exp (lam j x / 32) ^ 2 := by
  have e (x : Point n) : root j x = exp (lam j x / 32) ^ 2 := by rw [root, sq, ← exp_add]; ring_nf
  have := add_one_le_exp (lam j y / 32 - lam j x / 32)
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at this
  exact ⟨by rw [bregmanDivergence, e, e]; nlinarith [exp_pos (lam j x / 32)], e⟩

theorem bregmanDivergence_nonneg (j) (x y : Point n) : 0 ≤ bregmanDivergence j x y := (sq_nonneg _).trans (le_bregmanDivergence j x y).1

variable [NeZero n]

structure Normal (R ρ : ℝ) (y : Point n) : Prop where
  tame : Tame y
  label : BoundedLabel R y
  upper : Upper y.2.1
  small : ‖y.2.2‖ ≤ ρ

theorem Normal.lam_eq (h : Normal R ρ y) (j) : lam j y = log ‖alphaAt y (probe n j)‖ := by rw [lam, logAtom, h.upper.len_eq, mul_one]

theorem Normal.pos (h : Normal R ρ y) (j) : 0 < ‖alphaAt y (probe n j)‖ := norm_pos_iff.2 (h.tame.alpha_ne _ (probe_ne_zero j))

variable (n R) in
structure Scene where
  M : ℕ
  ρ : ℝ
  x : Point n
  normal : Normal R ρ x
  centred : x.2.1 = axis n

variable (n R) in
def deep : Filter (Scene n R) := comap (fun b => (b.M, b.ρ)) (atTop ×ˢ 𝓝 0)

theorem tendsto_level : Tendsto Scene.M (deep n R) atTop := tendsto_fst.comp (tendsto_comap (f := fun b : Scene n R => (b.M, b.ρ)))

theorem eventually_lam {P : ℝ → Prop} (h : ∀ᶠ l in atBot, P l) : ∀ᶠ b in deep n R, ∀ j y, Normal R b.ρ y → P (lam (n := n) j y) := by
  obtain ⟨A, h⟩ := eventually_atBot.1 h
  refine eventually_all.2 fun j => ?_
  have : Tendsto Scene.ρ (deep n R) (𝓝 0) := tendsto_snd.comp (tendsto_comap (f := fun b : Scene n R => (b.M, b.ρ)))
  filter_upwards [(this.const_mul (n * ‖atomVec (probe n j)‖)).eventually_le_const (u := exp A) (by simp [exp_pos])] with b l y hy
  exact h _ (hy.lam_eq j ▸ (log_le_iff_le_exp (hy.pos j)).2 ((norm_dot_le _ _).trans (by grw [hy.small, l])))

theorem eventually_root {ε : ℝ} (h : 0 < ε) : ∀ᶠ b in deep n R, ∀ j y, Normal R b.ρ y → |root (n := n) j y| ≤ ε := by
  simpa only [root, abs_exp] using! eventually_lam ((tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (r := 16) (by norm_num))).eventually_le_const h)

abbrev Feat (n : ℕ) := Displacement₂ n × Mat n × (Probe n → ℝ × ℝ × Vec n)

def feat (x y : Point n) : Feat n := (displacement₃ (axis n) x y, herm y.2.1 - herm (axis n), fun j => (root j y - root j x, lam j y, lam j y • off j x y))

def atomGap (j : Probe n) (x y : Point n) : ℝ := (root j y - root j x) ^ 2 + bregmanDivergence j x y + |lam j y| * ‖off j x y‖ ^ 2

def gap (x y : Point n) : ℝ := ‖displacement₃ (axis n) x y‖ ^ 2 + ∑ j, atomGap j x y

omit [NeZero n] in
theorem atomGap_nonneg (j) (x y : Point n) : 0 ≤ atomGap j x y := by have := bregmanDivergence_nonneg j x y; unfold atomGap; positivity

theorem norm_disp_sq_le_gap (x y : Point n) : ‖displacement₃ (axis n) x y‖ ^ 2 ≤ gap x y := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => atomGap_nonneg _ _ _)

theorem atomGap_le (j) (x y : Point n) : atomGap j x y ≤ gap x y :=
  le_add_of_nonneg_of_le (sq_nonneg _) (Finset.single_le_sum (f := (atomGap · x y)) (fun _ _ => atomGap_nonneg _ _ _) (Finset.mem_univ j))

theorem gap_nonneg (x y : Point n) : 0 ≤ gap x y := (sq_nonneg _).trans (norm_disp_sq_le_gap x y)

theorem Scene.gap_self (b : Scene n R) : gap b.x b.x = 0 := by simp [gap, atomGap, displacement₃, b.centred, bregmanDivergence, off]

def Low (R : ℝ) (f : ℕ → Point n → Point n → ℝ) : Prop := ∃ C, ∀ ε > 0, ∀ᶠ b in deep n R, ∃ (c : ℝ) (ℓ : Feat n →L[ℝ] ℝ), |c| ≤ C ∧ ‖ℓ‖ ≤ ε ∧
  f b.M b.x b.x = c + ℓ (feat b.x b.x) ∧ ∀ y, Normal R b.ρ y → c + ℓ (feat b.x y) ≤ f b.M b.x y + ε * gap b.x y

variable {f g u : ℕ → Point n → Point n → ℝ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace Low

theorem const (c : ℝ) : Low (n := n) R fun _ _ _ => c :=
  ⟨|c|, fun ε h => .of_forall fun b => ⟨c, 0, le_rfl, by simpa using h.le, by simp, fun y _ => by simpa using mul_nonneg h.le (gap_nonneg _ _)⟩⟩

theorem add : Low R f → Low R g → Low R fun M x y => f M x y + g M x y
  | ⟨C, h⟩, ⟨D, k⟩ => ⟨C + D, fun ε e => by
    filter_upwards [h _ (half_pos e), k _ (half_pos e)] with b ⟨c, ℓ, a1, a2, a3, a4⟩ ⟨c', ℓ', b1, b2, b3, b4⟩
    exact ⟨c + c', ℓ + ℓ', by linarith [abs_add_le c c'], by linarith [norm_add_le ℓ ℓ'], by simp; linarith, fun y h => by simp; linarith [a4 y h, b4 y h]⟩⟩

theorem const_mul {k : ℝ} (z : 0 ≤ k) : Low R f → Low R fun M x y => k * f M x y
  | ⟨C, h⟩ => by
    obtain rfl | p := z.eq_or_lt
    · simpa using const 0
    refine ⟨k * C, fun ε e => (h (ε / k) (by positivity)).mono fun b ⟨c, ℓ, a1, a2, a3, a4⟩ => ⟨k * c, k • ℓ, by rw [abs_mul, abs_of_pos p]; gcongr,
      by rwa [norm_smul, Real.norm_of_nonneg z, ← le_div_iff₀' p], by simp [a3, mul_add], fun y h => ?_⟩⟩
    exact (le_of_eq_of_le (by simp [mul_add]) (mul_le_mul_of_nonneg_left (a4 y h) z)).trans_eq (by field_simp)

theorem mono : Low R f → (∀ᶠ b in deep n R, g b.M b.x b.x = f b.M b.x b.x ∧ ∀ y, Normal R b.ρ y → f b.M b.x y ≤ g b.M b.x y) → Low R g
  | ⟨C, h⟩, k => ⟨C, fun ε e => by
    filter_upwards [h ε e, k] with b ⟨c, ℓ, a1, a2, a3, a4⟩ k
    exact ⟨c, ℓ, a1, a2, k.1.trans a3, fun y h => by linarith [a4 y h, k.2 y h]⟩⟩

theorem congr (h : Low R f) (e : ∀ (b : Scene n R) y, Normal R b.ρ y → f b.M b.x y = g b.M b.x y) : Low R g :=
  h.mono (.of_forall fun b => ⟨(e b _ b.normal).symm, fun y h => (e b y h).le⟩)

theorem of_near (L : Feat n →ₗ[ℝ] W) (D : ℝ) (h : ∀ ε > 0, ∀ᶠ b in deep n R, ∃ (c : ℝ) (ℓ : W →L[ℝ] ℝ), |c| ≤ ε ∧ ‖ℓ‖ ≤ ε ∧
    ∀ y, Normal R b.ρ y → |f b.M b.x y - c - ℓ (L (feat b.x y))| ≤ ε * (D * gap b.x y)) : Low R f := by
  refine ⟨1, fun ε e => ?_⟩
  have ev (k : ℝ) : ∀ᶠ η : ℝ in 𝓝 0, η * k ≤ ε := (tendsto_id.mul_const k).eventually_le_const (by simpa)
  obtain ⟨η, ⟨e1, e2, e3⟩, e0⟩ := ((((eventually_le_nhds one_pos).and ((ev ‖L.toContinuousLinearMap‖).and (ev D))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  filter_upwards [h η e0] with b ⟨c, ℓ, a1, a2, a3⟩
  refine ⟨c, ℓ.comp L.toContinuousLinearMap, a1.trans e1, (ℓ.opNorm_comp_le _).trans (by grw [a2, e2]), ?_, fun y h => ?_⟩
  · simpa [b.gap_self, sub_sub, sub_eq_zero] using a3 _ b.normal
  · change c + ℓ (L _) ≤ _
    nlinarith [(abs_le.1 (a3 y h)).1, gap_nonneg b.x y]

theorem of_jet (L : Feat n →ₗ[ℝ] W) (D : ℝ) (le : ∀ x y, ‖L (feat x y)‖ ^ 2 ≤ D * gap x y)
    (h : ∀ ε > 0, ∀ᶠ b in deep n R, Jet (fun y : {y // Normal R b.ρ y} => L (feat b.x y.1)) (fun y => f b.M b.x y.1) ε) : Low R f :=
  of_near L D fun ε e => (h ε e).mono fun _ ⟨c, ℓ, a1, a2, a3⟩ => ⟨c, ℓ, a1, a2, fun y h => (a3 ⟨y, h⟩).2.trans (mul_le_mul_of_nonneg_left (le _ _) e.le)⟩

end Low

inductive Combo : (ℕ → Point n → Point n → ℝ) → ℝ → Prop
  | zero : Combo (fun _ _ _ => 0) 0
  | cell (t : Atom n) {φ} : Reg (axis n) φ → Combo (fun M x => cellGreen M t fun v => φ (v + -address x t)) (if t = 0 then φ 0 else 0)
  | add {u v κ κ'} (k : ℝ) : Combo u κ → Combo v κ' → Combo (fun M x y => u M x y + k * v M x y) (κ + k * κ')

def IsTouchedByUnit (R : ℝ) (f : ℕ → Point n → Point n → ℝ) : Prop := ∃ u κ, Combo u κ ∧ Low R fun M x y => f M x y + u M x y

theorem Low.isTouchedByUnit_of_low (h : Low R f) : IsTouchedByUnit R f := ⟨_, _, .zero, by simpa using h⟩

namespace IsTouchedByUnit

theorem add : IsTouchedByUnit R f → IsTouchedByUnit R g → IsTouchedByUnit R fun M x y => f M x y + g M x y
  | ⟨_, _, a, b⟩, ⟨_, _, c, d⟩ => ⟨_, _, a.add 1 c, (b.add d).congr fun _ _ _ => by ring⟩

theorem const_mul {k : ℝ} (z : 0 ≤ k) : IsTouchedByUnit R f → IsTouchedByUnit R fun M x y => k * f M x y
  | ⟨_, _, a, b⟩ => ⟨_, _, Combo.zero.add k a, (b.const_mul z).congr fun _ _ _ => by ring⟩

theorem mono (c : ℝ) : IsTouchedByUnit R f → (∀ᶠ b in deep n R, g b.M b.x b.x = f b.M b.x b.x + c ∧ ∀ y, Normal R b.ρ y → f b.M b.x y + c ≤ g b.M b.x y) → IsTouchedByUnit R g
  | ⟨_, _, a, b⟩, h => ⟨_, _, a, (b.add (.const c)).mono (h.mono fun _ h => ⟨by linarith [h.1], fun y k => by linarith [h.2 y k]⟩)⟩

theorem congr (h : IsTouchedByUnit R f) (e : ∀ (b : Scene n R) y, Normal R b.ρ y → f b.M b.x y = g b.M b.x y) : IsTouchedByUnit R g :=
  h.mono 0 (.of_forall fun b => ⟨by simp [e b _ b.normal], fun y h => by simp [e b y h]⟩)

theorem sum {ι : Type} (s : Finset ι) {f : ι → ℕ → Point n → Point n → ℝ} (h : ∀ i, IsTouchedByUnit R (f i)) : IsTouchedByUnit R fun M x y => ∑ i ∈ s, f i M x y := by
  induction s using Finset.cons_induction with
  | empty => exact (Low.const 0).isTouchedByUnit_of_low
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem near (h : IsTouchedByUnit R f) (k : IsTouchedByUnit R fun M x y => -u M x y) (z : ∀ b : Scene n R, u b.M b.x b.x = 0) (c : ℝ)
    (e : ∀ᶠ b in deep n R, ∀ y, Normal R b.ρ y → |g b.M b.x y - f b.M b.x y - c| ≤ u b.M b.x y) : IsTouchedByUnit R g :=
  (h.add k).mono c (e.mono fun b e => ⟨by have := abs_le.1 (e _ b.normal); linarith [z b, this.1, this.2], fun y h => by linarith [(abs_le.1 (e y h)).1]⟩)

end IsTouchedByUnit

theorem exists_net (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (D : ℝ) : ∃ s : Finset W, ∀ e : s → W, (∀ i, ‖e i‖ ≤ 1) →
    ∀ m : W, ‖m‖ ≤ D → ∃ a ∈ stdSimplex ℝ s, ∑ i, a i • (i.1 - e i) = m := by
  classical
  obtain ⟨s, -, fin, cov⟩ := (isCompact_closedBall (0 : W) (|D| + 3)).finite_cover_balls one_pos
  lift s to Finset W using fin
  refine ⟨s, fun e he m hm => ?_⟩
  by_contra no
  let L := Fintype.linearCombination ℝ fun i : s => i.1 - e i
  obtain ⟨u, c, a, b⟩ := geometric_hahn_banach_closed_point (x := m) ((convex_stdSimplex ℝ s).linear_image L) ((isCompact_stdSimplex ℝ s).image L.continuous_of_finiteDimensional).isClosed no
  have key (v) (l : ‖v‖ ≤ |D| + 3) : u v < ‖u‖ * (|D| + 2) := by
    obtain ⟨i, hi, d⟩ := mem_iUnion₂.1 (cov (mem_closedBall_zero_iff.2 l))
    have h1 : u i - u (e ⟨i, hi⟩) < c := by simpa [L] using a _ ⟨_, single_mem_stdSimplex ℝ (⟨i, hi⟩ : s), rfl⟩
    have le {w : W} {r} (l : ‖w‖ ≤ r) : u w ≤ ‖u‖ * r := (le_abs_self _).trans (u.le_opNorm_of_le l)
    linarith [le (mem_ball_iff_norm.1 d).le, map_sub u v i, le (he ⟨i, hi⟩), le (hm.trans (le_abs_self D))]
  have z : 0 < ‖u‖ := pos_of_mul_pos_left (by simpa only [map_zero] using key 0 (by simp; positivity)) (by positivity)
  have : ‖u‖ ≤ ‖u‖ * (|D| + 2) / (|D| + 3) := u.opNorm_le_of_unit_norm (by positivity) fun v l => by
    have n : ‖(|D| + 3) • v‖ ≤ |D| + 3 := by rw [norm_smul, l, mul_one, Real.norm_of_nonneg (by positivity)]
    have k1 := key _ n; have k2 := key (-((|D| + 3) • v)) (by rwa [norm_neg])
    simp only [map_neg, map_smul, smul_eq_mul] at k1 k2
    rw [le_div_iff₀ (by positivity), Real.norm_eq_abs]; obtain e | e := abs_choice (u v) <;> rw [e] <;> linarith
  rw [le_div_iff₀ (by positivity)] at this; linarith

end FormsAsCovers.Infinity.Unit

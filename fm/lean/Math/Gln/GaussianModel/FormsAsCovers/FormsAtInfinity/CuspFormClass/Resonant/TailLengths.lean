import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.VanishingSeriesShort
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.ResonantSeries

namespace FormsAsCovers.Infinity.True.ResonantSeries

open Newton Filter Topology
open FormsAsCovers.Infinity.Norm (Size by₁ Atlas Fibre Same Fn subst translateRescaleCLM translateRescaleMatrix)
open Polar (Words Weighs vectors inFrame pol convex_divisor_aux_of_bounded)
open Thom (IsHorizontalForm)
open scoped Matrix MatrixGroups ContDiff

variable {P : Type} {Y : Tests.Space P} {F : Fibre Y} {n d e : ℕ} {A : Atlas n F} {x : Point n} {w : ExteriorFockSpace (Idx n)} {c y₀ θ ρ t L : ℝ}

theorem words_coeff {N Q} {s : Finset (Idx n)} (h : Words (vectors N 1) s.card w c) (Q0 : 0 < Q) (le : ∀ a, ‖N (Pi.single a 1)‖ ≤ Q) : ‖w s‖ ≤ Q ^ s.card * c := by
  replace h := h.scale Q0 fun _ => Polar.vectors_scale Q0
  generalize Q ^ s.card * c = c at h
  induction s using Finset.induction_on generalizing w with
  | empty => exact h
  | insert a s m ih =>
    rw [Finset.card_insert_of_notMem m] at h
    obtain ⟨e, a, rfl⟩ : ∃ e b, a = idx e b := by obtain a | a := a; exacts [⟨false, a, rfl⟩, ⟨true, a, rfl⟩]
    have := ih (h (e, Pi.single a 1) (le a))
    rw [Polar.hook_apply, Fintype.sum_eq_single a fun _ z => by simp [z]] at this
    rcases mul_self_eq_one_iff.1 (ExteriorFockSpace.sortSign_sq (idx e a) s) with z | z <;> simpa [ExteriorFockSpace.contract_apply, m, z] using this

theorem words_norm {N Q} (h : Words (vectors N 1) d w c) (deg : HasDegree d w) (c0 : 0 ≤ c) (Q0 : 0 < Q) (le : ∀ a, ‖N (Pi.single a 1)‖ ≤ Q) : ‖w‖ ≤ Q ^ d * c := by
  refine (pi_norm_le_iff_of_nonempty _).2 fun s => ?_
  obtain ne | rfl := ne_or_eq s.card d
  exacts [by rw [deg s ne, norm_zero]; positivity, words_coeff h Q0 le]

theorem size_translate {γ} (mem : γ ∈ A.Γ) (s : Size (A.short (Norm.translate γ.1 x)) d w c) : Size (A.short x) d (subst (translateRescaleMatrix γ.1 1 1) w) c := by
  have der_move {h} := Norm.der_move (γ := γ.1) (h := h) (mul_one 1) norm_one
  have same (y) : Same A.Γ y (translateRescaleCLM γ.1 (1 * 1) (1 * 1) y) := ⟨γ, mem, _, _, by simp, rfl⟩
  have comm (c d y) : translateRescaleCLM γ.1 (1 * 1) (1 * 1) (rescale c d y) = rescale c d (translateRescaleCLM γ.1 (1 * 1) (1 * 1) y) := by
    simp only [Norm.translateRescaleCLM_apply, rescale, Norm.translate, Matrix.smul_vecMul, smul_comm c, smul_comm d]
  rw [show Norm.translate γ.1 x = translateRescaleCLM γ.1 (1 * 1) (1 * 1) x by simp [Norm.translateRescaleCLM_apply]] at s
  generalize translateRescaleCLM γ.1 (1 * 1) (1 * 1) = L, translateRescaleMatrix γ.1 1 1 = M at *
  refine one_mul c ▸ s.map (subst M) zero_le_one fun v e r c => mul_comm ‖c‖ 1 ▸ Size.smul ?_ c
  clear s; subst e
  induction v with
  | nil => simpa using Size.prod (S := A.short x) 1 [] rfl nofun
  | cons a v ih =>
    obtain ⟨⟨s, f, ⟨N, hN, t, cov, k⟩, rfl⟩, rest⟩ := List.forall_mem_cons.1 r
    let f' : Fn n := ⟨fun y => f.1 (L y), f.2.1.comp (L.restrictScalars ℝ).contDiff, fun c d e y => by simp only [comm, f.2.2 c d e]⟩
    rw [List.foldr_cons, Norm.subst_by₁]
    convert! (ih rest).cons (a := Norm.derivLinearMap x s f') ⟨s, f', ⟨_, L.continuous.tendsto x hN, t, fun p y m a => cov p _ m (A.same a (same y)),
      fun E m => (k E m).imp_right fun ⟨v, c, e⟩ => ⟨v, c, fun p y m a => e p _ m (A.same a (same y))⟩⟩, rfl⟩ with a
    show _ = Norm.der s a (fun y => Norm.cx f (L y)) x
    simp only [der_move (Norm.smooth f), map_one, one_mul]; rfl

theorem modest_right [NeZero n] {H l R K} {γ : SL(n, ℂ)} (nat : Tail.Natural H l x) (l0 : 0 < l) (g₁ : ∀ i k, ‖γ.1 i k‖ ≤ R) (g₂ : ∀ i k, ‖γ.1⁻¹ i k‖ ≤ R) (p : ‖x.2.1‖ = 1)
    (two : 2 ≤ K) (le : n * (H * l * R) ≤ K) : Single.Modest K (rightAt γ x) := by
  obtain ⟨dom, -, g, inv, -, α, -⟩ := (Polar.natural_iff l0).1 nat
  refine ⟨two, p, ((rightAt_mem γ x).2 dom).2, norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonempty _).2 fun i => (pi_norm_le_iff_of_nonempty _).2 fun k =>
    (Norm.norm_dot (g.1 i) (g₁ · k)).trans le, norm_prod_le_iff.2 ⟨p.trans_le (by linarith), (pi_norm_le_iff_of_nonempty _).2 fun k => (Norm.norm_dot α (g₁ · k)).trans le⟩⟩, fun i k => ?_⟩
  rw [rightAt_g, Matrix.mul_inv_rev]; exact (Norm.norm_dot (g₂ i) (inv.1 · k)).trans (by linarith)

theorem eventually_near [NeZero n] (h : A.WeakAtlasBound y₀) (d : ℕ) (H : ℝ) : ∀ᶠ C : ℕ in atTop, ∀ R ≥ 2, ∀ l ≥ 1, ∀ (x : Point n) (γ : SL(n, ℂ)), Tail.Natural H l x →
    ‖x.2.2 ᵥ* (Matrix.of x.1)⁻¹‖ ≤ 1 → (∀ i k, ‖γ.1 i k‖ ≤ R) → (∀ i k, ‖γ.1⁻¹ i k‖ ≤ R) → rightAt γ x ∈ A.Ω → ‖x.2.1‖ = 1 → 
    Real.exp (-R) ≤ Thom.rho (rightAt γ x) ∨ Single.IsUniform A →
    ∀ w, ∀ c ≥ 0, HasDegree d w → (∀ e, Norm.radial (rightAt γ x) e w = 0) → Weighs l x d (rightF γ w) c → Size (A.short (rightAt γ x)) d w (R ^ C * c) := by
  obtain ⟨k, frame⟩ := h.frame
  choose! q even using Single.IsUniform.modest (A := A)
  obtain ⟨a, ha⟩ := pol fun R => n * (H * (2 * H) * R)
  obtain ⟨b, hb⟩ := pol fun R => (n ^ 2 + 3) * R ^ a * (1 + n) * R
  filter_upwards [convex_divisor_aux_of_bounded fun R => Fintype.card (Finset (Idx n)) * ((2 * H * R ^ a) ^ d * (2 * H * (n * R) ^ d) * (R ^ b) ^ Fintype.card (Idx n) * ((R ^ b) ^ k) ^ d),
    convex_divisor_aux_of_bounded fun R => Fintype.card (Finset (Idx n)) * ((2 * H * R ^ a) ^ d * (2 * H * (n * R) ^ d) * ((2 * R ^ a) ^ q) ^ d)] with C hC hD R two l l1 x γ nat near g₁ g₂ mem p low w c c0 deg hor weighs
  have l0 : 0 < l := by linarith
  have one (a) : 1 ≤ R ^ a := one_le_pow₀ (one_le_two.trans two)
  obtain ⟨dom, s, g, inv, -, -, far⟩ := (Polar.natural_iff l0).1 nat
  have H0 := (norm_nonneg _).trans (Polar.size_parts s).1
  have lH : l ≤ 2 * H := by nlinarith
  replace inv (i k) : ‖(Matrix.of (rightAt γ x).1)⁻¹ i k‖ ≤ R ^ a := by
    rw [rightAt_g, Matrix.mul_inv_rev]; exact (Norm.norm_dot (g₂ i) (inv.1 · k)).trans (by grw [← ha R two, lH, mul_comm R])
  have bulk : Thom.bulk (rightAt γ x) ≤ 1 + n := add_le_add le_rfl ((Finset.sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _)
    (by grw [βC_right, βC_apply, norm_le_pi_norm, near])).trans (by simp))
  have B low : Norm.Bounds (R ^ b) (rightAt γ x) := (bounds_of ((rightAt_mem γ x).2 dom) p (one a) ((pi_norm_le_iff_of_nonempty _).2 fun i => (pi_norm_le_iff_of_nonempty _).2
    fun k => (Norm.norm_dot (g.1 i) (g₁ · k)).trans (by grw [← ha R two, lH])) inv (one_le_two.trans two) low).mono (by grw [bulk, hb R two])
  have le := words_norm (Q := l * R ^ a) (weighs.right (by have := NeZero.pos n; positivity) g₁ g₂).1 deg (by positivity) (by positivity) fun i =>
    (pi_norm_le_iff_of_nonempty _).2 <| by
      rintro (j | j) <;> simp only [Polar.inFrame_apply, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_of_nonneg l0.le]
      · gcongr; obtain i | i := i <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply, inv, zero_le_one.trans (one a)]
      · grw [inv_le_one_of_one_le₀ l1, ← one a, ← l1.le, Function.comp, norm_le_pi_norm (Pi.single i 1 : Period n → ℂ), Pi.norm_single, norm_one]
  obtain u | low := low.symm
  · exact ((even u mem (modest_right (K := 2 * R ^ a) nat l0 g₁ g₂ p (by linarith [one a]) (by grw [lH]; linarith [one a, ha R two]))).form hor deg
      ((norm_nonneg _).trans le) fun s _ => (norm_le_pi_norm w s).trans le).of_le (by grw [← hD R two, lH, lH]; exact le_of_eq (by ring))
  obtain ⟨i, fr⟩ := frame _ _ mem (B low)
  have unit (s : Finset (Idx n)) : ∏ a ∈ s, Norm.unitOf (rightAt γ x) a ≤ (R ^ b) ^ Fintype.card (Idx n) := by
    grw [← pow_le_pow_right₀ (one b) s.card_le_univ, ← Finset.prod_const]
    gcongr with a; exact fun _ _ => Norm.unitOf_nonneg _
    rcases a with (_ | _) | (_ | _) <;> first | exact one b | exact (norm_snd_le (rightAt γ x).2).trans ((norm_snd_le _).trans (B low).norm)
  exact (fr.form hor deg fun s => mul_le_mul ((norm_le_pi_norm w s).trans le) (unit s) (Finset.prod_nonneg fun _ _ => Norm.unitOf_nonneg _) (by positivity)).of_le
    (by grw [← hC R two, lH, lH]; exact le_of_eq (by ring))

variable (A) in
structure Spot (x : Point n) (t L : ℝ) : Prop where
  mem : x ∈ A.Ω
  size : size x ≤ 9
  pos : 0 < t
  one : t ≤ 1
  small : ‖yAt x‖ ≤ t
  base : Beside A t x ∨ ∀ e, Size (A.short x) 1 (by₁ (Thom.dyCovector e x) exteriorUnit) (L * t)
  unit : ‖x.2.1‖ = 1
  two : 2 ≤ L
  low : Real.exp (-L) ≤ Thom.rho x ∨ Single.IsUniform A

theorem Spot.inDom (h : Spot A x t L) : x ∈ dom n := ⟨(A.ne h.mem).1, (A.ne h.mem).2.2⟩

theorem Spot.of (h : Beside A t x) (unit : ‖x.2.1‖ = 1) (two : 2 ≤ L) (low : Real.exp (-L) ≤ Thom.rho x) : Spot A x t L :=
  ⟨h.mem, h.size_le unit, h.pos, h.one, h.eq.trans_le (pow_le_of_le_one h.pos.le h.one (by simp)), .inl h, unit, two, .inl low⟩

structure Short (A : Atlas n F) (θ : ℝ) (d e : ℕ) (X : ℕ → Point n → ExteriorFockSpace (Idx n)) : Prop where
  le : ∀ᶠ b : ℕ in atTop, ∀ {x t L}, Spot A x t L → ∀ j, Size (A.short x) d (X j x) (L ^ b * (t ^ e * θ ^ j))
  null (x : Point n) : Tendsto (X · x) atTop (𝓝 0)

def Trails (ht : SL(n, ℂ) → ℝ) (θ ρ : ℝ) (e : ℕ) (X : ℕ → ℂ → Forms n) : Prop := ∀ L H, ∃ C, ∀ j γ l x, 1 ≤ l → Tail.Natural H l x →
  ‖Tail.word l x L (right γ (X j (detAt x)) x)‖ ≤ C * (ht γ * (‖yAt x‖ ^ e * (θ ^ j / l ^ ρ)))

variable {ht : SL(n, ℂ) → ℝ} {X : ℕ → ℂ → Forms n}

theorem Trails.words (h : Trails ht θ ρ e X) (pos : ∀ g, 0 < ht g) (θ0 : 0 < θ) (H d) : ∃ C ≥ 0, ∀ j γ l x, 1 ≤ l → Tail.Natural H l x →
    Words (vectors (inFrame l x) 1) d (right γ (X j (detAt x)) x) (C * (ht γ * (‖yAt x‖ ^ e * (θ ^ j / l ^ ρ)))) :=
  ((eventually_ge_atTop 0).and (Polar.words_of_word (I := ℕ × SL(n, ℂ) × {a : ℝ × Point n // 1 ≤ a.1 ∧ Tail.Natural H a.1 a.2})
    (w := fun a => right a.2.1 (X a.1 (detAt a.2.2.1.2)) a.2.2.1.2) (l := (·.2.2.1.1)) (x := (·.2.2.1.2))
    (b := fun a => ht a.2.1 * (‖yAt a.2.2.1.2‖ ^ e * (θ ^ a.1 / a.2.2.1.1 ^ ρ))) (fun a => by have := a.2.2.2.1; have := pos a.2.1; positivity)
    (fun L => (h L H).imp fun _ h a => h _ _ _ _ a.2.2.2.1 a.2.2.2.2) (fun a u => (Polar.per_inverse (by linarith [a.2.2.2.1]) a.2.2.2.2.mem.2 u).1) d)).exists.imp
    fun _ => .imp_right fun h j γ l x a b => h (j, γ, ⟨(l, x), a, b⟩)

theorem rightF_one (w : ExteriorFockSpace (Idx n)) : rightF 1 w = w := by
  induction w using ExteriorFockSpace.induction with
  | one => simp [rightF]
  | add _ _ a b => simp [a, b]
  | smul _ _ a => simp [a]
  | step a w h =>
    obtain ⟨e, a, rfl⟩ : ∃ e b, a = idx e b := by obtain a | a := a; exacts [⟨false, a, rfl⟩, ⟨true, a, rfl⟩]
    simp [rightF_wedge, h, onPeriods, Matrix.one_apply, apply_ite (tw e), -Fintype.sum_sum_type]

theorem Trails.summable (h : Trails ht θ ρ e X) (pos : ∀ g, 0 < ht g) (hθ : θ ∈ Set.Ioo 0 1) (deg : ∀ j, ∀ b ≠ 0, IsDegree d (X j b)) (x) :
    Summable fun j => X j (detAt x) x := by
  by_cases hx : x ∈ dom n
  swap; · simp [Forms.apply_of_notMem _ hx]
  obtain ⟨H, H1, s, atom⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (size x)).and (eventually_all.2 fun a => eventually_ge_atTop ‖Tail.atom a 1 x‖))).exists
  obtain ⟨Q, Q0, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun a => eventually_ge_atTop ‖inFrame 1 x (Pi.single a 1)‖)).exists
  obtain ⟨C, C0, words⟩ := h.words pos hθ.1 H d
  have := pos 1; have := hθ.1
  refine .of_norm_bounded ((summable_geometric_of_lt_one hθ.1.le hθ.2).mul_left (Q ^ d * C * ht 1 * ‖yAt x‖ ^ e)) fun j => ?_
  have := words j 1 1 x le_rfl ⟨hx, s, atom, by grw [← H1]; simp⟩
  rw [right_apply, rightF_one, show rightAt 1 x = x by simp [Polar.rightAt_eq]] at this
  simpa [mul_assoc] using words_norm this (deg j _ hx.2 _) (by positivity) Q0 le

theorem domain_right {γ} (δ) : rightAt γ x ∈ Polar.domain n y₀ → rightAt δ x ∈ Polar.domain n y₀ := fun ⟨p, α, det, small⟩ =>
  ⟨p, fun z => α (show x.2.2 ᵥ* γ.1 = 0 by rw [Matrix.eq_zero_of_vecMul_eq_zero (v := x.2.2) (δ.2.trans_ne one_ne_zero) z, Matrix.zero_vecMul]),
    by simpa using det, by simpa using small⟩

variable (A ht) in
def IsSharpPolarisation (d : ℕ) (ρ : ℝ) : Prop := ∀ {θ e X}, θ ∈ Set.Ioo 0 1 → (∀ j, ∀ b ≠ 0, IsHorizontalForm d (X j b)) → (∀ j b, ∀ γ ∈ A.Γ, right γ (X j b) = X j b) → Trails ht θ ρ e X →
  Short A θ d e fun j x => X j (detAt x) x

theorem eventually_isSharpPolarisation [Grand.Limit.Divisors P] [NeZero n] {L : Polar.Labels n P} {N κ} (h : L.IsAtlas A N κ y₀) (lt : d < ρ) :
    ∀ᶠ a in atTop, ∀ {ht}, (∀ g, 0 < ht g) → Polar.Reduces A.Γ ht a → IsSharpPolarisation A ht d ρ := by
  obtain ⟨H, cartan⟩ := Polar.exists_cartan n 9
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (sub_pos.2 lt) d
  filter_upwards [h.exists_size d ε0 H 1, eventually_near h.crude d H] with a far near ht pos ⟨E, reduces⟩ θ e X hθ hor fixed trails
  have θ0 := hθ.1
  refine ⟨?_, fun x => (trails.summable pos hθ (fun j b z => (hor j b z).1) x).tendsto_atTop_zero⟩
  obtain ⟨C, C0, words⟩ := trails.words pos θ0 H d
  filter_upwards [convex_divisor_aux_of_bounded fun L => C * E * L ^ a] with b big y t L s j
  replace hor := hor j _ s.inDom.2
  obtain ⟨l, l1, x, g, nat, eq⟩ := cartan y s.inDom s.size
  obtain ⟨γ, m, R, two, g₁, g₂, le⟩ := reduces g
  rw [← Thom.fixedBy_of (γ := γ) (w := X j (detAt y)) (fun x => by rw [← right_apply, fixed _ _ γ m]) y]
  refine size_translate m ?_
  subst eq
  rw [show Norm.translate γ.1 (rightAt g x) = rightAt (g * γ) x by change rightAt γ _ = _; simp [Polar.rightAt_eq, Polar.move_move]]
  generalize g * γ = δ at g₁ g₂ le
  have := pos δ; have := s.pos; have L2 := s.two; have l0 : 0 < l := by linarith
  replace words := words j δ l x l1 nat
  rw [right_apply, ← detAt_right g, ← yAt_right g] at words
  replace words := words.mono le_rfl (show _ ≤ C * (ht δ * (t ^ e * (θ ^ j / l ^ ρ))) by grw [s.small])
  have weighs : Weighs l x d _ _ := ⟨words.mono le_rfl (le_mul_of_one_le_left (by positivity) l1), words.mono (fun _ => And.left) le_rfl⟩
  have low : Real.exp (-(R * L)) ≤ Thom.rho (rightAt δ x) ∨ _ := s.low.imp_left fun low => le_trans (Real.exp_le_exp.2 (by nlinarith)) (low.trans (by simp [Thom.rho]))
  have mem : rightAt δ x ∈ A.Ω := h.domain ▸ domain_right δ (h.domain ▸ s.mem)
  have up : R ≤ R * L := by nlinarith
  replace g₁ (i k) := (g₁ i k).trans up; replace g₂ (i k) := (g₂ i k).trans up
  refine Size.of_le (c := (R * L) ^ a * (l ^ ((1 + ε) * d) * (C * (ht δ * (t ^ e * (θ ^ j / l ^ ρ)))))) ?_ ?_
  · obtain k | k := le_total 1 ‖x.2.2 ᵥ* (Matrix.of x.1)⁻¹‖
    · exact far _ (two.trans up) l l1 x δ nat (by rwa [one_mul]) g₁ g₂ mem _ _ (by positivity) (hor.1 _) (hor.radial _) weighs
    · exact (near _ (two.trans up) l l1 x δ nat k g₁ g₂ mem s.unit low _ _ (by positivity) (hor.1 _) (hor.radial _) weighs).of_le
        (by grw [← Real.one_le_rpow (z := (1 + ε) * d) l1 (by positivity), one_mul])
  grw [← big L L2, ← le, Real.rpow_le_rpow_of_exponent_le l1 (show (1 + ε) * d ≤ ρ by linarith), mul_pow]
  exact le_of_eq (by field_simp)

end FormsAsCovers.Infinity.True.ResonantSeries

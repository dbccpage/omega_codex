import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
noncomputable section
open Filter Topology ArtinSoluble.C.Rec ArtinSoluble.C.Rec.Disc
open scoped Nat
namespace ArtinSoluble.Z.K.ResidueDiscCover
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {ι G V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [T2Space V]

variable (p ι G V) in
structure Frame where
  D : Disc p ι G
  v : V →+ G
  q : ι → G →+ ℂ_[p]
  zeros : D.IsZeros (fun i => q i) v
  mor : ∀ y (j : ℕ), j ≠ 0 → D.IsMor D ⊤ (y + j • ·) ∧ ∃ ψ, D.IsMor D ⊤ ψ ∧ ∀ x, y + j • ψ x = x ∧ ψ (y + j • x) = x
  homeo : ∀ j : ℕ, j ≠ 0 → IsHomeomorph fun a : V => j • a
  rad_zero : D.rad 0 = 0
  m : ℕ
  m_ne : m ≠ 0
  m_lt : ‖(m : ℂ_[p])‖ < 1
  contract : ∀ x, D.rad (m • x) ≤ D.rad x ^ 2
  Λ : OpenAddSubgroup V
  compact : IsCompact (Λ : Set V)

namespace Frame
variable (S : Frame p ι G V) {Ψ : V → ℂ_[p]} {g : G → ℂ_[p]} {j : ℕ} {ρ : ℝ} (e : ι → ℕ)

theorem eq_zero {x} (h : S.D.rad x ≤ 0) : x = 0 := S.D.inj <| funext fun i => AddChar.ext _ _ fun b => by
  obtain rfl | n := eq_or_ne b 0
  · simp
  have (y) (h : S.D.rad y ≤ 0) : S.D.T y i b = 0 := by
    rw [← norm_eq_zero, norm_addChar, ((ReciprocityFractions.le_rad y i).trans h).antisymm (norm_nonneg _), Real.zero_rpow (by simpa using n)]
  rw [this x h, this 0 S.rad_zero.le]

theorem rad_pow (x) (N : ℕ) : S.D.rad (S.m ^ N • x) ≤ S.D.rad x ^ N := by
  refine le_trans ?_ (pow_le_pow_of_le_one (a := S.D.rad x) (norm_nonneg _) (S.D.rad_lt x).le N.lt_two_pow_self.le)
  induction N with
  | zero => simp
  | succ N h =>
    rw [pow_succ', mul_smul, pow_succ, pow_mul]
    exact (S.contract _).trans (pow_le_pow_left₀ (norm_nonneg _) h _)

theorem shrink (h : ρ < 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ x, S.D.rad x ≤ ρ → S.D.rad (S.m ^ N • x) < ε := by
  obtain ⟨r, r0, r1, le⟩ := Ser.exists_rho h
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).eventually_lt_const hε] with N h x hx
  exact ((S.rad_pow x N).trans (pow_le_pow_left₀ (norm_nonneg _) (hx.trans le) _)).trans_lt h

theorem absorb {K U : Set V} (c : IsCompact K) (h : U ∈ 𝓝 0) : ∀ᶠ N : ℕ in atTop, ∀ a ∈ K, S.m ^ N • a ∈ U := by
  have C : Continuous fun a => S.D.rad (S.v a) := (continuous_pi fun i => S.zeros.cont i 1).norm
  obtain ⟨b, -, hb⟩ := (c.insert 0).exists_isMaxOn (by simp) C.continuousOn
  obtain ⟨ε, ε0, hε⟩ := ((S.zeros.proper _ one_half_lt_one).diff (isOpen_interior (s := U))).exists_forall_le' C.continuousOn (a := 0)
    fun a m => not_le.1 fun l => m.2 (by rwa [S.zeros.inj ((S.eq_zero l).trans S.v.map_zero.symm), mem_interior_iff_mem_nhds])
  filter_upwards [S.shrink (S.D.rad_lt (S.v b)) (lt_min ε0 one_half_pos)] with N h a m
  have := h _ (hb (.inr m))
  rw [← map_nsmul, lt_min_iff] at this
  exact interior_subset (by_contra fun n => this.1.not_ge (hε _ ⟨this.2.le, n⟩))

variable (p V) in
def locallyConstantCompactSupport : Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := {Ψ | IsLocallyConstant Ψ ∧ HasCompactSupport Ψ}
  zero_mem' := ⟨.const 0, .zero⟩
  add_mem' a b := ⟨a.1.add b.1, a.2.add b.2⟩
  smul_mem' c _ h := ⟨h.1.comp (c * ·), h.2.comp_left (g := (c * ·)) (mul_zero c)⟩

theorem ind_mem {U : Set V} (c : IsCompact U) (o : IsOpen U) : U.indicator 1 ∈ locallyConstantCompactSupport p V :=
  ⟨(LocallyConstant.charFn ℂ_[p] ⟨c.isClosed, o⟩).2, .intro c fun _ h => Set.indicator_of_notMem h _⟩

include S in
theorem affine (a : V) (h : j ≠ 0) : IsHomeomorph fun x => a + j • x := (Homeomorph.addLeft a).isHomeomorph.comp (S.homeo j h)

include S in
theorem aff_mem (m : Ψ ∈ locallyConstantCompactSupport p V) (a : V) (h : j ≠ 0) : (fun x => Ψ (a + j • x)) ∈ locallyConstantCompactSupport p V :=
  ⟨m.1.comp_continuous (S.affine a h).continuous, m.2.comp_isClosedEmbedding (S.affine a h).isClosedEmbedding⟩

theorem ok (h : Ψ ∈ locallyConstantCompactSupport p V) (hg : g ∈ S.D.hol) : S.D.FractionHypotheses (fun i => ⇑(S.q i) ^ (e i + 1)) S.v Ψ g 1 :=
  ⟨S.zeros.pow fun _ => Nat.succ_ne_zero _, h.1, h.2, hg, one_mem _, by simp⟩

def fr (g : G → ℂ_[p]) : (V → ℂ_[p]) →ₗ[ℂ_[p]] M p ι :=
  Classical.epsilon fun l => ∀ Ψ ∈ locallyConstantCompactSupport p V, l Ψ = S.D.frac (fun i => ⇑(S.q i) ^ (e i + 1)) S.v Ψ g 1

theorem fr_eq (h : Ψ ∈ locallyConstantCompactSupport p V) (hg : g ∈ S.D.hol) : S.fr e g Ψ = S.D.frac (fun i => ⇑(S.q i) ^ (e i + 1)) S.v Ψ g 1 := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := locallyConstantCompactSupport p V) ⟨⟨fun Ψ => S.D.frac (fun i => ⇑(S.q i) ^ (e i + 1)) S.v Ψ.1 g 1,
    fun a b => (S.ok e a.2 hg).frac_add (S.ok e b.2 hg)⟩, fun c a => (S.ok e a.2 hg).frac_smul c⟩
  exact Classical.epsilon_spec (p := fun l : (V → ℂ_[p]) →ₗ[ℂ_[p]] M p ι =>
    ∀ Ψ ∈ locallyConstantCompactSupport p V, l Ψ = S.D.frac (fun i => ⇑(S.q i) ^ (e i + 1)) S.v Ψ g 1) ⟨l, fun Ψ h => LinearMap.congr_fun hl ⟨Ψ, h⟩⟩ Ψ h

theorem mul_fr (h : Ψ ∈ locallyConstantCompactSupport p V) (hg : g ∈ S.D.hol) : S.D.mul g (S.fr e 1 Ψ) = S.fr e g Ψ := by
  rw [S.fr_eq e h hg, S.fr_eq e h (one_mem _), (S.ok e h (one_mem _)).mul_frac hg, mul_one]

theorem isFin (h : Ψ ∈ locallyConstantCompactSupport p V) : S.D.IsFin (S.fr e 1 Ψ) := S.fr_eq e h (one_mem _) ▸ (S.ok e h (one_mem _)).isFin

theorem norm_aff (m : Ψ ∈ locallyConstantCompactSupport p V) (hg : g ∈ S.D.hol) (a : V) (h : j ≠ 0) :
    ‖S.fr e (fun x => g (S.v a + j • x)) fun x => Ψ (a + j • x)‖ = ‖(j : ℂ_[p])‖ ^ (∑ i, (e i + 1)) * ‖S.fr e g Ψ‖ := by
  obtain ⟨m1, ψ, m2, i⟩ := S.mor (S.v a) j h
  have A := m1.isAdic m2 fun x => (i x).2
  have B := m2.isAdic m1 fun x => (i x).1
  have iso (α) : ‖S.D.pull S.D (S.v a + j • ·) α‖ = ‖α‖ := (A.norm_pull_le α).antisymm <| by
    refine le_of_eq_of_le (congrArg _ ?_) (B.norm_pull_le _)
    have := A.pull_comp B
    rw [show (S.v a + j • ·) ∘ ψ = id from funext fun x => (i x).1, pull_id] at this
    exact congrArg (· α) this
  have g' : (fun x => g (S.v a + j • x)) ∈ S.D.hol := m1.comp_mem hg
  have o := S.ok e (S.aff_mem m a h) g'
  let d : Matrix ι ι (G → ℂ_[p]) := .diagonal fun i _ => j ^ (e i + 1)
  have E : (fun i => (⇑(S.q i) ^ (e i + 1)) ∘ (S.v a + j • ·)) = d.mulVec fun i => ⇑(S.q i) ^ (e i + 1) := by
    ext i x; simp [d, Matrix.mulVec_diagonal, S.zeros.zero i a, mul_pow]
  have o' : S.D.FractionHypotheses (fun i => (⇑(S.q i) ^ (e i + 1)) ∘ (S.v a + j • ·)) S.v (fun x => Ψ (a + j • x)) (fun x => g (S.v a + j • x)) 1 :=
    { o with zeros := ⟨fun i => m1.comp_mem (o.zeros.mem i), fun i b => by simp [S.zeros.zero], S.zeros.inj, S.zeros.cont, S.zeros.proper,
      fun ρ l U b t => o.zeros.near ρ l U b fun i => by
        simpa [S.zeros.zero, mul_pow, h, Pi.pow_def] using (t i).const_mul ((j : ℂ_[p]) ^ (e i + 1))⁻¹⟩ }
  have P := (S.ok e m hg).pull_frac (s := (a + j • ·)) A (by ext; simp) o'
  rw [E] at P o'
  have c := ReciprocityFractions.cmem (D := S.D) ((j : ℂ_[p]) ^ ∑ i, (e i + 1))
  rw [← iso (S.fr e g Ψ), S.fr_eq e m hg, P, ← norm_pow, ← norm_smul, ← S.D.mul_const, S.fr_eq e (S.aff_mem m a h) g']
  refine congrArg _ ((o'.mul_frac c).trans (FractionHypotheses.frac_congr (fun i l => ?_) o { o' with num := mul_mem c g' } (ReciprocityFractions.ofEq (zero_mem _) ?_))).symm
  · exact ite_mem.2 ⟨fun _ => ReciprocityFractions.cmem _, fun _ => zero_mem _⟩
  · ext; simp [d, Finset.prod_pow_eq_pow_sum]

def ball (a : V) (N : ℕ) : Set V := (a + S.m ^ N • ·) '' S.Λ

theorem isOpen_ball (a N) : IsOpen (S.ball a N) := (S.affine a (pow_ne_zero _ S.m_ne)).isOpenMap _ S.Λ.isOpen

theorem ball_mem (a N) : (S.ball a N).indicator 1 ∈ locallyConstantCompactSupport p V := ind_mem (S.compact.image (by fun_prop)) (S.isOpen_ball a N)

theorem ev_const (h : IsLocallyConstant Ψ) (a) : ∀ᶠ N in atTop, (S.ball a N).indicator Ψ = Ψ a • (S.ball a N).indicator 1 := by
  filter_upwards [S.absorb S.compact ((h.comp_continuous (continuous_const_add a)).eventually_eq 0)] with N h
  ext x
  by_cases m : x ∈ S.ball a N <;> simp [m]
  obtain ⟨b, m, rfl⟩ := m
  simpa using h b m

theorem of_balls (l : (V → ℂ_[p]) →ₗ[ℂ_[p]] M p ι) (m : Ψ ∈ locallyConstantCompactSupport p V)
    (h : ∀ a, Ψ a ≠ 0 → Tendsto (fun N => l ((S.ball a N).indicator 1)) atTop (𝓝 0)) : l Ψ = 0 := by
  classical
  by_contra n
  rw [← ne_eq, ← norm_pos_iff] at n
  have (a : V) : ∃ N, ‖l ((S.ball a N).indicator Ψ)‖ < ‖l Ψ‖ := by
    have : Tendsto (fun N => ‖Ψ a • l ((S.ball a N).indicator 1)‖) atTop (𝓝 0) := by
      by_cases z : Ψ a = 0
      · simp [z]
      · simpa using ((h a z).const_smul (Ψ a)).norm
    exact ((this.eventually_lt_const n).and (S.ev_const m.1 a)).exists.imp fun N h => by rw [h.2, map_smul]; exact h.1
  choose N hN using this
  obtain ⟨s, hs⟩ := m.2.elim_finite_subcover _ (fun a => S.isOpen_ball a (N a)) fun a _ => Set.mem_iUnion.2 ⟨a, 0, zero_mem _, by simp⟩
  suffices ‖l ((⋃ a ∈ s, S.ball a (N a)).indicator Ψ)‖ < ‖l Ψ‖ by
    rw [Set.indicator_eq_self.2 (subset_closure.trans hs)] at this; exact this.false
  refine Finset.induction_on_max_value N s (by simpa [← Pi.zero_def] using n) fun a s _ le ih => ?_
  rw [Finset.set_biUnion_insert]
  by_cases d : Disjoint (S.ball a (N a)) (⋃ a ∈ s, S.ball a (N a))
  · rw [Set.indicator_union_of_disjoint d, ← Pi.add_def, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hN a) ih)
  rwa [Set.union_eq_right.2]
  obtain ⟨_, ⟨x, hx, rfl⟩, d⟩ := Set.not_disjoint_iff.1 d
  obtain ⟨b, m, y, hy, e⟩ := Set.mem_iUnion₂.1 d
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, hc⟩ := pow_dvd_pow S.m (le b m)
  refine Set.mem_iUnion₂.2 ⟨b, m, y + c • (z - x), add_mem hy (nsmul_mem (sub_mem hz hx) _), ?_⟩
  dsimp only at e ⊢
  rw [smul_add, ← add_assoc, e, smul_smul, ← hc, smul_sub]; abel

def Flat (g : G → ℂ_[p]) (y : G) (r : ℕ) : Prop :=
  ∀ ρ < 1, ∃ C, ∀ᶠ N : ℕ in atTop, ∀ x, S.D.rad x ≤ ρ → ‖g (y + S.m ^ N • x)‖ ≤ C * (‖(S.m : ℂ_[p])‖ ^ N) ^ r

theorem m_pos : 0 < ‖(S.m : ℂ_[p])‖ := by simpa using S.m_ne

theorem null (hg : g ∈ S.D.hol) {a} (h : S.Flat g (S.v a) (∑ i, (e i + 1) + 1)) :
    Tendsto (fun N => S.fr e g ((S.ball a N).indicator 1)) atTop (𝓝 0) := by
  have I := ind_mem (p := p) S.compact S.Λ.isOpen
  obtain ⟨ρ, l, B, hB⟩ := (S.isFin e I).norm_mul_le
  obtain ⟨C, h⟩ := h ρ l
  refine squeeze_zero_norm' (h.mono fun N h => ?_) (mul_zero (B * C) ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one S.m_pos.le S.m_lt).const_mul (B * C))
  have n := pow_ne_zero N S.m_ne
  have g' : (fun x => g (S.v a + S.m ^ N • x)) ∈ S.D.hol := (S.mor _ _ n).1.comp_mem hg
  have := hB _ g' _ h
  rw [S.mul_fr e I g', show (S.Λ : Set V).indicator 1 = fun x => (S.ball a N).indicator (1 : V → ℂ_[p]) (a + S.m ^ N • x) from
    funext fun x => (Set.indicator_image (f := 1) (S.affine a n).injective).symm, S.norm_aff e (S.ball_mem a N) hg a n, Nat.cast_pow, norm_pow] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by ring)) (pow_pos (pow_pos S.m_pos _) _)

theorem flat {y r} (h : (fun x => g (y + x)) =O[(𝓝 0).comap S.D.rad] fun x => ‖(S.q · x)‖ ^ r) : S.Flat g y r := fun ρ l => by
  obtain ⟨C, C0, h⟩ := h.exists_pos
  obtain ⟨ε, ε0, h⟩ := (Metric.nhds_basis_ball.comap _).eventually_iff.1 h.bound
  choose B hB using fun i => exists_bound (S.zeros.mem i) l
  refine ⟨C * ‖B‖ ^ r, (S.shrink l ε0).mono fun N s x m => (h (by simpa [rad] using s x m)).trans ?_⟩
  rw [norm_pow, norm_norm, mul_assoc, ← mul_pow]
  gcongr
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [map_nsmul, nsmul_eq_mul', norm_mul, Nat.cast_pow, norm_pow]
  gcongr
  exact (hB i x m).trans ((Real.le_norm_self _).trans (norm_le_pi_norm B i))

def Step (g : G → ℂ_[p]) : Prop := ∀ Ψ ∈ locallyConstantCompactSupport p V, S.D.mul g (S.fr 0 1 Ψ) = S.fr 0 1 (g ∘ S.v * Ψ)

theorem step (hg : g ∈ S.D.hol) (c : IsLocallyConstant (g ∘ S.v))
    (h : ∀ a r, ∃ u ∈ S.D.ideal fun i => S.q i, S.Flat (g - (fun _ => g (S.v a)) - u) (S.v a) (r + 1)) : S.Step g := fun Ψ m => by
  rw [S.mul_fr 0 m hg, ← sub_eq_zero]
  refine S.of_balls (S.fr 0 g - S.fr 0 1 ∘ₗ .mulLeft _ (g ∘ S.v)) m fun a _ => ?_
  obtain ⟨u, hu, h⟩ := h a (∑ i, ((0 : ι → ℕ) i + 1))
  have g1 := sub_mem hg (ReciprocityFractions.cmem (g (S.v a)))
  have g2 := sub_mem g1 (ReciprocityFractions.toHol hu S.zeros.mem)
  refine (S.null 0 g2 h).congr' ((S.ev_const c a).mono fun N e => ?_)
  have b := S.ball_mem a N
  have A := FractionHypotheses.frac_congr (A := 1) (fun _ _ => ite_mem.2 ⟨fun _ => one_mem _, fun _ => zero_mem _⟩) (S.ok 0 b g2)
    (u' := g - fun _ => g (S.v a)) (w' := 1)
  rw [Matrix.one_mulVec, ← S.fr_eq 0 b g1, ← S.fr_eq 0 b g2] at A
  have B := (S.isFin 0 b).add_mul g1 (ReciprocityFractions.cmem (g (S.v a)))
  rw [sub_add_cancel, S.D.mul_const, S.mul_fr 0 b hg, S.mul_fr 0 b g1, A (S.ok 0 b g1) (by simpa using hu)] at B
  have : g ∘ S.v * (S.ball a N).indicator 1 = (S.ball a N).indicator (g ∘ S.v) := by ext; simp [Set.indicator]
  simp [B, this, e]

def SimpleFractionsDense : Prop := ∀ α, ∀ ε > 0, ∃ Ψ ∈ locallyConstantCompactSupport p V, ‖α - S.fr 0 1 Ψ‖ ≤ ε

theorem le_iff {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] {α β : E} {ε : ℝ} (h : ‖α - β‖ ≤ ε) : ‖α‖ ≤ ε ↔ ‖β‖ ≤ ε :=
  ⟨fun k => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_sub_rev β α).trans_le h) k),
    fun k => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)⟩

theorem detect (D : Disc p ι G) (h : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ α, ∃ δ > 0, ∀ g ∈ D.int, ‖D.mul g α‖ ≤ δ → ∀ x, D.rad x ≤ ρ → ‖g x‖ ≤ ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε h
  obtain ⟨c, c0, hc⟩ := NormedField.exists_norm_lt ℂ_[p] (lt_min hε one_pos)
  rw [lt_min_iff] at hc
  have s := (isSys_pows (D := D) ⟨1, fun _ => one_pos⟩).pow fun _ => N
  refine ⟨D.inv fun i => D.pows 1 i ^ N, _, c0, fun g m b x l => ?_⟩
  obtain ⟨r, hr, i⟩ := (s.norm_le_iff (mem_hol m) c).1 b
  obtain ⟨u, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (s.mem_span_int (g := g - c • r) (sub_mem m (mul_mem (const_mem hc.2.le) hr)) i)
  rw [← eq_sub_iff_add_eq.1 e, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact Ser.add_le' (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun i _ => Symb.mul_le (Symb.le_one (u i).2 x)
    ((norm_pow (D.T x i 1) N).trans_le ((pow_le_pow_left₀ (norm_nonneg _) ((ReciprocityFractions.le_rad x i).trans l) _).trans hN.le))) (Symb.mul_le (Symb.le_one hr x) hc.1.le)

theorem endo_zero (d : S.SimpleFractionsDense) (ψ : G →+ G) (m : S.D.IsMor S.D ⊤ ψ) (z : ∀ a, ψ (S.v a) = 0) (x) : ψ x = 0 := by
  refine S.eq_zero (ReciprocityFractions.rad_le.2 ⟨le_rfl, fun i => le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_⟩)
  obtain ⟨α, δ, δ0, H⟩ := detect S.D (S.D.rad_lt x) hε
  obtain ⟨Ψ, s, l⟩ := d α δ δ0
  refine H _ (m.int i 1) ((le_iff (Symb.norm_mul_sub (m.int i 1) l)).2 ?_) x le_rfl
  rw [S.mul_fr 0 s (m i 1), S.of_balls _ s fun a _ => S.null 0 (m i 1) fun ρ l => ?_]
  · simpa using δ0.le
  generalize ∑ i, ((0 : ι → ℕ) i + 1) + 1 = r
  obtain ⟨ρ', l, b⟩ := m.rad_le l
  have c := pow_pos S.m_pos r
  obtain ⟨N, h⟩ := (S.shrink l c).exists
  refine ⟨((‖(S.m : ℂ_[p])‖ ^ r) ^ N)⁻¹, (eventually_ge_atTop N).mono fun K le x hx => (ReciprocityFractions.le_rad _ _).trans ?_⟩
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [map_add, z, zero_add, map_nsmul, pow_add, mul_nsmul, pow_right_comm _ (N + K), pow_add, inv_mul_cancel_left₀ (pow_pos c N).ne']
  exact (S.rad_pow _ K).trans (pow_le_pow_left₀ (norm_nonneg _) (h _ (b x hx)).le _)

end Frame
end ArtinSoluble.Z.K.ResidueDiscCover

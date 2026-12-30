import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.Tilt
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed pow_tendsto exists_lim_pow shift_mono q_ne)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ}
  {s t : X → TiltCp p} {φ : X → Y}

theorem ppow_add (n : ℕ) (l : ℤ) : ppow p (n + l) = p ^ n • ppow p l := by
  ext; simp [ppow, zpow_add₀ (pQ (p := p)), Ser.coe_nat]

theorem exists_eq_nsmul_ppow_neg (a : PInvertedNaturals p) : ∃ m n : ℕ, a = m • ppow p (-n) := by
  obtain ⟨n, m, h⟩ := a.2
  exact ⟨m, n, by ext; simp [ppow, Ser.coe_nat, ← h, hp.1.ne_zero]⟩

theorem exists_co (t : AddChar (PInvertedNaturals p) ℂ_[p]) : ∃ u, ∀ l, t (ppow p l) = sharp (frobeniusZPow p l u) := by
  obtain ⟨u, hu⟩ := exists_roots (u := fun n => t (ppow p (-n))) fun n => by
    rw [show (-n : ℤ) = (1 : ℕ) + -(n + 1 : ℕ) by omega, ppow_add, t.map_nsmul_eq_pow, pow_one]
  refine ⟨u, fun l => ?_⟩
  rw [← l.toNat_sub_toNat_neg, sub_eq_add_neg, ppow_add, t.map_nsmul_eq_pow, ← hu, ← map_pow, frobenius_pow_prime_pow]

variable (D) in
def co (x : X) (i : ι) : TiltCp p := (exists_co (D.T x i)).choose

omit [Fintype ι] in
theorem T_eq (x i l) : D.T x i (ppow p l) = sharp (frobeniusZPow p l (co D x i)) := (exists_co (D.T x i)).choose_spec l

theorem rad_eq (x) : D.rad x = ‖co D x‖ := by
  have h i : ‖D.T x i 1‖₊ = ‖co D x i‖₊ := NNReal.eq ((congrArg norm (T_eq x i 0)).trans (norm_sharp _))
  simp only [Disc.rad, Pi.norm_def, h]

theorem co_le (x i) : ‖co D x i‖ ≤ D.rad x := rad_eq (D := D) x ▸ norm_le_pi_norm _ i
variable (D) in
theorem co_lt (x i) : ‖co D x i‖ < 1 := (co_le x i).trans_lt (D.rad_lt x)

theorem co_inj : Function.Injective (co D) := fun x y h => D.inj <| funext fun i => AddChar.ext _ _ fun a => by
  obtain ⟨m, n, rfl⟩ := exists_eq_nsmul_ppow_neg a
  simp only [AddChar.map_nsmul_eq_pow, T_eq, h]

variable (D) in
theorem co_surj {u : ι → TiltCp p} (h : ∀ i, ‖u i‖ < 1) : ∃ x, co D x = u := by
  choose t ht using fun i => (existsUnique_addChar (fun n => sharp (frobeniusZPow p (-n) (u i))) fun n => by rw [← map_pow, root_succ]).exists
  obtain ⟨x, rfl⟩ := D.surj t fun i => (congrArg norm (ht i 0)).trans_lt (sharp_lt (h i) _)
  exact ⟨x, funext fun i => sharp_ext fun n => by rw [← T_eq, ht]⟩

theorem tendsto_of_co {f} (hf : f ∈ D.hol) {S : Type} {l : Filter S} {x : S → X} {y : X}
    (h : Tendsto (fun s => co D (x s)) l (𝓝 (co D y))) : Tendsto (fun s => f (x s)) l (𝓝 (f y)) := by
  refine Disc.tendsto_of_T hf fun i a => ?_
  obtain ⟨m, n, rfl⟩ := exists_eq_nsmul_ppow_neg a
  simp only [AddChar.map_nsmul_eq_pow, T_eq]
  refine Tendsto.pow (Metric.tendsto_nhds.2 fun ε hε => ?_) m
  obtain ⟨δ, h0, hδ⟩ := sharp_small p (-n) hε
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 h i) δ h0] with s hs
  rw [dist_eq_norm] at hs ⊢
  exact hδ _ _ (co_lt D y i).le hs.le

variable (p ι) in
def std : Disc p ι {t : ι → AddChar (PInvertedNaturals p) ℂ_[p] // ∀ i, ‖t i 1‖ < 1} := ⟨(·.1), Subtype.val_injective, (·.2), fun t h => ⟨⟨t, h⟩, rfl⟩⟩

variable (K D) in
def Hol (t : X → TiltCp p) : Prop := ∀ l, (fun x => sharp (frobeniusZPow p l (t x))) ∈ D.holIn (CompletedUnramifiedIntegers p K)

theorem isMor_iff : D.IsMor E (CompletedUnramifiedIntegers p K) φ ↔ ∀ i, Hol K D fun x => co E (φ x) i := by
  refine ⟨fun h i l => by simpa only [T_eq] using h i (ppow p l), fun h i a => ?_⟩
  obtain ⟨m, n, rfl⟩ := exists_eq_nsmul_ppow_neg a
  simp only [AddChar.map_nsmul_eq_pow, T_eq]
  exact pow_mem (h i _) m

variable (E) in
theorem exists_mor {t : κ → X → TiltCp p} (h : ∀ i, Hol K D (t i)) (h1 : ∀ i x, ‖t i x‖ < 1) :
    ∃ φ, D.IsMor E (CompletedUnramifiedIntegers p K) φ ∧ ∀ x, co E (φ x) = (t · x) := by
  choose φ hφ using fun x => co_surj E (h1 · x)
  exact ⟨φ, isMor_iff.2 (by simpa only [hφ]), hφ⟩

namespace Hol
theorem coord (i) : Hol K D (co D · i) := isMor_iff.1 Disc.isMor_id i
theorem const {ω} (h : ω ∈ PrimeFieldClosureInTilt p) : Hol K D fun _ => ω := fun l => Disc.const_mem (sharp_mem_completedUnramifiedIntegers (frobenius_mem_Fb h l))
theorem frob (h : Hol K D t) (l : ℤ) : Hol K D fun x => frobeniusZPow p l (t x) := fun m => by simpa only [frobenius_frobenius] using h _
theorem comp {t : Y → TiltCp p} (h : Hol K E t) (k : D.IsMor E (CompletedUnramifiedIntegers p K) φ) : Hol K D fun x => t (φ x) := fun l => k.comp_mem (h l)
theorem mul (h : Hol K D s) (k : Hol K D t) : Hol K D fun x => s x * t x := fun l => by simp only [map_mul]; exact mul_mem (h l) (k l)
theorem le (h : Hol K D t) (x) : ‖t x‖ ≤ 1 := by simpa using (Disc.mem_int.1 (Disc.holIn_mono inf_le_right (h 0))).2 x

theorem bound (h : Hol K D t) (h1 : ∀ x, ‖t x‖ < 1) (hρ : ρ < 1) : ∃ r, 0 < r ∧ r < 1 ∧ ∀ x, D.rad x ≤ ρ → ‖t x‖ ≤ r := by
  obtain ⟨B, hB, e⟩ := Disc.exists_bound_lt (x₀ := D.nonempty.some) (Disc.holIn_mono inf_le_right (h 0)) (sharp_lt (h1 _) 0) hρ
  obtain ⟨r, a, b, c⟩ := Ser.exists_rho hB
  exact ⟨r, a, b, fun x hx => by simpa using (e x hx).trans c⟩

theorem of_cg (h : ∀ l, ∀ ρ < 1, ∃ g ∈ D.holIn (CompletedUnramifiedIntegers p K), ∀ x, D.rad x ≤ ρ → CongruentModP (frobeniusZPow p l (t x)) (g x)) : Hol K D t :=
  fun l => Disc.Approx.mem fun ρ hρ ε hε => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (mixed p).lt
    obtain ⟨g, hg, e⟩ := h (l - n) ρ hρ
    exact ⟨g ^ p ^ n, pow_mem hg _, fun x hx => (e x hx).root.trans hn.le⟩

theorem sub (h : Hol K D s) (k : Hol K D t) : Hol K D fun x => s x - t x := of_cg fun l _ _ =>
  ⟨_, sub_mem (h l) (k l), fun x _ => by rw [map_sub]; exact (CongruentModP.self (norm_frobenius_le_one (h.le x) l)).sub (.self (norm_frobenius_le_one (k.le x) l))⟩

theorem add (h : Hol K D s) (k : Hol K D t) : Hol K D fun x => s x + t x := by simpa using h.sub ((const (zero_mem _)).sub k)

theorem of_approx (h : ∀ ρ < 1, ∀ ε > 0, ∃ s, Hol K D s ∧ ∀ x, D.rad x ≤ ρ → ‖t x - s x‖ ≤ ε) : Hol K D t := of_cg fun l ρ hρ => by
  obtain ⟨δ, h0, hδ⟩ := exists_norm_frobenius_sub_le p l (mixed p).pos
  obtain ⟨s, hs, e⟩ := h ρ hρ δ h0
  exact ⟨_, hs l, fun x hx => (CongruentModP.self (norm_frobenius_le_one (hs.le x) l)).left (hδ _ _ (e x hx))⟩

theorem approx (h : Hol K D t) (P : (X → TiltCp p) → Prop) (hc : ∀ ω ∈ PrimeFieldClosureInTilt p, P fun _ => ω) (hv : ∀ i l, P fun x => frobeniusZPow p l (co D x i))
    (ho : ∀ s t, Hol K D s → Hol K D t → P s → P t → P (s + t) ∧ P (s * t)) (hρ : ρ < 1) (hε : 0 < ε) :
    ∃ s, P s ∧ ∀ x, D.rad x ≤ ρ → ‖t x - s x‖ ≤ ε := by
  obtain ⟨θ, θ0, θ1, hθ⟩ : ∃ θ, ‖(p : ℂ_[p])‖ ≤ θ ∧ θ < 1 ∧ ∀ x ∈ CompletedUnramifiedField p K, ‖x‖ < 1 → ‖x‖ ≤ θ := by
    obtain ⟨ϖ, h0, h1, -, h⟩ := LF.exists_unif_Wf p K
    refine ⟨_, le_sup_left, max_lt (mixed p).lt h1, fun x hx l => le_max_of_le_right ?_⟩
    obtain rfl | x0 := eq_or_ne x 0; · simp
    obtain ⟨j, hj⟩ := h x hx x0
    rw [hj, zpow_lt_one_iff_right_of_lt_one₀ (norm_pos_iff.2 h0) h1] at l
    simpa [hj] using zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.2 h0) h1.le (show 1 ≤ j from l)
  let A : Subsemiring (X → TiltCp p) :=
    { carrier := {s | Hol K D s ∧ P s}, zero_mem' := ⟨const (zero_mem _), hc 0 (zero_mem _)⟩, one_mem' := ⟨const (one_mem _), hc 1 (one_mem _)⟩
      add_mem' := fun a b => ⟨a.1.add b.1, (ho _ _ a.1 b.1 a.2 b.2).1⟩, mul_mem' := fun a b => ⟨a.1.mul b.1, (ho _ _ a.1 b.1 a.2 b.2).2⟩ }
  have pos := (mixed p).pos.trans_le θ0
  obtain ⟨n, hn⟩ := ((pow_tendsto pos.le θ1 (pow_right_strictMono₀ hp.1.one_lt)).eventually_le_const hε).exists
  obtain ⟨g, hg, e⟩ := Disc.mem_holIn.1 (h (-n)) ρ hρ θ pos
  obtain ⟨s, hs, e'⟩ := Ser.poly_ind (P := fun g => ∃ s ∈ A, ∀ x, ∃ u, CongruentModP (s x) u ∧ ‖g x - u‖ ≤ θ) (fun r hr a => by
      obtain ⟨ω, hω, e⟩ := exists_residue hr.2
      choose m k hm using fun i => exists_eq_nsmul_ppow_neg (a i)
      obtain ⟨s, hs, e'⟩ : ∃ s ∈ A, ∀ x, D.mon a x = sharp (s x) := ⟨∏ i, (fun x => frobeniusZPow p (-k i) (co D x i)) ^ m i,
        prod_mem fun i _ => A.pow_mem ⟨(coord i).frob _, hv _ _⟩ _, fun x => by
          simp only [Disc.mon, hm, AddChar.map_nsmul_eq_pow, T_eq]; simp⟩
      refine ⟨_, A.mul_mem ⟨const hω, hc ω hω⟩ hs, fun x => ⟨_, (CongruentModP.self (norm_le_one_of_mem_algClosurePrimeField hω)).mul (.self (hs.1.le x)), ?_⟩⟩
      rw [Pi.smul_apply, smul_eq_mul, e', ← sub_mul]
      exact nmul' (hθ _ (sub_mem hr.1 (sharp_mem_completedUnramifiedIntegers hω).1) e) (CongruentModP.self (hs.1.le x)).le)
    (fun f g ⟨s, hs, a⟩ ⟨t, ht, b⟩ => ⟨_, add_mem hs ht, fun x => by
      obtain ⟨u, a⟩ := a x
      obtain ⟨v, b⟩ := b x
      exact ⟨_, a.1.add b.1, by rw [Pi.add_apply, add_sub_add_comm]; exact norm_add_le_of_le_ultrametric₄ a.2 b.2⟩⟩) hg
  refine ⟨_, (pow_mem hs (p ^ n)).2, fun x hx => le_trans ?_ hn⟩
  obtain ⟨u, a, b⟩ := e' x
  have := pow_le_pow_left₀ (norm_nonneg _) ((((CongruentModP.self (norm_frobenius_le_one (h.le x) (-n))).sub a).le_iff θ0).2 (norm_sub_le_trans_ultrametric₂ (e x hx) b)) (p ^ n)
  rwa [← norm_pow, sub_pow_char_pow, frobenius_pow_prime_pow, add_neg_cancel, frobeniusIterate_zero] at this

theorem uniform (h : Hol K D t) (hρ : ρ < 1) (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ x y, D.rad x ≤ ρ → D.rad y ≤ ρ → (∀ i, ‖co D x i - co D y i‖ ≤ δ) → ‖t x - t y‖ ≤ ε := by
  obtain ⟨s, hs, e⟩ := h.approx (fun t => ∀ᶠ δ : ℝ in 𝓝 0, ∀ x y, (∀ i, ‖co D x i - co D y i‖ ≤ δ) → ‖t x - t y‖ ≤ ε) (by simp [hε.le])
    (fun i l => let ⟨δ, h0, h⟩ := exists_norm_frobenius_sub_le p l hε; (eventually_le_nhds h0).mono fun _ k _ _ e => h _ _ ((e i).trans k))
    (fun s t hs ht a b => ⟨(a.and b).mono fun _ h x y e => by simp only [Pi.add_apply, add_sub_add_comm]; exact norm_add_le_of_le_ultrametric₄ (h.1 x y e) (h.2 x y e),
      (a.and b).mono fun _ h x y e => norm_mul_sub_mul_le (hs.le x) (ht.le y) (h.1 x y e) (h.2 x y e)⟩) hρ hε
  exact hs.mono fun _ h x y hx hy k => norm_sub_le_trans_ultrametric₂ (e x hx) (norm_sub_le_trans_ultrametric₂ (h x y k) (norm_sub_rev (t y) _ ▸ e y hy))
end Hol

theorem mor_uniform (h : D.IsMor E (CompletedUnramifiedIntegers p K) φ) (hρ : ρ < 1) (hε : 0 < ε) : ∃ δ > 0, ∀ x y, D.rad x ≤ ρ → D.rad y ≤ ρ →
    (∀ i, ‖co D x i - co D y i‖ ≤ δ) → ∀ i, ‖co E (φ x) i - co E (φ y) i‖ ≤ ε :=
  (eventually_all.2 fun i => (isMor_iff.1 h i).uniform hρ hε).exists_gt.imp fun _ h => ⟨h.1, fun x y a b c i => h.2 i x y a b c⟩

theorem mor_origin (h : D.IsMor E (CompletedUnramifiedIntegers p K) φ) {x} (hx : co D x = 0) : co E (φ x) = 0 := funext fun i => by_contra fun h0 => by
  have h0 : 0 < ‖co E (φ x) i‖ := norm_pos_iff.2 h0
  obtain ⟨s, hs, e⟩ := (isMor_iff.1 h i).approx (· x ∈ PrimeFieldClosureInTilt p) (fun _ h => h) (by simp [hx])
    (fun _ _ _ _ a b => ⟨add_mem a b, mul_mem a b⟩) (D.rad_lt x) (half_pos h0)
  have := LF.norm_eq_of_near ((e x le_rfl).trans_lt (half_lt_self h0))
  exact (co_lt E _ i).ne (this.symm.trans (norm_eq_one_of_mem_Fb hs (norm_pos_iff.1 (this ▸ h0))))

theorem mor_small (h : D.IsMor E (CompletedUnramifiedIntegers p K) φ) (hε : 0 < ε) : ∃ δ > 0, ∀ x, D.rad x ≤ δ → E.rad (φ x) ≤ ε := by
  obtain ⟨o, ho⟩ := co_surj D (u := 0) (by simp)
  obtain ⟨δ, h0, e⟩ := mor_uniform h one_half_lt_one hε
  refine ⟨min δ (1 / 2), by positivity, fun x hx => ?_⟩
  rw [rad_eq, pi_norm_le_iff_of_nonneg hε.le]
  simpa [mor_origin h ho] using e x o (hx.trans inf_le_right) (by simp [rad_eq, ho]) fun i => by simpa [ho] using (co_le x i).trans (hx.trans inf_le_left)

theorem exists_limit {φ : ℕ → X → Y} (h : ∀ n, D.IsMor E (CompletedUnramifiedIntegers p K) (φ n))
    (hc : ∀ ρ < 1, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, D.rad x ≤ ρ → ∀ i, ‖co E (φ (n + 1) x) i - co E (φ n x) i‖ ≤ ε) :
    ∃ ψ, D.IsMor E (CompletedUnramifiedIntegers p K) ψ ∧ ∀ x, Tendsto (fun n => co E (φ n x)) atTop (𝓝 (co E (ψ x))) := by
  have key : ∀ ρ < 1, ∀ ε > 0, ∃ n, ∀ x, D.rad x ≤ ρ → ∀ i, ∀ m ≥ n, ‖co E (φ m x) i - co E (φ n x) i‖ ≤ ε := fun ρ hρ ε hε =>
    (eventually_atTop.1 (hc ρ hρ ε hε)).imp fun n h x hx i m hm => by
      induction m, hm using Nat.le_induction with
      | base => simp [hε.le]
      | succ m hm ih => exact norm_sub_le_trans_ultrametric₂ (h m hm x hx i) ih
  choose t ht using fun i x => cauchySeq_tendsto_of_complete (u := fun n => co E (φ n x) i) (Metric.cauchySeq_iff'.2 fun ε hε =>
    (key _ (D.rad_lt x) _ (half_pos hε)).imp fun n h m hm => by rw [dist_eq_norm]; exact (h x le_rfl i m hm).trans_lt (half_lt_self hε))
  replace key i : ∀ ρ < 1, ∀ ε > 0, ∃ n, ∀ x, D.rad x ≤ ρ → ‖t i x - co E (φ n x) i‖ ≤ ε := fun ρ hρ ε hε =>
    (key ρ hρ ε hε).imp fun n h x hx => le_of_tendsto ((ht i x).sub_const _).norm (eventually_atTop.2 ⟨n, h x hx i⟩)
  obtain ⟨ψ, hψ, e⟩ := exists_mor (K := K) (D := D) E (t := t)
    (fun i => .of_approx fun ρ hρ ε hε => (key i ρ hρ ε hε).elim fun n e => ⟨_, isMor_iff.1 (h n) i, e⟩)
    fun i x => (key i _ (D.rad_lt x) _ one_half_pos).elim fun n e =>
      (nle (le_max_of_le_left (e x le_rfl)) le_sup_right).trans_lt (max_lt one_half_lt_one (co_lt ..))
  exact ⟨ψ, hψ, fun x => e x ▸ tendsto_pi_nhds.2 (ht · x)⟩

variable (D) in
def nb (x : X) : Filter X := comap (co D) (𝓝 (co D x))

theorem tendsto_rad (x) : Tendsto D.rad (nb D x) (𝓝 (D.rad x)) := by rw [funext rad_eq]; exact tendsto_comap.norm

theorem Hol.tendsto (h : Hol K D t) (x) : Tendsto t (nb D x) (𝓝 (t x)) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => by
  obtain ⟨ρ, h1, h2⟩ := exists_between (D.rad_lt x)
  obtain ⟨δ, h0, e⟩ := (h.uniform h2 hε).exists_gt
  filter_upwards [(tendsto_rad x).eventually_le_const h1, preimage_mem_comap (Metric.closedBall_mem_nhds _ h0)] with y a b
  exact mem_closedBall_iff_norm.2 (e y x a h1.le ((pi_norm_le_iff_of_nonneg h0.le).1 (mem_closedBall_iff_norm.1 b)))

theorem mor_tendsto (h : D.IsMor E (CompletedUnramifiedIntegers p K) φ) (x) : Tendsto φ (nb D x) (nb E (φ x)) :=
  tendsto_comap_iff.2 (tendsto_pi_nhds.2 fun i => (isMor_iff.1 h i).tendsto x)

variable (K D) in
def Scales (x : X) : Prop := ∀ e₀ > 0, ∃ᶠ e : ℝ in 𝓝[>] e₀, ∃ y, ∀ t, Hol K D t → ‖t y‖ = ‖t x‖ ^ e

variable (K) in
theorem frequently_scales (z : X) : ∃ᶠ x in nb D z, Scales K D x := by
  refine (Metric.nhds_basis_closedBall.comap _).frequently_iff.2 fun δ hδ => ?_
  obtain ⟨n, hn⟩ := ((small p).eventually_le_const hδ).exists
  have c i := CongruentModP.self (norm_frobenius_le_one (co_lt D z i).le (-n))
  obtain ⟨ϖ, h0, h1, hg⟩ := exists_curve fun i => (c i).le
  choose g hg using hg
  have d i : ‖frobeniusZPow p n (evalInTilt ϖ (g i)) - co D z i‖ ≤ _ := (root_le n).1 (by simpa using (hg i).dist (c i))
  have l i := (nle (le_max_of_le_left (d i)) le_sup_right).trans_lt (max_lt (pow_lt_one₀ (norm_nonneg _) (mixed p).lt q_ne) (co_lt D z i))
  obtain ⟨x, hx⟩ := co_surj D l
  refine ⟨x, mem_closedBall_iff_norm.2 ((pi_norm_le_iff_of_nonneg hδ.le).2 fun i => hx ▸ (d i).trans hn),
    fun e₀ he₀ => (nhdsGT_basis e₀).frequently_iff.2 fun e₁ he₁ => ?_⟩
  obtain ⟨s, s1, s2⟩ := Ser.exists_norm_btwn p (Real.rpow_pos_of_pos h0 e₁) (Real.rpow_lt_rpow_of_exponent_gt h0 h1 he₁)
  obtain ⟨e, he⟩ : ∃ e : ℝ, ‖ϖ‖ ^ e = ‖s‖ := ⟨_, Real.rpow_logb h0 h1.ne ((Real.rpow_pos_of_pos h0 e₁).trans s1)⟩
  rw [← he, Real.rpow_lt_rpow_left_iff_of_base_lt_one h0 h1] at s1 s2
  obtain ⟨s, rfl⟩ := sharp_surj s
  rw [norm_sharp] at he
  have e0 := he₀.trans s2
  have hs g (l : ℤ) : ‖frobeniusZPow p l (evalInTilt s g)‖ = ‖frobeniusZPow p l (evalInTilt ϖ g)‖ ^ e := by
    obtain rfl | hg := eq_or_ne g 0; · simp [e0.ne']
    obtain ⟨m, hm⟩ := exists_norm_eval_eq_norm_pow hg
    simp only [norm_frobeniusIterate, hm ϖ h1, hm s (he ▸ Real.rpow_lt_one h0.le h1 e0), ← he, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; ring_nf
  obtain ⟨y, hy⟩ := co_surj D fun i => (hs (g i) n).trans_lt (Real.rpow_lt_one (norm_nonneg _) (l i) e0)
  refine ⟨e, ⟨s2, s1⟩, y, fun t ht => ?_⟩
  have hc : IsClosed {u : TiltCp p × TiltCp p | ‖u.2‖ = ‖u.1‖ ^ e} := isClosed_eq (by fun_prop) (continuous_fst.norm.rpow_const fun _ => .inr e0.le)
  refine (Metric.mem_of_closed' hc (a := (t x, t y))).2 fun ε hε => ?_
  obtain ⟨u, hu, k⟩ := ht.approx (fun u => ∀ᶠ m : ℤ in atBot, ∃ g, u x = frobeniusZPow p m (evalInTilt ϖ g) ∧ u y = frobeniusZPow p m (evalInTilt s g))
    (fun ω hω => .of_forall fun m => ⟨.C ⟨_, frobenius_mem_Fb hω (-m)⟩, by simp⟩)
    (fun i l => (eventually_le_atBot (l + n)).mono fun m hm => by
      obtain ⟨k, hk⟩ := Int.le.dest hm
      exact ⟨g i ^ p ^ k, by simp only [hx, hy, RingHom.map_pow, ← frobeniusIterate_natCast, frobenius_frobenius, hk, and_self]⟩)
    (fun _ _ _ _ a b => ⟨(a.and b).mono fun _ ⟨⟨g, a⟩, h, b⟩ => ⟨g + h, by simp [a, b]⟩, (a.and b).mono fun _ ⟨⟨g, a⟩, h, b⟩ => ⟨g * h, by simp [a, b]⟩⟩)
    (max_lt (D.rad_lt x) (D.rad_lt y)) (half_pos hε)
  obtain ⟨m, g, a, b⟩ := hu.exists
  exact ⟨(u x, u y), by rw [a, b]; exact hs g m, by
    rw [dist_eq_norm]; exact (max_le (k x le_sup_left) (k y le_sup_right)).trans_lt (half_lt_self hε)⟩
end ArtinSoluble.C.Rec.Tower₄

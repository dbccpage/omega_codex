import Gln.GaussianModel.AllRanks.HodgeSign.ExplicitClasses
import Gln.GaussianModel.AllRanks.HodgeSign.ReflectedHalves
import Gln.GaussianModel.AllRanks.Chart.Cuts
import Gln.GaussianModel.AllRanks.Limit.Twist

noncomputable section

namespace Grand.HodgeSignConclusion

open Limit Tube Entry Ample Filter Grand.HodgeSignConclusion.Frame MeasureTheory

open scoped SchwartzMap FourierTransform

variable {n S T : ℕ} [HasField n] {P ι : Type} [Setting n P] {R r ρ : ι → ℝ} {β ψ : 𝓢(Euc (Fin n), ℝ)} {φ : ι → 𝓢(Euc (Fin n), ℝ)}

structure Shape (β ψ : 𝓢(Euc (Fin n), ℝ)) : Prop where
  support {u : Euc (Fin n)} : β u ≠ 0 → ‖u‖ ≤ 1
  transform (ξ : Euc (Fin n)) : ψ ξ = (𝓕 (fun u => (β u : ℂ)) ξ).re

variable (n) in
theorem exists_shape : ∃ ψ : 𝓢(Euc (Fin n), ℝ), Shape (Entry.round _ 1) ψ ∧ (∀ u, 0 ≤ ψ u) ∧ 0 < ψ 0 := by
  have b := isBump_round (E := Euc (Fin n)) one_pos
  obtain ⟨ψ, s⟩ : ∃ ψ : 𝓢(Euc (Fin n), ℝ), Shape (Entry.round _ 1) ψ :=
    ⟨(𝓕 ((Entry.round (Euc (Fin n)) 1).postcompCLM Complex.ofRealCLM)).postcompCLM Complex.reCLM, fun h => le_of_not_ge (mt b.support h), fun _ => rfl⟩
  refine ⟨ψ, s, ?_⟩
  simp only [s.transform, fourier_eq_cosine (SchwartzMap.integrable _) b.even, Complex.ofReal_re]
  exact ⟨fun _ => b.definite _, by simpa [cosine] using b.integral_pos⟩

theorem Shape.cell_eq (h : Shape β ψ) (M : ℕ) [NeZero M] {ρ : ℝ} (p : 0 < ρ) :
    Test.cell (stretch ρ ψ) 0 (M : ℚ)⁻¹ = Test.mirror (Test.cell ((M * ρ) ^ n • stretch ρ⁻¹ β) 0 M) := by
  have M0 : (M : ℝ) ≠ 0 := NeZero.ne _
  have c (f : 𝓢(Euc (Fin n), ℝ)) : Test.toComplex (Test.cell f 0 M) = Test.cell (f.postcompCLM Complex.ofRealCLM) 0 M := by
    ext x; simp [Test.cell_apply, NeZero.ne, apply_ite Complex.ofReal]
  have e (ξ) : 𝓕 ((stretch ρ⁻¹ β).postcompCLM Complex.ofRealCLM) ξ = (ρ ^ n)⁻¹ • 𝓕 (fun u => (β u : ℂ)) (ρ⁻¹ • ξ) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    convert Measure.integral_comp_smul_of_nonneg (volume : Measure (Euc (Fin n))) (fun v => 𝐞 (-inner ℝ v (ρ⁻¹ • ξ)) • (β v : ℂ)) ρ (hR := p.le) using 3
    · simp [stretch_apply, p.ne', real_inner_smul_left, real_inner_smul_right]
    · simp
  ext x
  rw [Test.cell_smul, map_smul, Test.smul_apply, Test.mirror_apply, c, Test.transform_cell, Test.smul_apply]
  simp only [Test.cell_apply _ _ (inv_ne_zero (NeZero.ne (M : ℚ)))]
  split_ifs
  · simp only [e, Complex.smul_re, ← h.transform, stretch_apply p.ne', smul_eq_mul, Rat.cast_natCast, Nat.abs_cast, Fintype.card_fin, mul_pow]
    field_simp
  · simp

theorem bounded_stretch (f : 𝓢(Euc (Fin n), ℝ)) (p : ∀ i, 0 < ρ i) (b : Bounded R ρ) (b' : Bounded R fun i => (ρ i)⁻¹) (l) :
    Bounded R fun i => Schwartz.size l (stretch (ρ i) f) :=
  Bounded.of_nonneg (((((Bounded.const _).add b).mul ((Bounded.const 1).add b')).pow l).mul (.const _)) (fun _ => Schwartz.size_nonneg _ _)
    fun i => size_stretch_le (f := f) (a := 0) (p i) (fun u => by rw [stretch_apply (p i).ne', sub_zero]) l

theorem central_of {N : Window} {c : Chain n} {J r t : ℝ} (s : (c.ball N t).Spaced J) (l : N.size ≤ J) (a : spread c t ≤ J)
    (b : (c.ball N t).Spans J ∨ 1 ≤ spread c t) (le : J ^ 2 ≤ r) : Central r (c.ball N t) := by
  have o : 1 ≤ J := le_trans (mod_cast NeZero.one_le) l
  have le' : J ≤ r := by nlinarith
  rw [← sqrt_trace c N] at a b
  refine ⟨by linarith, ⟨a.trans le', fun f e x h => (inv_anti₀ (by positivity) le).trans ((le_sqrt_of_spaced (e ▸ s) l h).trans (Real.sqrt_le_sqrt ?_))⟩,
    b.imp (·.mono le') fun h => one_le_mul_of_one_le_of_one_le (o.trans le') (Real.one_le_sqrt.1 h)⟩
  rw [norm_sq_eq_dot]
  exact form_le_length f.g f.q f.q'_nonneg _

abbrev firstClass (M : ℕ) [NeZero M] (φ : Euc (Fin n) → ℝ) (p : P) : ℝ := hodge (exactCut (.sym M) 0 0) φ (chain p)

structure Hodge (M : ℕ) [NeZero M] (ξ η : Class P) : Prop where
  vertical {ι : Type} {R : ι → ℝ} {u : ι → P → ℝ} : Mild R u → Thin R (fun i => chain ⁻¹' Omega (.sym M) (big (R i) ^ 1)) (fun _ => z) u →
    Negligible R fun i => cls (u i) * ξ
  first {ι : Type} {R : ι → ℝ} {φ : ι → 𝓢(Euc (Fin n), ℝ)} (S : ℕ) : (∀ l, Bounded R fun i => Schwartz.size l (φ i)) → ∃ u : ι → P → ℝ, Mild R u ∧
    (∀ i p, chain p ∈ Omega (.sym M) (big (R i) ^ S) → u i p = firstClass M (φ i) p) ∧ Negligible R fun i => cls (u i) * ξ - (φ i 0 : ℂ) • (cls (z : P → ℝ) * η)
  second {ι : Type} {R : ι → ℝ} {φ : ι → 𝓢(Euc (Fin n), ℝ)} (S : ℕ) : (∀ l, Bounded R fun i => Schwartz.size l (φ i)) → ∃ u : ι → P → ℝ, Mild R u ∧
    (∀ i p, chain p ∈ Omega (.sym M) (big (R i) ^ S) → u i p = firstClass M (φ i) (mirror p)) ∧
    Negligible R fun i => cls (u i) * ξ + (φ i 0 : ℂ) • (cls (z' : P → ℝ) * η)

structure Base (P : Type) [Setting n P] where
  M : ℕ
  [ne : NeZero M]
  three : 3 ≤ (Window.sym M).size
  ξ : Class P
  η : Class P
  second : cls (z' : P → ℝ) * ξ = 0
  hodge : Hodge M ξ η

attribute [instance] Base.ne

namespace Base

variable (B : Base P)

def frame : Frame P where
  Ω r := chain ⁻¹' Omega (.sym B.M) r
  E r p := stay (.sym B.M) r (chain p)
  x := firstClass B.M (Entry.round _ 1)
  ξ := B.ξ
  Ω_mono _ _ l := Set.preimage_mono (Omega_mono l)
  E_mono _ _ l _ := stay_mono l
  E_nonneg _ _ := stay_nonneg
  E_support := stay_eq_zero
  z_le := (z_le_mirror n).imp fun _ h r _ => h _ r _
  E_le := (stay_le n B.M).imp fun _ h r p => by simpa only [chain_mirror, stay_fmirror] using h r (chain p)
  second := B.second

variable (S) {M : ι → ℕ} [∀ i, NeZero (M i)] {k : ι → ℤ}

theorem both_star (bM : Bounded R fun i => (M i : ℝ)) (bk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) : ∃ r, Bounded R r ∧ ∀ i,
    Cut (r i) (exactCut (n := n) (.sym (M i)) (k i) 0) ∧ (Window.sym (M i)).size ≤ r i ∧ (∀ p ∈ B.frame.tube S R i, chain p ∈ Omega (.sym (M i)) (r i)) ∧
      ∀ p ∈ B.frame.both S R i, chain p ∈ OmegaStar (.sym (M i)) (r i) := by
  obtain ⟨C, hC⟩ := exists_omega_subset n
  obtain ⟨J, bJ, hJ⟩ := omegaStar_mirror n
  have bs : Bounded R fun i => ((Window.sym (M i)).size : ℝ) := by simpa using bM.pow 2
  obtain ⟨r, b, l, h⟩ : ∃ r : ι → ℝ, Bounded R r ∧ (∀ i, (Window.sym (M i)).size ≤ r i) ∧ ∀ i, ∀ p ∈ B.frame.tube S R i, chain p ∈ Omega (.sym (M i)) (r i) :=
    ⟨_, bs.max (((Bounded.self.big.pow S).max (bs.max (.const ((Window.sym B.M).size : ℝ)))).big.pow C), fun _ => le_sup_left, fun i p m =>
      Omega_mono le_sup_right (hC (.sym B.M) _ _ (two_le_big _) (le_trans (by simp) (le_big _)) (le_trans (by simp) (le_big _)) (Omega_mono (le_sup_left.trans (le_big _)) m))⟩
  refine ⟨_, (b.max (bJ.app b)).max ((Bounded.const 2).mul bk), fun i => ⟨(cut_exact n _ _).mono (le_max_of_le_right ?_), (l i).trans (by simp),
    fun p m => Omega_mono (by simp) (h i p m), fun p m => m.elim (fun m => OmegaStar_mono (by simp) (Omega_subset (h i p m))) fun m => ?_⟩⟩
  · simpa using zpow_le_abs (k i)
  · exact OmegaStar_mono (R := J (r i)) (by simp) (by simpa [chain_mirror] using hJ (l i) (Omega_subset (h i _ m)))

theorem anchors (bM : Bounded R fun i => (M i : ℝ)) (bk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) : ∃ (r : ι → ℝ) (τ : ι → P → ℝ), Bounded R r ∧
    ∀ i, ∀ p ∈ B.frame.both S R i, Anchor (r i) (exactCut (.sym (M i)) (k i) 0) (chain p) (τ i p) ∧ ∀ s ≥ r i ^ 2, Central s ((chain p).ball (.sym (M i)) (τ i p)) := by
  obtain ⟨r, b, h⟩ := B.both_star S bM bk
  obtain ⟨J, bJ, hJ⟩ := exists_anchor n
  choose! τ a s t using fun i p m => hJ (h i).1 (h i).2.1 ((h i).2.2.2 p m)
  exact ⟨_, τ, bJ.app b, fun i p m => ⟨a i p m, fun _ => central_of (s i p m) (a i p m).size (a i p m).radius ((t i p m).imp_right Eq.ge)⟩⟩

variable {S B} in
theorem inTube_of_both {i p} : p ∈ B.frame.both S R i → (chain p).InTube :=
  (·.elim inTube_of_omega fun m => by simpa [chain_mirror] using inTube_of_omega m)

theorem narrow (bM : Bounded R fun i => (M i : ℝ)) (bk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) : ∃ w : ι → ℝ, Bounded R w ∧ (∀ i, 1 ≤ w i) ∧
    ∀ {β ψ : 𝓢(Euc (Fin n), ℝ)} {ρ c : ι → ℝ}, Shape β ψ → (∀ i, w i ≤ ρ i) → Bounded R c → Thin R (B.frame.both S R) (fun _ => z) fun i p =>
      half (exactCut (.sym (M i)) (k i) 0) (Test.cell (c i • stretch (ρ i)⁻¹ β) 0 (M i)) (chain p).mirror -
        Tube.hodge (exactCut (.sym (M i)) (k i) 0) ⇑(c i • stretch (ρ i)⁻¹ β) (chain p).mirror := by
  obtain ⟨r, b, h⟩ := B.both_star S bM bk
  obtain ⟨J, J', bJ, bJ', hJ⟩ := half_sub_hodge n
  refine ⟨_, (bJ.app b).big, fun _ => one_le_big _, fun {β ψ ρ c} s l bc => .of_le_mul ((bJ'.app b).mul (bc.norm.mul (.const (SchwartzMap.seminorm ℝ 0 0 β)))).abs fun i p m => ?_⟩
  have p0 := (big_pos _).trans_le (l i)
  refine (hJ (K := ‖c i‖ * SchwartzMap.seminorm ℝ 0 0 β) (h i).1 (h i).2.1 (fmirror_mem_OmegaStar.1 <| chain_mirror p ▸ (h i).2.2.2 (mirror p) (by simpa [both, or_comm] using m)) (fun u => ?_) fun u ne => ?_).trans
    (mul_le_mul (le_abs_self _) (min_le_right _ _) (le_min (Chain.z_nonneg _) (Chain.z_nonneg _)) (abs_nonneg _))
  · exact norm_mul_le_of_le (α := ℝ) le_rfl ((congrArg norm (stretch_apply (inv_ne_zero p0.ne') β u)).trans_le (β.norm_le_seminorm ℝ _))
  · grw [(le_big _).trans (l i)]
    have := s.support (u := ρ i • u) fun e => ne (by simp [stretch_apply, p0.ne', e])
    simpa [norm_smul, abs_of_pos p0] using this

theorem null_hodge (b : ∀ l, Bounded R fun i => Schwartz.size l (φ i)) : ∃ v, (B.frame.null R).Mem v ∧
    Thin R (B.frame.both S R) (fun _ => z) fun i p => firstClass B.M (φ i) (mirror p) - φ i 0 * B.frame.x (mirror p) - v i p := by
  have one := (isBump_round (E := Euc (Fin n)) one_pos).zero
  have b0 : Bounded R fun i => φ i 0 := (b 0).of_le fun i => by simpa using Schwartz.apply_le_size (φ i) 0 0
  obtain ⟨u, mu, eu, nu⟩ := B.hodge.second (S + 1) b
  obtain ⟨v, mv, ev, nv⟩ := B.hodge.second (R := R) (φ := fun _ => Entry.round _ 1) (S + 1) fun _ => .const _
  obtain ⟨J, bJ, l⟩ : ∃ J : ι → ℝ, Bounded R J ∧ ∀ i (p : P), (chain p).InTube → |firstClass B.M (φ i) (mirror p) - φ i 0 * B.frame.x (mirror p)| ≤ |J i * z' p| := by
    obtain ⟨k, C, h⟩ := hodge_sub_le n
    refine ⟨_, ((Bounded.const C).mul (((b k).add (b0.neg.norm.mul (.const _))).of_nonneg (fun i => Schwartz.size_nonneg k (φ i + -φ i 0 • Entry.round _ 1))
      fun i => (Schwartz.size_add_le ..).trans_eq (congrArg _ (Schwartz.size_smul ..)))).mul (.const 4), fun i p t => ?_⟩
    exact (h (cut_exact n _ 0) (by simpa [chain_mirror]) _ _ one).trans (le_trans (by rw [chain_mirror, Chain.fieldMirror_z, ← mul_assoc]) (le_abs_self _))
  have mw := mu.sub (mv.smul b0)
  have mc : Mild R _ := BoundedTame.clip (tame_z'.bounded.mul bJ).abs mw
  have e (i p) (m : p ∈ B.frame.tube (S + 1) R i) : u i p - φ i 0 * v i p = firstClass B.M (φ i) (mirror p) - φ i 0 * B.frame.x (mirror p) := by
    rw [eu i p m, ev i p m]; rfl
  have c (i p m) := clamp_eq_self_of_abs_le ((congrArg abs (e i p m)).trans_le (l i p (inTube_of_omega m)))
  have t : Thin R all (fun _ => z') fun i p => clip |J i * z' p| (u i p - φ i 0 * v i p) := (Thin.refl.smul bJ).of_abs_le fun _ _ _ => abs_clip_le (abs_nonneg _)
  refine ⟨_, ⟨mc, t.trans (null_z' (F := B.frame)).2.1, ?_⟩, .union (.of_eq_zero fun i p m => ?_)
    ((((Thin.refl.smul bJ).of_abs_le fun i p m => l i p (inTube_of_both (.inr m))).sub t.on).trans (B.frame.thin_z' S R))⟩
  · refine (((B.hodge.vertical (mc.sub mw) (.of_eq_zero fun i p m => sub_eq_zero.2 (c i p (tube_mono (F := B.frame) (Nat.le_add_left 1 S) i m)))).add nu).sub
      (negligible_smul b0.ofReal nv)).congr fun i => ?_
    rw [cl_sub (mc.tame i) (mw.tame i), cl_sub (mu.tame i) ((mv.smul b0).tame i), cls_real_mul, one, Complex.ofReal_one, one_smul]
    simp only [Algebra.smul_def, frame]
    ring
  · rw [c i p (tube_mono S.le_succ i m), e i p (tube_mono S.le_succ i m), sub_self]

def dualHalf (ψ : 𝓢(Euc (Fin n), ℝ)) (ρ : ℝ) (p : P) : ℝ :=
  (chain p).G (Test.cell (stretch ρ ψ) 0 (B.M : ℚ)⁻¹) - half (exactCut (.sym B.M) 0 0) (Test.cell (stretch ρ ψ) 0 (B.M : ℚ)⁻¹) (chain p)

variable (R) in
theorem dual_half : ∃ w : ι → ℝ, Bounded R w ∧ (∀ i, 1 ≤ w i) ∧ ∀ {β ψ : 𝓢(Euc (Fin n), ℝ)} {ρ : ι → ℝ}, Shape β ψ → (∀ i, w i ≤ ρ i) → Bounded R ρ →
    ∃ φ : ι → 𝓢(Euc (Fin n), ℝ), (∀ l, Bounded R fun i => Schwartz.size l (φ i)) ∧ (∀ i, φ i 0 = (B.M * ρ i) ^ n * β 0) ∧
      Thin R (B.frame.both S R) (fun _ => z) fun i p => B.dualHalf ψ (ρ i) p - firstClass B.M (φ i) (mirror p) := by
  obtain ⟨w, bw, o, h⟩ := B.narrow S (R := R) (M := fun _ => B.M) (k := fun _ => 0) (.const _) (.const _)
  refine ⟨w, bw, o, fun {β ψ ρ} s l b => ?_⟩
  have p (i) := zero_lt_one.trans_le ((o i).trans (l i))
  have bc := ((Bounded.const (B.M : ℝ)).mul b).pow n
  refine ⟨fun i => twistS ((B.M * ρ i) ^ n • stretch (ρ i)⁻¹ β), fun k => ?_, fun i => by simp [stretch_apply, (p i).ne'], (h s l bc).congr_on fun i q m => ?_⟩
  · simpa only [size_twistS, Schwartz.size_smul] using bc.norm.mul (bounded_stretch β (fun i => inv_pos.2 (p i)) (.inv_of_le one_pos fun i => (o i).trans (l i)) (by simpa) k)
  · rw [half_mirror (inTube_of_both m) 0 (Test.level_cell_dvd _ (zero_mem _) dvd_rfl), ← s.cell_eq B.M (p i), firstClass, chain_mirror, hodge_fmirror, twistS_twistS, neg_zero, dualHalf]

theorem seminorm_avg (b : Bounded R ρ) (o : ∀ i, 1 ≤ ρ i) (q : ι → ℚ) (l) : Bounded R fun i => (Test.cell (stretch (ρ i) ψ) 0 (q i)).seminorm l :=
  (bounded_stretch ψ (fun i => zero_lt_one.trans_le (o i)) b (.inv_of_le one_pos o) l).of_nonneg (fun _ => Test.seminorm_nonneg _ _) fun _ => Test.seminorm_cell_le ..

theorem sized_G {θ : ι → Test (Fin n) ℝ} (bM : Bounded R fun i => (M i : ℝ)) (l : ∀ i, (θ i).level ∣ M i) (b : ∀ l, Bounded R fun i => (θ i).seminorm l) :
    Sized R fun i (p : P) => (chain p).G (θ i) :=
  Space.Mem.sized (boundedTame_G (((bM.pow _).mul (b _)).of_nonneg (fun _ => Test.gauge_nonneg _ _) fun i => Test.gauge_le (l i) (NeZero.ne _) le_rfl))

variable (R) in
theorem dictionary : ∃ (r : ι → ℝ) (τ : ι → P → ℝ), Bounded R r ∧
    (∀ i, ∀ p ∈ B.frame.both S R i, τ i p ∈ (chain p).times B.M ∧ ∀ s ≥ r i, Central s ((chain p).ball (.sym B.M) (τ i p))) ∧
    ∀ᶠ T in atTop, ∀ {β ψ : 𝓢(Euc (Fin n), ℝ)} {a b ρ : ι → ℝ} {H : ι → P → ℝ}, Shape β ψ → Bounded R a → Bounded R b → Bounded R ρ → (∀ i, r i ≤ ρ i) → Sized R H →
      (B.frame.Tub S T R fun i p => H i p - a i * τ i p - b i * (chain p).before B.M (τ i p) (Test.cell (stretch (ρ i) ψ) 0 (B.M : ℚ)⁻¹)) →
      ∀ {u}, Sized R u → (∀ i, Dominates (H i) (u i)) → Reg (B.frame.std S T R) u := by
  obtain ⟨r, τ, br, h⟩ := B.anchors S (R := R) (M := fun _ => B.M) (k := fun _ => 0) (.const _) (.const _)
  obtain ⟨w, bw, o, hw⟩ := B.dual_half S R
  obtain ⟨T₀, l₀⟩ := br.exists_le
  refine ⟨_, τ, (br.pow 2).max bw, fun i p m => ⟨(h i p m).1.mem, fun s l => (h i p m).2 s (le_sup_left.trans l)⟩, ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T lT β ψ a b ρ H s ba bb bρ l sH tH u su d
  have t : B.frame.Tub S T R fun i p => z p + stay (.sym B.M) (r i) (chain p) :=
    tubular_const_z.add ((tubularBound_reach lT).le fun i p _ => (abs_of_nonneg stay_nonneg).trans_le (stay_mono (l₀ i)))
  have lw (i) := le_sup_right.trans (l i)
  have bs := seminorm_avg (ψ := ψ) bρ (fun i => (o i).trans (lw i)) fun _ => (B.M : ℚ)⁻¹
  have lev (i) := Test.level_cell_inv_dvd (stretch (ρ i) ψ) (zero_mem _) (dvd_refl B.M)
  obtain ⟨φ, bφ, e, tφ⟩ := hw s lw bρ
  obtain ⟨v, nv, tv⟩ := B.null_hodge S bφ
  obtain ⟨k, J, bJ, hJ⟩ := anchor_half n
  obtain ⟨k', J', bJ', hJ'⟩ := anchor_hodge n
  have t₁ := (Thin.of_le_mul ((bJ.app br).mul (bs k)) fun i p m => (hJ (h i p m).1 (Window.fits_of_level (lev i) (lev i))).2).trans t
  have t₂ := (Thin.of_le_mul ((bJ'.app br).mul (.const _)) fun i p m => (hJ' (h i p m).1 (Entry.round _ 1)).2).trans t
  have d' (i) := (d i).add_convex (.of_unit ((units P).smul_mem (-b i) (G_mem_units (Test.cell (stretch (ρ i) ψ) 0 (B.M : ℚ)⁻¹))))
  refine ⟨su, _, ⟨fun i => (d' i).convex, sH.add ((sized_G (M := fun _ => B.M) (.const _) lev bs).smul bb.neg), _, _, _, ba,
    bb.neg.mul ((((Bounded.const (B.M : ℝ)).mul bρ).pow n).mul (.const (β 0))), nv.smul bb.neg,
    ((tH.sub (t₂.smul ba)).sub ((t₁.add ((tφ.add tv).trans tubular_const_z)).smul bb)).congr fun i p => ?_⟩, d'⟩
  simp only [e, (isBump_round one_pos).zero, dualHalf, frame, firstClass, Pi.smul_apply, smul_eq_mul]
  ring

end Base

end Grand.HodgeSignConclusion

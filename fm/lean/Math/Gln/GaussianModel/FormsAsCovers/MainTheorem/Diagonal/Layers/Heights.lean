import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.GenericFibre
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.Congruence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.FiniteRank

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open Grand hiding twist_eq twist_twist
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Set FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Diagonal.Square
open QuaternionForms hiding red ulim len
open Grand.Variety (late ev od)
open Submodule (subset_span)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {W : Measured S} {I : Type*} {l : Filter I} {ε w t H θ : ℝ} {s : S.R₁} {z f : S.R}
  {A : Set (Label n)}

theorem fst_twist (t s) : S.fst (S.Θ (-t) * s) = S.twist (-(t, 0)) (S.fst s) := by simp [twist_eq, theta]

theorem Measured.fst_mem (W : Measured S) (m : s ∈ S.sec₁ t) : S.fst (S.Θ (-t) * s) ∈ W.room.sec t :=
  W.subset_sec (D := (t, 0)) le_rfl ((mem_affine W.roots).2 (by rw [fst_twist, twist_twist, add_neg_cancel, twist_zero]; exact m.1))

theorem Measured.snd_mem (W : Measured S) (m : s ∈ S.sec₁ t) : S.snd (S.Θ (-t) * s) ∈ W.room.sec 0 :=
  W.subset_sec (D := (0, t)) le_rfl ((mem_affine W.roots).2 (by
    rw [show S.snd (S.Θ (-t) * s) = S.twist (-(0, t)) (S.snd s) by simp [twist_eq, theta], twist_twist, add_neg_cancel, twist_zero]; exact m.2))

variable (S) in
structure Faint (A : Set (Label n)) (θ ε : ℝ) (N : Set S.R) : Prop where
  terms {f : S.R} : f ∈ N → ∃ a : ℕ → S.F, (∀ i, a i ∈ plain S.toPair) ∧ UltraPower.mk late a = f
  low {ι : Type} [Fintype ι] {a : ι → ℕ → S.F} {δ : ℝ} : (∀ j i, a j i ∈ plain S.toPair) → (∀ j, UltraPower.mk late (a j) ∈ N) → ε < δ →
    ∀ᶠ i in late, Low S.toPair A (4 * θ) δ (range (a · i))

namespace Faint

variable {N N' : Set S.R} {θ' ε' r α β : ℝ}

theorem intro (h : ∀ (ι : Type) [Fintype ι] (f : ι → S.R), (∀ j, f j ∈ N) → ∃ a : ι → ℕ → S.F, (∀ j i, a j i ∈ plain S.toPair) ∧ (∀ j, UltraPower.mk late (a j) = f j) ∧
    ∀ δ > ε, ∀ᶠ i in late, Low S.toPair A (4 * θ) δ (range (a · i))) : Faint S A θ ε N := by
  refine ⟨fun m => let ⟨_, x, e, _⟩ := h Unit _ fun _ => m; ⟨_, x (), e ()⟩, fun {ι _ b δ} p m l => ?_⟩
  obtain ⟨a, -, e, h⟩ := h ι _ m
  obtain ⟨η, x, y⟩ := exists_between l
  filter_upwards [h η x, ((tendsto_finsetSum .univ fun j _ => (UltraPower.mk_eq_mk late).1 (e j).symm).const_add η).eventually_le_const (u := δ) (by simpa)]
    with i h using h.perturb (p · i)

theorem mono (h : Faint S A θ ε N) (a : θ' ≤ θ) (b : ε ≤ ε') (c : N' ⊆ N) : Faint S A θ' ε' N' :=
  ⟨(h.1 <| c ·), fun p m l => (h.2 p (c <| m ·) (b.trans_lt l)).mono fun _ h => h.mono (by linarith) le_rfl le_rfl⟩

theorem union (h : Faint S A θ ε N) (k : Faint S A θ ε' N') : Faint S A θ (ε + ε') (N ∪ N') := ⟨(·.elim h.1 k.1), fun {ι _ a δ} p m l => by
  classical
  obtain ⟨η, x, y⟩ := exists_between (lt_sub_iff_add_lt.2 l)
  filter_upwards [h.2 (a := fun j : {j // UltraPower.mk late (a j) ∈ N} => a j) (p ·) (·.2) x,
    k.2 (a := fun j : {j // UltraPower.mk late (a j) ∈ N'} => a j) (p ·) (·.2) (lt_sub_comm.1 y)] with p h k
  exact (h.union k).mono le_rfl (by simp) (range_subset_iff.2 fun j => (m j).imp (fun m => ⟨⟨j, m⟩, rfl⟩) fun m => ⟨⟨j, m⟩, rfl⟩)⟩

theorem map (h : Faint S A θ ε N) {φ : S.F → S.F} {Φ : S.R → S.R} (e : ∀ a, Φ (.mk late a) = .mk late (φ <| a ·)) (p : ∀ a ∈ plain S.toPair, φ a ∈ plain S.toPair)
    (k : ∀ δ T, Low S.toPair A (4 * θ) δ T → Low S.toPair A (4 * θ') δ (φ '' T)) : Faint S A θ' ε (Φ '' N) := intro fun ι _ f m => by
  choose g m eq using m
  choose a x ea using fun j => h.1 (m j)
  exact ⟨fun j i => φ (a j i), fun j i => p _ (x j i), fun j => by rw [← e, ea, eq], fun δ l => (h.2 x (fun j => ea j ▸ m j) l).mono fun _ h => range_comp' φ _ ▸ k _ _ h⟩

theorem flow {φ ξ} (h : Faint S A θ ε N) (l : S.Lifts φ (Sht.flow _ n ξ) (Sht.flow _ n ξ)) : Faint S A (ξ.exp * θ) ε (UltraPower.map late φ '' N) :=
  h.map (UltraPower.map_mk φ) (map_plain φ.toRingHom _ (lifts_fixed l)) fun _ _ h => mul_left_comm ξ.exp 4 θ ▸ h.flow l

protected theorem tens (h : Faint S A θ ε N) (x : Faint S A r α N') (y : Faint S A (r - θ) β N') : Faint S A r (ε * α + β) (Variety.tens N N') := intro fun ι _ f m => by
  choose s ms t mt e using fun j => Variety.mem_tens.1 (m j)
  choose a pa ea using fun j => h.1 (ms j)
  choose b pb eb using fun j => x.1 (mt j)
  simp only [← ea, ← eb] at ms mt e
  refine ⟨fun j => (ev <| a j ·) * (od <| b j ·), fun j i => mul_mem (copy_plain _ (pa j i)) (copy_plain _ (pb j i)), fun j => by rw [← e, map_mul, Variety.ev_mk, Variety.oddEmbedding_mk], fun δ l => ?_⟩
  obtain ⟨η, q, small⟩ := ((Continuous.tendsto (f := fun η => (ε + η) * (α + η) + (β + η)) (by fun_prop) 0).eventually_le_const (u := δ) (by simpa)).exists_gt
  filter_upwards [h.2 pa ms (lt_add_of_pos_right _ q), x.2 pb mt (lt_add_of_pos_right _ q), y.2 pb mt (lt_add_of_pos_right _ q)] with p h x y
  exact (h.tens x (mul_sub 4 r θ ▸ y)).mono le_rfl small (range_subset_iff.2 fun j => Variety.mul_mem_tens ⟨j, rfl⟩ ⟨j, rfl⟩)

end Faint

variable (W) in
structure Heights where
  tot : Degrees W.room.root
  le (H : ℝ) : ∃ D, tot H ≤ W.room.sec D
  complete (f : S.R) : ∃ c ∈ tot 0, ‖c‖ ≤ 1 - ‖f‖ ∧ IsUnit (f + c)
  plain {H : ℝ} {f : S.R} : f ∈ tot H → ∃ a : ℕ → S.F, (∀ i, a i ∈ plain S.toPair) ∧ UltraPower.mk late a = f

namespace Heights

section

variable (T : Heights W)

abbrev contacts (A : Set (Label n)) : W.room.Contacts where
  tot := T.tot
  tot_le := T.le
  complete := T.complete
  Faint := Faint S A
  mono := .mono
  union := .union
  one := .intro fun _ _ _ e => ⟨1, by simp, fun j => (map_one _).trans (e j).symm, fun _ p => .of_forall fun _ =>
    (Low.of_plain (range_subset_iff.2 (by simp))).mono (by simp) p.le le_rfl⟩
  of_norm θ _ _ _ m l := by
    obtain ⟨a, k, rfl⟩ := T.plain m
    exact .intro fun _ _ _ e => ⟨fun _ => a, fun _ => k, (e · |>.symm), fun _ p => ((UltraPower.tendsto_rank late a).eventually_le_const l).mono fun i h =>
      (Low.of_norm (k i) h).mono le_rfl p.le range_const_subset⟩
  moved J _ _ _ h := h.map (Variety.move_mk J) (fun _ => copy_plain _) fun _ _ h => h.moved J
  flow {k θ ε N} ne := by
    have := W.dim
    have p : (0 : ℝ) < k := by positivity
    obtain ⟨ψ, e, -, l⟩ := W.flows.inv ne
    have back (f) : UltraPower.map late ψ (W.room.root k f) = f := OpHom.injective _ (Blur.Flows.HasFlows.cancel e _)
    exact ⟨fun h => by simpa only [Real.exp_log p, image_image, back, image_id'] using h.flow l, fun h => by simpa [Real.exp_neg, Real.exp_log p, ne] using h.flow (S.lifts_root ne)⟩
  tens := .tens

theorem poly (m : f ∈ T.tot H) : f ∈ S.poly := W.fractions_le ((T.contacts ∅).tot_poly m)

theorem faint_of_near {ι : Type} [Fintype ι] {f : ι → S.F} {q : ι → S.R} {σ H' η} (h : Low S.toPair A θ ε (range f)) (m : σ ∈ T.tot H) (k : ∀ j, q j ∈ T.tot H')
    (near : ∀ j, ‖UltraPower.diag late (f j) * σ - q j‖ ≤ η) : Faint S A (θ / 4) (ε + Fintype.card ι * η) (range q) := .intro fun κ _ g e => by
  obtain ⟨σ, p, rfl⟩ := T.plain m
  choose a x eq using fun j => T.plain (k j)
  choose j e using e
  refine ⟨a ∘ j, fun _ => x _, fun _ => (eq _).trans (e _), fun δ l => ?_⟩
  refine (((tendsto_finsetSum .univ fun j _ => UltraPower.tendsto_rank late (a j - (fun _ => f j) * σ)).const_add ε).eventually_le_const (l.trans_le' ?_)).mono fun i small => ?_
  · refine add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ η fun j _ => ?_).trans (by simp))
    rw [map_sub, eq, map_mul, norm_sub_rev]; exact near j
  · exact ((h.span (T' := range (f · * σ i)) (range_subset_iff.2 fun j => Submodule.smul_mem _ (⟨.op (σ i), p i⟩ : (Layers.plain S.toPair).op)
      (subset_span (mem_range_self j)))).perturb (x · i) small).mono (by linarith) le_rfl (range_comp_subset_range j (a · i))

def IsRatio (f : S.R) : Prop := ∀ ε > 0, ∃ H, ∃ σ ∈ T.tot H, W.room.IsDen σ ∧ f ⫫ σ ∧ ∃ q ∈ T.tot H, ‖f * σ - q‖ ≤ ε

variable {T}

theorem IsRatio.apart (h : T.IsRatio f) (p : 0 < ε) {α : Type} [MulAction 𝔖 α] [Nominal α] (z : α) :
    ∃ H, ∃ σ ∈ T.tot H, W.room.IsDen σ ∧ σ ⫫ (f, z) ∧ ∃ q ∈ T.tot H, ‖f * σ - q‖ ≤ ε := by
  obtain ⟨H, σ, i, d, a, q, m, l⟩ := h ε p
  obtain ⟨γ, k⟩ := exists_apart_copy σ (f, z)
  obtain ⟨γ', x, y⟩ := a.exists_glue (g := 1) (h := γ) (by simpa using (apart_prod.1 k).1.symm)
  rw [one_smul] at x
  exact ⟨H, _, T.tot.copy γ i, d.copy γ, k, _, T.tot.copy γ' m, by rwa [← y, ← x, ← smul_mul', ← smul_sub, rank_smul]⟩

theorem IsRatio.copy (h : T.IsRatio f) (γ : 𝔖) : T.IsRatio (γ • f) := fun ε p => let ⟨H, _, i, d, a, _, m, l⟩ := h ε p
  ⟨H, _, T.tot.copy γ i, d.copy γ, a.smul γ, _, T.tot.copy γ m, by rwa [← smul_mul', ← smul_sub, rank_smul]⟩

end

variable {T : I → Heights W}

variable (l T) in
def Ratios : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] ⦃f : ι → S.F⦄, (∀ j, f j ∈ Layers.plain S.toPair) → ∀ᶠ i in l, ∀ ε > 0, ∃ H, ∃ σ ∈ (T i).tot H, W.room.IsDen σ ∧
  ∀ j, UltraPower.diag late (f j) ⫫ σ ∧ ∃ q ∈ (T i).tot H, ‖UltraPower.diag late (f j) * σ - q‖ ≤ ε

theorem fam_sub (a) : S.fst (S.fam a) - S.snd (S.fam a) = UltraPower.diag late (S.y (S.fixed a) - S.x (S.fixed a)) := by
  rw [map_sub]; exact congrArg₂ _ (UltraPower.map_mk ..) (UltraPower.map_mk ..)

theorem Ratios.single (r : Ratios l T) (a) : ∀ᶠ i in l, (T i).IsRatio (S.fst (S.fam a) - S.snd (S.fam a)) := by
  rw [fam_sub]
  exact (r fun _ : Unit => sub_mem (y_plain a) (x_plain a)).mono fun _ h ε p => let ⟨H, σ, m, d, k⟩ := h ε p; ⟨H, σ, m, d, k ()⟩

variable (l T) in
def IsTame (ε : ℝ) (z : S.R) : Prop := ∃ f ∈ S.poly, (∀ᶠ i in l, (T i).IsRatio f) ∧ (∃ θ > 0, ∃ A ∈ 𝓝 1, ∃ a, Low S.toPair A θ ε {a} ∧ UltraPower.diag late a = f) ∧
  ∃ D, ∃ p ∈ W.room.sec D, ‖z - f * p‖ ≤ ε + ε

theorem IsTame.mul {σ} (m : σ ∈ W.room.sec t) : IsTame l T ε z → IsTame l T ε (z * σ)
  | ⟨f, a, b, c, _, _, p, k⟩ => ⟨f, a, b, c, _, _, W.room.mul_sec p m, by grw [← mul_assoc, ← sub_mul, rank_mul_le_left, k]⟩

theorem IsTame.copy (γ : 𝔖) : IsTame l T ε z → IsTame l T ε (γ • z)
  | ⟨_, a, b, ⟨θ, x, A, y, u, c, e⟩, _, _, p, k⟩ => ⟨_, Pair.copy_poly γ a, b.mono fun _ h => h.copy γ, 
    ⟨θ, x, A, y, γ • u, by simpa [move_perm] using c.moved γ, by rw [map_smul, e]⟩, _, _, W.room.sec.copy γ p,
    by rwa [← smul_mul', ← smul_sub, rank_smul]⟩

namespace Ratios

variable (r : Ratios l T)

include r

theorem exists_tame (h : S.IsTame s) (m : s ∈ S.sec₁ 1) (pw : 0 < w) (p : 0 < ε) :
    ∃ σ ∈ W.room.sec w, W.room.IsDen σ ∧ ∃ g ∈ W.room.sec w, IsTame l T ε (S.fst (S.Θ (-1) * s) * σ - g) := by
  obtain ⟨a, σ, mσ, τ, mτ, uσ, uτ, near⟩ := h w pw ε p
  have central (t) (f : S.R₁) : Commute (S.Θ t) f := (Apart.of_fixed (S.Θ_scalar · t)).commute
  replace near : ‖S.Θ (-1) * s * (S.Θ (-w) * τ) - ev (S.fam a) * od (S.Θ (-w) * σ)‖ ≤ ε := by
    rw [norm_sub_rev]
    refine le_of_eq_of_le (congrArg _ ?_) ((rank_mul_le_right (S.Θ (-w) * S.Θ (-1)) _).trans near)
    rw [map_mul, show od (S.Θ (-w)) = _ from S.Θ_scalar _ _, ← (central (-w) _).left_comm, ← (central (-w) (_ * s)).left_comm]
    simp only [mul_sub, mul_assoc, ← mul_assoc (S.Θ (-1)) (S.Θ 1), ← AddChar.map_add_eq_mul (S.Θ) (-1) 1, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]; rfl
  obtain ⟨xσ, yσ, xτ, yτ, ys, uσ, uτ⟩ := And.intro (W.fst_mem mσ) <| And.intro (W.snd_mem mσ) <| And.intro (W.fst_mem mτ) <| And.intro (W.snd_mem mτ) <|
    And.intro (W.snd_mem m) <| And.intro ((S.Θ.val_isUnit (-w)).mul uσ) ((S.Θ.val_isUnit (-w)).mul uτ)
  generalize S.Θ (-w) * σ = σ, S.Θ (-w) * τ = τ, S.Θ (-1) * s = s at near xσ yσ xτ yτ ys uσ uτ
  have side (φ : S.R₁ →ₒ S.R) : ‖φ s * φ τ - ev (φ (S.fam a)) * od (φ σ)‖ ≤ ε := by
    simpa only [map_sub, map_mul, Variety.map_ev, Variety.map_oddEmbedding] using (φ.rank_map _).trans_le near
  obtain ⟨γ, e, apart⟩ := (Variety.evenEmbedding_apart_oddEmbedding (S.snd (S.fam a)) (S.fst σ)).exists_copy (od (S.snd σ))
  have other := side S.snd
  rw [← rank_smul (g := γ), smul_sub, smul_mul' γ (ev _), e] at other
  have den : W.room.IsDen (S.snd σ) := W.isDen yσ (Pair.snd_mem uσ.unit⁻¹.1) (by simp [← map_mul])
  replace xσ : od _ ∈ _ := W.room.sec.moved _ xσ
  replace yσ : γ • od _ ∈ _ := W.room.sec.copy γ (W.room.sec.moved _ yσ)
  obtain ⟨A, nA, near⟩ := Low.congruence (P := S.toPair) a 1 p
  obtain ⟨θ, pos, near⟩ := (eventually_mem_nhdsWithin.and near).exists
  rw [translate_one] at near
  refine ⟨S.fst τ * γ • od (S.snd σ), add_zero w ▸ W.room.mul_sec xτ yσ, .mul (W.isDen xτ (Pair.fst_mem uτ.unit⁻¹.1) (by simp [← map_mul])) ((den.copy _).copy γ),
    _, W.room.sec.mono (by simp) (W.room.mul_sec (W.room.sec.copy γ (W.room.mul_sec ys yτ)) xσ), ev (S.fst (S.fam a) - S.snd (S.fam a)),
    Pair.copy_poly _ (sub_mem (Pair.fst_mem _) (Pair.snd_mem _)), (r.single a).mono fun _ h => h.copy _, ⟨θ, pos, A, nA, _, image_singleton ▸ near.moved TestsBoundedBy.even,
      (Variety.map_ev ..).trans (congrArg ev (fam_sub a).symm)⟩, _, _, W.room.mul_sec xσ yσ, ?_⟩
  refine le_of_eq_of_le (congrArg _ ?_) (norm_sub_le_of_le ((rank_mul_le_left _ (γ • od (S.snd σ))).trans (side S.fst)) ((rank_mul_le_left _ (od (S.fst σ))).trans other))
  simp only [map_sub, sub_mul, mul_assoc, apart.comm.eq]; abel

theorem exists_common (Z : Finset S.R₁) (h : ∀ s ∈ Z, S.IsTame s ∧ s ∈ S.sec₁ 1 ∧ ∀ γ : 𝔖, γ • S.fst (S.Θ (-1) * s) = S.fst (S.Θ (-1) * s)) (pw : 0 < w) (p : 0 < ε) :
    ∃ σ ∈ W.room.sec w, W.room.IsDen σ ∧ ∀ s ∈ Z, ∃ g ∈ W.room.sec w, IsTame l T ε (S.fst (S.Θ (-1) * s) * σ - g) := by
  classical
  induction Z using Finset.induction generalizing w with
  | empty => exact ⟨1, W.room.sec.one pw.le, .one, by simp⟩
  | insert s Z _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨⟨σ, m, d, all⟩, τ, k, e, g, i, tame⟩ := And.intro (ih h.2 (half_pos pw)) (r.exists_tame h.1.1 h.1.2.1 (half_pos pw) p)
    obtain ⟨γ, apart⟩ := exists_apart_copy τ σ
    rw [← add_halves w]
    refine ⟨_, W.room.mul_sec m (W.room.sec.copy γ k), d.mul (e.copy γ), (Finset.forall_mem_insert ..).2 ⟨⟨_, W.room.mul_sec (W.room.sec.copy γ i) m, ?_⟩, fun s j =>
      let ⟨_, i, h⟩ := all s j; ⟨_, W.room.mul_sec i (W.room.sec.copy γ k), by simpa only [sub_mul, mul_assoc] using h.mul (W.room.sec.copy γ k)⟩⟩⟩
    simpa only [smul_sub, smul_mul', h.1.2.2, sub_mul, mul_assoc, apart.comm.eq] using (tame.copy γ).mul m

set_option maxHeartbeats 400000 in
theorem eventually_monomialsGenerate (h : S.HasMonomials) : ∀ᶠ A in (𝓝 (1 : Label n)).smallSets, ∀ᶠ i in l, ((T i).contacts A).MonomialsGenerate := by
  classical
  obtain ⟨Z, tame, gen⟩ := h.generate (w := 1 / 8) (by simp)
  have p := div_pos tolerance_pos three_pos
  have scalar (s) (m : s ∈ Z) (γ : 𝔖) : γ • S.fst (S.Θ (-1) * s) = S.fst (S.Θ (-1) * s) := by rw [fst_twist, smul_twist]; exact congrArg _ (((tame s m).2.2 true).scalar γ)
  obtain ⟨σ, mσ, den, all⟩ := r.exists_common (w := 1 / 8) Z (fun s m => ⟨(tame s m).2.1, (tame s m).1, scalar s m⟩) (by simp) p
  choose g mg f poly ratio near D u mu close using fun s : Z => all s s.2
  choose θ pos B nB a near eq using near
  filter_upwards [eventually_all.2 fun s => eventually_smallSets_subset.2 (nB s)] with A sub
  filter_upwards [eventually_all.2 ratio] with i ratio
  refine ⟨Z.image fun s => S.fst (S.Θ (-1) * s), σ, mσ, den, fun N t lt => ?_, Finset.forall_mem_image.2 fun s m => ⟨W.fst_mem (tame s m).1, scalar s m, fun k ne => ?_, ?_⟩⟩
  · have lim := W.tendsto_gap (W.room.sec.one le_rfl) (Z.finite_toSet.image fun s => S.fst (S.Θ (-1) * s) ^ N)
      (image_subset_iff.2 fun s m => mem_preimage.2 (power_scalar (scalar s m) N ▸ W.room.sec.power (W.fst_mem (tame s m).1) N)) (t + N) (t + N / 8)
    rw [Finset.coe_image, image_image, ← ENNReal.toReal_eq_toReal_iff' (W.room.ne_top le_rfl) ENNReal.zero_ne_top, ← W.room.mul_one]
    refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun b q => ?_))
    have zero := (len_theta (-(t + N + N / 8, b)) ..).trans (gen true N t b (by linarith [N.cast_nonneg (α := ℝ)]) q)
    dsimp only
    rw [nonpos_iff_eq_zero.1 ((S.G.mono ?_ ?_).trans zero.le)]; simp
    · rw [← im_twist, affine_im]; simp [twist_eq, theta_mul, bidegree, div_eq_inv_mul]
    simp only [Submodule.map_iSup]
    refine iSup₂_le fun s m => le_iSup_of_le ⟨_, s, m, rfl⟩ (le_of_eq ?_)
    rw [← im_twist, affine_im]
    dsimp only
    rw [← map_pow S.fst, ((Apart.of_fixed (S.Θ_scalar · _)).commute).mul_pow, ← AddChar.map_nsmul_eq_pow, smul_neg, fst_twist, twist_twist, map_pow S.fst]
    refine congrArg₂ (fun D E => S.im (S.twist D (S.fst s ^ N)) E) ?_ ?_ <;> ext <;> simp [bidegree] <;> ring
  · rw [fst_twist, twist_eq, map_mul, W.roots ne, (theta_comm ..).mul_pow, show W.room.root k (S.fst s) ^ k = S.fst s from ((tame s m).2.2 true).root ne]
    have (D : ℝ × ℝ) (k : ℕ) : S.theta D ^ k = S.theta ((k : ℝ) • D) := by induction k <;> simp [pow_succ, theta_mul, add_smul, *]
    rw [this, smul_inv_smul₀ (by positivity)]
  lift s to Z using m
  obtain ⟨H, ρ, mρ, d, apart, q, mq, small⟩ := (ratio s).apart p (σ, g s, u s)
  obtain ⟨E, le⟩ := (T i).le H
  refine ⟨_, mg s, _, div_pos (pos s) four_pos, H, max E (E + D s), ρ, W.room.sec.mono le_sup_left (le mρ), d, ?_, _, W.room.sec.mono le_sup_right (W.room.mul_sec (le mq) (mu s)),
    ⟨{q}, ⟨by simp, by simpa, ((T i).faint_of_near (ι := Unit) (f := fun _ => a s) (by simpa using (near s).subset (sub s)) mρ (fun _ => mq) fun _ => eq s ▸ small).mono le_rfl
      (by simp; linarith) (by simp)⟩,
      singleton_subset_iff.2 (W.room.mul_mem (subset_span rfl) (W.room.poly_mem (mu s)))⟩, ?_⟩
  · rintro _ (rfl | rfl) <;> exact Apart.commute (by apart!)
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le ((rank_mul_le_left _ ρ).trans (close s)) ((rank_mul_le_left _ (u s)).trans small)).trans (by linarith))
  simp only [sub_mul, mul_assoc, (show ρ ⫫ u s by apart!).comm.eq]; abel

end Ratios

end Heights

end FormsAsCovers.Summit.Diagonal.Layers

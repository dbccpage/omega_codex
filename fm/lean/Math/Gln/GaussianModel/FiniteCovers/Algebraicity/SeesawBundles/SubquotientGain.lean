import Gln.GaussianModel.FiniteCovers.Algebraicity.SeesawBundles.OptimalSubbundle
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags MeasureTheory Filter Topology NeutralBundleDegrees
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes}

variable (W) in
structure Window where
  Φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)
  Ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)
  prod : Host.IsProd Φ Ψ
  z : GaussianFoundations.Flag (W.Sub Unit)
  simple : GaussianFoundations.Flag.IsFinite z
  fin (x) : extendedHeight (z x) ≠ ∞
  len_z : GaussianFoundations.Flag.mean z = 0
  s : ℝ
  nonneg : 0 ≤ s

namespace Window
variable (w : Window W) {lo hi lo' hi' a b : W.Sub Unit} {Z Z' : W.Sub Unit}

theorem emb : GaussianFoundations.Flag.Map.IsEmb w.Φ := w.prod.left.embed

def subquotientTensor (lo hi : W.Sub Unit) (Z : W.Sub Unit) : W.Sub Unit := w.Φ lo ⊔ w.Φ hi ⊓ w.Ψ Z

@[simp] theorem cylinder_self (Y : W.Sub Unit) (Z) : w.subquotientTensor Y Y Z = w.Φ Y := sup_inf_self

@[simp] theorem subquotientTensor_bot (lo hi) : w.subquotientTensor lo hi ⊥ = w.Φ lo := by simp [subquotientTensor, w.Ψ.bot]

theorem subquotientTensor_top (le : lo ≤ hi) : w.subquotientTensor lo hi ⊤ = w.Φ hi := by simp [subquotientTensor, w.Ψ.top, w.Φ.mono le]

theorem cylinder_top (lo Z) : w.subquotientTensor lo ⊤ Z = w.Φ lo ⊔ w.Ψ Z := by simp [subquotientTensor, w.Φ.top]

theorem cylinder_mono (p : lo ≤ lo') (q : hi ≤ hi') (r : Z ≤ Z') : w.subquotientTensor lo hi Z ≤ w.subquotientTensor lo' hi' Z' :=
  sup_le_sup (w.Φ.mono p) (inf_le_inf (w.Φ.mono q) (w.Ψ.mono r))

theorem cylinder_le (le : lo ≤ hi) (Z) : w.subquotientTensor lo hi Z ≤ w.Φ hi := sup_le (w.Φ.mono le) inf_le_left

theorem rk_cyl (le : lo ≤ hi) (Z) : GaussianFoundations.rk (w.subquotientTensor lo hi Z) = GaussianFoundations.rk lo + (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * GaussianFoundations.rk Z := NeutralBundleDegrees.rk_sup_inf_of_isProd w.prod le Z

theorem cylinder_inf_and_sup (p : lo ≤ hi) (q : lo' ≤ hi') (Z) : w.subquotientTensor (lo ⊓ lo') (hi ⊓ hi') Z = w.subquotientTensor lo hi Z ⊓ w.subquotientTensor lo' hi' Z ∧
    w.subquotientTensor (lo ⊔ lo') (hi ⊔ hi') Z = w.subquotientTensor lo hi Z ⊔ w.subquotientTensor lo' hi' Z := by
  have d : w.Φ hi ⊓ w.Ψ Z ⊔ w.Φ hi' ⊓ w.Ψ Z = w.Φ (hi ⊔ hi') ⊓ w.Ψ Z := by
    refine GaussianFoundations.eq_of_le_of_rk_le (by rw [w.emb.sup]; order) ?_
    have := len_modular (w.Φ hi ⊓ w.Ψ Z) (w.Φ hi' ⊓ w.Ψ Z)
    rw [← inf_inf_distrib_right, ← w.emb.inf] at this
    simp only [(indep w.prod).len_inf] at this ⊢
    linear_combination GaussianFoundations.rk Z * len_modular hi hi' - this
  have e : w.subquotientTensor (lo ⊔ lo') (hi ⊔ hi') Z = w.subquotientTensor lo hi Z ⊔ w.subquotientTensor lo' hi' Z := by
    rw [subquotientTensor, ← d, w.emb.sup, sup_sup_sup_comm]; rfl
  refine ⟨GaussianFoundations.eq_of_le_of_rk_le (le_inf (w.cylinder_mono inf_le_left inf_le_left le_rfl) (w.cylinder_mono inf_le_right inf_le_right le_rfl)) ?_, e⟩
  have := len_modular (w.subquotientTensor lo hi Z) (w.subquotientTensor lo' hi' Z)
  rw [← e, w.rk_cyl p, w.rk_cyl q, w.rk_cyl (sup_le_sup p q)] at this
  rw [w.rk_cyl (inf_le_inf p q)]
  linear_combination this - GaussianFoundations.rk Z * len_modular hi hi' - (1 - GaussianFoundations.rk Z) * len_modular lo lo'

theorem subquotientTensor_inf (p : lo ≤ hi) (Y Z) : w.subquotientTensor lo hi Z ⊓ w.Φ Y = w.subquotientTensor (lo ⊓ Y) (hi ⊓ Y) Z := by rw [(w.cylinder_inf_and_sup p le_rfl Z).1, cylinder_self]

theorem cylinder_sup (p : lo ≤ hi) (Y Z) : w.subquotientTensor lo hi Z ⊔ w.Φ Y = w.subquotientTensor (lo ⊔ Y) (hi ⊔ Y) Z := by rw [(w.cylinder_inf_and_sup p le_rfl Z).2, cylinder_self]

theorem ht_Φ (h : extendedHeight a ≠ ∞) : extendedHeight (w.Φ a) ≠ ∞ := (ht_emb w.prod.left a).trans_ne h

theorem eht_cyl_ne_top (n : Nest lo hi) (x) : extendedHeight (w.subquotientTensor lo hi (w.z x)) ≠ ∞ :=
  ht_sup_ne (w.ht_Φ n.lo) (ht_inf_ne (w.ht_Φ n.hi) ((ht_emb w.prod.right _).trans_ne (w.fin x)))

theorem step_le (x : ℝ) : w.z (x + w.s) ≤ w.z (x - w.s) := GaussianFoundations.Flag.antitone _ (by linarith [w.nonneg])

theorem nest (n : Nest lo hi) (x : ℝ) : Nest (w.subquotientTensor lo hi (w.z (x + w.s))) (w.subquotientTensor lo hi (w.z (x - w.s))) :=
  ⟨w.cylinder_mono le_rfl le_rfl (w.step_le x), w.eht_cyl_ne_top n _, w.eht_cyl_ne_top n _⟩

theorem integrable (f : W.Sub Unit → ℝ) (bot : f ⊥ = 0) (top : f ⊤ = 0) : Integrable fun x => f (w.z x) := by
  simpa using integrable_steps w.simple 0 0 (f := fun Z _ _ => f Z) (fun _ => continuous_const) (fun _ => bot) fun _ => top

variable {G : Type} {K : Cells 𝒟 G} [Terms W K] [Nonempty G] [Finite G] {M M' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {θ : ℝ}

def level (M : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (θ : ℝ) (lo hi : W.Sub Unit) (x : ℝ) : ℝ :=
  h1 M (x + θ) (w.subquotientTensor lo hi (w.z (x + w.s))) (w.subquotientTensor lo hi (w.z (x - w.s)))

def gain (M : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (θ : ℝ) (lo hi : W.Sub Unit) : ℝ := ∫ x, w.level M θ lo hi x

def rise (M : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (lo hi : W.Sub Unit) (Z : W.Sub Unit) : ℝ :=
  dg M (w.subquotientTensor lo hi Z) + dg M (w.subquotientTensor hi ⊤ Z) - dg M (w.Φ hi) - dg M (w.subquotientTensor lo ⊤ Z)

variable (h : IsMarking K.Split M)
include h

theorem integrable_level (θ : ℝ) (n : Nest lo hi) : Integrable (w.level M θ lo hi) := by
  have := integrable_steps w.simple (-w.s) w.s (f := fun Z Z' x => h1 M (x + θ) (w.subquotientTensor lo hi Z) (w.subquotientTensor lo hi Z'))
  simp only [sub_neg_eq_add] at this
  exact this (fun u => ((continuous_best h (w.nest n u)).comp (continuous_add_const θ)).sub (by unfold subbundleObjective; fun_prop))
    (by simp [h1, best_self h _ (w.ht_Φ n.lo)]) (by simp [h1, w.subquotientTensor_top n.le, best_self h _ (w.ht_Φ n.hi)])

theorem gain_self (f : extendedHeight a ≠ ∞) : w.gain M θ a a = 0 := by simp [gain, level, h1, best_self h _ (w.ht_Φ f)]

theorem gain_onto (n : Nest lo hi) (n' : Nest lo' hi') (le : lo' ≤ lo) (e : lo ⊔ hi' = hi) : w.gain M θ lo hi ≤ w.gain M θ lo' hi' := by
  have le' := le_sup_right.trans e.le
  refine integral_mono (w.integrable_level h θ n) (w.integrable_level h θ n') fun x => h1_le h _ (w.nest n x) (w.eht_cyl_ne_top n' _)
    ((sup_le (w.nest n x).le (w.cylinder_mono le le' le_rfl)).antisymm ?_) (le_inf (w.cylinder_mono le le' le_rfl) (w.nest n' x).le)
  refine le_trans ?_ (sup_le_sup_right le_sup_left _)
  rw [sup_comm, w.cylinder_sup n'.le, sup_eq_right.2 le, sup_comm, e]

theorem gain_add (n : Nest a hi) (n' : Nest b hi) (e : a ⊔ b = hi) : w.gain M θ a hi + w.gain M θ b hi ≤ w.gain M θ (a ⊓ b) hi := by
  have m : Nest (a ⊓ b) hi := inf_idem hi ▸ n.inf n'
  rw [gain, gain, ← integral_add (w.integrable_level h θ n) (w.integrable_level h θ n')]
  refine integral_mono ((w.integrable_level h θ n).add (w.integrable_level h θ n')) (w.integrable_level h θ m) fun x => ?_
  have f := w.eht_cyl_ne_top m (x - w.s)
  have k {c} (n : Nest c hi) (le : a ⊓ b ≤ c) := h1_le h (x + θ) (w.nest n x) f ((sup_le (w.nest n x).le
    (w.cylinder_mono le le_rfl le_rfl)).antisymm (le_trans (by rw [sup_comm, w.cylinder_sup m.le, sup_eq_right.2 le, sup_eq_left.2 n.le])
      (sup_le_sup_right (le_sup_left (a := w.Φ c)) _))) le_rfl
  have s := best_supermod h (x + θ) ⟨inf_le_right, ht_inf_ne (w.eht_cyl_ne_top n (x + w.s)) f, f⟩
    ⟨inf_le_right, ht_inf_ne (w.eht_cyl_ne_top n' (x + w.s)) f, f⟩
  rw [← inf_inf_distrib_right, ← (w.cylinder_inf_and_sup n.le n'.le _).1, inf_idem, inf_idem, inf_eq_left.2 (w.nest m x).le, sup_idem,
    (sup_le inf_le_right inf_le_right).antisymm, best_self h _ f] at s
  · have := add_le_add (k n inf_le_left) (k n' inf_le_right)
    simp only [level, h1] at this ⊢
    linarith
  · refine le_trans ?_ (sup_le_sup (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_left))
    rw [inf_comm (w.Φ a), inf_comm (w.Φ b), w.subquotientTensor_inf m.le, w.subquotientTensor_inf m.le,
      ← (w.cylinder_inf_and_sup (inf_le_inf_right _ m.le) (inf_le_inf_right _ m.le) _).2, inf_eq_right.2 n.le, inf_eq_right.2 n'.le, e]
    exact w.cylinder_mono (by order) le_rfl le_rfl

theorem gain_sum {ι : Type} {k lo : ι → W.Sub Unit} (f : extendedHeight hi ≠ ∞) (n : ∀ i, Nest (k i) (lo i)) (σ : Finset ι)
    (ind : ∑ i ∈ σ, GaussianFoundations.exc hi (k i) ≤ GaussianFoundations.exc hi (σ.inf k)) :
    extendedHeight (σ.inf lo) ≠ ∞ ∧ ∑ i ∈ σ, w.gain M θ (hi ⊓ lo i) hi ≤ w.gain M θ (hi ⊓ σ.inf lo) hi := by
  induction σ using Finset.cons_induction with
  | empty => simp [w.gain_self h f]
  | cons i σ _ ih =>
    simp only [Finset.sum_cons, Finset.inf_cons] at ind ⊢
    obtain ⟨g, ih⟩ := ih (by linarith [GaussianFoundations.excess_inf_le₂ hi (k i) (σ.inf k)])
    refine ⟨ht_inf_ne (n i).hi g, (add_le_add_right ih _).trans ?_⟩
    rw [inf_inf_distrib_left]
    refine w.gain_add h ⟨inf_le_left, ht_inf_ne f (n i).hi, f⟩ ⟨inf_le_left, ht_inf_ne f g, f⟩
      (GaussianFoundations.eq_of_le_of_rk_le (sup_le inf_le_left inf_le_left) (le_trans ?_ (len_le_len (sup_le_sup (inf_le_inf_left _ (n i).le)
        (inf_le_inf_left _ (Finset.inf_mono_fun fun j _ => (n j).le))))))
    have a := gap_finsetInf_le σ hi k
    rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂ hi (_ ⊓ _), inf_inf_distrib_left] at ind
    linarith [len_modular (hi ⊓ k i) (hi ⊓ σ.inf k), GaussianFoundations.excess_eq_rank_sub_rank_inf₂ hi (σ.inf k)]

theorem gain_marks (h' : IsMarking K.Split M') (n : Nest lo hi) (k : ∀ X Y, X ≤ Y → Y ≤ w.Φ hi →
    dg M' Y - dg M' X + θ * (GaussianFoundations.rk Y - GaussianFoundations.rk X) ≤ dg M Y - dg M X) : w.gain M θ lo hi ≤ w.gain M' 0 lo hi :=
  integral_mono (w.integrable_level h θ n) (w.integrable_level h' 0 n) fun x => sub_le_iff_le_add.2 <|
    (w.nest n x).best_le fun X p q f => by
      have := le_best h' (x + 0) p q f
      simp only [level, h1, subbundleObjective] at this ⊢
      linarith [k _ _ q (w.cylinder_le n.le _)]

omit h in
def stack (V : ℕ → W.Sub Unit) (θ : ℕ → ℝ) (u : ℝ) : ℕ → W.Sub Unit
  | 0 => ⊤
  | n + 1 => stack V θ u n ⊓ w.subquotientTensor (V (n + 1)) ⊤ (w.z (u - θ n))

theorem le_sum_gain {r : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {V : ℕ → W.Sub Unit} {θ : ℕ → ℝ} {n : ℕ} {m : ℝ} {Λ y₀ : GaussianFoundations.Flag (W.Sub Unit)} {U : GaussianFoundations.Flag (W.Sub Unit)}
    (emb : GaussianFoundations.Flag.Map.IsEmb r) (nest : ∀ j, Nest (V (j + 1)) (V j)) (top : V 0 = ⊤) (mono : Monotone θ) (m0 : 0 ≤ m)
    (hk : ∀ Z, GaussianFoundations.rk (w.Φ (V n) ⊔ r Z) = 1 - m * (1 - GaussianFoundations.rk Z)) (hΛ : ∀ v, r (Λ v) ≤ w.Φ (V n) ⊔ (av M) v)
    (hU : ∀ j, ∃ α < θ j, U α ≤ V (j + 1)) :
    m * (∫ t in -w.s..w.s, GaussianFoundations.Flag.mean (GaussianFoundations.Flag.shift y₀ t ⊔ Λ)) -
      2 * w.s * (GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map y₀ r) (GaussianFoundations.Flag.map U w.Φ + GaussianFoundations.Flag.map w.z w.Ψ) 0 + (dg M ⊤ - dg M (w.Φ (V n)))) ≤
    ∑ j ∈ .range n, w.gain M (θ j) (V (j + 1)) (V j) + ∫ x, ∑ j ∈ .range n, w.rise M (V (j + 1)) (V j) (w.z x) := by
  have full (j) : Nest (V j) ⊤ := ⟨le_top, (nest j).hi, by simp⟩
  have low (n u) : Nest (w.Φ (V n)) (w.stack V θ u n) := by
    induction n with
    | zero => exact ⟨le_top, w.ht_Φ (nest 0).hi, by simp [stack]⟩
    | succ n ih => exact ⟨le_inf ((w.Φ.mono (nest n).le).trans ih.le) le_sup_left, w.ht_Φ (nest _).hi,
        ht_inf_ne ih.hi (w.eht_cyl_ne_top (full _) _)⟩
  have up (n u) : w.stack V θ u n ≤ w.subquotientTensor (V n) ⊤ (w.z (u - θ n)) := by
    obtain _ | n := n
    · simp [top, w.Φ.top]
    · exact inf_le_right.trans (w.cylinder_mono le_rfl le_rfl (GaussianFoundations.Flag.antitone _ (sub_le_sub_left (mono n.le_succ) _)))
  have join (n Z) : w.subquotientTensor (V (n + 1)) ⊤ Z ⊔ w.Φ (V n) = w.subquotientTensor (V n) ⊤ Z := by
    rw [w.cylinder_sup le_top, sup_eq_right.2 (nest n).le, top_sup_eq]
  have i (j) := w.integrable (w.rise M (V (j + 1)) (V j)) (by simp [rise]) (by simp [rise, w.subquotientTensor_top, (nest j).le])
  have i' (j) := (w.integrable_level h (θ j) (nest j)).fun_add ((i j).comp_sub_right w.s)
  refine (le_integral_h1 h (y := (w.stack V θ · n)) emb m0 hk hΛ ?_ (low n) ?_ ?_ (fun u => ?_) w.nonneg
    (integrable_finsetSum (.range n) fun j _ => (i' j).comp_sub_right (θ j)) fun u => ?_).trans_eq ?_
  all_goals clear hk hΛ
  · induction n with
    | zero => exact .const _
    | succ n ih =>
      exact (ih.pair ((stair w.simple).sub (θ n))).map (f := fun X => X.1 ⊓ w.subquotientTensor (V (n + 1)) ⊤ X.2) fun _ _ le =>
        inf_le_inf le.1 (w.cylinder_mono le_rfl le_rfl le.2)
  · induction n with
    | zero => exact .of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih, eventually_top (FiniteCoverTheory.Flags.Simple.capped (FiniteCoverTheory.Flags.Simple.shift w.simple (θ n)))] with u p q
      rw [stack, p, ← GaussianFoundations.Flag.shift_apply, q, w.subquotientTensor_top le_top, w.Φ.top, inf_idem]
  · induction n with
    | zero => simp [stack, top, w.Φ.top]
    | succ n _ =>
      filter_upwards [eventually_bot (FiniteCoverTheory.Flags.Simple.capped (FiniteCoverTheory.Flags.Simple.shift w.simple (θ n)))] with u q
      exact le_antisymm (inf_le_right.trans (by rw [← GaussianFoundations.Flag.shift_apply, q, subquotientTensor_bot])) (low _ u).le
  · induction n with
    | zero => exact le_top
    | succ n ih =>
      obtain ⟨α, lt, le⟩ := hU n
      refine le_inf ih ((add_apply_le_sup _ _ (a := α) (b := u - θ n) (by linarith)).trans ?_)
      rw [map_apply_of_isSpec w.emb.toIsSpec, map_apply_of_isSpec w.prod.right.embed.toIsSpec, cylinder_top]
      exact sup_le_sup_right (w.Φ.mono le) _
  · refine And.right (a := Nest (w.stack V θ (u + w.s) n) (w.stack V θ (u - w.s) n)) ?_
    induction n with
    | zero => exact ⟨.self (by simp [stack]), by simp [stack, h1, best_self h]⟩
    | succ n ih =>
      have ne : Nest (w.stack V θ (u + w.s) (n + 1)) (w.stack V θ (u - w.s) (n + 1)) := ih.1.inf <| by
        rw [add_sub_right_comm, sub_right_comm]; exact w.nest (full _) _
      have meet (u) : w.stack V θ u (n + 1) ⊓ w.Φ (V n) = w.subquotientTensor (V (n + 1)) (V n) (w.z (u - θ n)) := by
        rw [stack, inf_right_comm, inf_eq_right.2 (low n u).le, inf_comm, w.subquotientTensor_inf le_top, inf_eq_left.2 (nest n).le, top_inf_eq]
      have join' (u) : w.stack V θ u (n + 1) ⊔ w.Φ (V n) = w.stack V θ u n := by
        rw [stack, inf_sup_assoc_of_le _ (low n u).le, join, inf_eq_left.2 (up n u)]
      have a := best_cut h u ne (w.ht_Φ (nest n).hi)
      rw [meet, meet, join', join', add_sub_right_comm] at a
      have b := subbundleFunctional_supermodular h u (low n (u - w.s)).hi (w.eht_cyl_ne_top (full (n + 1)) (u - w.s - θ n))
      rw [(sup_le (up n _) (w.cylinder_mono (nest n).le le_rfl le_rfl)).antisymm
        ((join n _).ge.trans (sup_le le_sup_right (le_sup_of_le_left (low n _).le)))] at b
      change _ ≤ subbundleObjective M u (w.stack V θ (u - w.s) (n + 1)) + _ at b
      refine ⟨ne, ?_⟩
      rw [Finset.sum_range_succ, level, sub_add_cancel, rise]
      have ih := ih.2
      simp only [h1, subbundleObjective, sub_right_comm u w.s, w.rk_cyl (full n).le, w.rk_cyl (full (n + 1)).le,
        w.rk_cyl (nest n).le, w.emb.rk_eq] at a b ih ⊢
      linarith
  · rw [integral_finsetSum _ fun j _ => (i' j).comp_sub_right (θ j), integral_finsetSum _ fun j _ => i j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_sub_right_eq_self fun x => w.level M (θ j) _ _ x + w.rise M (V (j + 1)) (V j) (w.z (x - w.s)),
      integral_add (w.integrable_level h _ (nest j)) ((i j).comp_sub_right _),
      integral_sub_right_eq_self fun x => w.rise M (V (j + 1)) (V j) (w.z x), gain]

end Window
end FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle

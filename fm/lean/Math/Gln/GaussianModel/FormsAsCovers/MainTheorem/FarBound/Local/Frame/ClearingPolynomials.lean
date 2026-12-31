import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Descent
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.MinimalRules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Slopes

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds
open GaussianFoundations.TestsBoundedBy (even odd)
open MulOpposite (op)
open Submodule (span subset_span)
open scoped Pointwise

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] [Fintype ι] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {A A' : P₀ → ℝ} {D D' : P → ℝ} {t t' κ : ℝ}

local notation "𝔽" => X.self.Fn
local notation "𝔽₀" => X₀.self.Fn
local notation "I" => ℕ × ℕ × ℕ

variable (ι) in
structure Lined (X₀ : Summit.Model P₀ d₀) (X : Summit.Model P d) extends Line.Product ι X₀ X where
  systems {A : P₀ → ℝ} : IsConvex A → Tendsto (hom.change.hom '' ·) (X₀.systems A) (X.systems (A ∘ fst))
  nonempty : Nonempty P₀
  convex_ends : IsConvex fun p => ∑ i, |υ i p|
  first (p : P) : X.first p = X₀.first (fst p) + ∑ i, |υ i p|
  major (p : P) : majorant p = majorant (fst p) + ∑ i, |υ i p|

namespace Lined

variable (ι) in
def box (t : ℝ) : Set (ι → ℚ) := {w | ∀ i, |(w i : ℝ)| ≤ t}

variable (f : Lined ι X₀ X)

abbrev link : Link X₀ X := ⟨f.fst, f.hom.change.j, f.hom.change.hom, f.hom.change.const, f.const, f.hom.isPull.convex, f.systems⟩

def up (A : P₀ → ℝ) (t : ℝ) : P → ℝ := A ∘ f.fst + t • fun p => ∑ i, |f.υ i p|

theorem up_add : f.up A t + f.up A' t' = f.up (A + A') (t + t') := by ext; simp [up]; ring

theorem up_mono (l : A ≤ A') (k : t ≤ t') : f.up A t ≤ f.up A' t' := fun p => add_le_add (l _) (mul_le_mul_of_nonneg_right k (by positivity))

theorem up_first (t : ℝ) : t • X.first = f.up (t • X₀.first) t := by ext; simp [up, f.first, mul_add]

theorem up_convex (c : IsConvex A) (z : 0 ≤ t) : IsConvex (f.up A t) := Divisors.add_mem (f.link.convex c) (Divisors.smul_mem z f.convex_ends)

theorem exists_up (c : IsConvex D) : ∃ (A : _) (n : ℕ), IsConvex A ∧ D ≤ f.up A n :=
  let ⟨n, l⟩ := (Pairing.eventually_le_majorant c).exists; ⟨_, n, Pairing.convex_majorant n, l.trans_eq (by ext; simp [up, f.major, mul_add])⟩

theorem exists_pads {Q} (q : X.Near (f.up A t) Q) (c : IsConvex A) (l : t < t') :
    ∃ V : ℕ × ℕ → Set X₀.F, Tendsto V iteratedPairUltrafilter (X₀.systems A) ∧ ∀ᶠ i in iteratedPairUltrafilter, ∃ W ⊆ box ι t', W.Finite ∧ X.tailChartSectionSet Q i ⊆ f.x '' W * f.link.old '' V i := by
  let Φ (n i) := {φ ∈ (X.chart n).grid i | ∀ G : Val (X.E n), G φ ≤ Q n G}
  have near : X₀.Near A fun n G => Q n (G.comp (f.old n)) := ⟨c, fun n => (q.2 n).comp _, fun ε z => (q.3 ε z).mono fun n h p => by
    simpa [up, f.weak, f.fst_pair, f.υ_pair, show X.val n (f.pair p 0) = (X₀.val n p).comp (f.old n) by ext; simp [f.val, f.fst_pair, f.υ_pair]] using h (f.pair p 0)⟩
  refine ⟨fun i => (X₀.chart i.1).x '' (f.old i.1 '' Φ i.1 i.2) * (X₀.chart i.1).base i.2, fun U m => eventually_pair_iff_eventually_eventually.2 ((near.eventually_sections m).mono fun n m =>
    Powers.tendsto_monomials (X := (X₀.chart n).variety.toPads) (X₀.chart n).axioms.narrow (fun i => ((X.chart n).finite_grid i (Q n)).image (f.old n))
      (fun _ => forall_mem_image.2 fun _ m G => m.2 (G.comp _)) m), (tendsto_fst_pairFilter.eventually (q.3 _ (sub_pos.2 l))).mono fun ⟨n, i⟩ h =>
    ⟨(fun φ => (f.weight n · φ)) '' Φ n i, image_subset_iff.2 fun φ m j => ?_, ((X.chart n).finite_grid ..).image _, ?_⟩⟩
  · classical
    by_contra! lt
    obtain ⟨p⟩ := f.nonempty
    obtain ⟨r, big⟩ := exists_nat_gt ((A p + (t' - t) * X₀.weak p - X₀.val n p (f.old n φ)) / (|(f.weight n j φ : ℝ)| - t'))
    rw [div_lt_iff₀ (sub_pos.2 lt)] at big
    have this (v : ℝ) := (sub_le_sub_right (m.2 _) _).trans (abs_le.1 (h (f.pair p (Pi.single j v)))).2
    simp only [up, f.val, f.weak, f.fst_pair, f.υ_pair, Pi.add_apply, Function.comp, Pi.smul_apply, smul_eq_mul, Pi.single_apply, apply_ite abs, abs_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    have a := this r; have b := this (-r)
    simp only [abs_neg, Nat.abs_cast] at a b
    rcases abs_choice (f.weight n j φ : ℝ) with e | e <;> rw [e] at big <;> linarith
  · rintro _ ⟨_, ⟨φ, m, rfl⟩, b, k, rfl⟩
    obtain ⟨b, k, rfl⟩ := (f.base n i).le k
    exact ⟨_, ⟨_, ⟨φ, m, rfl⟩, rfl⟩, _, ⟨_, mul_mem_mul ⟨_, ⟨φ, m, rfl⟩, rfl⟩ ‹b ∈ _›, rfl⟩, by simp only [map_mul, ← mul_assoc, ← f.scalar]⟩

def sec (D : P → ℝ) : AddSubgroup 𝔽 :=
  .closure {x | ∃ A, ∃ s ∈ secs X₀ A, ∃ w : ι → ℚ, A ∘ f.fst + ∑ i, (w i : ℝ) • f.υ i ≤ D ∧ f.link.fn s * X.self.embed (f.x w) = x}

theorem fixed_embed (γ : 𝔖) (w) : γ • X.self.embed (f.x w) = X.self.embed (f.x w) := by rw [← map_smul, f.fixed]

theorem convex_weight (w : ι → ℚ) : IsConvex (∑ i, (w i : ℝ) • f.υ i) := by classical exact (Summit.convex P).Convex.sum_mem fun i _ => f.convex_unit _ i

theorem embed_mem (w : ι → ℚ) : X.self.embed (f.x w) ∈ secs X (∑ i, (w i : ℝ) • f.υ i) := by
  classical exact mem_secs_of_mem_self_secs (f.convex_weight w) ⟨_, f.fixed_mem X.self w, rfl⟩

theorem sec_mono : Monotone f.sec := fun _ _ l => AddSubgroup.closure_mono fun _ ⟨A, s, m, w, k, e⟩ => ⟨A, s, m, w, k.trans l, e⟩

theorem sec_copy (γ : 𝔖) {s} (m : s ∈ f.sec D) : γ • s ∈ f.sec D := by
  refine (AddSubgroup.closure_le ((f.sec D).comap (DistribSMul.toAddMonoidHom 𝔽 γ))).2 ?_ m
  rintro _ ⟨A, s, m, w, l, rfl⟩
  exact AddSubgroup.subset_closure ⟨A, _, smul_mem_sections₃ γ m, w, l, ((smul_mul' γ ..).trans (by rw [f.fixed_embed, map_smul])).symm⟩

theorem sec_mul {s r} (m : s ∈ f.sec D) (k : r ∈ f.sec D') : s * r ∈ f.sec (D + D') := by
  refine (AddSubgroup.closure_le ((f.sec (D + D')).comap (.mulRight r))).2 (fun s h => (AddSubgroup.closure_le ((f.sec (D + D')).comap (.mulLeft s))).2 ?_ k) m
  obtain ⟨A, s, m, w, l, rfl⟩ := h
  rintro _ ⟨A', r, k, v, l', rfl⟩
  refine AddSubgroup.subset_closure ⟨_, _, mul_mem_sections₂ m k, w + v, le_of_eq_of_le ?_ (add_le_add l l'), ?_⟩
  · simp only [Pi.add_comp, Pi.add_apply, Rat.cast_add, add_smul, Finset.sum_add_distrib]; abel
  · rw [map_mul, AddChar.map_add_eq_mul, map_mul]; exact (Apart.of_fixed (f.fixed_embed · w)).commute.symm.mul_mul_mul_comm ..

theorem mem_sec {s w} (m : s ∈ secs X₀ A) (k : w ∈ box ι t) : f.link.fn s * X.self.embed (f.x w) ∈ f.sec (f.up A t) :=
  AddSubgroup.subset_closure ⟨A, s, m, w, add_le_add le_rfl fun p => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans (by grw [abs_mul, k i]), rfl⟩

theorem clear_span {V} (h : X₀.IsSystem κ A V) (c : IsConvex A) (p : 0 < κ) {T : Set Site} (k : T.Countable) {z} (m : z ∈ span X.kᵐᵒᵖ (f.x '' box ι t * f.link.old '' V)) :
    ∃ σ ∈ f.sec (f.up (κ • X₀.first) 0), IsUnit σ ∧ Lies Tᶜ σ ∧ ∃ b ∈ f.sec (f.up (A + κ • X₀.first) t), ‖σ * X.self.embed z - b‖ ≤ 2 * κ := by
  have big := X₀.isBig_first.smul p
  have old {A s} (m : s ∈ secs X₀ A) : f.link.fn s ∈ f.sec (f.up A 0) := by simpa using f.mem_sec (w := 0) (t := 0) m (by simp [box])
  obtain ⟨σ, i, off, y, small, h⟩ := h.2.exists_unit big.1 big.2 (Divisors.add_mem c big.1) (h.1.image _).countable k
  suffices ∃ b ∈ f.sec (f.up (A + κ • X₀.first) t), f.link.fn y ∣ f.link.fn σ * X.self.embed z - b from
    ⟨_, old i, σ.isUnit.map _, f.link.fn.lies_iff.2 off, this.imp fun _ h => ⟨h.1, (norm_le_of_dvd h.2).trans (by rwa [OpHom.rank_map])⟩⟩
  refine Submodule.span_induction ?_ ⟨0, zero_mem _, by simp⟩ (fun _ _ _ _ ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, add_mem a b, by simpa only [map_add, mul_add, add_sub_add_comm] using dvd_add x y⟩)
    (fun a _ _ ⟨b, m, d⟩ => ⟨b * X.self.embed (emb _ _ a.unop), ?_, by simpa only [smul_eq, map_mul, sub_mul, mul_assoc] using d.mul_right (X.self.embed (emb _ _ a.unop))⟩) m
  · rintro _ ⟨_, ⟨w, m, rfl⟩, _, ⟨a, k, rfl⟩, rfl⟩
    obtain ⟨b, i, d⟩ := h _ ⟨a, k, rfl⟩
    refine ⟨_, f.mem_sec i m, ((map_dvd f.link.fn d).mul_right (X.self.embed (f.x w))).trans (dvd_of_eq ?_)⟩
    simp only [(Apart.of_fixed (z := f.link.old a) (f.fixed · w)).commute.eq, map_sub, map_mul, sub_mul, mul_assoc]
    simp [twice, Model.Over.embed]
  · obtain ⟨a, e⟩ := f.link.bijective.2 (mk₂ fun _ => a.unop)
    simpa only [up_add, add_zero, f.link.fn_emb, e, emb_mk₂] using! f.sec_mul m (old (emb_mem_sections_zero a))

theorem norm_clear {F : Type} [OpField F] {ρ τ b b' a σ β : F} (c : Commute (od τ) ρ) :
    ‖ρ * od b * ev a - od τ * b'‖ ≤ ‖ev a * od σ - β‖ + ‖ρ * β - b'‖ + ‖τ * σ - b‖ := by
  have e : ρ * od b * ev a - od τ * b' = od τ * ρ * (ev a * od σ - β) + od τ * (ρ * β - b') - ρ * od (τ * σ - b) * ev a := by
    simp only [(commute_evenEmbedding_oddEmbedding a σ).eq, map_sub, map_mul, mul_sub, sub_mul, ← mul_assoc, c.eq]; abel
  exact e ▸ norm_sub_le_of_le (norm_add_le_of_le (rank_mul_le_right ..) (rank_mul_le_right ..)) (by grw [rank_mul_le_mid, norm_hom])

theorem odd_mem_section {s : 𝔽} (m : s ∈ f.sec D) : od s ∈ f.sec D := let ⟨γ, (e : od s = _)⟩ := exists_move_eq odd s; e ▸ f.sec_copy γ m

theorem clear (c : IsConvex A) (z : 0 ≤ t) (p : 0 < κ) : ∀ᶠ N in X.systems (f.up A t), ∀ a ∈ N, ∃ σ ∈ f.sec ((5 * κ) • X.first),
    ∃ b ∈ f.sec (f.up A t + (5 * κ) • X.first), 1 - 5 * κ ≤ ‖σ‖ ∧ ev a ⫫ σ ∧ ‖σ * X.self.embed (ev a) - b‖ ≤ 5 * κ := by
  have big := X.isBig_first.smul p
  have big₀ := X₀.isBig_first.smul p
  obtain ⟨⟨Q, q⟩, R, r⟩ := And.intro (X.exists_near (f.up_convex c z)) (X.exists_near big.1)
  obtain ⟨V, lim, pad⟩ := f.exists_pads (f.up_first κ ▸ r) big₀.1 (lt_add_of_pos_right _ p)
  obtain ⟨V', lim', pad'⟩ := f.exists_pads (f.up_add ▸ f.up_first κ ▸ q.add r) (Divisors.add_mem c big₀.1) (lt_add_of_pos_right _ p)
  refine (Model.systems_fraction q r big.3 p).mono fun N h a m => ?_
  obtain ⟨i, ⟨σ, mσ, unit, γ, y, small, h⟩, ⟨W, sub, -, pad⟩, ⟨W', sub', -, pad'⟩, sys, sys'⟩ :=
    (h.and (pad.and (pad'.and ((Model.tendsto_systems.1 lim _ (half_pos p)).and (Model.tendsto_systems.1 lim' _ p))))).exists
  obtain ⟨β, mβ, d⟩ := mem_share.1 (h a m)
  replace sys : X₀.IsSystem κ (κ • X₀.first) (V i ∪ 1) := by simpa only [add_halves] using sys.union ((X₀.isSystem_one (half_pos p)).mono le_rfl big₀.2)
  replace pad : X.tailChartSectionSet R i ∪ 1 ⊆ f.x '' box ι (κ + κ) * f.link.old '' (V i ∪ 1) := by
    refine union_subset (pad.trans (Set.mul_subset_mul (Set.image_mono sub) (Set.image_mono subset_union_left))) (Set.one_subset.2 ?_)
    have zero : 0 ∈ box ι (κ + κ) := fun _ => by simpa using p.le
    simpa only [AddChar.map_zero_eq_one, map_one, mul_one] using mul_mem_mul (mem_image_of_mem f.x zero) (mem_image_of_mem f.link.old (mem_union_right (V i) Set.one_mem_one))
  obtain ⟨τ, mτ, uτ, -, b, mb, near⟩ := f.clear_span sys big₀.1 p countable_empty (Submodule.span_mono pad mσ)
  obtain ⟨T, cT, on⟩ := exists_lies (ev a, od τ)
  obtain ⟨ρ, mρ, uρ, off, b', mb', near'⟩ := f.clear_span (t := t + κ + κ) (sys'.copy γ) (Divisors.add_mem c big₀.1) p cT (Submodule.span_mono (image_subset_iff.2 (pad'.trans (by
    rintro _ ⟨_, ⟨w, m, rfl⟩, _, ⟨a, k, rfl⟩, rfl⟩; exact ⟨_, ⟨w, sub' m, rfl⟩, _, ⟨_, ⟨a, k, rfl⟩, rfl⟩, by simp [f.fixed, map_smul]⟩))) mβ)
  rw [lies_prod] at on
  have le := first_mono X₀ (show κ + (κ + κ) ≤ 5 * κ by linarith)
  simp only [add_smul] at le
  refine ⟨ρ * od b, f.sec_mono ?_ (f.sec_mul mρ (f.odd_mem_section mb)), od τ * b', f.sec_mono ?_ (f.sec_mul (f.odd_mem_section mτ) mb'), ?_,
    (Apart.mul (Apart.symm (show ev a ⫫ ρ from ⟨T, on.1, off⟩)) ((lies_ev a).apart (lies_range_odd_oddEmbedding b) disjoint_halves).symm).symm, ?_⟩
  · rw [f.up_first, up_add]; exact f.up_mono le (by linarith)
  · rw [f.up_first, up_add, up_add]; exact f.up_mono (le_of_eq_of_le (by abel) (add_le_add (le_refl A) le)) (by linarith)
  · rw [rank_unit_mul uρ, norm_hom]; linarith only [near, p, norm_sub_norm_le (τ * X.self.embed σ) b, isUnit_iff_rank.1 (uτ.mul (unit.map X.self.embed))]
  replace d := (X.self.embed.rank_map _).trans_le ((norm_le_of_dvd d).trans small)
  rw [map_sub, map_mul, map_ev, map_oddEmbedding] at d
  rw [map_ev]
  exact (norm_clear (commute_of_lies on.2 off)).trans ((add_le_add_three d near' near).trans_eq (by ring))

def letters : Letters X where
  sec := f.sec
  le _ := (AddSubgroup.closure_le _).2 fun _ ⟨_, _, m, w, l, e⟩ => e ▸ sections_mono₂ l (mul_mem_sections₂ (f.link.mem m) (f.embed_mem w))
  mono := f.sec_mono
  const := f.link.bijective.2.forall.2 fun a => AddSubgroup.subset_closure ⟨0, _, emb_mem_sections_zero a, 0, by simp, by rw [f.link.fn_emb]; simp⟩
  mul := f.sec_mul
  copy γ _ _ := f.sec_copy γ
  degs := {D | ∃ A t, IsConvex A ∧ 0 ≤ t ∧ D = f.up A t}
  convex := fun ⟨_, _, c, z, e⟩ => e ▸ f.up_convex c z
  first z := ⟨_, _, convex_first X₀ z, z, f.up_first _⟩
  above c := let ⟨A, n, c, l⟩ := f.exists_up c; ⟨_, ⟨A, n, c, n.cast_nonneg, rfl⟩, l⟩
  clear {_ ε} := by
    rintro ⟨A, t, c, z, rfl⟩ p
    refine (f.clear c z (κ := ε / 5) (by positivity)).mono fun N h a m => ?_
    rw [mul_div_cancel₀ ε (by simp)] at h
    obtain ⟨⟨σ, i, b, j, large, ap, near⟩, γ, e : ev a = _⟩ := And.intro (h a m) (exists_move_eq even a)
    rw [← inv_smul_smul γ a, ← e, map_smul]
    exact ⟨_, f.sec_copy γ⁻¹ i, _, f.sec_copy γ⁻¹ j, by rwa [rank_smul], ap.smul _, by rwa [← smul_mul', ← smul_sub, rank_smul]⟩

def monomials (Z : Set Site) : Submonoid (I → 𝔽) where
  carrier := image2 (fun (α : I → 𝔽₀) w j => f.link.fn (α j) * X.self.embed (f.x w)) (fixedElements X₀ Z) univ
  one_mem' := ⟨1, one_mem _, 0, trivial, by ext; simp⟩
  mul_mem' := by
    rintro _ _ ⟨α, a, w, -, rfl⟩ ⟨β, b, v, -, rfl⟩
    exact ⟨_, mul_mem a b, w + v, trivial, funext fun j => by
      simpa only [Pi.mul_apply, map_mul, AddChar.map_add_eq_mul] using (Apart.of_fixed (f.fixed_embed · w)).commute.symm.mul_mul_mul_comm ..⟩

theorem eventually_again {c} (m : c ∈ f.sec D) (pos : 0 < κ) : ∀ᶠ N : Finset (𝔽₀ × (P₀ → ℝ)) in atTop, ∀ Z, ∀ ρ ∈ boundedDegreeSequences X₀, (∀ j, Lies Z (ρ j)) →
    (∀ p ∈ N, Lies Zᶜ p.1 ∧ (IsConvex p.2 → p.1 ∈ secs X₀ p.2 → (Letters.all X₀).Clears ρ (p.2 + κ • X₀.first) p.1)) →
      ∃ a ∈ Subring.closure (f.monomials Z : Set (I → 𝔽)), lim₃ a = lim₃ (f.link.fn <| ρ ·) * diagonalUltrapowerEmbedding c ∧ ∀ j, a j ∈ f.sec (D + κ • X.first) := by
  induction m using AddSubgroup.closure_induction with
  | zero => exact .of_forall fun _ _ _ _ _ _ => ⟨0, zero_mem _, by simp, fun _ => zero_mem _⟩
  | neg _ _ h => exact h.mono fun _ h Z ρ a b c => let ⟨_, m, e, k⟩ := h Z ρ a b c; ⟨_, neg_mem m, by simp only [map_neg, e, mul_neg], (neg_mem <| k ·)⟩
  | add _ _ _ _ h k =>
    filter_upwards [h, k] with _ h k Z ρ a b c
    obtain ⟨⟨_, m, e, h⟩, _, n, f, k⟩ := And.intro (h Z ρ a b c) (k Z ρ a b c)
    exact ⟨_, add_mem m n, by simp only [map_add, e, f, mul_add], fun j => add_mem (h j) (k j)⟩
  | mem _ m =>
    obtain ⟨A, s, e | ⟨E, cE, le, m⟩, w, l, rfl⟩ := m
    · exact .of_forall fun _ _ _ _ _ _ => ⟨0, zero_mem _, by simp [(map_eq_zero_iff _ (termwise X₀).injective).1 e], fun _ => zero_mem _⟩
    replace m : s ∈ secs X₀ E := .inr ⟨E, cE, le_rfl, m⟩
    filter_upwards [eventually_ge_atTop {(s, E)}] with N sub Z ρ bound on h
    obtain ⟨off, h⟩ := h _ (sub (Finset.mem_singleton_self _))
    obtain ⟨α, k, e⟩ := h cE m
    refine ⟨_, Subring.subset_closure ⟨α, ⟨⟨_, Divisors.add_mem cE (convex_first X₀ pos.le), k⟩, ρ, bound, s, ⟨E, cE, m⟩, on, off, e⟩, w, trivial, rfl⟩,
      (map_mul lim₃ (f.link.fn <| α ·) fun _ => _).trans ?_, fun j => AddSubgroup.subset_closure ⟨_, _, k j, w, fun p => ?_, rfl⟩⟩
    · rw [map_mul, ← mul_assoc, diagonalUltrapowerEmbedding_twice, ← UltraPower.map_mk, e, map_mul, UltraPower.map_mk]; exact congrArg _ (diagonalUltrapowerEmbedding_mk fun _ => f.x w).symm
    · have a := l p; have b := le (f.fst p)
      have c : 0 ≤ κ * ∑ i, |f.υ i p| := by positivity
      simp only [Pi.add_apply, Function.comp, Pi.smul_apply, smul_eq_mul, f.first] at a ⊢; linarith

def alphabet : Alphabet X where
  toLetters := f.letters
  ring Z := .closure (f.monomials Z)
  bounded _ := Subring.closure_le.2 (image2_subset_iff.2 fun _ ⟨⟨_, c, m⟩, _⟩ w _ =>
    ⟨_, Divisors.add_mem (f.link.convex c) (f.convex_weight w), fun j => mul_mem_sections₂ (f.link.mem (m j)) (f.embed_mem w)⟩)
  isOpen m := Subring.closure_induction (forall_mem_image2.2 fun α m w k => (eventually_fixedElements m).mono fun _ m => Subring.subset_closure ⟨α, m, w, k, rfl⟩) (by simp) (by simp)
    (fun _ _ _ _ a b => (a.and b).mono fun _ h => add_mem h.1 h.2) (by simp) (fun _ _ _ _ a b => (a.and b).mono fun _ h => mul_mem h.1 h.2) m
  moved γ Z _ m := by
    refine (Subring.closure_le (t := (Subring.closure (f.monomials (γ '' Z) : Set (I → 𝔽))).comap (MulSemiringAction.toRingHom 𝔖 _ γ))).2 ?_ m
    rintro _ ⟨α, m, w, k, rfl⟩
    exact Subring.subset_closure ⟨_, copy_fixedElements γ m, w, k, funext fun j => ((smul_mul' γ ..).trans (by rw [f.fixed_embed, ← map_smul]; rfl)).symm⟩
  null _ c e := by
    obtain ⟨c, rfl⟩ := f.link.bijective.2.comp_left c
    simp only [Function.comp, ← f.link.fn_emb] at e ⊢
    rw [← UltraPower.map_mk, map_eq_zero_iff _ (OpHom.injective _)] at e
    exact Subring.subset_closure ⟨(emb _ 𝔽₀ <| c ·), ⟨⟨0, convex_zero, fun _ => emb_mem_sections_zero _⟩, 0, zero_mem _, 0, zero_mem _, fun _ => .of_fixed smul_zero, .of_fixed smul_zero,
      e.trans (by simp)⟩, 0, trivial, by simp⟩
  again {A T κ} fin c pos := by
    obtain ⟨N, h⟩ := (fin.eventually_all.2 fun p _ => eventually_imp_distrib_left.2 fun m : p.1 ∈ f.sec p.2 => f.eventually_again m pos).exists
    obtain ⟨U, cU, l⟩ := exists_lies_all (N.countable_toSet.image Prod.fst)
    obtain ⟨ρ, k, clear⟩ := (Letters.all X₀).exists_common N.finite_toSet pos (c.union cU)
    obtain ⟨Z, sub, cZ, on⟩ := (lies_pi.2 (k · |>.2.2)).exists_countable
    exact ⟨Z, sub.trans (by simp), cZ, (f.link.fn <| ρ ·), (Pi.isUnit_iff.2 (k · |>.1.map _)).map _, UltraPower.lies_mk tripleUltrafilter (f.link.fn.lies_iff.2 <| on.apply ·), fun p a b =>
      h p a b Z ρ ⟨_, convex_first X₀ pos.le, (k · |>.2.1)⟩ on.apply fun p m => ⟨(l _ ⟨p, m, rfl⟩).mono fun _ a b => sub b (.inr a), clear p m⟩⟩

variable (X₀ X) in
abbrev _root_.FormsAsCovers.Summit.Far.Spelling := List ((I → 𝔽₀) × (I → 𝔽))

def sums (S : Pairing X) (Z : Set Site) : AddSubmonoid (I → S.E) where
  carrier := {g | ∃ L : Spelling X X₀, (∀ p ∈ L, p.1 ∈ fixedElements X₀ Z ∧ p.2 ∈ wilds X Z) ∧ ∀ j, total S ((L.map (Prod.map (· j) (· j))).map (Prod.map f.link.fn id)) = g j}
  zero_mem' := ⟨[], by simp, fun _ => rfl⟩
  add_mem' := fun ⟨L, h, e⟩ ⟨M, k, f⟩ => ⟨L ++ M, List.forall_mem_append.2 ⟨h, k⟩, fun j => by simp only [Pi.add_apply, ← e, ← f, total, List.map_append, List.sum_append]⟩

theorem auxiliary_comparison {w : ι → ℚ} (l : A ∘ f.fst + ∑ i, (w i : ℝ) • f.υ i ≤ f.up A' t) : A ≤ A' := fun p => by simpa [up, f.fst_pair, f.υ_pair] using l (f.pair p 0)

variable {S : Pairing X} (agree : ∀ w, S.x (X.self.embed (f.x w)) = S.y (X.self.embed (f.x w)))
include agree

theorem polys_le (Z) : f.alphabet.polys S Z ≤ f.sums S Z := AddSubmonoid.closure_le.2 <| image2_subset_iff.2 fun a m r k => by
  have term {α} (m : α ∈ fixedElements X₀ Z) (w) : (fun j => S.x (f.link.fn (α j) * X.self.embed (f.x w)) * S.y (r j)) ∈ f.sums S Z :=
    ⟨[(α, (fun _ => X.self.embed (f.x w)) * r)], List.forall_mem_singleton.2 ⟨m, mul_mem ⟨⟨_, f.convex_weight w, fun _ => f.embed_mem w⟩, fun _ _ => Lies.of_fixed (f.fixed_embed · w)⟩ k⟩,
      fun _ => by simp only [total, List.map_singleton, List.sum_singleton, Prod.map, Pi.mul_apply, id, map_mul, agree, mul_assoc]⟩
  replace m := Subring.mem_closure_iff.1 m
  rw [Submonoid.closure_eq] at m
  refine AddSubgroup.closure_induction'' (forall_mem_image2.2 fun _ m w _ => term m w) (forall_mem_image2.2 fun α ⟨a, σ, b, s, c, on, off, e⟩ w _ => ?_)
    (by simp [← Pi.zero_def]) (fun _ _ _ _ a b => by simpa only [Pi.add_apply, map_add, add_mul] using! (f.sums S Z).add_mem a b) m
  simpa only [Pi.neg_apply, map_neg, neg_mul] using! term (α := -α) ⟨neg_mem a, σ, b, -s, neg_mem c, on, (lying 𝔽₀ Zᶜ).neg_mem off, by simp only [map_neg, e, mul_neg]⟩ w

theorem Rk_gen_le {K Ψ : Type} [OpField K] [OpField Ψ] [Consts K Ψ] {B : Degrees K Ψ} {C : S.Contacts} (δ : f.link.Lowering S B) (Θ : Thaws C) (free : S.IsFree)
    (c : IsConvex A) (z : 0 ≤ t) (p : 0 < κ) : Rk (S.gen (f.up A t)) ⊥ ≤ Rk ((f.link.under S).gen (A + κ • X₀.first)) ⊥ := by
  refine (Θ.Rk_gen_le f.alphabet free ⟨A, t, c, z, rfl⟩ p).trans (Rk.mono_left (iSup₂_le (forall_mem_image.2 fun s m => (Submodule.map_span_le ..).2 fun ξ k => ?_)))
  rw [f.up_first, up_add] at m
  refine (AddSubgroup.closure_le (((f.link.under S).gen (A + κ • X₀.first)).toAddSubgroup.comap (((smulAddHom S.E S.U).flip ξ).comp S.x.toRingHom.toAddMonoidHom))).2 ?_ m
  rintro _ ⟨_, s, m, w, l, rfl⟩
  obtain ⟨J, off⟩ := exists_avoid ((δ.countable ξ).preimage (even.trans even).injective)
  have e := δ.y_all (J := J) (ξ := ξ) (X.self.embed (f.x w)) fun t => off ⟨t, rfl⟩
  rw [show moveHom J (X.self.embed (f.x w)) = _ from f.fixed_embed _ w] at e
  show S.x _ • ξ ∈ (f.link.under S).gen _
  rw [map_mul, agree, mul_smul, e, smul_comm]
  exact Submodule.smul_mem _ _ (Pairing.lat_subset (S := f.link.under S) ⟨s, sections_mono₂ (f.auxiliary_comparison l) m, ξ, k, rfl⟩)

end Lined

end FormsAsCovers.Summit.Far

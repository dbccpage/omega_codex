import Gln.GaussianModel.AllRanks.ShtukaLowerBound.FarCycle.FamilyLift
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.SpanFlows
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Varieties Grand.Count
open Fintype (card)

def Densities.stretch (d : Densities) (q : ℕ → ℝ) (one : ∀ R, 1 ≤ q R) : Densities where
  𝒰 := (uiter (hyperfilter ℕ) fun _ => d.𝒰).map fun p => p.1.pair p.2
  le_atTop := show Tendsto _ _ _ from tendsto_atTop.2 fun b => eventually_uiter.2 (.of_forall fun _ =>
    (d.le_atTop (eventually_ge_atTop b) |> Eventually.mono) fun _ h => h.trans (Nat.right_le_pair ..))
  r n := q n.unpair.1 * d.r n.unpair.2
  one_le _ := one_le_mul_of_one_le_of_one_le (one _) (d.one_le _)
  tendsto := tendsto_map' <| tendsto_atTop.2 fun b => eventually_uiter.2 (.of_forall fun R => (d.tendsto.eventually_ge_atTop b).mono fun n h => by
    simpa using h.trans (le_mul_of_one_le_left (d.pos n).le (one R)))

namespace Cycle.HasHeights
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {ι : Type} [Fintype ι] {C : Cycle k ι} {d : Densities} {h : ι → Height k ⊤} {H : Count.Sizes k}
  {φ : Scaling k} {c : ℝ} (hh : C.HasHeights d h) (r : k.Rich)
include hh r

theorem exists_big [Nonempty ι] {ρ} (ample : C.Ample d h ρ c) (c0 : 0 < c) (un : ∀ j, ∀ ε > 0, ∃ u : InvertibleMatrixClass Ω, ∀ i, disc (u.map (h i).emb) (ρ j i) < ε) {T : Class Ω}
    (le : k.toClass ≤ T) (dense : ∀ A : Ω.Sub (Unit ⊕ Unit), ∀ ε > 0, ∃ B, T B ∧ dist B A < ε) (bdl : ∀ A : Ω.Sub Unit, T A → ∀ i, Bdl ((h i).emb A)) :
    ∃ (K : ι → Ω.Sub Unit) (G : _), (∀ j, T (K j) ∧ (sys ⊤ (K j)).Over k ⊤) ∧ (C.family d).Rational G ∧ C.Same d (C.lift d (∏ j, sys ⊤ (K j))) G ∧
      (c / 8) ^ card ι ≤ (C.family d).volume ((C.family d).cls G) := by
  obtain ⟨x, im, big⟩ := ample
  have n0 := Fintype.card_pos (α := ι)
  obtain ⟨δ, δ0, main⟩ := cls_le_of_near C.V C.top d (η := c / 2 / card ι) (by positivity)
  have this (j) : ∃ K G, (T K ∧ (sys ⊤ K).Over k ⊤) ∧ (C.family d).Rational G ∧ C.Lifts d (sys ⊤ K) G ∧
      ((C.family d).cls fun n => pairSys C.V.const (x j n)) ≤ (4 : ℝ) • (C.family d).cls G + (c / 2 / card ι) • (C.family d).rulings := by
    obtain ⟨u, small⟩ := un j δ δ0
    obtain ⟨y, ly⟩ := C.exists_liftsMatrix d u
    obtain ⟨a, ya, ea⟩ := ly.exists_graph
    obtain ⟨A, tame, near⟩ := dense u.graph (1 / 4) (by simp)
    have corank {Ω : Lin} [Tensor Ω] {A} {a : Auto Ω} (h : dist A a.1.graph ≤ 1 / 4) : 0 < exc ⊤ A ∧ exc ⊤ A ≤ 2 := by
      have := abs_le.1 ((abs_rk_sub_le ..).trans h); norm_num [excess_top_eq_card_sub_rk] at this ⊢; linarith
    have p := (corank near.le).1
    obtain ⟨K, o, mem, cost⟩ := exists_kernel r A p
    choose! K' o' _ cost' using fun n => exists_kernel C.V.rich (C.val (d.r n) A)
    have near' := (tendsto_dist_ultralimit d.𝒰 (fun n => C.val (d.r n) A) fun n => (a n).1.graph).eventually_le_const (u := 1 / 4) (by rwa [ea, ultralimit_val_eq_lim, Emb.dist_eq])
    have l : C.Lifts d (sys ⊤ K) fun n => sys ⊤ (K' n) := ⟨near'.mono fun n h => (o' n (corank h).1).mono le_rfl C.top.ge, fun l => cost _ ▸
      ((l.out A).div (by simpa [ultralimit_val_eq_lim, excess_top_eq_card_sub_rk] using tendsto_exc_ultralimit d.𝒰 (fun _ => ⊤) fun n => C.val (d.r n) A) p.ne').congr' (near'.mono fun n h => (cost' n (corank h).1 _).symm)⟩
    have g := (l.over.rational fun i Λ => (l.tilt hh i Λ.cast_nonneg).trans_le ((Count.Sizes.le_tilt {h i} (mem_singleton_self _) _ Λ.cast_nonneg).trans
      ((Count.Sizes.Size.of_ht o (by simpa using bdl K (mem T le tame) i)).le Λ.cast_nonneg))).1
    refine ⟨K, _, ⟨mem T le tame, o⟩, g, l, main _ _ (.of_tilt d.pos fun i ε e => ?_) g ?_⟩
    · obtain ⟨u, small⟩ := un j _ (half_pos e)
      obtain ⟨y, ly⟩ := C.exists_liftsMatrix d u
      exact (ly.imitates (im j) i (small i)).mono fun n h => by grw [Cost.triangle _ _ (y n), Cost.div_comm _ (x j n)]; linarith
    filter_upwards [near', eventually_all.2 fun i => ly.imitates (im j) i (small i)] with n near t
    refine ⟨a n, _, near, fun h => ?_, ya n ▸ t⟩
    grw [← (corank near).2, cost' n (corank near).1, mul_div_cancel₀ _ (corank near).1.ne']; exact h.sys_nonneg _
  choose K G tame g l le using this
  obtain ⟨rat, sum⟩ := rational_prod g univ
  refine ⟨K, _, tame, rat, lift_prod (fun j => (tame j).2) (fun j => (C.lifts d (tame j).2).same (l j)) univ, le_volume (by positivity) ?_⟩
  filter_upwards [big, up_mono (sum_le_sum (s := univ) fun j _ => le j), eventually_all.2 (C.family d).up_ruling] with s a b e
  have u := a.trans b
  rw [sum_add_distrib, ← smul_sum, ← sum, ← sum_smul, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), map_add, map_smul, map_smul,
    show (C.family d).up s (C.family d).rulings = ((C.family d).scale s).rulings by simp only [rulings, map_sum, e], ← sub_le_iff_le_add] at u
  convert smul_le_smul_of_nonneg_left u (show (0 : ℝ) ≤ 4⁻¹ by simp) using 1 <;> module

variable (mem : ∀ i, h i ∈ H) (sc : ∀ h ∈ H, φ.Scales h)
include mem sc

theorem gains_of_hullAt (c0 : 0 < c) (b : ℝ) : ∃ N, ∀ (s t Λ : ℝ) (E) (Z W : Sys Ω), 0 < s → 0 < t → (C.family d).Box E (fun _ => s) → Z.Over k ⊤ → W.Over k ⊤ →
    H.tilt Z t ≤ b → (c * (s * t)) ^ card ι ≤ Λ → (1 - 2 / t) * Λ ≤ (C.family d).hullAt (E * C.lift d (φ.flow s (Z * W))) (fun _ => s) Λ →
    H.Gains (card ι) N W t := by
  obtain ⟨A, A0, tail⟩ := hullAt_le (Φ := C.Φ) (I := ℕ) ι
  obtain ⟨B, two, le, inv, big⟩ := ((eventually_ge_atTop (2 : ℝ)).and ((eventually_ge_atTop b).and ((eventually_ge_atTop c⁻¹).and
    (eventually_ge_atTop (A * (1 + 5 * card ι)))))).exists
  have B0 : 0 < B := by linarith
  refine (gains_of_meter r (card ι) B0).imp fun N main s t Λ E Z W s0 t0 box z w size price read => ?_
  have e := box.even.over
  have l {X : Sys Ω} (x : X.Over k ⊤) := C.lifts d (φ.over_flow s x)
  refine main H (fun X Λ => (C.family d).hullAt (E * C.lift d (φ.flow s X)) (fun _ => s) (s ^ card ι * Λ) / s ^ card ι) Z W t ⟨fun {X Y u Λ t} x y u0 Λ0 t0 => ?_⟩
    (fun X T Λ x one Λ0 => ?_) z w t0 (size.trans le) fun Λ' Λ0 small => ?_
  · have eq {X : Sys Ω} (x : X.Over k ⊤) {Λ} := ((Same.refl e).mul (lift_mul (φ.over_flow s z) (φ.over_flow s x))).hullAt (Λ := Λ) s0
    have := (isMeter r (e.mul (l z).over) s0).ruzsa (t := s ^ card ι * t) (φ.over_flow s x) (φ.over_flow s y) u0 Λ0 (by positivity)
    rw [← map_mul, φ.hull_flow, φ.hull_flow] at this
    rw [map_mul, map_mul, eq x (by positivity), eq y (by positivity)]
    simpa only [div_div, mul_assoc] using this
  · have T0 : 0 < T := by linarith
    have u (i) : (C.family d).tilt (E * C.lift d (φ.flow s X)) i (s * T) + 3 * s ≤ s * (H.tilt X T + 5) := by
      grw [tilt_box_mul box (l x).over i (by positivity), (l x).tilt hh i (by positivity), (sc _ (mem i)).tilt X s0 T0.le, H.le_tilt (mem i) X T0.le]; linarith
    have v := H.tilt_nonneg X T0.le
    grw [tail _ _ s (s * T) _ (e.mul (l x).over) s0 (by positivity) (by positivity), sum_le_sum fun i _ => u i, ← big, sum_const, card_univ, nsmul_eq_mul, mul_pow]
    field_simp; nlinarith [show 0 ≤ card ι * (5 * T * T ^ card ι + 4 * H.tilt X T * Λ) + (1 + H.tilt X T) * Λ by positivity]
  have p : 0 < Λ := lt_of_lt_of_le (by positivity) price
  grw [← hullAt_div_anti (e.mul (l (z.mul w)).over) s0 (Λ' := Λ) (by positivity) (by grw [small, ← price, ← inv, ← mul_pow]; exact le_of_eq (by field_simp)), ← read, ← two]
  exact le_of_eq (by field_simp)

variable [Nonempty ι]

theorem gains_box (c0 : 0 < c) (b : ℝ) : ∃ N, ∀ {I : Type} (𝒱 : Ultrafilter I) (ρ) (u : ι → I → InvertibleMatrixClass Ω) (P : ι → I → Sys Ω), C.Ample d h ρ c →
    (∀ j n, IsPair k (P j n) (u j n)) → (∀ j i, Tendsto (fun n => disc ((u j n).map (h i).emb) (ρ j i)) 𝒱 (𝓝 0)) →
    (∀ j i (l : ℕ), Agree (fun _ => tiltedCostHeight (h i) 1 rfl) 𝒱 (fun n => InvertibleMatrixClass.emb (φ.emb (2 ^ l)) (u j n)) (u j ^ 2 ^ l)) →
    (∀ T > 0, ∀ᶠ n in 𝒱, H.tilt (∏ j, P j n) T ≤ b) → ∀ a : ℕ, ∀ᶠ n in 𝒱, H.Gains (card ι) N (φ.box (∏ j, P j n) 0 a) (2 ^ a) := by
  refine (hh.gains_of_hullAt r mem sc (half_pos c0) (2 * b)).imp fun N main I 𝒱 ρ u P ⟨x, im, big⟩ pair un flow size a => ?_
  choose y ly using C.exists_liftsMatrix d
  let 𝒲 := uiter 𝒱 fun _ => d.𝒰
  have snd : Tendsto Prod.snd (𝒲 : Filter (I × ℕ)) d.𝒰 := fun _ h => eventually_uiter.2 (.of_forall fun _ => h)
  have : Unbounded (𝒲 : Filter (I × ℕ)) := ⟨_, snd.mono_right d.le_atTop⟩
  have pos (n : I × ℕ) := d.pos n.2
  let 𝓖 := inUnits C.V 𝒲 _ pos
  have one (j) : Agree (fun n : I × ℕ => sizeCostPlusError C.V C.top (d.r n.2)) 𝒲 (fun n => y (u j n.1) n.2) (x j ·.2) := .of_tilt pos fun i ε e =>
    eventually_uiter.2 (((un j i).eventually_lt_const e).mono fun n => (ly _).imitates (im j) i)
  have two (j) (l : ℕ) : Agree (fun n : I × ℕ => sizeCostPlusError C.V C.top (d.r n.2)) 𝒲 (fun n => y (InvertibleMatrixClass.emb (φ.emb (2 ^ l)) (u j n.1)) n.2) ((x j ·.2) ^ 2 ^ l) :=
    .trans (.of_tilt pos fun i ε e => eventually_uiter.2 <| (Tendsto.eventually_lt_const e (flow j i l)).mono fun n h =>
      ((((ly _).div ((ly (u j n)).pow _)).tendsto (hh.isLimit i zero_le_one)).eventually_le_const h).mono fun n h => by
        simpa [abs_of_pos (d.pos n), div_le_iff₀ (d.pos n)] using h) ((one j).pow _)
  have this (j) : ∃ X, (C.family d).Rational X ∧ (C.family d).cls X = (C.family d).cls (fun n => pairSys C.V.const (x j n)) ∧ ∀ p, ∃ (β : Type) (_ : Fintype β) (w : β → ℕ),
      Nonempty β ∧ IsSpan (fun n : I × ℕ => sizeCostPlusError C.V C.top (d.r n.2)) 𝒲 (x j ·.2) ((X ·.2) ^ p) w ∧ ∀ b, w b ≤ p := by
    by_cases h : (C.family d).Rational fun n => pairSys C.V.const (x j n)
    · exact ⟨_, h, rfl, IsSpan.pow (fun _ => isPair_pairSys C.V.rich _) ((one j).symm.trans (one j))⟩
    exact ⟨1, .one, by rw [cls_one, cls_of_not h], fun p => ⟨Unit, inferInstance, _, inferInstance, (one_pow p).symm.subst (motive := fun X => IsSpan _ _ _ X _) .one, by simp⟩⟩
  choose X rat cls span using this
  obtain ⟨g, sum⟩ := rational_prod rat univ
  obtain ⟨e, vol, le⟩ := ((tendsto_atTop_mono (fun e => show e ≤ 2 ^ (e + a) - 1 by have := (e + a).lt_two_pow_self; omega) tendsto_id).eventually
    ((eventually_hull_pow (t := 2 ^ a) g (pow_pos c0 _) (le_volume c0.le (by simpa only [sum, cls] using big)) (by positivity)).and (eventually_ge_atTop 1))).exists
  have succ := Nat.sub_add_cancel (Nat.one_le_two_pow (n := e + a))
  generalize 2 ^ (e + a) - 1 = p at vol le succ
  have cast : (2 : ℝ) ^ e * 2 ^ a = p + 1 := by rw [← pow_add]; exact_mod_cast succ.symm
  obtain ⟨E, box⟩ := (C.family d).exists_box (a := fun _ => 2 ^ e) fun _ => by positivity
  have vol := vol _ (by rw [ge_iff_le, div_le_iff₀ (by positivity)]; linarith) E box
  have Λ0 : 0 < c ^ card ι * p ^ card ι := by positivity
  have price : (c / 2 * (2 ^ e * 2 ^ a)) ^ card ι ≤ c ^ card ι * p ^ card ι := by
    rw [← mul_pow]; gcongr ?_ ^ _; rw [cast]; nlinarith [show (1 : ℝ) ≤ p from mod_cast le]
  generalize c ^ card ι * p ^ card ι = Λ at vol Λ0 price
  let Y (j) := ∏ l ∈ range (e + a), fun n : I × ℕ => pairSys C.V.const (y (InvertibleMatrixClass.emb (φ.emb (2 ^ l)) (u j n.1)) n.2)
  have oY (j) : 𝓖.Over (Y j) := .prod fun _ _ => over_pairs (top := C.top) pos _
  have oX (j) : 𝓖.Over ((X j ·.2) ^ p) := Over.pow (𝓕 := 𝓖) (snd.eventually (rat j).over) p
  have oE : 𝓖.Over (E ·.2) := snd.eventually box.even.over
  have step (s : Finset ι) : ∀ M, 𝓖.Over M → 𝓖.hull ((∏ j ∈ s, (X j ·.2) ^ p) * M) Λ ≤ 𝓖.hull ((∏ j ∈ s, Y j) * M) Λ := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih =>
      intro M m
      obtain ⟨β, _, w, _, t, le⟩ := span j p
      obtain ⟨z, small, cost⟩ := t.cost_sys_le_of_isSpan (.box (fun _ _ => isPair_pairSys C.V.rich _) (two j) (e + a)) C.V.rich (fun b => ⟨w b, by have := le b; omega⟩) fun _ => rfl
      rw [prod_cons, prod_cons, mul_assoc, mul_assoc, mul_left_comm]
      refine (ih _ ((oX j).mul m)).trans ?_
      rw [mul_left_comm]; exact cost_hull_le_of_sys_le_add_negligible pos (oX j) (oY j) ((Over.prod fun j _ => oY j).mul m) small cost Λ0.le
  have o := (g.over.pow p).mul box.even.over
  have o' := (Over.prod (s := univ) fun j _ => oY j).mul oE
  have s0 (_ : ι) : (0 : ℝ) < 2 ^ e := by positivity
  have : (1 - 2 / 2 ^ a) * Λ < 𝓖.hullAt ((∏ j, Y j) * (E ·.2)) (fun _ => 2 ^ e) Λ := by
    have : Nonempty {a : ι → ℝ // ∀ i, 0 < a i} := ⟨_, s0⟩
    refine lt_of_lt_of_le (by gcongr; field_simp; simp) (vol.trans (le_trans (le_ciInf fun a => ?_) ((step univ _ oE).trans (hull_le_hullAt o' s0 Λ0.le))))
    refine (hull_le_hullAt o a.2 Λ0.le).trans_eq (Tendsto.limUnder_eq ?_).symm
    simpa [Function.comp_def, prod_pow] using (Volume.tendsto_term_hull o a.2 Λ0.le).comp snd
  filter_upwards [eventually_uiter.1 ((Volume.tendsto_term_hull o' s0 Λ0.le).eventually_const_le this), size (2 ^ a / 2 ^ (-e : ℤ)) (by positivity)] with n read size
  have oP (j) := (pair j n).over r
  have oB := Sys.Over.prod (s := univ) fun j _ => oP j
  refine main (2 ^ e) _ Λ E (φ.box _ (-e) 0) _ (by positivity) (by positivity) box (φ.over_box oB ..) (φ.over_box oB ..)
    (by grw [H.tilt_box sc oB _ _ (by positivity), size]; simp) price ?_
  have same := (Same.refl box.even.over).mul <| lift_prod (fun j => .prod fun l _ => φ.over_flow (2 ^ l) (oP j)) (fun j => lift_prod (fun l => φ.over_flow _ (oP j))
    (fun l => (C.lifts d (φ.over_flow _ (oP j))).same ((ly _).pair r ((pair j n).flow φ (2 ^ l)))) (range (e + a))) univ
  rw [φ.box_mul_box _ (by simp) (by simp), ← zpow_natCast 2 e, φ.flow_box, add_neg_cancel, ← Nat.cast_add, box_eq_prod, zpow_natCast]
  simp only [map_prod]
  rw [Finset.prod_comm, same.hullAt (by positivity) Λ0.le]
  exact ge_of_tendsto (Volume.tendsto_term_hull same.right s0 Λ0.le) (by simpa [Y, mul_comm (E _)] using read)

theorem gains_pow {γ : ℕ → SitedFieldEmbedding Ω Ω} {q : ℕ → ℝ} (one : ∀ R, 1 ≤ q R) (const : ∀ R (A : Ω.Sub Unit), k A → k (γ R A))
    (near : ∀ R (A : Ω.Sub Unit), Tendsto (fun r => dist (C.val r (γ R A)) (C.val (q R * r) A)) atTop (𝓝 0)) {X G} (x : X.Over k ⊤) (c0 : 0 < c)
    (g : (C.family (d.stretch q one)).Rational G) (same : C.Same (d.stretch q one) (C.lift (d.stretch q one) X) G)
    (vol : c ^ card ι ≤ (C.family (d.stretch q one)).volume ((C.family (d.stretch q one)).cls G)) :
    ∃ N, ∀ t > 0, ∃ p > (0 : ℕ), ∀ᶠ R in hyperfilter ℕ, H.Gains (card ι) N (φ.flow (t / (p * q R)) (sysMap (γ R) X) ^ p) t := by
  refine (hh.gains_of_hullAt r mem sc c0 0).imp fun N main t t0 => ?_
  obtain ⟨p, vol, p0⟩ := ((eventually_hull_pow g (pow_pos c0 _) vol t0).and (eventually_gt_atTop 0)).exists
  have s0 : 0 < p / t := by positivity
  have Λ0 : 0 < c ^ card ι * p ^ card ι := by positivity
  obtain ⟨E, box⟩ := exists_boxes C.V s0
  have b := (d.stretch q one).box (.of_forall fun n => box _ (Densities.pos _ n))
  have same := (lift_pow x same p).mul (.refl b.even.over)
  have u := (vol _ le_rfl _ b).trans (hull_le_hullAt same.right (fun _ => s0) Λ0.le)
  rw [← same.hullAt s0 Λ0.le] at u
  have v := (Volume.tendsto_term_hull same.left (fun _ => s0) Λ0.le).eventually_const_le (u := (1 - 2 / t) * (c ^ card ι * p ^ card ι))
    (lt_of_lt_of_le (by gcongr; field_simp; simp) u)
  refine ⟨p, p0, (eventually_uiter.1 (eventually_map.1 v)).mono fun R read => ?_⟩
  have q0 := one_pos.trans_le (one R)
  have b : (C.family d).Box _ fun _ => p / t * q R := d.box (E := fun n => E (q R * d.r n)) <| .of_forall fun n => by
    have le := inv_anti₀ (d.pos n) (le_mul_of_one_le_left (d.pos n).le (one R))
    simpa only [mul_assoc] using (box _ (mul_pos q0 (d.pos n))).mono le le
  have o {X : Sys Ω} (x : X.Over k ⊤) : (sysMap (γ R) X).Over k ⊤ := Sys.over_sys.2 ⟨const _ _ x.source, trivial, by rw [Emb.excess_hom_eq]; exact x.pos⟩
  have e (A : Ω.Sub Unit) := (ultralimit_eq_iff.2 ((near R A).comp d.tendsto)).symm.trans (C.ultralimit_val_eq_lim d _)
  have same := (Same.refl b.even.over).mul ((C.lifts d (o (x.pow p))).same (lifts_sys (o (x.pow p)) (fun _ => C.const _ (x.pow p).source) (e _) (e _)))
  refine main _ t (c ^ card ι * p ^ card ι * q R ^ card ι) _ 1 _ (by positivity) t0 b .one ((φ.over_flow _ (o x)).pow p) (H.tilt_one t0.le).le
    (le_of_eq (by simp only [← mul_pow]; field_simp)) ?_
  rw [one_mul, map_pow, φ.flow_flow (by positivity) (by positivity), show p / t * q R * (t / (p * q R)) = 1 by field_simp, φ.flow_one, ← map_pow,
    same.hullAt (by positivity) (by positivity)]
  refine ge_of_tendsto (Volume.tendsto_term_hull same.right (fun _ => by positivity) (by positivity)) (read.mono fun n h => ?_)
  grw [← mul_assoc, h]
  simp only [Densities.stretch, Nat.unpair_pair, Pi.mul_apply, lift, valSys, mul_pow, mul_assoc, mul_comm (sys _ _)]
  exact le_of_eq (by rw [div_mul_eq_div_div_swap, div_mul_cancel₀ _ (by positivity)])

end Cycle.HasHeights
end Grand.Lower

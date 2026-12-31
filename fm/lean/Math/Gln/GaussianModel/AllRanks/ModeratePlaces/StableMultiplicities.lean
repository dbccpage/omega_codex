import Gln.GaussianModel.AllRanks.ModeratePlaces.RankOneSubspace
import Gln.GaussianModel.AllRanks.Volume.ExponentSpace
import Gln.GaussianModel.AllRanks.Volume.SystemIntersection

noncomputable section

namespace Grand.Place

open GaussianFoundations.Laurent QuaternionForms Filter Topology MulOpposite Volume Toric
open Variety (Consts DimLe ev ideal)
open Chow (of)
open scoped Pointwise

variable {K F L I E : Type} [OpField K] [OpField F] [Consts K F] [CField L] [AddCommGroup E] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰}
  {B M N : I → Finset F} {κ : I → ℝ} {k : I → ℕ} {w w' : ℝ}

theorem inv_le_tail {S : Finset F} {Λ : ℝ} (m : 1 ∈ S) (l : 1 ≤ Λ) : Λ⁻¹ ≤ tail K Λ S := by
  refine le_trans (le_tail (S := {1}) (by linarith) fun y => ?_) (tail_mono (finsetSpan_mono (by simpa)))
  have : 1 - ‖y‖ ≤ corank K {(1 : F)} (ideal K y) := by
    rw [corank, ← ENNReal.ofReal_le_iff_le_toReal Rk_finsetSpan_ne_top, sp, Finset.coe_singleton, Variety.Rk_span_eq]
    refine le_iInf fun a => ENNReal.ofReal_le_ofReal ?_
    have := (norm_sub_norm_le ..).trans (Special.Place.rank_le_of_dvd a.2)
    simp at this; linarith
  grw [← this, sub_div, one_div]
  linarith [div_le_self (norm_nonneg y) l]

theorem exists_round (o : 1 ≤ B) (r : Reads K 𝒰 𝓒.tail B κ 1) (z : 𝓒.HasMult 1 0) (p : 0 < w) : ∃ k : I → ℕ, (∀ i, 0 < k i) ∧
    ∀ {N w'}, Reads K 𝒰 𝓒.tail B κ N → 𝓒.HasMult N w' → ∀ Λ > 0, Tendsto (fun i => Λ * tail K (k i * Λ) (N i * B i)) 𝒰 (𝓝 (min (w' / w) Λ)) := by
  have t : Tendsto (fun i => w * κ i) 𝒰 atTop := tendsto_atTop.2 fun b => by
    have e : 𝓒.tail 1 w = 0 := by simpa [p.le, p.ne'] using z w p
    filter_upwards [(e ▸ r.tendsto p).eventually_lt_const (u := (max b 1)⁻¹) (by simp)] with i l
    exact not_lt.1 fun h => l.not_ge ((inv_le_tail (by simpa using o i) le_sup_right).trans (Variety.excess_mono (h.le.trans le_sup_left) le_rfl le_rfl))
  refine ⟨fun i => ⌈w * κ i⌉₊, fun i => Nat.ceil_pos.2 (mul_pos p (r.pos i)), fun {N w'} r h Λ q => ?_⟩
  have u := r.tendsto (mul_pos q p)
  rw [show min (w' / w) Λ = Λ * 𝓒.tail N (Λ * w) by
    rw [← mul_left_inj' p.ne', mul_right_comm, h _ (mul_pos q p), min_mul_of_nonneg _ _ p.le, div_mul_cancel₀ _ p.ne']]
  refine .const_mul _ (tendsto_of_tendsto_of_tendsto_of_le_of_le (div_one (𝓒.tail N _) ▸ u.div (tendsto_nat_ceil_div_atTop.comp t) one_ne_zero) u
    (fun i => ?_) fun i => Variety.excess_mono (by grw [← Nat.le_ceil]; linarith) le_rfl le_rfl)
  have := r.pos i
  have l : 1 ≤ ⌈w * κ i⌉₊ / (w * κ i) := (one_le_div (by positivity)).2 (Nat.le_ceil _)
  refine (div_le_iff₀' (one_pos.trans_le l)).2 ((Variety.excess_le_mul l).trans_eq ?_)
  dsimp only [tail]; congr 2; field_simp

variable [Countable I] [GaussianFoundations.Unbounded (𝒰 : Filter I)]

variable (K 𝒰 k) in
abbrev space (M : I → Finset F) := Variety.Ambient.of K 𝒰 k fun i => (M i : Set F)

theorem Rk_space (p : ∀ i, 0 < k i) (o : 0 ≤ w) (h : ∀ Λ > 0, Tendsto (fun i => Λ * tail K (k i * Λ) (M i)) 𝒰 (𝓝 (min w Λ))) :
    (space K 𝒰 k M).FG ∧ Rk (space K 𝒰 k M) ⊥ = .ofReal w := by
  have d : DimLe K 𝒰 k (fun i => (M i : Set F)) (fun _ => ∅) w := fun Λ q ε e => (h Λ q).eventually_le_const (inf_le_left.trans_lt (by simpa))
  have z : Variety.Ambient.of K 𝒰 k (fun _ => (∅ : Set F)) = ⊥ := bot_unique fun _ ⟨z, m, e⟩ => by
    rw [← e, show z = 0 from funext (by simpa using m)]; simp
  refine ⟨Variety.Ambient.fg_of (by simp) d, (z ▸ Variety.Ambient.Rk_of_le d).antisymm (le_of_forall_gt_imp_ge_of_dense fun r l => ?_)⟩
  induction r using ENNReal.recTopCoe with
  | top => simp
  | coe r =>
    have := Variety.Ambient.dimLe_of_Rk (B := fun _ => ∅) p (by simp) (by simp) d r.coe_nonneg (by simpa only [z, ENNReal.ofReal_coe_nnreal] using l.le)
    simpa using le_of_forall_pos_le_add fun ε e => le_of_tendsto (h (w + 1) (by positivity)) (this _ (by positivity) ε e)

omit [GaussianFoundations.Unbounded (𝒰 : Filter I)] in
theorem space_sup (M N : I → Finset F) : space K 𝒰 k (M ⊔ N) = space K 𝒰 k M ⊔ space K 𝒰 k N := by
  simp only [space, Variety.Ambient.of, Pi.sup_apply, Finset.sup_eq_union, Finset.coe_union, Set.image_union, Submodule.span_union]
  refine le_antisymm (fun _ ⟨z, m, e⟩ => ?_) (sup_le (fun _ ⟨z, m, e⟩ => ⟨z, fun i => Submodule.mem_sup_left (m i), e⟩)
    fun _ ⟨z, m, e⟩ => ⟨z, fun i => Submodule.mem_sup_right (m i), e⟩)
  choose x a y b s using fun i => Submodule.mem_sup.1 (m i)
  exact Submodule.mem_sup.2 ⟨_, ⟨x, a, rfl⟩, _, ⟨y, b, rfl⟩, by rw [← map_add, ← e]; exact congrArg _ (funext s)⟩

omit [GaussianFoundations.Unbounded (𝒰 : Filter I)] in
theorem smul_mem_space (c : I → F) {ξ} : ξ ∈ space K 𝒰 k M → UltraPower.mk 𝒰 c • ξ ∈ space K 𝒰 k (single c * M) := fun ⟨z, m, e⟩ =>
  ⟨_, fun i => (Submodule.map_span_le (Variety.lmul K (ev (c i))) _ _).2 (Set.forall_mem_image.2 fun _ m =>
    Submodule.subset_span (s := ev '' ((single c * M) i : Set F)) ⟨_, Finset.mul_mem_mul (Finset.mem_singleton_self (c i)) m, map_mul ev ..⟩) ⟨_, m i, rfl⟩, e ▸ (Variety.Ambient.mk_smul c z).symm⟩

theorem points_add_seg [Module ℚ E] {P : Val E → ℝ} {φ : E} (p : IsPolytope (P - seg φ)) : points (P + seg φ) ⊆ points P ∪ points (P + lin φ) := by
  rw [show P + seg φ = P - seg φ + seg (2 • φ) by rw [seg_nsmul]; abel, points_add p (isPolytope_seg _)]
  rintro _ ⟨x, m, _, n, rfl⟩
  obtain ⟨t, ⟨a, b⟩, rfl⟩ := mem_points_seg.1 n
  have k {t : ℚ} (a : 0 ≤ t) (b : t ≤ 1) : x + t • φ ∈ points P := by simpa using add_mem_points m (mem_points_seg (φ := φ).2 ⟨t, ⟨a, b⟩, rfl⟩)
  refine (le_total (2 * t) 1).imp (fun l => ?_) fun l => ?_
  · convert k (by linarith) l using 1; module
  · convert add_mem_points (k (t := 2 * t - 1) (by linarith) (by linarith)) (mem_points.2 (le_refl (lin φ))) using 1; module

variable {𝓜 : Monos E 𝓒} {W : (Val E → ℝ) → I → Finset F} {vol : (Val E → ℝ) → ℝ}

theorem exists_window (j : InPower K F L 𝒰) (fill : ∀ P, IsPolytope P → 𝓜.Fills (W P) (points P)) (mult : ∀ P, IsPolytope P → 𝓒.HasMult (W P) (vol P))
    (zero : 𝓒.HasMult 1 0) {s : Set (Val E → ℝ)} {T : Set (I → F)} {H} (cs : s.Countable) (cT : T.Countable) (m : H ∈ s) (p : 0 < vol H)
    (poly : ∀ P ∈ s, IsPolytope P ∧ P ≤ H) : ∃ S : Sections L E, (∀ P ∈ s, S.Fixed P ∧ ‖S.Γ P‖ = vol P / vol H) ∧
      (∀ P ∈ s, ∀ R ∈ s, P ≤ R → S.Γ R ∣ S.Γ P) ∧
      (∀ P ∈ s, ∀ R ∈ s, ∀ R' ∈ s, points P = points R ∪ points R' → ∃ x y, S.Γ P = S.Γ R * x + S.Γ R' * y) ∧
      ∀ P ∈ s, ∀ R ∈ s, ∀ c ∈ T, ∀ b A, UltraPower.mk 𝒰 c = j.hom b → 𝓜.Below (single c) A → A + points P ⊆ points R → S.Maps b P R := by
  have := cs.to_subtype
  have frame (B : I → Finset F) : ∃ f : Frame, ∀ c : I → F, c ⫫ f → ∀ P ∈ s, Apt (single c) (W P ⊔ B) :=
    (exists_frame fun (P : s) i (x : (W P ⊔ B) i) => x.1).imp fun f l c a P m =>
      ⟨fun i _ e x n => Finset.mem_singleton.1 e ▸ (((((l.of_frame a).apply i).symm.apart_apply_dependent ⟨P, m⟩).apart_apply_dependent i).apply ⟨x, n⟩).symm⟩
  obtain ⟨f, apt⟩ := frame 1
  choose g away using fun c : I → F => exists_apart_copy c f
  let 𝓐 := insert 1 (W '' s ∪ .image2 (fun P R => W P ⊔ W R) s s ∪ .image2 (fun c M => single (g c • c) * M) T (insert 1 (W '' s)))
  have c : 𝓐.Countable := (((cs.image _).union (cs.image2 cs _)).union (cT.image2 ((cs.image _).insert 1) _)).insert 1
  obtain ⟨B, κ, o, -, reads⟩ := 𝓒.bases (c.image2 c (· ⊔ ·))
  replace reads {M N} (m : M ∈ 𝓐) (n : N ∈ 𝓐) := (reads _ (Set.mem_image2_of_mem m n)).1
  have read {M} (m : M ∈ 𝓐) : Reads K 𝒰 𝓒.tail B κ M := by simpa using reads m m
  have mem {P} (m : P ∈ s) : W P ∈ 𝓐 := .inr (.inl (.inl ⟨P, m, rfl⟩))
  obtain ⟨k, k0, lim⟩ := exists_round o (read (.inl rfl)) zero p
  have rank {N w} (r : Reads K 𝒰 𝓒.tail B κ N) (h : 𝓒.HasMult N w) := Rk_space (M := N * B) k0 (div_nonneg h.nonneg p.le) (lim r h)
  have sub {M N w} (n : N ∈ 𝓐) (h : 𝓒.HasMult N w) (e : Rk (space K 𝒰 k ((M ⊔ N) * B)) ⊥ = .ofReal (w / vol H)) : space K 𝒰 k (M * B) ≤ space K 𝒰 k (N * B) := by
    rw [sup_mul', space_sup, sup_comm, Rk.sup_left, (rank (read n) h).2, sup_bot_eq] at e
    exact Variety.Ambient.saturated_lim _ ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (e.trans (add_zero _).symm))
  have le {M N w} (m : M ∈ 𝓐) (n : N ∈ 𝓐) (h : 𝓒.HasMult N w) (l : 𝓒.StableHullLe M N) := sub n h (rank (reads m n) (h.sup l)).2
  replace fill {P} (m : P ∈ s) := fill P (poly P m).1
  replace mult {P} (m : P ∈ s) := mult P (poly P m).1
  obtain ⟨f', apt'⟩ := frame B
  obtain ⟨S, dim, span, maps⟩ := exists_sections j (X := fun P => space K 𝒰 k (W P * B)) cs m (fun P m => (rank (read (mem m)) (mult m)).1)
    (fun P n => le (mem n) (mem m) (mult m) ((fill n).sub (fill m) (points_mono (poly P n).2)).le)
    (by rw [(rank (read (mem m)) (mult m)).2, div_self p.ne', ENNReal.ofReal_one]) f'
  refine ⟨S, fun P m => ⟨(dim P m).1, ?_⟩, fun P m R r l => ?_, fun P m R r R' r' l => span P m R r R' r' ?_,
    fun P m R r c t b A e below l => maps P m R r b c e fun g' a ξ n => ?_⟩
  · exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (div_nonneg (mult m).nonneg p.le)).1 ((dim P m).2.trans (rank (read (mem m)) (mult m)).2)
  · obtain ⟨x, y, e⟩ := span P m R r R r (le_sup_of_le_left (le (mem m) (mem r) (mult r) ((fill m).sub (fill r) (points_mono l)).le))
    exact ⟨x + y, e.trans (mul_add ..).symm⟩
  · have f := l ▸ (fill r).sup (fill r')
    have a := ((fill m).sub f le_rfl).le
    rw [← space_sup, ← sup_mul']
    exact le (mem m) (.inr (.inl (.inr ⟨R, r, R', r', rfl⟩))) ((mult m).congr (f.sub (fill m) le_rfl).le a) a
  have a₀ {P} (m : P ∈ s) := (separatedFamilies_sup_right.1 (apt _ (away c) P m)).1
  have r₀ := reads (.inr (.inr ⟨c, t, _, .inr ⟨P, m, rfl⟩, rfl⟩)) (mem r)
  have h := (mult r).sup ((((copy_single (fun _ => g c) c ▸ below.copy _).mul (fill m).below (a₀ m)).mono l).sub (fill r).above).le
  refine sub (M := single (g' • c) * W P) (mem r) (mult r) (Rk_space k0 (div_nonneg h.nonneg p.le) fun Λ q => (lim r₀ h Λ q).congr fun i => ?_).2
    (mul_assoc _ _ B ▸ smul_mem_space _ n)
  have key {x} (a : Apt (single x) (W P ⊔ B ⊔ W R)) : x i ⫫ ((↑) : (W P ⊔ B ⊔ W R) i → F) := (sep_iff.1 (a.out i)).apply ⟨x i, by simp⟩
  have a₁ : Apt (single (g c • c)) B := by simpa only [mul_one] using (read (.inr (.inr ⟨c, t, 1, .inl rfl, rfl⟩))).apart
  obtain ⟨π, e, f⟩ := (key (separatedFamilies_sup_right.2 ⟨separatedFamilies_sup_right.2 ⟨a₀ m, a₁⟩, a₀ r⟩)).exists_glue (g := g' * (g c)⁻¹) (h := 1)
    (by simpa [mul_smul] using key (separatedFamilies_sup_right.2 ⟨apt' _ a P m, (separatedFamilies_sup_right.1 (apt' _ a R r)).1⟩))
  replace f {M : I → Finset F} (l : M ≤ W P ⊔ B ⊔ W R) : π • M i = M i := copy_eq fun x m => by simpa using congrFun f ⟨x, l i m⟩
  rw [← tail_copy π]
  simp only [Pi.mul_apply, Pi.sup_apply, Finset.sup_eq_union, copy_mul, Finset.smul_finset_union, single_apply, Finset.smul_finset_singleton, e,
    f le_sup_right, f (le_sup_of_le_left le_sup_left), f (le_sup_of_le_left le_sup_right)]
  simp [mul_smul]

theorem exists_countableInterFilter_eventually_mem (α : Type) : ∃ l : Filter {s : Set α // s.Countable}, l.NeBot ∧ CountableInterFilter l ∧ ∀ a, ∀ᶠ s in l, a ∈ s.1 := by
  have : Nonempty {s : Set α // s.Countable} := ⟨∅, by simp⟩
  have : IsDirectedOrder {s : Set α // s.Countable} := ⟨fun s t => ⟨⟨_, s.2.union t.2⟩, Set.subset_union_left, Set.subset_union_right⟩⟩
  refine ⟨atTop, inferInstance, ⟨fun S c h => ?_⟩, fun a => (eventually_ge_atTop ⟨{a}, by simp⟩).mono fun _ => Set.singleton_subset_iff.1⟩
  choose s h using fun U m => mem_atTop_sets.1 (h U m)
  exact mem_atTop_sets.2 ⟨⟨_, c.biUnion fun U m => (s U m).2⟩, fun t l U m => h U m t fun _ n => l (Set.mem_iUnion₂.2 ⟨U, m, n⟩)⟩

theorem exists_ambient [Module ℚ E] {m d : ℕ} {Y : Numbers E m} {Q} (j : InPower K F L 𝒰) (p : 0 < w) (q : IsPolytope Q) (pos : 0 < Y.num (of Q ^ (d + 1)))
    (ex : ∀ P, IsPolytope P → ∃ W, 𝓜.Fills W (points P) ∧ 𝓒.HasMult W (Y.num (of P ^ (d + 1)) / w)) :
    ∃ A : Ambient L d Y, ∀ {P b c}, IsPolytope P → UltraPower.mk 𝒰 c = j.hom b → 𝓜.Below (single c) (points P) → A.Sec P b := by
  choose! W fill mult using ex
  have zero : 𝓒.HasMult 1 0 := by simpa using (mult 0 .zero).congr (Monos.Fills.one.sub (fill 0 .zero) (by simp)).le ((fill 0 .zero).sub .one (by simp)).le
  obtain ⟨l, _, _, late⟩ := exists_countableInterFilter_eventually_mem ((Val E → ℝ) ⊕ (I → F))
  have ex (s : {s : Set ((Val E → ℝ) ⊕ (I → F)) // s.Countable}) (H : Val E → ℝ) (h : IsPolytope H) (o : 0 < Y.num (of H ^ (d + 1))) :=
    exists_window j fill mult zero (s := {P ∈ insert H (Sum.inl ⁻¹' s.1) | IsPolytope P ∧ P ≤ H})
      (((s.2.preimage Sum.inl_injective).insert H).mono fun _ => And.left) (s.2.preimage Sum.inr_injective) ⟨.inl rfl, h, le_rfl⟩ (div_pos o p) fun _ => And.right
  have : Nonempty (Sections L E) := (ex ⟨∅, by simp⟩ Q q pos).nonempty
  choose! S rank mono span maps using ex
  have mem {P H} (p : IsPolytope P) (k : P ≤ H) : ∀ᶠ s in l, P ∈ {P ∈ insert H (Sum.inl ⁻¹' s.1) | IsPolytope P ∧ P ≤ H} :=
    (late (.inl P)).mono fun _ m => ⟨.inr m, p, k⟩
  refine ⟨⟨_, l, S, fun q h o k => ?_, fun q r h o k k' => ?_, fun {P H φ} q h o k => ?_⟩, fun {P b c} q e below => ⟨q, fun r h o k k' => ?_⟩⟩
  · exact (mem q k).mono fun s m => (rank s _ h o _ m).imp_right (·.trans (div_div_div_cancel_right₀ p.ne' ..))
  · filter_upwards [mem q (k.trans k'), mem r k'] with s m n using mono s _ h o _ m _ n k
  · have r : IsPolytope P := by simpa using q.add (isPolytope_seg φ)
    have a : P ≤ P + seg φ := le_add_of_nonneg_right (seg_nonneg φ)
    have b : P + lin φ ≤ P + seg φ := by grw [lin_le_seg]
    filter_upwards [mem (r.add (isPolytope_seg φ)) k, mem r (a.trans k), mem (r.add (isPolytope_lin φ)) (b.trans k)] with s x y z
    exact span s _ h o _ x _ y _ z ((points_add_seg q).antisymm (Set.union_subset (points_mono a) (points_mono b)))
  filter_upwards [mem r k, mem (r.add q) k', late (.inr c)] with s x y z
  exact maps s _ h o _ x _ y c z b _ e below (by rw [points_add r q, add_comm])

end Grand.Place

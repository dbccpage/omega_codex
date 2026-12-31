import Gln.GaussianModel.Arakelov.Currents.CycleModels.ProductClass
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.Kunneth
import Gln.GaussianModel.Varieties.Product.FlatCycleProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset GaussianFoundations.Laurent Locus
open QuaternionForms hiding mean
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs Blocks Problem Embedded Λ)
open RamanujanBound (copyAlong IsHard)
open Hodge (Form basic charge closed res fn AmbientAffineSpace)
open Fintype (card)
variable {F R E X : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] {S T T' : Blocks}
  [Nonempty S.ι] [Nonempty T.ι] [Nonempty T'.ι]

theorem gen_mul {f g u w : AmbientAffineSpace S → ℝ} (s : Nice u) (t : Nice w) : gen f u * gen g w = gen (f * g) (u + w) := (map_mul res _ _).symm.trans <| Hodge.res_congr fun x i => by
  have z (u : AmbientAffineSpace S → ℝ) : theta u x ^ Module.finrank ℂ (Hodge.Ext (AmbientAffineSpace S)) = 0 := congrFun theta_pow x
  have k (u : AmbientAffineSpace S → ℝ) : expo (theta u) x = expo (theta u x) := by rw [nilpotentExp_eq theta_pow, nilpotentExp_eq (z u)]; simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply]
  simp only [Pi.mul_apply, k, Hodge.fn_apply]
  rw [theta_add (s.smooth i) (t.smooth i), nilpotentExp_add (a := theta u x) (b := theta w x) (congrFun (commute_theta (u := u) (theta w)) x) ⟨_, z u⟩ ⟨_, z w⟩]
  generalize expo (theta u x) = a; generalize expo (theta w x) = b
  simp [smul_smul, mul_comm, -Complex.coe_smul]

open Hodge in
theorem current_mul (p : Part S T) (q : Part S T') {v ρ v' ρ' v'' ρ''} {h : S.locus.IsVolume v ρ} {k : T.locus.IsVolume v' ρ'} {l : T'.locus.IsVolume v'' ρ''}
    (e : ∀ a ∈ T.locus.ball 1, ∀ b ∈ T'.locus.ball 1, p.map.pull a + q.map.pull b ∈ S.locus.ball 1 → ∀ f g, T.locus.Smooth f → T'.locus.Smooth g →
      h.measure (p.map.pull a + q.map.pull b) (f ∘ p.map.fn * g ∘ q.map.fn) = k.measure a f * l.measure b g) {a b} (x : a ∈ basic T) (y : b ∈ basic T') (z : a ∈ charge T 0)
    (z' : b ∈ charge T' 0) : current h (p.isMap.pull a * q.isMap.pull b) = current k a * current l b := by
  refine eq_on_neutral (current h ∘ₗ .mulRight ℂ (q.isMap.pull b) ∘ₗ p.isMap.pull.toLinearMap) ((current k).smulRight (current l b)) (Q := fun u => (0, u) ∈ T.locus.ball 2⁻¹)
    (fun _ h => h.narrow) (fun f u s t m => ?_) x z
  refine eq_on_neutral (current h ∘ₗ .mulLeft ℂ (p.isMap.pull (gen f u)) ∘ₗ q.isMap.pull.toLinearMap) (current k (gen f u) • current l) (Q := fun u => (0, u) ∈ T'.locus.ball 2⁻¹)
    (fun _ h => h.narrow) (fun g w s' t' m' => ?_) y z'
  have n := ball_mono (t := 1) (Locus.ball_add (p.map.ball (by simp) m) (q.map.ball (by simp) m')) (by norm_num)
  have m := ball_mono (t := 1) m (by norm_num)
  have m' := ball_mono (t := 1) m' (by norm_num)
  have e := e _ m _ m' n f g s.locus s'.locus
  simp only [Map.pull_eq, map_zero, Prod.mk_add_mk, add_zero] at n e
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [current_gen k s t m, current_gen l s' t' m', ← Complex.ofReal_mul, ← e, ← current_gen h (f := f ∘ p.map.fn * g ∘ q.map.fn) (u := u ∘ p.map.fn + w ∘ q.map.fn)
    (by simpa [Nice] using! Hodge.Smooth.mul (s.pull p.isMap) (s'.pull q.isMap))
    ((t.pull p.isMap).add (t'.pull q.isMap)) n, pull_gen _ p.analytic t, pull_gen _ q.analytic t']
  exact congrArg _ (gen_mul (t.pull p.isMap) (t'.pull q.isMap))

theorem exists_diagonal {α β : ℤ → Type} (B : Site → Site → ∀ m, α m → β m → ℂ)
    (h : ∀ i i' j j', i ≠ i' → j ≠ j' → ∀ m a a' b b', B i j m a b * B i' j' m a' b' = (-1) ^ m * (B i j' m a b' * B i' j m a' b)) :
    ∃ i, ∀ m a a' b b', B i i m a b * B i i m a' b' = (-1) ^ m * (B i i m a b' * B i i m a' b) := by
  by_contra! bad
  choose m bad using bad
  obtain ⟨n, many⟩ : ∃ n, (m ⁻¹' {n}).Infinite := not_forall.1 fun h => not_countable (Set.Countable.of_preimage_singleton (h · |>.countable))
  obtain ⟨i, (rfl : _ = n)⟩ := many.nonempty
  have ne k (e : m k = m i) : ∃ a b, B k k (m i) a b ≠ 0 := by rw [← e]; by_contra! z; simpa [z] using bad k
  obtain ⟨k, p, ki⟩ := many.exists_notMem_finite (Set.toFinite {i})
  obtain ⟨l, q, li⟩ := many.exists_notMem_finite (Set.toFinite {i, k})
  obtain ⟨⟨x, y, z⟩, ⟨x', y', z'⟩, a, a', b, b', bad⟩ := ne k p, ne l q, bad i
  obtain ⟨li, lk⟩ := not_or.1 li
  have e u v (p : u ≠ k) (q : v ≠ k) a b := eq_div_of_mul_eq z (h u k v k p q (m i) a x b y)
  have sign : B i i _ a b * B l l _ x' y' = (-1) ^ m i * B i i _ a b * B l l _ x' y' := by
    rw [h i l i l (Ne.symm li) (Ne.symm li), e i l (Ne.symm ki) lk, e l i lk (Ne.symm ki), e l l lk lk, e i i (Ne.symm ki) (Ne.symm ki)]; ring
  exact bad (by rw [mul_right_cancel₀ z' sign]; simp only [e i i (Ne.symm ki) (Ne.symm ki)]; ring)

theorem Region.Apart.swap_le {U V U' V' : Region X} {L M L' M' : Lat X E} (h : (U ⊔ V).Apart (U' ⊔ V')) (k : U'.Apart V') :
    (U ⊔ V).times (U' ⊔ V') (U.times V L M) (U'.times V' L' M') ≤ (U ⊔ V').times (U' ⊔ V) (U.times V' L M') (U'.times V L' M) := by
  have mem {U V : Region X} {a b : X → E} (p : a ∈ U.ring E) (q : b ∈ V.ring E) := mul_mem (Region.le_left p) (Region.le_right q)
  refine (h.times_span (Set.mul_subset_iff.2 fun _ p _ q => mem p.2 q.2) (Set.mul_subset_iff.2 fun _ p _ q => mem p.2 q.2)).trans_le (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨a, p, b, q, rfl⟩, _, ⟨c, r, d, s, rfl⟩, rfl⟩
  dsimp only; rw [mul_assoc, h.commute (Region.le_right q.2) (mem r.2 s.2), k.commute r.2 s.2, mul_assoc, ← mul_assoc]
  exact Region.mul_mem_times (Region.mul_mem_times p.1 p.2 s.1 s.2) (mem p.2 s.2) (Region.mul_mem_times r.1 r.2 q.1 q.2) (mem r.2 q.2)

variable (S T) in
abbrev Part.outer : Part ((S.prod T).prod (S.prod T)) (S.prod T) := ⟨.sumMap .inl .inr, by rintro (_ | _) <;> rfl⟩

variable (S T) in
abbrev Part.inner : Part ((S.prod T).prod (S.prod T)) (S.prod T) := ⟨.trans (.sumMap .inl .inr) (Equiv.sumComm ..).toEmbedding, by rintro (_ | _) <;> rfl⟩

theorem pull_swap {m a a' b b'} (q : a' ∈ charge S m) (r : b ∈ charge T (-m)) (s : b' ∈ charge T (-m)) :
    (Part.fst ..).isMap.pull (Hodge.box a b) * (Part.snd ..).isMap.pull (Hodge.box a' b') =
      (-1 : ℂ) ^ m • ((Part.outer S T).isMap.pull (Hodge.box a b') * (Part.inner S T).isMap.pull (Hodge.box a' b)) := by
  let u := (Part.fst (S.prod T) (S.prod T)).isMap
  let v := (Part.snd (S.prod T) (S.prod T)).isMap
  let f := Hodge.isMap_fst S T
  let g := Hodge.isMap_snd S T
  rw [show (Part.outer S T).isMap.pull (Hodge.box a b') = u.pull (f.pull a) * v.pull (g.pull b') by simp only [Hodge.box, map_mul, Hodge.IsMap.pull_pull],
    show (Part.inner S T).isMap.pull (Hodge.box a' b) = v.pull (f.pull a') * u.pull (g.pull b) by simp only [Hodge.box, map_mul, Hodge.IsMap.pull_pull],
    Hodge.box.eq_1 a, map_mul, mul_assoc, Hodge.charge_comm (u.pull_charge (g.pull_charge r)) (v.pull_charge (Hodge.box_charge q s)), Hodge.box,
    Hodge.charge_comm (f.pull_charge q) (g.pull_charge s)]
  by_cases e : Even m <;> simp [mul_assoc, neg_one_zpow_eq_ite, Int.even_mul, e]

variable [Fact (∀ i, S.moving i)] [Fact (∀ i, T.moving i)]

namespace Infinite
variable (𝔓 : Infinite τ γ E)

theorem Inside.prod {𝔓 : Infinite τ γ E} {P : Sample X S.locus τ} {Q : Sample X T.locus τ} {U V} (h : 𝔓.Inside P U) (k : 𝔓.Inside Q V) : 𝔓.Inside (P.prod Q) (U ⊔ V) :=
  ⟨by simpa only [Sample.prod, coe_union] using! Set.union_subset_union h.1 k.1, fun r => by simp only [Sample.prod, h.2 r.1, k.2 r.2]⟩

theorem exists_sheafLayout [Nonempty S.locus.sphere] [Nonempty T.locus.sphere] : ∃ (X : Type) (s : Site → VariableSiteAssignment X τ S) (t : Site → VariableSiteAssignment X τ T), (∀ i j, (s i).Apart (t j)) ∧
    ∀ i i' j j', i ≠ i' → j ≠ j' → ((s i).region 𝔓 ⊔ (t j).region 𝔓).Apart ((s i').region 𝔓 ⊔ (t j').region 𝔓) := by
  classical
  let e (b : Bool) (i : Site) : Fin 3 × Site ↪ Site := ⟨fun p => tile (((b, p.1), i), p.2), by simp [Injective]⟩
  refine ⟨(Site → _) × (Site → _), fun i => ⟨e true i, (·.1 i), fun x => ⟨(fun _ => x, Classical.arbitrary (Site → ℕ × ∀ i : τ, (Fin T.dim → Fin (τ.N i)) → T.locus.sphere)), rfl⟩⟩,
    fun i => ⟨e false i, (·.2 i), fun x => ⟨(Classical.arbitrary _, fun _ => x), rfl⟩⟩, fun i j => ⟨by simp [e], fun x y => ⟨(x.1, y.2), rfl, rfl⟩⟩, fun i i' j j' p q =>
    ⟨.union_left (.union_right ?_ ?_) (.union_right ?_ ?_), fun x y => ⟨(update y.1 i (x.1 i), update y.2 j (x.2 j)), ⟨update_self .., update_self ..⟩, update_of_ne p.symm .., update_of_ne q.symm ..⟩⟩⟩ <;>
    exact (Set.disjoint_image_of_injective (half 1).injective (Set.disjoint_range_iff.2 (by simp [e, p, q]))).preimage _

variable [Theta.Multipliers R] [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] [γ.HasSections] (Z Z' : RamanujanBound.Variety Qbar) [Embedded Z S] [Embedded Z' T]

theorem _root_.Arakelov.Current.exists_cycles (x : Λ Z γ) : ∃ (n : ℕ) (c : Fin n → ℝ) (B : _ → Problem S F Unit), (∀ k, (B k).Countable ∧ γ.IsCycle (B k)) ∧ ∑ k, c k • γ.cl Z (B k) = x := by
  obtain ⟨n, c, g, e⟩ := Submodule.mem_span_set'.1 (((GaussianVarieties.Product.span_smoothOn S γ Z).trans (γ.rational_eq_top Z)).ge (Submodule.mem_top (x := x)))
  choose B h k using fun k => (g k).2
  exact ⟨n, c, B, fun k => (GaussianVarieties.Product.SmoothOn.flat (h k)).regular.elim fun _ h => ⟨h.1, eventually_atTop.2 ⟨fun _ => _, h.2⟩⟩, by simpa only [k]⟩

theorem exists_square [Nonempty S.locus.sphere] [Nonempty T.locus.sphere] : ∃ B : Λ Z γ → Λ Z' γ → Module.Dual ℂ (Form (S.prod T)),
    (∀ x y, ∃ c c', (x, c) ∈ 𝔓.has Z ∧ (y, c') ∈ 𝔓.has Z' ∧ (Λ.box x y, B x y) ∈ 𝔓.has (Z.prod Z') ∧
      ∀ a ∈ basic S, ∀ b ∈ basic T, a ∈ charge S 0 → b ∈ charge T 0 → B x y (Hodge.box a b) = c a * c' b) ∧
    ∀ m, ∀ a ∈ (basic S).toSubmodule ⊓ charge S m, ∀ a' ∈ (basic S).toSubmodule ⊓ charge S m, ∀ b ∈ (basic T).toSubmodule ⊓ charge T (-m), ∀ b' ∈ (basic T).toSubmodule ⊓ charge T (-m),
      ∀ x x' y y', B x y (Hodge.box a b) * B x' y' (Hodge.box a' b') = (-1) ^ m * (B x y' (Hodge.box a b') * B x' y (Hodge.box a' b)) := by
  obtain ⟨X, s, t, d, far⟩ := 𝔓.exists_sheafLayout (S := S) (T := T)
  have : Fact (∀ i, ((S.prod T).prod (S.prod T)).moving i) := have h : ∀ i, (S.prod T).moving i := Fact.out; ⟨Sum.rec h h⟩
  have two := Part.splits_prod S T
  have four := Part.splits_prod (S.prod T) (S.prod T)
  have cross := Part.splits (p := .outer S T) (q := .inner S T) ⟨by rintro ((_ | _) | _ | _) ((_ | _) | _ | _) <;> simp, by rintro ((_ | _) | _ | _) <;> simp⟩
  obtain ⟨w, w₁, w₂, w₃, w₄, f₂, f₄, f₅⟩ := ((𝔓.eventually_wide S).and <| (𝔓.eventually_wide T).and <| (𝔓.eventually_wide (S.prod T)).and <|
    (𝔓.eventually_wide ((S.prod T).prod (S.prod T))).and <| (𝔓.eventually_fubini two (Part.smooth _) (Part.smooth _)).and <|
    (𝔓.eventually_fubini four (Part.smooth _) (Part.smooth _)).and (𝔓.eventually_fubini cross (Part.smooth _) (Part.smooth _))).exists
  obtain ⟨n, m₄⟩ := (𝔓.eventually_model ((S.prod T).prod (S.prod T)).locus w).exists
  obtain ⟨n, m₃, t₄⟩ := ((𝔓.eventually_model (S.prod T).locus w).and (𝔓.eventually_times four n)).exists
  obtain ⟨v, le, m₁, m₂, t₂⟩ := ((eventually_ge_atTop w).and <| (𝔓.eventually_model S.locus w).and <| (𝔓.eventually_model T.locus w).and (𝔓.eventually_times two n)).exists
  obtain ⟨⟨k, hk⟩, l, hl⟩ := 𝔓.exists_nonempty_piece_of_isCycle S v, 𝔓.exists_nonempty_piece_of_isCycle T v
  obtain ⟨N, h₁, h₂, h₃⟩ := ((𝔓.eventually_piece k Z w₁ le).and <| (𝔓.eventually_piece l Z' w₂ le).and (𝔓.eventually_box k l Z Z' w₃ le)).exists
  have odd i j : 𝔓.Odd ((s i).region 𝔓 ⊔ (t j).region 𝔓) := .union_right ((s i).odd 𝔓) ((t j).odd 𝔓)
  have both {i j L L'} (a : 𝔓.IsToric (s i).sample _ v L) (b : 𝔓.IsToric (t j).sample _ v L') :=
    t₂ ((d i j).region 𝔓) (Sample.over_fst _ _) (Sample.over_snd _ _) a b (a.inside.prod b.inside)
  let cur {i j L L'} a b := current ((m₃ (@both i j L L' a b)).some.isVolume (odd i j) w₃.radius)
  have swap {i i' j j' L L' M M'} (p : i ≠ i') (q : j ≠ j') x y x' y' m (a a' : ↥((basic S).toSubmodule ⊓ charge S m)) (b b' : ↥((basic T).toSubmodule ⊓ charge T (-m))) :
      @cur i j L M x y (Hodge.box a b) * @cur i' j' L' M' x' y' (Hodge.box a' b') = (-1) ^ m * (cur x y' (Hodge.box a b') * cur x' y (Hodge.box a' b)) := by
    obtain ⟨N⟩ := m₄ (t₄ (far i i' j j' p q) (Sample.over_fst _ _) (Sample.over_snd _ _) (both x y) (both x' y') ((both x y).inside.prod (both x' y').inside))
    have o : 𝔓.Odd (_ ⊔ _) := .union_right (odd i j) (odd i' j')
    have z {a b} (p : a ∈ charge S m) (q : b ∈ charge T (-m)) := add_neg_cancel m ▸ Hodge.box_charge p q
    have inl {S T : Blocks} [Nonempty S.ι] [Nonempty T.ι] a b i j : ((Part.splits_prod S T).glue a b).1 ⟨.inl i, j⟩ = a.1 ⟨i, j⟩ := congr(($(((Part.splits_prod S T).pt_glue a b).1)).1 ⟨i, j⟩)
    have inr {S T : Blocks} [Nonempty S.ι] [Nonempty T.ι] a b i j : ((Part.splits_prod S T).glue a b).1 ⟨.inr i, j⟩ = b.1 ⟨i, j⟩ := congr(($(((Part.splits_prod S T).pt_glue a b).2)).1 ⟨i, j⟩)
    have u := current_mul _ _ (f₄ N (m₃ (both x y)).some (m₃ (both x' y')).some o (odd ..) (odd ..) w₄.radius w₃.radius w₃.radius (far _ _ _ _ p q) (Sample.over_fst _ _) (Sample.over_snd _ _) rfl)
      (Hodge.box_basic a.2.1 b.2.1) (Hodge.box_basic a'.2.1 b'.2.1) (z a.2.2 b.2.2) (z a'.2.2 b'.2.2)
    have v := current_mul _ _ (f₅ N (m₃ (both x y')).some (m₃ (both x' y)).some o (odd ..) (odd ..) w₄.radius w₃.radius w₃.radius (far _ _ _ _ p q.symm) ?_ ?_ ?_)
      (Hodge.box_basic a.2.1 b'.2.1) (Hodge.box_basic a'.2.1 b.2.1) (z a.2.2 b'.2.2) (z a'.2.2 b.2.2)
    · rw [pull_swap a'.2.2 b.2.2 b'.2.2, map_smul, v] at u; exact u.symm
    · intro _ _ _; ext ⟨_ | _, _⟩
      exacts [((inl ..).trans (inl ..)).trans (inl ..).symm, ((inr ..).trans (inr ..)).trans (inr ..).symm]
    · intro _ _ _; ext ⟨_ | _, _⟩
      exacts [((inr ..).trans (inl ..)).trans (inl ..).symm, ((inl ..).trans (inr ..)).trans (inr ..).symm]
    exact le_antisymm ((far _ _ _ _ p q).swap_le ((d ..).region 𝔓)) ((far _ _ _ _ p q.symm).swap_le ((d ..).region 𝔓))
  choose n c B hB eq using exists_cycles (γ := γ) Z
  choose n' c' C hC eq' using exists_cycles (γ := γ) Z'
  have p i x a := (hk (s i) _ N (hB x a).1 (hB x a).2).some
  have q i x a := (hl (t i) _ N (hC x a).1 (hC x a).2).some
  let D i j x y := ∑ a : Fin (n x) × _, ∑ b : Fin (n' y) × _, (c x a.1 * (p i x a.1).c a.2) • (c' y b.1 * (q j y b.1).c b.2) • cur ((p i x a.1).basic a.2).toric ((q j y b.1).basic b.2).toric
  obtain ⟨i, h⟩ := exists_diagonal (fun i j m (a : _ × ↥((basic S).toSubmodule ⊓ charge S m)) (b : _ × ↥((basic T).toSubmodule ⊓ charge T (-m))) => D i j a.1 b.1 (Hodge.box a.2 b.2))
    fun i i' j j' u v m a a' b b' => by
      simp only [D, LinearMap.sum_apply, sum_mul_sum]; simp only [mul_sum]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_)
      simp only [LinearMap.smul_apply, smul_mul_smul_comm, swap u v]; simp only [Complex.real_smul, Complex.ofReal_mul]; ring
  refine ⟨D i i, fun x y => ?_, fun m a p a' p' b q b' q' x x' y y' => h m (x, ⟨a, p⟩) (x', ⟨a', p'⟩) (y, ⟨b, q⟩) (y', ⟨b', q'⟩)⟩
  have u := sum_mem fun a (_ : a ∈ univ) => Submodule.smul_mem _ (c x a) (h₁ (p i x a) fun j => (m₁ ((p i x a).basic j).toric).some)
  have v := sum_mem fun a (_ : a ∈ univ) => Submodule.smul_mem _ (c' y a) (h₂ (q i y a) fun j => (m₂ ((q i y a).basic j).toric).some)
  have z := sum_mem fun a (_ : a ∈ univ) => Submodule.smul_mem _ (c x a) <| sum_mem fun b (_ : b ∈ univ) => Submodule.smul_mem _ (c' y b)
    (h₃ (p i x a) (q i y b) (odd i i) (fun j k => (m₃ (both ((p i x a).basic j).toric ((q i y b).basic k).toric)).some) (d i i))
  simp only [Prod.smul_mk, ← prod_mk_sum] at u v z
  refine ⟨_, _, eq x ▸ u, eq' y ▸ v, ?_, fun a ha b hb za zb => ?_⟩
  · convert z using 2
    · conv_lhs => rw [← eq x, ← eq' y]
      simp [smul_sum, smul_comm (c x _)]; exact sum_comm
    simp only [D, Fintype.sum_prod_type, smul_sum]
    exact sum_congr rfl fun _ _ => sum_comm_cycle.symm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [cur]; module)
  have e {L L'} (x : 𝔓.IsToric (s i).sample _ _ L) (y : 𝔓.IsToric (t i).sample _ _ L') : cur x y (Hodge.box a b) = _ :=
    current_mul (.fst S T) (.snd S T) (f₂ (m₃ (both x y)).some (m₁ x).some (m₂ y).some (odd i i) ((s i).odd 𝔓) ((t i).odd 𝔓)
    w₃.radius w₁.radius w₂.radius ((d i i).region 𝔓) (Sample.over_fst _ _) (Sample.over_snd _ _) rfl) ha hb za zb
  simp only [D, LinearMap.sum_apply, LinearMap.smul_apply, e, smul_smul, ← smul_mul_smul_comm (c x _ * _), ← sum_mul_sum]
  simp only [Fintype.sum_prod_type, smul_sum, mul_smul]

end Infinite
end Arakelov.Current

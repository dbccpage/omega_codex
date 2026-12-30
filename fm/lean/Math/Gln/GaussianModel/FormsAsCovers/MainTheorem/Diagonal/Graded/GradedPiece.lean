import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.Action
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.LatticeMultiple

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Seeds PartialClassEmbedding PartialClassEmbedding.Test
open MulOpposite (op)
open Submodule (span)
open scoped ENNReal NNReal

variable {P R N : Type} [Divisors P] {d : ℕ} {X : Model P d} {H : (convex P).Convex} [Ring R] [BigLength R] [AddCommGroup N] [Module R N]
  (T : Test (X.self.all.axes H)) (b C : ℕ) (δ : ℝ) (m : ℝ≥0)

local notation "𝔽" => X.self.Fn
local notation "𝐡" => Tests.Space.polar H
local notation "𝔤" => ParametrisedFamilies.gauge R

def Suits (θ : Twist X) (s : Finset (List (X.F × 𝔽))) (ζ : ℝ≥0∞) : Prop :=
  ∀ {R V : Type} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] {x y ω} (h : ActionPair (X := X) (R := R) (V := V) m x y ω) {M N η}, 0 < η →
    IsLattice x M → IsLattice y N → Matches C δ η y M N → ParametrisedFamilies.gauge R (N (C • 𝐡)) ⊥ ≤ m * η →
    (∀ l ∈ s, ω (l.map fun p => y (X.self.embed p.1) * x p.2).sum.range ≤ ζ + m * ‖(l.map fun p => X.self.embed p.1 * p.2).sum‖ₑ) →
    (∀ U, ω U ≤ 1 → ParametrisedFamilies.gauge R (N (C • 𝐡) ⊓ U) ⊥ ≤ η) → (∀ n ≤ b, ParametrisedFamilies.gauge R (N (n • 𝐡)) ⊥ ≤ C * η + ParametrisedFamilies.gauge R (M (n • 𝐡 + δ • 𝐡)) ⊥) ∧
      ∀ a, (∀ n ≤ C, ParametrisedFamilies.gauge R (M (n • 𝐡 + δ • 𝐡)) ⊥ ≤ η + ParametrisedFamilies.gauge R (N (n • 𝐡)) ⊥) →
        T.Has ((IsAction.of y).exact H 1).hom C N η a → T.Has (h.action.exact H θ).hom b (fun g => M (g + δ • 𝐡)) (C * η) a

structure Fits (η : ℝ≥0) (y : 𝔽 →+* Module.End R N) (Z : Deg H → Submodule R N) (ℓ : ℕ → ℝ≥0) (a : ℝ) : Prop where
  lattice : IsLattice y Z
  has : T.Has ((IsAction.of y).exact H 1).hom C Z η a
  large : ∀ n ≤ C, ℓ n ≤ 𝔤 (Z (n • 𝐡)) ⊥ + η
  bounded : ∀ n ≤ C, 𝔤 (Z (n • 𝐡)) ⊥ ≤ m * η
  margin : ∀ n ≤ C, 𝔤 (Z (n • 𝐡 + δ • 𝐡)) (Z (n • 𝐡)) ≤ η
  spans : ∀ n ≤ C, missed y Z (n • 𝐡 - d • 𝐡) ≤ η

variable {T b C δ m}

theorem Suits.mono {θ s ζ ζ'} (h : Suits T b C δ m θ s ζ) (l : ζ' ≤ ζ) : Suits T b C δ m θ s ζ' := fun t _ _ _ p x y a b e =>
  h t p x y a b fun _ m => (e _ m).trans (by gcongr)

theorem Fits.mono {η y ℓ a} {Z : Deg H → Submodule R N} (h : Fits T C δ m η y Z ℓ a) (l : b ≤ C) : Fits T b δ m η y Z ℓ a :=
  ⟨h.1, h.2.mono l le_rfl, fun n k => h.3 n (k.trans l), fun n k => h.4 n (k.trans l), fun n k => h.5 n (k.trans l), fun n k => h.6 n (k.trans l)⟩

theorem acts_of_plain (p : T.IsPlain) {u : _ → Module.End R N} (h : IsAction (fun g : Deg H => X.self.all.sec g) u) : T.Acts h.hom :=
  ⟨by rw [h.hom_eq T.z.mem, p.1, h.one]; exact Function.bijective_id, fun δ z => by rw [h.hom_eq (T.ξ δ).mem, p.2 δ z, h.one]; exact (𝔤).eq_zero fun _ => id⟩

variable [NeZero d]

variable (d C) in
irreducible_def many : ℕ := next d C * (next d (next d C) * Test.cut d (next d (next d C)))

theorem lt_cut : b < Test.cut d b := by
  have := cost_filtration_const_pos (r := d)
  have a := lt_next (r := d) (b := wider d b)
  have z := Nat.zero_lt_of_lt (lt_more (r := d) (b := next d (wider d b)))
  exact cut_def d b ▸ lt_of_lt_of_le (by grind) ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem le_many : next d C < Test.cut d (next d (next d C)) ∧ Test.cut d (next d (next d C)) ≤ many d C := ⟨lt_next.trans lt_cut,
  many_def d C ▸ (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt lt_next)).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt lt_next))⟩

namespace Pairing
variable {S : Pairing X} [Module S.Φ N] [SMulCommClass S.Φ R N] {A : Set Site} {W W' : Submodule S.Φᵐᵒᵖ S.U} {L : Set S.U} {B : Base X} {c : (P → ℝ) → ℝ → B.cone}

variable (S R N) in
abbrev inY (k : 𝔽 →+* 𝔽) : 𝔽 →+* Module.End R N := (Module.toModuleEnd R N).comp (S.onSeed.comp k)

namespace Basis
variable (β : S.Basis A (L ∩ W) W') (Q : S.Product R N) {Z Z' : Submodule R N}

def into (l : Fin β.m) : N →ₗ[R] Q.Step W W' := ((Q.whole W').mkQ ∘ₗ Q.mul (β.u l)).codRestrict _ fun _ => ⟨_, Q.mul_mem (β.mem l).2 trivial, rfl⟩

def gen (Z : Submodule R N) : Submodule R (Q.Step W W') := ⨆ l, (Z.map (Module.toModuleEnd R N (β.E 0 0))).map (β.into Q l)

def size : ℝ≥0 := β.m / (β.n + 1)

omit [NeZero d] in
theorem coe_size : (β.size : ℝ≥0∞) = β.m / (β.n + 1) := by simp [size]

omit [NeZero d] [BigLength R] in
theorem gen_eq : β.gen Q Z = Q.down W W' (Q.prod (.range (op (β.E 0 0) • β.u ·)) Z) := Submodule.map_injective_of_injective (Submodule.injective_subtype _) <| by
  rw [Q.map_down (Q.prod_mono (Set.range_subset_iff.2 fun l => W.smul_mem _ (β.mem l).2) le_top), Product.prod, iSup_range]
  simp only [gen, Submodule.map_iSup, ← Submodule.map_comp]
  exact iSup_congr fun l => congrArg Z.map (LinearMap.ext fun _ => congrArg (Q.whole W').mkQ (Q.mul_smul ..).symm)

omit [NeZero d] in
theorem gauge_gen (k : ∀ i j, ∀ v ∈ Z, β.E i j • v ∈ Z) (k' : ∀ i j, ∀ v ∈ Z', β.E i j • v ∈ Z') : 𝔤 (β.gen Q Z) (β.gen Q Z') ≤ β.size * 𝔤 Z Z' := by
  grw [← gauge_corner (β.units.map (Module.toModuleEnd R N)) k k', ← mul_assoc, coe_size, ENNReal.div_mul_cancel (by simp) (by simp)]
  exact ((𝔤).iSup_le_sum ..).trans ((Finset.sum_le_sum fun l _ => ((𝔤).anti_right (le_iSup (fun l => (Z'.map _).map (β.into Q l)) l)).trans
    ((𝔤).map_le ..)).trans (by simp))

omit [NeZero d] in
theorem le_gen (flat : Q.IsFlat 𝔤 B c) (full : S.IsFull Z) (U) : (β.size - Rk U W') * 𝔤 Z ⊥ ≤ 𝔤 (β.gen Q Z) (Q.down W W' (Q.whole U)) := by
  rw [gen_eq, Q.gauge_down _ (Q.prod_mono (Set.range_subset_iff.2 fun l => W.smul_mem _ (β.mem l).2) le_top)]
  refine le_trans ?_ ((flat.positive _ (U ⊔ W') full).trans ((𝔤).anti_right (sup_le (Q.whole_mono le_sup_left) (Q.whole_mono le_sup_right))))
  gcongr; grw [tsub_le_iff_right, coe_size, β.le, Rk.triangle _ (U ⊔ W') W', Rk.sup_self]

omit [NeZero d] [BigLength R] in
theorem into_smul (h : S.IsStep A W W') (free : S.IsFree) (k : Zone X A) (l s) : β.into Q l ∘ₗ S.inY R N k.hom s = Q.onY h free k s ∘ₗ β.into Q l :=
  LinearMap.ext fun v => Subtype.ext (.trans (congrArg (Q.whole W').mkQ (by rw [← Q.smul_mul, β.y_smul l (k.lies s), Q.mul_smul]; rfl))
    (Q.onStep_mk h (w := Q.mul (β.u l) v) ⟨free.y_ring _, S.y.lies_iff.2 (k.lies s)⟩ rfl))

omit [NeZero d] [BigLength R] in
theorem unit_smul (k : Zone X A) (i j s) : Module.toModuleEnd R N (β.E i j) ∘ₗ S.inY R N k.hom s = S.inY R N k.hom s ∘ₗ Module.toModuleEnd R N (β.E i j) :=
  (β.commute i j (k.lies s)).map (Module.toModuleEnd R N)

end Basis

variable [Algebra ℚ R] (Q : S.Product R N)

set_option maxHeartbeats 800000 in
theorem IsStep.has (h : S.IsStep A W W') (free : S.IsFree) (flat : Q.IsFlat 𝔤 B c) (plain : T.IsPlain) {θ s ζ} (suits : Suits T b C δ m θ s (m * ζ)) (far : b ≤ C) {j k : Zone X A}
    (const : ∀ c, S.x (j.hom (X.self.embed (emb X.k X.F c))) = S.y (k.hom (X.self.embed (emb X.k X.F c)))) {r f η : ℝ≥0} (rank : Rk W W' = r)
    (basis : ∀ {ε : ℝ≥0∞}, ε ≠ 0 → ∃ β : S.Basis A (L ∩ W) W', Rk W W' ≤ β.m / (β.n + 1) + ε)
    (rank_error_le : ∀ l ∈ s, Rk (W.map (S.act (l.map fun p => S.y (k.hom (X.self.embed p.1)) * S.x (j.hom p.2)).sum)) W' ≤
      (ζ + ‖(l.map fun p => X.self.embed p.1 * p.2).sum‖ₑ) * Rk W W') (mem : ∀ l ∈ s, ∀ p ∈ l, ∃ D, p.2 ∈ secs X D)
    {Z ℓ a} (fits : Fits T (many d C) δ m η (S.inY R N k.hom) Z ℓ a) (full : ∀ g, S.IsFull (Z g)) {M : Deg H → _}
    (lattice : IsLattice (Q.act <| S.x <| j.hom ·) M) (sub : ∀ g, M g ≤ Q.whole W) (pos : 0 < f) (error : r * η ≤ f)
    (first : 𝔤 (Q.prod (L ∩ W) (Z 0)) (M 0 ⊔ Q.whole W') ≤ f) (size : 𝔤 (M (δ • 𝐡)) (Q.whole W') ≤ r * ℓ 0 + f) :
    (∀ n ≤ b, r * ℓ n ≤ 𝔤 (M (n • 𝐡 + δ • 𝐡)) (Q.whole W') + ↑((C + 1) * (many d C * f))) ∧ ((∀ n ≤ many d C, 𝔤 (M (n • 𝐡 + δ • 𝐡)) (Q.whole W') ≤ r * ℓ n + f) →
      T.Has ((Q.isAction_left j h.bot).exact H θ).hom b (fun g => (M (g + δ • 𝐡)).map (Q.whole W').mkQ) ((C + 1) * (many d C * f)) (r * a)) := by
  obtain ⟨⟨low, top⟩, more⟩ := And.intro (le_many (d := d) (C := C)) (lt_next (r := d) (b := C))
  have three : 3 * f ≤ many d C * f := by gcongr; exact mod_cast by have := lt_next (r := d) (b := next d C); have := lt_cut (d := d) (b := next d (next d C)); lia
  have wide : 3 * (f : ℝ≥0∞) ≤ ↑(many d C * f) := mod_cast three
  have one : (f : ℝ≥0∞) ≤ ↑(many d C * f) := (le_mul_of_one_le_left' (by simp)).trans wide
  have keeps {D s} (m : s ∈ secs X D) := onQuot_mk (Q.whole_keeps (h.bot.keeps (j.x_mem m).1 (j.x_mem m).2))
  obtain rfl | z := eq_or_ne r 0
  · refine ⟨by simp, fun l => ?_⟩
    rw [NNReal.coe_zero, zero_mul]
    refine ((acts_of_plain plain _).has_small (b := C) (η := f) (N := fun g => (M (g + δ • 𝐡)).map (Q.whole W').mkQ)
      ((IsAction.keeps _).2 fun _ _ s m _ ⟨v, x, e⟩ => ⟨_, lattice _ (by simpa using θ.2 m) v x, e ▸ (keeps (θ.2 m) v).symm⟩)
      fun n o => ?_).mono far (le_mul_of_one_le_of_le (by simp) (by gcongr; lia))
    rw [(𝔤).map_bot, Submodule.ker_mkQ]; simpa using! l n (by lia)
  obtain ⟨β, near⟩ := basis (ε := min (r / m) (f / ‖a‖₊)) (by simp [z, pos.ne'])
  rw [rank, ← β.coe_size] at near
  have le : β.size ≤ r := ENNReal.coe_le_coe.1 (β.coe_size ▸ rank ▸ β.le.trans
    (Rk.mono_left (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => W.smul_mem _ (β.mem l).2))))
  have err : (r * η : ℝ≥0∞) ≤ f := mod_cast error
  have units (g i j) := full g _ (β.const i j)
  have comm (U s) : (β.gen Q U).map (Q.onY h free k s) = β.gen Q (U.map (S.inY R N k.hom s)) := by
    simp only [Basis.gen, Submodule.map_iSup, ← Submodule.map_comp, ← LinearMap.comp_assoc, ← β.into_smul Q h free k]; simp only [LinearMap.comp_assoc, β.unit_smul k]
  have large (n) (l : n ≤ C) : r * ℓ n ≤ 2 * f + 𝔤 (β.gen Q (Z (n • 𝐡))) ⊥ := by
    have := (β.le_gen Q flat (full (n • 𝐡)) ⊥).trans ((𝔤).anti_right bot_le)
    rw [Rk.bot_left, tsub_zero] at this
    grw [fits.large n (by lia), mul_add, err, near, add_mul, this, fits.bounded n (by lia), min_le_left, ← mul_assoc, mul_comm _ (m : ℝ≥0∞), ENNReal.mul_div_le, err]
    exact le_of_eq (by ring)
  have upper (n) (l : n ≤ C) {g} (o : 𝔤 (M g) (Q.whole W') ≤ r * ℓ n + f) : 𝔤 (Q.down W W' (M g)) ⊥ ≤ ↑(many d C * f) + 𝔤 (β.gen Q (Z (n • 𝐡))) ⊥ := by
    grw [Q.gauge_down_bot _ (sub _), o, large n l, ← wide]; exact le_of_eq (by ring)
  have total : 𝔤 (β.gen Q (Z (C • 𝐡))) ⊥ ≤ β.size * 𝔤 (Z (C • 𝐡)) ⊥ := by
    simpa only [show β.gen Q ⊥ = ⊥ by simp [Basis.gen]] using β.gauge_gen Q (Z' := ⊥) (units (C • 𝐡)) (by simp)
  have bound := fits.bounded C (by lia)
  obtain ⟨lower, test⟩ := suits (Q.actionPair_onStep h free flat m const) (M := (Q.down W W' <| M ·)) (N := (β.gen Q <| Z ·)) (η := many d C * f) (lt_of_lt_of_le (by positivity) three)
    (fun _ _ s m _ ⟨v, x, e⟩ => ⟨_, lattice s m v x, Q.onStep_mk h (j.x_mem m) e⟩)
    (fun _ _ s m => Submodule.map_le_iff_le_comap.1 ((comm _ s).trans_le (iSup_mono fun _ => by gcongr; exact Submodule.map_le_iff_le_comap.2 (fits.lattice s m))))
    ⟨by
      grw [β.gen_eq, ← one, ← first, ← Q.gauge_down _ (Q.prod_mono Set.inter_subset_right le_top)]; gcongr 𝔤 (Q.down _ _ ?_) _
      exact Q.prod_le.2 (Set.forall_mem_range.2 fun l v x => Q.mul_smul _ (β.u l) v ▸ Q.mul_mem (β.mem l) (units _ _ _ v x)),
    by simpa only [zero_smul] using upper 0 C.zero_le size, fun n l => by grw [β.gauge_gen Q (units _) (units _), fits.margin n (by lia), le, err, one], fun n l => by
      grw [← one, ← err, ← le, ← fits.spans n (by lia)]
      refine le_trans (by simp only [missed, comm]; simp only [Basis.gen, Submodule.map_iSup]; rw [iSup_comm]) (β.gauge_gen Q (units _) fun i j =>
        Submodule.map_le_iff_le_comap (f := Module.toModuleEnd R N (β.E i j)) |>.1 ((Submodule.map_iSup ..).trans_le (iSup_mono fun _ => ?_)))
      rw [← Submodule.map_comp, β.unit_smul k, Submodule.map_comp]; exact Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (units _ i j))⟩
    (by grw [total, bound, le, mul_left_comm, err, one]) (fun l o => by
      rw [← mul_add, mul_div_assoc]; exact mul_le_mul_right (ENNReal.div_le_of_le_mul ((Q.rank_sum_onStep_le_Rk h free j k l (mem l o)).trans (rank_error_le l o))) _) fun U small => by
      obtain rfl | zm := eq_or_ne m 0
      · grw [inf_le_left, total, bound]; simp
      rw [rank, ENNReal.div_le_iff (by simpa) (by simp), one_mul] at small
      obtain ⟨⟨V, into⟩, few⟩ := iInf_lt_iff.1 (show Q.rank W W' U < 2 * r / m by
        rw [ENNReal.lt_div_iff_mul_lt (by simp [zm]) (by simp), mul_comm]; exact small.trans_lt (mod_cast lt_two_mul_self z.bot_lt))
      have k := ((𝔤).inf_right (β.gen Q (Z (C • 𝐡))) U ⊥).ge
      grw [inf_bot_eq, total, le_tsub_add (b := (β.size : ℝ≥0∞)) (a := Rk V W'), add_mul, (β.le_gen Q flat (full _) V).trans ((𝔤).anti_right into), bound, few.le,
        ← mul_assoc, ENNReal.div_mul_cancel (by simpa) (by simp), mul_assoc, err] at k
      exact (ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (b := β.size * (m * η)) (by finiteness) (by grw [← bot_le (a := U), total, bound])) k).trans
        (le_trans (by gcongr; norm_num) wide)
  refine ⟨fun n l => ?_, fun l => ?_⟩
  · grw [large n (by lia), lower n l, Q.gauge_down_bot _ (sub _), show 2 * (f : ℝ≥0∞) ≤ _ from le_trans (by gcongr; norm_num) wide]; push_cast; exact le_of_eq (by ring)
  have keep : Keeps _ ((IsAction.of (S.inY R N k.hom)).exact H 1).hom Z := (IsAction.keeps _).2 fun _ _ _ m => fits.lattice _ (fn_mem m)
  have commutes (i j) := IsAction.commutes ((IsAction.of (S.inY R N k.hom)).exact H 1) ((IsAction.of _).exact H 1) fun _ _ _ => β.unit_smul k i j _
  have has := (Has.corner (n := β.n) (η := η / (β.n + 1)) (x := a / (β.n + 1)) (by simpa (disch := positivity) only [mul_div_cancel₀] using fits.has.mono top le_rfl) keep
    (acts_of_plain plain _) (β.units.map (Module.toModuleEnd R N)) commutes units).copies (δ := Test.cut d (next d (next d C)) * f) (keep.map (commutes 0 0)) (acts_of_plain plain _)
    (acts_of_plain plain ((IsAction.of (Q.onY h free k)).exact H 1)) (fun l => IsAction.commutes _ _ fun _ _ _ => β.into_smul Q h free k l _)
    (by grw [← error, ← le, Basis.size]; exact le_of_eq (by ring)) fun n _ => le_add_right (le_trans (by
      grw [Rk.bot_left, tsub_zero, ← gauge_corner (Z' := ⊥) (β.units.map (Module.toModuleEnd R N)) (units (n • 𝐡)) (by simp), ← mul_assoc, β.coe_size,
        ENNReal.div_mul_cancel (by simp) (by simp), Submodule.map_bot]; rfl) ((β.le_gen Q flat (full (n • 𝐡)) ⊥).trans ((𝔤).anti_right bot_le)))
  have last := (test _ (fun n o => upper n o (l n (by lia))) (has.mono le_rfl (by rw [many_def]; push_cast; exact le_of_eq (by ring)))).map (φ := Submodule.subtype _)
    (IsAction.commutes _ ((Q.isAction_left j h.bot).exact H θ) fun _ _ m => LinearMap.ext fun ⟨_, v, _, e⟩ =>
      (Q.onStep_mk h (j.x_mem (θ.2 m)) e).symm.trans ((keeps (θ.2 m) v).symm.trans (congrArg _ e))) (acts_of_plain plain _) (by rw [Submodule.ker_subtype, (𝔤).self])
  simp only [Q.map_down (sub _)] at last
  refine (last.congr (δ := f) ?_).mono le_rfl (by rw [add_one_mul]; gcongr; exact mod_cast one)
  have : (r - β.size) * ‖a‖₊ ≤ f := mod_cast ENNReal.mul_le_of_le_div ((tsub_le_iff_left.2 near).trans (min_le_right ..))
  rw [abs_sub_comm, mul_div_assoc', mul_div_right_comm, ← sub_mul, abs_mul]
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, ← (r - β.size).abs_eq, NNReal.coe_sub le] at this
  simpa [Basis.size] using this

end Pairing

end FormsAsCovers.Summit.Diagonal

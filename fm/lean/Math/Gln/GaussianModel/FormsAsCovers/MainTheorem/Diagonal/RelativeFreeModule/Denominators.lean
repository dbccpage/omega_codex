import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LosTheorem

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open MulOpposite (op)
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {D U V : P → ℝ} {ε δ : ℝ} {T : Set Site}

local notation "𝔽" => X.self.Fn

theorem fn_mem_secs_of_near {Q} (q : X.Near D Q) {s : X.self.Ring} (m : ∀ n, s n ∈ (X.self.variety n).𝒜 (Q n)) : X.self.fn s ∈ secs X D := by
  choose z e using fun n => UltraPower.mk_surjective late (s n)
  rw [show X.self.fn s = mk₂ z.uncurry from congrArg _ (funext e).symm, mk_mem_secs_iff_tendsto q.1]
  refine fun _ w => eventually_pair_iff_eventually_eventually.2 ((q.eventually_sections w).mono fun n w => ?_)
  rw [← self_sections] at w
  exact ((X.self.variety n).mk_mem_iff (s := z n) (D := Q n)).1 (mem_of_eq_of_mem (e n) (m n)) w

theorem mem_secs_of_mem_self_secs (c : IsConvex D) {s : 𝔽} : s ∈ X.self.secs D → s ∈ secs X D := by
  rintro ⟨s, m, rfl⟩
  obtain ⟨z, e⟩ := mk₂_surjective (X.self.fn s)
  refine mem_of_eq_of_mem e.symm ((mk_mem_secs' c).2 (Over.nearby_of_fractions c fun U u V v ε p => ?_))
  obtain ⟨t, u, v, pos : 0 < t⟩ := ((Over.eventually_mem_nearby convex_zero X.isConvex_first u).and
    ((Over.eventually_mem_nearby c X.isConvex_first v).and eventually_mem_nhdsWithin)).exists
  have big := X.isBig_first.smul pos
  obtain ⟨⟨Q, q⟩, N, n⟩ := And.intro (X.exists_near c) (X.exists_near big.1)
  obtain ⟨τ, a, b, unit⟩ := Over.exists_terms q n big.3 m
  obtain ⟨⟨x, ex⟩, ⟨y, ey⟩, r, er⟩ := And.intro (mk₂_surjective (X.self.fn τ)) (And.intro (mk₂_surjective (X.self.fn (s * τ))) (mk₂_surjective.exists.1 unit.exists_right_inv))
  rw [zero_add] at u
  filter_upwards [(mk_mem_secs' n.1).1 (ex ▸ fn_mem_secs_of_near n a) u, (mk_mem_secs' (q.add n).1).1 (ey ▸ fn_mem_secs_of_near (q.add n) b) v,
    ((mk₂_eq_iff (a := x * r) (b := 1)).1 (by rw [map_mul, ex, er, map_one])).eventually_le_const p,
    ((mk₂_eq_iff (a := z) (b := y * r)).1 (by rw [map_mul, ey, map_mul, mul_assoc, er, mul_one, e])).eventually_le_const p] with i a b c d
  exact ⟨_, a, _, b, X.self.embed (r i), (congrArg _ (by simp)).trans_le ((X.self.embed.rank_map _).trans_le c),
    .inl ((congrArg _ (by simp)).trans_le ((X.self.embed.rank_map _).trans_le d))⟩

theorem emb_const_mem_secs (c) (z : 0 ≤ D) : emb X.self.C 𝔽 c ∈ secs X D := sections_mono₂ z (mem_secs_of_mem_self_secs convex_zero (Over.emb_const_mem_sections c))

theorem exists_unit_sec {s : 𝔽} (m : s ∈ secs X D) (z : 0 ≤ D) : ∃ u : 𝔽ˣ, u.1 ∈ secs X D ∧ ‖u - s‖ ≤ 1 - ‖s‖ :=
  let ⟨c, l, u, e⟩ := exists_isUnit_add X.self.C s; ⟨u, e ▸ add_mem m (emb_const_mem_secs c z), by simpa [e]⟩

theorem _root_.FormsAsCovers.Summit.Model.Over.IsCleared.exists_unit {N} (h : X.self.IsCleared ε U V N) (u : IsConvex U) (z : 0 ≤ U) (v : IsConvex V) (f : N.Countable) (t : T.Countable) :
    ∃ σ : 𝔽ˣ, σ.1 ∈ secs X U ∧ Lies Tᶜ σ.1 ∧ ∃ w : 𝔽, ‖w‖ ≤ 2 * ε ∧ ∀ a ∈ N, ∃ b ∈ secs X V, w ∣ σ * a - b := by
  obtain ⟨σ, m, off, y, large, small, h⟩ := h.fresh f t
  obtain ⟨c, l, unit⟩ := exists_isUnit_add X.self.C σ
  obtain ⟨γ, fix, lies⟩ := off.exists_copy t (Nominal.lies c)
  obtain ⟨τ, e⟩ : IsUnit (σ + emb _ 𝔽 (γ • c)) := by simpa [fix, map_smul] using unit.map (MulSemiringAction.toRingHom 𝔖 𝔽 γ)
  obtain ⟨w, i, j, sum⟩ := exists_ideal_sup X.self.C y (emb _ 𝔽 (γ • c))
  rw [OpHom.rank_map, rank_smul] at sum
  refine ⟨τ, e ▸ add_mem (mem_secs_of_mem_self_secs u m) (emb_const_mem_secs _ z), e ▸ (lying 𝔽 _).add_mem off ((emb ..).lies_iff.2 lies), w, by linarith, fun a m => ?_⟩
  obtain ⟨b, m, d⟩ := mem_share.1 (h a m)
  exact ⟨b, mem_secs_of_mem_self_secs v m, by rw [e, add_mul, add_sub_right_comm]; exact dvd_add (i d) (j (dvd_mul_right ..))⟩

theorem Seeds.norm_le_of_dvd {F : Type} [OpField F] {a b : F} : a ∣ b → ‖b‖ ≤ ‖a‖ := fun ⟨_, e⟩ => e ▸ rank_mul_le_left ..

variable (X) in
def Seeds.allDegreeSections : Subring 𝔽 where
  carrier := {s | ∃ D, IsConvex D ∧ s ∈ secs X D}
  one_mem' := ⟨0, convex_zero, one_mem_secs_of_nonneg le_rfl⟩
  zero_mem' := ⟨0, convex_zero, zero_mem _⟩
  mul_mem' := fun ⟨_, c, a⟩ ⟨_, e, b⟩ => ⟨_, Divisors.add_mem c e, mul_mem_sections₂ a b⟩
  add_mem' := fun ⟨_, c, a⟩ ⟨_, e, b⟩ => ⟨_, Divisors.sup_mem c e, add_mem (sections_mono₂ le_sup_left a) (sections_mono₂ le_sup_right b)⟩
  neg_mem' := fun ⟨_, c, a⟩ => ⟨_, c, neg_mem a⟩

theorem Seeds.copy_mem_allDegreeSections (γ : 𝔖) {s} (m : s ∈ allDegreeSections X) : γ • s ∈ allDegreeSections X := m.imp fun _ h => ⟨h.1, smul_mem_sections₃ γ h.2⟩

def IsTight (a : 𝔽) : Prop := ∀ ε > 0, ∀ T : Set Site, T.Countable → ∃ σ : 𝔽ˣ, σ.1 ∈ allDegreeSections X ∧ Lies Tᶜ σ.1 ∧ ∃ b ∈ allDegreeSections X, ‖σ * a - b‖ ≤ ε

namespace IsTight

variable {a b : X.self.Fn}

theorem of_mem (m : a ∈ allDegreeSections X) : IsTight a := fun _ p _ _ => ⟨1, one_mem _, (lying 𝔽 _).one_mem, a, m, by simp [p.le]⟩

theorem of_cleared (h : ∀ ε > 0, ∃ D, IsConvex D ∧ 0 ≤ D ∧ X.self.IsCleared ε D D {a}) : IsTight a := fun ε p T t => by
  obtain ⟨D, c, z, h⟩ := h _ (half_pos p)
  obtain ⟨σ, m, off, w, n, h⟩ := h.exists_unit c z c (countable_singleton a) t
  exact ⟨σ, ⟨D, c, m⟩, off, (h a rfl).imp fun b h => ⟨⟨D, c, h.1⟩, by linarith [norm_le_of_dvd h.2]⟩⟩

theorem of_systems {a : X.F} (h : ∀ ε > 0, ∃ D, IsConvex D ∧ X.IsSystem ε D {a}) : IsTight (X.self.embed a) := of_cleared fun ε p =>
  let ⟨_, c, _, h⟩ := h ε p; have big := X.isBig_first.smul p
  ⟨_, Divisors.sup_mem big.1 (Divisors.add_mem c big.1), le_sup_of_le_left big.2, image_singleton ▸ h.weaken le_rfl le_sup_left le_sup_right⟩

theorem copy (h : IsTight a) (γ : 𝔖) : IsTight (γ • a) := fun ε p _ t => let ⟨σ, m, off, b, n, l⟩ := h ε p _ (t.preimage γ.injective)
  ⟨.map (MulDistribMulAction.toMonoidHom _ γ) σ, copy_mem_allDegreeSections γ m, lies_smul_iff.2 off, _, copy_mem_allDegreeSections γ n, by simpa [smul_sub] using (rank_smul γ _).trans_le l⟩

protected theorem move (h : IsTight a) (J) : IsTight (move J a) := let ⟨γ, e⟩ := exists_move_eq J a; e ▸ h.copy γ

theorem common {A : Set 𝔽} (f : A.Finite) (h : ∀ a ∈ A, IsTight a) (p : 0 < ε) (t : T.Countable) :
    ∃ σ : 𝔽ˣ, σ.1 ∈ allDegreeSections X ∧ Lies Tᶜ σ.1 ∧ ∀ a ∈ A, ∃ b ∈ allDegreeSections X, ‖σ * a - b‖ ≤ ε := by
  induction A, f using Finite.induction_on with
  | empty => exact ⟨1, one_mem _, (lying 𝔽 _).one_mem, by simp⟩
  | @insert a A _ _ ih =>
    obtain ⟨σ, m, off, k⟩ := ih (h · <| .inr ·)
    obtain ⟨S, c, lies⟩ := exists_lies σ.1
    obtain ⟨τ, n, fresh, b, i, l⟩ := h a (.inl rfl) ε p _ (t.union c)
    refine ⟨τ * σ, mul_mem n m, (lying 𝔽 _).mul_mem (fresh.mono (by simp)) off, forall_mem_insert.2 ⟨⟨_, mul_mem m i, ?_⟩, fun x j => ?_⟩⟩
    · grw [Units.val_mul, ← (commute_of_lies lies (fresh.mono (by simp))).eq, mul_assoc, ← mul_sub, rank_mul_le_right, l]
    · exact let ⟨c, i, l⟩ := k x j; ⟨_, mul_mem n i, by grw [Units.val_mul, mul_assoc, ← mul_sub, rank_mul_le_right, l]⟩

theorem mul (h : IsTight a) (k : IsTight b) : IsTight (a * b) := fun ε p T t => by
  obtain ⟨σ, m, off, x, i, l⟩ := h _ (half_pos p) T t
  obtain ⟨S, c, lies⟩ := exists_lies (σ * a)
  obtain ⟨τ, n, fresh, y, j, u⟩ := k _ (half_pos p) _ (t.union c)
  exact ⟨τ * σ, mul_mem n m, (lying 𝔽 _).mul_mem (fresh.mono (by simp)) off, _, mul_mem i j, by
    grw [Units.val_mul, mul_assoc, ← mul_assoc σ.1, ← (commute_of_lies lies (fresh.mono (by simp))).left_comm, rank_mul_sub_le, l, u, add_halves]⟩

end IsTight

namespace Fibration.Square.Slight.Exact

variable {B : Fibration X} {S : B.Square} {C : S.Slight} {f g : S.E}

theorem add (h : C.Exact ε {f}) (k : C.Exact δ {g}) : C.Exact (ε + δ) {f + g} :=
  (h.union k).of_span (finite_singleton _) (singleton_subset_iff.2 (add_mem (subset_span (.inl rfl)) (subset_span (.inr rfl))))

theorem sum {s : Finset ι} {f : ι → S.E} (h : ∀ i ∈ s, C.Exact ε {f i}) : C.Exact (s.card * ε) {∑ i ∈ s, f i} := by
  simpa using (biUnion s h).of_span (finite_singleton _) (singleton_subset_iff.2 (Submodule.sum_mem _ fun i m => subset_span (mem_iUnion₂.2 ⟨i, m, rfl⟩)))

theorem congr [Fintype ι] {f g : ι → S.E} (h : C.Exact ε (range f)) (k : ∀ i, C.Exact δ {f i - g i}) : C.Exact (ε + Fintype.card ι * δ) (range g) := by
  simpa using (h.union (biUnion .univ fun i _ => k i)).of_span (finite_range g) (range_subset_iff.2 fun i => sub_sub_cancel (f i) (g i) ▸
    sub_mem (subset_span (.inl ⟨i, rfl⟩)) (subset_span (.inr (mem_iUnion₂.2 ⟨i, by simp, rfl⟩))))

variable (C) in
theorem near {a a' b b' : 𝔽} (h : ‖a - a'‖ ≤ ε) (k : ‖b - b'‖ ≤ δ) : C.Exact (ε + δ) {twice S.x a * twice S.y b - twice S.x a' * twice S.y b'} := by
  obtain ⟨z, rfl⟩ := mk₂_surjective a'
  convert (((left C (finite_singleton (a - mk₂ z)) fun _ e => e.symm.dvd).of_span (finite_singleton _) (singleton_subset_iff.2
    (Submodule.smul_mem _ (op b) (subset_span ⟨_, rfl, rfl⟩)))).add (right C (.x z) (b - b'))).mono (add_le_add h k)
  change _ = _ * twice S.y b + _
  simp [← twice_mk, sub_mul, mul_sub]

end Fibration.Square.Slight.Exact

end FormsAsCovers.Summit.Diagonal

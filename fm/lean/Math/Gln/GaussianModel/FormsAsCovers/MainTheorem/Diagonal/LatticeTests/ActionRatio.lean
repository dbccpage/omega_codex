import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.WideRingLatticeAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Finset Model.Over
open Matrix (single)
open scoped ENNReal NNReal

variable {R V P : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] [Divisors P] {d C n : ℕ} {X : Model P d} {H : (convex P).Convex} {M N : Deg H → Submodule R V}
  {m η : ℝ≥0} {δ : ℝ} {F₀ : Subring X.F} (𝕋 : Torus X F₀) {x : X.self.Fn → Module.End R V} {y : X.self.Fn →+* Module.End R V} {ω : Submodule R V → ℝ≥0∞}

local notation "𝔤" => ParametrisedFamilies.gauge R
local notation "𝐡" => Tests.Space.polar H

theorem gauge_single (E : Matrix (Fin n) (Fin n) ℚ →+* Module.End R V) {A B : Submodule R V} (a : ∀ i j, ∀ v ∈ A, E (single i j 1) v ∈ A)
    (b : ∀ i j, B ≤ B.comap (E (single i j 1))) (i) : n * 𝔤 (A.map (E (single i i 1))) B ≤ 𝔤 A B := by
  refine le_trans (b := 𝔤 (.pi .univ fun _ : Fin n => A.map (E (single i i 1))) (.pi .univ fun _ => B)) (by simp) (((𝔤).mono (fun v m => ?_)
    (by rintro _ ⟨v, m, rfl⟩ j -; exact b i j m)).trans ((𝔤).map_le (.pi fun j => E (single i j 1)) A B))
  choose u m e using fun j => m j trivial
  refine ⟨_, Submodule.sum_mem (t := univ) _ fun j _ => a j i _ (m j), funext fun j => ?_⟩
  rw [LinearMap.pi_apply, map_sum, Fintype.sum_eq_single j fun k n => by simp [← Module.End.mul_apply, ← map_mul, n.symm]]
  simp [← Module.End.mul_apply, ← map_mul, e]

namespace Torus

abbrev fn (w : 𝕋.W) : X.self.Fn := X.self.embed (𝕋.x w)

theorem fn_add (v w) : 𝕋.fn (v + w) = 𝕋.fn v * 𝕋.fn w := by rw [fn, AddChar.map_add_eq_mul, map_mul]

theorem fn_zero : 𝕋.fn 0 = 1 := by rw [fn, AddChar.map_zero_eq_one, map_one]

theorem fn_neg (w) : 𝕋.fn (-w) * 𝕋.fn w = 1 := by rw [← fn_add, neg_add_cancel, fn_zero]

theorem exists_units (w) {U} (big : X.IsBig U) {ε : ℝ} (pos : 0 < ε) :
    ∃ f ∈ F₀, ∃ τ ∈ secs X U, ∃ β ∈ secs X U, IsUnit τ ∧ IsUnit β ∧ ‖X.self.embed f * τ - 𝕋.fn w * β‖ ≤ ε := by
  have key : ∀ s ∈ X.self.secs U, ∃ e, s + e ∈ secs X U ∧ IsUnit (s + e) ∧ ‖e‖ ≤ 1 - ‖s‖ := by
    rintro _ ⟨s, m, rfl⟩
    obtain ⟨z, n, c, l, u⟩ := exists_completion big.convex m
    refine ⟨X.self.fn (z * X.self.const c), map_add X.self.fn .. ▸ fn_mem (add_mem m (add_zero U ▸ X.self.all.mul n (X.self.const_mem_sec c))), map_add X.self.fn .. ▸ u.map _, ?_⟩
    grw [map_mul, OpField.rank_mul_le_right, fn_const, norm_op]; exact l
  obtain ⟨f, m, τ, t, β, b, l, e⟩ := 𝕋.unit w big (div_pos pos four_pos)
  obtain ⟨⟨p, t, u, a⟩, q, b, v, c⟩ := And.intro (key τ t) (key β b)
  refine ⟨f, m, _, t, _, b, u, v, ?_⟩
  have := OpField.rank_mul_le_right (𝕋.fn (-w)) (𝕋.fn w * β)
  rw [← mul_assoc, fn_neg, one_mul] at this
  grw [mul_add, mul_add, add_sub_add_comm, norm_add_le, e, norm_sub_le, OpField.rank_mul_le_right _ p, OpField.rank_mul_le_right _ q]
  linarith [norm_le_insert (X.self.embed f * τ) (𝕋.fn w * β), OpField.rank_mul_le_right (X.self.embed f) τ]

variable (x y) in
def ratio (w : 𝕋.W) : Module.End R V := y (𝕋.fn (-w)) * x (𝕋.fn w)

end Torus

theorem const_mem (c) : X.self.embed (emb X.k X.F c) ∈ secs X 0 := by
  convert fn_mem (X.self.const_mem_sec fun _ => .diag late c) using 1
  exact ((fn_const ..).trans ((UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => UltraPower.map_mk ..)))).symm

namespace ActionPair

variable (h : ActionPair m x y ω)

theorem right_mem (s) : y s ∈ joint x y := le_sup_right (a := Subring.closure _) (y.mem_range_self s)

theorem left_mem {D s} (m : s ∈ secs X D) : x s ∈ joint x y := le_sup_left (b := y.range) (Subring.subset_closure ⟨s, Set.mem_iUnion_of_mem D m, rfl⟩)

include h

theorem bot : ω ⊥ = 0 := by simpa using h.share 0

theorem add_le (f g : Module.End R V) : ω (f + g).range ≤ ω f.range + ω g.range := (h.mono (f.range_add_le g)).trans (h.sup ..)

theorem sup_le {ι : Type} (s : Finset ι) (U) : ω (s.sup U) ≤ ∑ i ∈ s, ω (U i) := apply_sup_le_sum h.bot (h.sup ..) s

theorem mul_le {g} (m : g ∈ joint x y) (f k : Module.End R V) : ω (g * f * k).range ≤ ω f.range :=
  (h.mono ((LinearMap.range_comp_le_range k (g * f)).trans_eq (LinearMap.range_comp f g))).trans (h.map _ g m)

theorem commute_fn (w s) : Commute (x (𝕋.fn w)) (y s) := h.commute s (𝕋.mem w).choose_spec (Subring.mem_center_iff.2 fun s => (𝕋.central w s).symm)

theorem commute_ratio (w s) : Commute (𝕋.ratio x y w) (y s) := ((𝕋.central _ s).map y).mul_left (h.commute_fn ..)

theorem ratio_add (v w) : 𝕋.ratio x y (v + w) = 𝕋.ratio x y v * 𝕋.ratio x y w := by
  rw [Torus.ratio, neg_add, 𝕋.fn_add, 𝕋.fn_add, map_mul, h.1.mul (𝕋.mem v).choose_spec (𝕋.mem w).choose_spec]; exact (h.commute_fn ..).symm.mul_mul_mul_comm ..

theorem ratio_zero : 𝕋.ratio x y 0 = 1 := by rw [Torus.ratio, neg_zero, 𝕋.fn_zero, h.1.one, map_one, mul_one]

theorem exists_ratio (big : X.IsBig H) (pos : 0 < δ) (hM : IsLattice x M) (hN : IsLattice y N) (k : Matches C δ η y M N) (fin : 𝔤 (N 0) ⊥ ≠ ∞)
    (meets : ∀ U, ω U ≤ 1 → 𝔤 (N 0 ⊓ U) ⊥ ≤ η) (w f) {τ β} (t : τ ∈ secs X (δ • H.1)) (b : β ∈ secs X (δ • H.1)) (u : IsUnit τ) (v : IsUnit β) :
    ∃ U, ω U ≤ ω (y f * x τ - x (𝕋.fn w * β)).range + m * ‖f * τ - 𝕋.fn w * β‖ₑ ∧ 𝔤 ((N 0).map (𝕋.ratio x y w)) (M 0 ⊔ U) ≤ 11 * η := by
  have deg {s} (m : s ∈ secs X (δ • H.1)) : s ∈ secs X ↑(δ • 𝐡 - 0) := (sub_zero (δ • 𝐡)).symm ▸ m
  have up : M 0 ≤ M (δ • 𝐡) := fun v m => by simpa [h.1.one] using hM 1 (deg (one_mem_secs_of_nonneg (big.smul pos).nonneg)) v m
  have left {s} (m : s ∈ secs X (δ • H.1)) : 𝔤 ((N 0).map (x s)) (N 0) ≤ 3 * η := ENNReal.le_of_add_le_add_right fin <| by
    grw [(𝔤).triangle _ ((M 0).map (x s)) (N 0), (𝔤).map_le, k.first, Submodule.map_le_iff_le_comap.2 (hM s (deg m)), add_assoc, (𝔤).swap bot_le bot_le, k.size, ← up, k.first]
    exact le_of_eq (by ring)
  have right {s} (m : s ∈ secs X (δ • H.1)) : 𝔤 ((N 0).map (y s)) (N 0) ≤ η := by
    grw [Submodule.map_le_iff_le_comap.2 (hN s (deg m))]; simpa only [zero_smul, zero_add] using k.margin 0 zero_le
  have back (g : Module.End R V) (z : ω g.ker ≤ ω ⊥) : 𝔤 (N 0) ((N 0).map g) ≤ 𝔤 ((N 0).map g) (N 0) + η :=
    ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin (le_self_add.trans_eq ((𝔤).map_add_ker g _))) <| by
      grw [(𝔤).swap bot_le bot_le, ← (𝔤).map_add_ker g (N 0), meets _ (z.trans (h.bot.trans_le zero_le))]; exact le_of_eq (by ring)
  obtain ⟨U, eq⟩ : ∃ U, ((y f * x τ - x (𝕋.fn w * β)).range ⊔ (y (f * τ - 𝕋.fn w * β)).range).map (y (𝕋.fn (-w))) = U := ⟨_, rfl⟩
  refine ⟨U, by grw [← eq, h.map _ _ (right_mem _), h.sup, h.share], ?_⟩
  have one : (U.mkQ ∘ₗ 𝕋.ratio x y w) ∘ₗ x β = (U.mkQ ∘ₗ y (𝕋.fn (-w)) ∘ₗ y f) ∘ₗ x τ := LinearMap.ext fun v => ((Submodule.Quotient.eq U).2
    (eq.le ⟨_, Submodule.mem_sup_left ⟨v, rfl⟩, by rw [h.1.mul (𝕋.mem w).choose_spec b]; exact map_sub ..⟩)).symm
  have two : (U.mkQ ∘ₗ y (𝕋.fn (-w)) ∘ₗ y f) ∘ₗ y τ = U.mkQ ∘ₗ y β := LinearMap.ext fun v => (Submodule.Quotient.eq U).2 (eq.le ⟨_, Submodule.mem_sup_right ⟨v, rfl⟩, by
    rw [← Module.End.mul_apply, ← map_mul, mul_sub, ← mul_assoc _ _ β, 𝕋.fn_neg, one_mul, map_sub, map_mul, map_mul]; rfl⟩)
  have step (q : V →ₗ[R] V ⧸ U) (A B Z) : 𝔤 (.map q A) Z ≤ 𝔤 A B + 𝔤 (B.map q) Z := by grw [← (𝔤).map_le q, ← (𝔤).triangle]
  rw [← U.ker_mkQ, ← (𝔤).map_map]
  grw [step _ ((N 0).map _) (((N 0).map (x β)).map (𝕋.ratio x y w)), (𝔤).map_le (𝕋.ratio x y w), ← Submodule.map_comp, ← Submodule.map_comp, one, Submodule.map_comp (x τ),
    step _ ((N 0).map _) (N 0), step _ (N 0) ((N 0).map (y τ)), ← Submodule.map_comp, two, Submodule.map_comp, (𝔤).map_le U.mkQ, (𝔤).triangle _ (N 0) (M 0), k.first,
    back (x β) (h.unit ⊥ b v), back (y τ) (congrArg ω (LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 (u.map y)).1)).le, left t, left b, right t, right b]
  exact le_of_eq (by ring)

theorem exists_diagonal (e : Matrix (Fin n) (Fin n) ℚ →+* X.self.Fn) (ψ : Fin n → 𝕋.W) : ∃ u : (Module.End R V)ˣ, u.1 ∈ joint x y ∧ ↑u⁻¹ ∈ joint x y ∧
    (∀ i j, u * y (e (single i j 1)) = 𝕋.ratio x y (ψ i) * y (e (single i j 1))) ∧ ∀ i j, ↑u⁻¹ * y (e (single i j 1)) = 𝕋.ratio x y (-ψ i) * y (e (single i j 1)) := by
  let u (ψ : Fin n → 𝕋.W) := ∑ i, 𝕋.ratio x y (ψ i) * y (e (single i i 1))
  have on ψ i j : u ψ * y (e (single i j 1)) = 𝕋.ratio x y (ψ i) * y (e (single i j 1)) := by
    simp only [u, sum_mul, mul_assoc, ← map_mul]
    rw [Fintype.sum_eq_single i fun k n => by simp [n], Matrix.single_mul_single_same, one_mul]
  have inv ψ : u ψ * u (-ψ) = 1 := (mul_sum ..).trans <| by
    simp only [(h.commute_ratio 𝕋 ((-ψ) _) _).eq, ← mul_assoc, on]
    simp only [(h.commute_ratio 𝕋 _ _).eq, mul_assoc, ← h.ratio_add, Pi.neg_apply, add_neg_cancel, h.ratio_zero, mul_one, ← map_sum, Matrix.sum_single_one, map_one]
  have mem ψ : u ψ ∈ joint x y := sum_mem fun _ _ => mul_mem (mul_mem (right_mem _) (left_mem (𝕋.mem _).choose_spec)) (right_mem _)
  exact ⟨⟨_, _, inv ψ, by simpa using inv (-ψ)⟩, mem _, mem _, on _, on _⟩

theorem exists_first [NeZero n] (e : Matrix (Fin n) (Fin n) ℚ →+* X.self.Fn) {ψ : Fin n → 𝕋.W} {u} (on : ∀ i, u * y (e (single i i 1)) = 𝕋.ratio x y (ψ i) * y (e (single i i 1)))
    {A B : Submodule R V} (a : ∀ c, ∀ v ∈ A, y (e c) v ∈ A) (b : ∀ c, ∀ v ∈ B, y (e c) v ∈ B) {ζ η} (l : ∀ i, ∃ U, ω U ≤ ζ ∧ 𝔤 (A.map (𝕋.ratio x y (ψ i))) (B ⊔ U) ≤ η) :
    ∃ Z, ω Z ≤ n ^ 3 * ζ ∧ 𝔤 (A.map u) (B ⊔ Z) ≤ η := by
  choose U small l using l
  let F (p : Fin n × Fin n × Fin n) := (U p.1).map (y (e (single p.2.1 p.2.2 1)))
  have mem p : F p ≤ univ.sup F := le_sup (mem_univ p)
  have sum v : ∑ i, y (e (single i i 1)) v = v := by rw [← LinearMap.sum_apply, ← map_sum, ← map_sum, Matrix.sum_single_one, map_one, map_one]; rfl
  refine ⟨univ.sup F, (h.sup_le ..).trans ((sum_le_card_nsmul _ _ _ fun p _ => (h.map _ _ (right_mem _)).trans (small _)).trans (by simp [pow_three])), ?_⟩
  have split : A.map u ≤ ⨆ i, (A.map (𝕋.ratio x y (ψ i))).map (y (e (single i i 1))) := Submodule.map_le_iff_le_comap.2 fun v m => sum v ▸ sum_mem fun i _ =>
    Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i ⟨_, ⟨v, m, rfl⟩, congr($((on i).trans (h.commute_ratio ..)) v).symm⟩)
  refine (ENNReal.mul_le_mul_iff_right (a := n) (by simp [NeZero.ne]) (by simp)).1 ?_
  grw [split, (𝔤).iSup_le_sum, mul_sum]
  refine (sum_le_card_nsmul _ _ η fun i _ => (gauge_single (y.comp e) (by rintro _ _ _ ⟨v, m, rfl⟩; exact ⟨_, a _ v m, congr($((h.commute_ratio 𝕋 _ _).eq) v)⟩)
    (fun j k => _root_.sup_le (fun v m => Submodule.mem_sup_left (b _ v m)) (Finset.sup_le fun p _ => Submodule.map_le_iff_le_comap.2 fun v m => ?_)) i).trans
    (((𝔤).anti_right (sup_le_sup_left (fun v m => sum v ▸ sum_mem fun j _ => mem (i, j, j) ⟨v, m, rfl⟩) _)).trans (l i))).trans (by simp)
  refine Submodule.mem_sup_right (show (y (e _) * y (e _)) v ∈ _ from ?_)
  rw [← map_mul, ← map_mul]
  obtain rfl | ne := eq_or_ne k p.2.1
  exacts [mem (p.1, j, p.2.2) ⟨v, m, by simp⟩, by simp [ne]]

end ActionPair

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

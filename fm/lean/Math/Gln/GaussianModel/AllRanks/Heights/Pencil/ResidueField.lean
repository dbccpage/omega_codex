import Gln.GaussianModel.AllRanks.Heights.Pencil.Operations
import Gln.GaussianModel.AllRanks.Heights.Pencil.DiscreteCurve
import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.Main

noncomputable section
namespace Grand.Residue
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} (𝕜 : Residue W p)

def integers : AddSubgroup Qbar := (IsUltrametricDist.closedBall_openAddSubgroup _ one_pos).toAddSubgroup.comap 𝕜.num.toAddMonoidHom

def prime : AddSubgroup 𝕜.integers := (IsUltrametricDist.ball_openAddSubgroup _ one_pos).toAddSubgroup.comap (𝕜.num.toAddMonoidHom.comp 𝕜.integers.subtype)

theorem mem_integers {c} : c ∈ 𝕜.integers ↔ ‖𝕜.num c‖ ≤ 1 := mem_closedBall_zero_iff

theorem mem_prime {c} : c ∈ 𝕜.prime ↔ ‖𝕜.num c‖ < 1 := mem_ball_zero_iff

theorem norm_num_int (n : ℤ) : ‖𝕜.num n‖ = ‖(n : ℚ_[p])‖ := by rw [← PadicAlgCl.norm_extends]; simp

theorem norm_num_nat_le (n : ℕ) : ‖𝕜.num n‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one _ n

theorem norm_num_sub_lt {m n : ℕ} : ‖𝕜.num (m - n)‖ < 1 ↔ (n : ZMod p) = m := by
  rw [show (m - n : Qbar) = (m - n : ℤ) by simp, norm_num_int, Padic.norm_intCast_lt_one_iff, ← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp

instance : Infinite (𝕜.integers ⧸ 𝕜.prime) := .of_not_fintype fun _ => by
  let f : Polynomial Qbar := ∏ c : 𝕜.integers ⧸ 𝕜.prime, (.X - .C c.out.1)
  obtain ⟨x, e⟩ := IsAlgClosed.eval_surjective (p := f) (by simp [f]) 1
  have e : ∏ c : 𝕜.integers ⧸ 𝕜.prime, ‖𝕜.num (x - c.out)‖ = 1 := by simpa [f, Polynomial.eval_prod] using congrArg (‖𝕜.num ·‖) e
  by_cases m : x ∈ 𝕜.integers
  · classical
    have near := 𝕜.mem_prime.1 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk (s := 𝕜.prime) ⟨x, m⟩)).symm)
    rw [← mul_prod_erase _ _ (mem_univ (QuotientAddGroup.mk ⟨x, m⟩))] at e
    exact ((mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) fun (c : _ ⧸ 𝕜.prime) _ => 𝕜.mem_integers.1 (sub_mem m c.out.2))).trans_lt
      near).ne e
  · exact (prod_induction_nonempty _ (1 < ·) (fun _ _ a => one_lt_mul_of_le_of_lt a.le) univ_nonempty fun (c : _ ⧸ 𝕜.prime) _ => not_le.1 fun l =>
      m (sub_add_cancel x c.out.1 ▸ add_mem (𝕜.mem_integers.2 l) c.out.2)).ne' e

instance : Countable (𝕜.integers ⧸ 𝕜.prime) := QuotientAddGroup.mk_surjective.countable

def points : 𝕜.ordinary.Sites (𝕜.integers ⧸ 𝕜.prime) where
  dom := 𝕜.integers
  res := QuotientAddGroup.mk' _
  surjective := QuotientAddGroup.mk'_surjective _
  powers c := powers_of_norm (𝕜.mem_integers.1 c.2)
  distinct c n := powers_of_norm (by simpa using inv_le_one_of_one_le₀ (a := ‖𝕜.num c‖) (by simpa [mem_prime] using n))
  kills F c _ e p q := 𝕜.kills F (null_pow_len (by simpa [mem_prime] using e) p q)

theorem res_eq_iff {c d : 𝕜.points.dom} : 𝕜.points.res c = 𝕜.points.res d ↔ ‖𝕜.num (c - d)‖ < 1 := (QuotientAddGroup.eq_iff_sub_mem (N := 𝕜.prime)).trans 𝕜.mem_prime

theorem exists_line : ∃ Λ : Pencil.Line 𝕜.k (ZMod p), ∀ {Q : Width (deepScale τ p)} [Q.Linear] (F : 𝕜.ordinary.Frame Q), 0 < Q.scale → ∀ κ ≥ 0,
    ∃ Y, Λ.Member F.sites (Q.scale * κ) (2 / Q.scale) (fun c => F.kernel Unit 1 c.val κ) Y := by
  obtain ⟨Λ, h⟩ := Pencil.exists_line_of_curve 𝕜.points.line Curve.IsAdditive.bound_eq
  let i (c : ZMod p) : 𝕜.points.dom := ⟨c.val, 𝕜.mem_integers.2 (𝕜.norm_num_nat_le _)⟩
  let e : ZMod p ↪ _ := ⟨fun c => 𝕜.points.res (i c), fun c d e => by
    simpa using (𝕜.norm_num_sub_lt (m := d.val) (n := c.val)).1 ((𝕜.res_eq_iff (c := i d) (d := i c)).1 e.symm)⟩
  refine ⟨Λ.restrict e, fun {Q _} F pos κ z => (h _ (𝕜.points.frame_mem F pos) (by simpa using pos.le) (Q.scale * κ) (by positivity)).imp fun Y m => ?_⟩
  have k (c) : (𝕜.points.frame F pos).K (pointDiv (e c) (Q.scale * κ)) = F.kernel Unit 1 c.val κ :=
    (𝕜.points.frame_K_point F pos (i c) _).trans (by rw [mul_div_cancel_left₀ _ pos.ne'])
  simpa only [k] using (m.restrict e).mono (by simp) (le_of_eq (by simp; field_simp)) (by simp [div_eq_mul_inv])

def line : Pencil.Line 𝕜.k (ZMod p) := 𝕜.exists_line.choose

variable {Q : Width (deepScale τ p)} [Q.Linear] (F : 𝕜.ordinary.Frame Q) (pos : 0 < Q.scale) {κ : ℝ}

theorem rk_model_nat {α : Type} (w) (S : Finset α) (s : α → ℕ) (ψ) : rk (F.model w S (s ·) ψ) = max (min w 1 - ∑ t ∈ S, max (ψ t) 0) 0 :=
  F.rk_model_eq (by simp) w ψ

include pos

theorem exists_member (w) (z : 0 ≤ κ) : ∃ Y, 𝕜.line.Member F.sites (Q.scale * κ) (2 / Q.scale) (fun c => F.kernel Unit w c.val κ) Y := by
  obtain ⟨Y, m⟩ : ∃ Y, 𝕜.line.Member _ _ _ _ Y := 𝕜.exists_line.choose_spec F pos κ z
  have o : On F.sites (F.polys Unit w) := by simpa using F.on_model (w := w) (S := (∅ : Finset Unit)) (s := 0) (ψ := 0) (by simp)
  simp only [F.kernel_eq_model (.nat _)] at m ⊢
  have := (Pencil.Line.Member.const o).inf m fun c => by
    rw [← F.model_eq_inf, ← F.model_zero (S := (∅ : Finset ℕ)) (s := fun n => n)]
    simp only [rk_model_nat, 𝕜.rk_model_nat F w ∅ fun n => n, sum_singleton, sum_empty, Nat.card_unique]; grind
  exact ⟨_, by simpa only [← F.model_eq_inf, zero_add] using this⟩

theorem exists_member_affine (a b : ZMod p) (z : 0 ≤ κ) :
    ∃ Y, 𝕜.line.Member F.sites (Q.scale * κ) (2 / Q.scale) (fun c => F.kernel Unit 1 (a + c * b).val κ) Y := by
  obtain ⟨Y, m⟩ := 𝕜.exists_member F pos 1 z
  simp only [F.kernel_eq_model (.nat _)] at m ⊢
  obtain rfl | n := eq_or_ne b 0
  · simp only [mul_zero]; exact ⟨_, (Pencil.Line.Member.const (F.on_model fun _ _ => .nat _)).mono le_rfl (by positivity) (by positivity)⟩
  have u : Distinct (Moderate τ 𝕜.num) (b⁻¹.val : ℕ) (0 : ℕ) := distinct_of_norm <| le_antisymm
    (by simpa only [Nat.cast_zero, sub_zero] using 𝕜.norm_num_nat_le _) (not_lt.1 fun l => n (by simpa using (𝕜.norm_num_sub_lt.1 l).symm))
  rw [Distinct, Nat.cast_zero, sub_zero] at u
  have o : (On F.sites).HasMap (F.affine Unit b⁻¹.val (-a / b).val) := by
    rw [Acts.affine, F.oper_eq_act]; exact F.on_act ((IsOper.affine (.nat _) (.nat _)).entries Width.Linear.short)
  refine ⟨_, by
    convert m.image o (F.bijective_affine u.1 (.nat _) u.2 (.nat _)).1 using 2 with c
    rw [← F.image_affine_model (c := (-a / b).val) (fun _ _ => .nat (a + c * b).val) u.1 (.nat _) u.2 (.nat _)]
    refine congrArg _ (𝕜.motion F pos fun _ _ => ⟨𝕜.norm_num_nat_le _, ?_⟩)
    rw [← Nat.cast_mul, ← Nat.cast_add, norm_num_sub_lt]; simp; field_simp; ring⟩

theorem exists_member_model {α P : Type} (w) (S : Finset α) (a b : α → ZMod p) (ψ : α → ℝ) (e : P ↪ ZMod p) (i : ∀ c, Set.InjOn (fun t => a t + e c * b t) S) :
    ∃ Y, (𝕜.line.restrict e).Member F.sites (Q.scale * ∑ t ∈ S, max (ψ t) 0) (2 * #S / Q.scale) (fun c => F.model w S (fun t => (a t + e c * b t).val) ψ) Y := by
  classical
  induction S using Finset.induction with
  | empty =>
    simpa [F.model_of_nonpos] using Exists.intro (p := (𝕜.line.restrict e).Member _ _ _ _) _
      (.const (F.on_model (w := w) (S := (∅ : Finset α)) (s := 0) (ψ := 0) (by simp)))
  | insert t S n ih =>
    have j (c) := (i c).mono (subset_insert t S)
    obtain ⟨Y, m⟩ := ih j
    obtain ⟨Y', m'⟩ := 𝕜.exists_member_affine F pos (a t) (b t) (le_max_right (ψ t) 0)
    have inf {S : Finset α} {c} (i : Set.InjOn (fun t => a t + c * b t) S) := F.model_eq_finsetInf (w := w) (S := S) (ψ := ψ) (fun t _ => .nat (a t + c * b t).val)
      fun t m u k n => distinct_of_norm <| le_antisymm (𝕜.mem_integers.1 (sub_mem (𝕜.mem_integers.2 (𝕜.norm_num_nat_le _)) (𝕜.mem_integers.2 (𝕜.norm_num_nat_le _))))
        (not_lt.1 fun l => n (i m k (by simpa using (𝕜.norm_num_sub_lt.1 l).symm)))
    have k (c) : F.kernel Unit 1 (a t + e c * b t).val (max (ψ t) 0) ⊓ F.model w S (fun t => (a t + e c * b t).val) ψ =
        F.model w (insert t S) (fun t => (a t + e c * b t).val) ψ := by
      rw [inf (i c), inf (j c), inf_insert, inf_left_comm]; simp only [Acts.kernel, Acts.jet, Width.len_max]
    have := (m'.restrict e).inf m fun c => by
      rw [k, F.kernel_eq_model (.nat _)]
      simp only [rk_model_nat, sum_insert n, sum_singleton, Nat.card_unique]
      gcongr max ?_ _
      grw [← le_max_left (_ - _), ← le_max_left (_ - _), min_self, max_assoc, max_self, Nat.cast_one]; linarith
    simp only [k] at this
    exact ⟨_, this.mono le_rfl (by rw [sum_insert n, mul_add]) (le_of_eq (by simp [n]; ring))⟩

omit pos in
theorem card_solCount_le {σ A α : Type} [Fintype σ] [Countable A] {Q : σ → Width (deepScale τ p)} [∀ s, (Q s).Linear] (F : ∀ s, 𝕜.ordinary.Frame (Q s))
    (pos : ∀ s, 0 < (Q s).scale) (f : σ → A) (C : 𝕜.k.Sub σ) (w : σ → ℝ) (S : Finset α) (a b : α → ZMod p) (ψ : σ → α → ℝ) {ε D h : ℝ} (e : 0 < ε)
    (d : ∀ s, (Q s).scale * ∑ t ∈ S, max (ψ s t) 0 ≤ D) (t : ∀ s, 2 * #S / (Q s).scale ≤ h) (i : Set.InjOn a S) {s : Finset (ZMod p)}
    (l : ∀ c ∈ s, solCount f C (fun s => (F s).model (w s) S (fun t => (a t).val) (ψ s)) + ε ≤
      solCount f C fun s => (F s).model (w s) S (fun t => (a t + c * b t).val) (ψ s)) : (#s - #S ^ 2) * ε ^ 2 ≤ 4 * D * h * weightOf C ^ 2 := by
  classical
  let G (c : ZMod p) := Set.InjOn (fun t => a t + c * b t) S
  refine le_trans ?_ <| (𝕜.line.restrict (.subtype G)).card_solCount_le f C (s := s.subtype G) (Set.countable_iUnion fun s => (F s).finite.countable)
    (fun s => (𝕜.exists_member_model (F s) (pos s) (w s) S a b (ψ s) (.subtype G) (·.2)).imp fun _ m =>
      m.mono (Set.subset_iUnion (fun s => (F s).sites) s) (d s) (t s)) e fun c m => ⟨⟨0, by simpa [G]⟩, by simpa using l c (mem_subtype.1 m)⟩
  have : s ⊆ s.filter G ∪ image₂ (fun t u => (a t - a u) / (b u - b t)) S S := fun c m => mem_union.2 <| or_iff_not_imp_right.2 fun n =>
    mem_filter.2 ⟨m, fun t m u k e => i m k <| by_contra fun z => n (mem_image₂.2 ⟨t, m, u, k, by grind⟩)⟩
  gcongr
  grw [card_le_card this, card_union_le, card_image₂_le]; simp [sq]

end Grand.Residue

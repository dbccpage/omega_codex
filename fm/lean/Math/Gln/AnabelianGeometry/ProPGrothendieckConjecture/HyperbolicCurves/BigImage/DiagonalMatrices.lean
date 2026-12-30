import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Matrix
section
variable {K G : Type} [Field K] [Group G] {r : ℕ} {ρ : G →* Matrix (Fin r) (Fin r) K} {S : Set (Matrix (Fin r) (Fin r) K)} (hS : ∀ a ∈ S, ∀ g, ρ g * a * ρ g⁻¹ ∈ S)
theorem conj_mul_rep_eq (g : G) (a) : ρ g * a * ρ g⁻¹ * ρ g = ρ g * a := by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
include hS
theorem b2_row {H : Set G} (h : Submodule.span K (ρ '' H) = ⊤) (i) (o : ∀ a ∈ S, a * a = 0 ∧ ∀ j, i ≠ j → a i j = 0) : ∀ a ∈ S, a = 0 := fun a m => by
  have z : ∀ a ∈ S, ∀ j, a i j = 0 := fun a m j => by
    obtain rfl | n := eq_or_ne i j
    · have := congrFun₂ (o a m).1 i i
      rw [mul_apply, Finset.sum_eq_single i (fun j _ n => by rw [(o a m).2 j n.symm, zero_mul]) (by simp)] at this
      exact mul_self_eq_zero.1 this
    · exact (o a m).2 j n
  have : ∀ x ∈ Submodule.span K (ρ '' H), ∀ j, (x * a) i j = 0 := fun x k j => by
    induction k using Submodule.span_induction with
    | mem x k =>
      obtain ⟨g, -, rfl⟩ := k
      rw [← conj_mul_rep_eq, mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [z _ (hS a m g), zero_mul]
    | zero => simp
    | add x y _ _ b c => simp [add_mul, b, c]
    | smul c x _ b => simp [b]
  ext k j
  simpa using this (single i k 1) (h.ge trivial) j
theorem scalar_of_diagonal_of_span_powers_eq_top {m : ℕ} (hm : ∀ (f : G →* Equiv.Perm (Fin r)) g, f g ^ m = 1) (h : Submodule.span K (ρ '' Subgroup.closure (Set.range fun g : G => g ^ m)) = ⊤)
    (o : ∀ a ∈ S, ∀ i j, i ≠ j → a i j = 0) : ∀ a ∈ S, ∃ c : K, a = c • 1 := fun a k => by
  let : MulAction G (S → K) := { smul := fun g χ a => χ ⟨_, hS _ a.2 g⁻¹⟩, one_smul := fun χ => funext fun a => congrArg χ (Subtype.ext (by simp))
                                 mul_smul := fun g t χ => funext fun a => congrArg χ (Subtype.ext (by simp [mul_assoc])) }
  let χ : Fin r → S → K := fun i a => a.1 i i
  let X : SubMulAction G (S → K) := ⟨Set.range χ, by
    rintro g _ ⟨j, rfl⟩
    obtain ⟨i, n⟩ : ∃ i, ρ g⁻¹ j i ≠ 0 := by
      by_contra! n
      have := congrFun₂ (map_mul ρ g⁻¹ g) j j
      simp [mul_apply, n] at this
    refine ⟨i, funext fun a => mul_left_cancel₀ n ?_⟩
    have := congrFun₂ (conj_mul_rep_eq (ρ := ρ) g⁻¹ a) j i
    rw [mul_apply, Finset.sum_eq_single j (fun l _ n => by rw [o _ (hS _ a.2 _) j l n.symm, zero_mul]) (by simp), mul_apply (N := a.1),
      Finset.sum_eq_single i (fun l _ n => by rw [o _ a.2 l i n, mul_zero]) (by simp), mul_comm] at this
    exact this.symm⟩
  let ι : X ↪ Fin r := ⟨fun x => x.2.choose, fun x y e => Subtype.ext (x.2.choose_spec.symm.trans ((congrArg χ e).trans y.2.choose_spec))⟩
  have le : Subgroup.closure (Set.range fun g : G => g ^ m) ≤ (MulAction.toPermHom G X).ker := (Subgroup.closure_le _).2 (by
    rintro _ ⟨g, rfl⟩
    exact Equiv.Perm.viaEmbeddingHom_injective ι ((map_pow ((Equiv.Perm.viaEmbeddingHom ι).comp _) g m).trans ((hm _ g).trans (map_one _).symm)))
  have : ∀ x ∈ Submodule.span K (ρ '' Subgroup.closure (Set.range fun g : G => g ^ m)), Commute x a := fun x l => by
    induction l using Submodule.span_induction with
    | mem x l =>
      obtain ⟨g, l, rfl⟩ := l
      refine (conj_mul_rep_eq g a).symm.trans (congrArg (· * ρ g) (ext fun i j => ?_))
      obtain rfl | n := eq_or_ne i j
      · have : (ρ g⁻¹⁻¹ * a * ρ g⁻¹⁻¹⁻¹) i i = a i i := congrFun (congrArg Subtype.val (DFunLike.congr_fun (le (inv_mem l)) (⟨χ i, i, rfl⟩ : X))) ⟨a, k⟩
        rwa [inv_inv] at this
      · rw [o _ k i j n, o _ (hS a k g) i j n]
    | zero => exact .zero_left a
    | add x y _ _ b c => exact b.add_left c
    | smul c x _ b => exact b.smul_left c
  obtain ⟨c, rfl⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => this _ (h.ge trivial)
  exact ⟨c, by simp [smul_one_eq_diagonal]⟩
end
theorem b2_holds : ProPGrothendieck.HyperbolicCurves.B2 := by
  classical
  intro K G _ _ _ r m ρ L hL hm h
  refine or_iff_not_imp_left.2 fun ns a ta => ?_
  let T : Fin r → Fin r → Prop := fun i j => i ≠ j → single i j (1 : K) ∈ L
  have t0 : ∀ a ∈ L, ∀ i j, a i j ≠ 0 → T i j := fun a k i j o n => by simpa [o] using L.smul_mem (a i j)⁻¹ ((hL a k).2.2 i j n)
  have t1 : ∀ {i j k}, T i j → T j k → T i k := fun {i j k} b c n => by
    obtain rfl | u := eq_or_ne i j
    · exact c n
    obtain rfl | v := eq_or_ne j k
    · exact b n
    simpa [n.symm] using (hL _ (b u)).1 _ (c v)
  have sq : ∀ g a, a * a = 0 → ρ g * a * ρ g⁻¹ * (ρ g * a * ρ g⁻¹) = 0 := fun g a o => by rw [← mul_assoc, ← mul_assoc, conj_mul_rep_eq, mul_assoc _ a a, o, mul_zero, zero_mul]
  have s0 : ∀ i j : Fin r, single i j (1 : K) ≠ 0 := fun i j o => by simpa using congrFun₂ o i j
  obtain ⟨u, v, n, k⟩ : ∃ u v, u ≠ v ∧ single u v (1 : K) ∈ L := by
    by_contra! o
    exact ns (scalar_of_diagonal_of_span_powers_eq_top (fun a k => (hL a k).2.1) hm h fun a k i j n => by_contra fun c => o i j n (t0 a k i j c n))
  have t2 : ∀ {i j}, T i j → T j i := fun {i j} b => by_contra fun c => by
    have n : i ≠ j := fun o => c fun n => (n o.symm).elim
    obtain ⟨l, -, ml⟩ := Finset.univ.exists_min_image (fun l => (Finset.univ.filter (T l)).card) ⟨u, Finset.mem_univ u⟩
    refine s0 i j (b2_row (S := {a | a ∈ L ∧ a * a = 0 ∧ ∀ b ∈ L, (a * b).trace = 0}) (fun a k g => ⟨(hL a k.1).2.1 g, sq g a k.2.1, fun b o => ?_⟩) h l (fun a k => ⟨k.2.1, fun j n => by_contra fun o => o ?_⟩) _
      ⟨b n, by simp [n.symm], fun b k => by simpa [trace_single_mul] using by_contra fun o => c (t0 b k j i o)⟩)
    · have := k.2.2 _ ((hL b o).2.1 g⁻¹)
      rwa [inv_inv, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc] at this
    · have := (Finset.eq_of_subset_of_card_le (Finset.monotone_filter_right _ fun x _ => t1 (t0 a k.1 l j o)) (ml j (Finset.mem_univ j))).ge (Finset.mem_filter.2 ⟨Finset.mem_univ l, fun n => (n rfl).elim⟩)
      simpa [trace_mul_single] using k.2.2 _ ((Finset.mem_filter.1 this).2 n.symm)
  have t3 : ∀ i, ∃ j, i ≠ j ∧ single i j (1 : K) ∈ L := fun i => by
    by_contra! o
    exact s0 u v (b2_row (S := {a | a ∈ L ∧ a * a = 0}) (fun a k g => ⟨(hL a k.1).2.1 g, sq g a k.2⟩) h i (fun a k => ⟨k.2, fun j n => by_contra fun c => o j n (t0 a k.1 i j c n)⟩) _ ⟨k, by simp [n.symm]⟩)
  have t4 : ∀ i j, T i j := fun i j => by
    obtain ⟨c, e⟩ := scalar_of_diagonal_of_span_powers_eq_top (S := {x | ∀ a ∈ L, Commute a x}) (fun x o g a k => by
      have := congrArg (ρ g * · * ρ g⁻¹) (o _ ((hL a k).2.1 g⁻¹)).eq
      simp only [inv_inv, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at this
      rw [mul_assoc _ (ρ g) (ρ g⁻¹), ← map_mul, mul_inv_cancel, map_one, mul_one] at this
      simpa only [Commute, SemiconjBy, ← mul_assoc] using this) hm h
      (fun x o i j n => (t3 j).elim fun l k => col_eq_zero_of_commute_single (o _ k.2) n) (diagonal fun l => if T i l then 1 else 0) fun a k => ext fun l q => by
        rw [mul_diagonal, diagonal_mul, mul_comm]
        obtain o | o := eq_or_ne (a l q) 0
        · rw [o, mul_zero, mul_zero]
        · rw [if_congr ⟨fun b => t1 b (t2 (t0 a k l q o)), fun b => t1 b (t0 a k l q o)⟩ rfl rfl]
    have b := congrFun₂ e i i
    have d := congrFun₂ e j j
    by_contra o
    rw [diagonal_apply_eq, Matrix.smul_apply, one_apply_eq] at b d
    rw [if_pos fun n => (n rfl).elim, ← d, if_neg o] at b
    exact one_ne_zero b
  have e : a = ∑ i, ∑ j, (single i j (a i j) - if i = j then single u u (a i i) else 0) := by
    simp only [Finset.sum_sub_distrib, ← matrix_eq_sum_single, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [show ∑ i, single u u (a i i) = single u u a.trace from (map_sum (singleAddMonoidHom (α := K) u u) (fun i => a i i) _).symm, ta, single_zero, sub_zero]
  rw [e]
  refine L.sum_mem fun i _ => L.sum_mem fun j _ => ?_
  split_ifs with o
  · subst o
    obtain rfl | o := eq_or_ne i u
    · simp
    simpa [smul_sub] using L.smul_mem (a i i) ((hL _ (t4 i u o)).1 _ (t4 u i o.symm))
  · simpa using L.smul_mem (a i j) (t4 i j o)
end ProPGrothendieck.HyperbolicCurves

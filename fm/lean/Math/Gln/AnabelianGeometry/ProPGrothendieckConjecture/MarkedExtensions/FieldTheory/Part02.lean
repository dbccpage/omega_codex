import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerValueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative WithZero Module Submodule
open MvPolynomial in
theorem is_holds : PointsWithoutTangentVector := by
  intro k B J _ _ _ σ _ P
  classical
  have ex : ∀ (l : Dual k B) (P : MvPolynomial σ B), ∃ Q : MvPolynomial σ k, ∀ z, Q.eval z = l (P.eval (algebraMap k B ∘ z)) ∧ ∀ i, (Q.pderiv i).eval z = l ((P.pderiv i).eval (algebraMap k B ∘ z)) := fun l P => by
    induction P using MvPolynomial.induction_on with
    | C b => exact ⟨C (l b), by simp⟩
    | add a b u v => obtain ⟨a', u⟩ := u; obtain ⟨b', v⟩ := v; exact ⟨a' + b', fun z => by simp [u z, v z]⟩
    | mul_X a i u =>
      obtain ⟨a', u⟩ := u
      refine ⟨a' * X i, fun z => ⟨by simp [u z, mul_comm _ (algebraMap k B _), ← Algebra.smul_def, mul_comm], fun j => ?_⟩⟩
      by_cases e : i = j <;> simp [u z, e, ← Algebra.smul_def]
  choose Q q using ex
  let N := Ideal.span (Set.range fun z : Dual k B × J => Q z.1 (P z.2))
  generalize hS : {z : σ → k | _} = S
  have vn : ∀ z ∈ S, ∀ f ∈ N, eval z f = 0 := fun z h f m => Ideal.span_le (I := RingHom.ker (eval z)).2 (by rintro _ ⟨⟨l, j⟩, rfl⟩; exact (q l _ z).1.trans (by rw [(hS.ge h).1, map_zero])) m
  have key : ∀ z ∈ S, ∃ r : MvPolynomial σ k, eval z r = 1 ∧ ∀ y ∈ S, y ≠ z → eval y r = 0 := fun z h => by
    let M : Ideal (MvPolynomial σ k) := Ideal.span (Set.range fun i => X i - C (z i))
    have xm : ∀ i, X i - C (z i) ∈ M := fun i => Ideal.subset_span ⟨i, rfl⟩
    let T : (σ → k) →ₗ[k] MvPolynomial σ k := Fintype.linearCombination k fun i => X i - C (z i)
    have tm : ∀ w, T w ∈ M := fun w => sum_mem fun i _ => M.smul_of_tower_mem _ (xm i)
    have ty : ∀ f, f - C (eval z f) - T (fun i => eval z (pderiv i f)) ∈ M * M := fun f => by
      induction f using MvPolynomial.induction_on with
      | C b => simp [show (fun _ => 0 : σ → k) = 0 from rfl]
      | add a b u v => convert add_mem u v using 1; simp only [map_add, ← Pi.add_def]; ring
      | mul_X a i u =>
        convert add_mem (Ideal.mul_mem_right (X i) _ u) (Ideal.mul_mem_mul (tm fun j => eval z (pderiv j a)) (xm i)) using 1
        rw [show (fun j => eval z (pderiv j (a * X i))) = Pi.single i (eval z a) + z i • fun j => eval z (pderiv j a) from funext fun j => by
          by_cases e : i = j <;> simp [e, eq_comm (a := j)], map_add, map_smul]
        simp only [T, Fintype.linearCombination_apply_single, smul_eq_C_mul, map_mul, eval_X]; ring
    have : ((N ⊔ M * M).restrictScalars k).comap T = ⊤ := by
      by_contra c
      obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top c)
      have := (hS.ge h).2 (fun i => f fun j => if i = j then 1 else 0) fun j => (forall_dual_apply_eq_zero_iff k _).1 fun l => by
        have m : Q l (P j) ∈ N := Ideal.subset_span ⟨(l, j), rfl⟩
        have := hf (x := fun i => eval z (pderiv i (Q l (P j)))) (show T _ ∈ N ⊔ M * M by simpa [vn z h _ m] using sub_mem (mem_sup_left (T := M * M) m) (mem_sup_right (ty (Q l (P j)))))
        rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
        simpa [(q l _ z).2, mul_comm] using this
      exact f0 (LinearMap.ext fun w => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [show ∀ i, f _ = 0 from congrFun this])
    obtain ⟨r, r1, r2⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := M) (N := N) (IsNoetherian.noetherian M) le_rfl (Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩; simpa [T] using show T _ ∈ N ⊔ M * M from this.ge (mem_top (x := Pi.single i 1))))
    refine ⟨r, ?_, fun y a b => ?_⟩
    · simpa [sub_eq_zero] using Ideal.span_le (I := RingHom.ker (eval z)).2 (by rintro _ ⟨i, rfl⟩; simp) r1
    · obtain ⟨i, e⟩ := Function.ne_iff.1 b
      simpa [sub_eq_zero, e] using vn y a _ (r2 (smul_mem_pointwise_smul _ r M (xm i)))
  choose! r r1 r2 using key
  obtain ⟨T, t1, t2⟩ := (fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span (r '' S)))
  choose s s1 s2 using fun t : T => t1 t.2
  refine (Set.finite_range s).subset fun z h => by_contra fun c => one_ne_zero ((r1 z h).symm.trans ?_)
  exact Ideal.span_le (I := RingHom.ker (eval z)).2 (fun t m => (congrArg (eval z) (s2 ⟨t, m⟩).symm).trans (r2 _ (s1 _) z h fun e => c ⟨_, e.symm⟩)) (t2.le (subset_span ⟨z, h, rfl⟩))
open IntermediateField in
theorem finiteDimensional_adjoin_of_trdeg_eq_one {k L : Type} [Field k] [Field L] [Algebra k L] (fg : (⊤ : IntermediateField k L).FG) (h : Algebra.trdeg k L = 1) {t : L} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ L := by
  have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero h k⟮t⟯ (trdeg_ne_zero_iff.2 ⟨⟨AdjoinSimple.gen k t, fun h => ht (IntermediateField.isAlgebraic_iff.1 h)⟩⟩)
  have := fg_top_iff.1 fg
  have := Algebra.EssFiniteType.of_comp k k⟮t⟯ L
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
open IntermediateField Polynomial algebraAdjoinAdjoin in
theorem field_statement_holds : ValuationRingHomStatement := by
  intro k L K _ _ _ _ _ O r h0 hs h1 fg td
  choose c c1 c2 using h1
  choose y hy using hs
  let ι : k →+* O := (algebraMap k L).codRestrict O fun x => c1 x ▸ (c x).2
  have ri : ∀ x, r (ι x) = algebraMap k K x := fun x => by rw [← c2]; exact congrArg r (Subtype.ext (c1 x).symm)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ O := not_forall.1 fun h => h0 (eq_top_iff.2 fun x _ => h x)
  let π : O := ⟨_, (O.mem_or_inv_mem x).resolve_left hx⟩
  have p0 : π ≠ 0 := fun e => hx (inv_eq_zero.1 (congrArg Subtype.val e) ▸ zero_mem O)
  have p1 : r π = 0 := (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective r fun x => ⟨_, hy x⟩)).ge fun u => hx (by
    obtain ⟨z, e⟩ := u.exists_right_inv
    exact (inv_inv x ▸ eq_inv_of_mul_eq_one_right (congrArg Subtype.val e) :) ▸ z.2)
  have ev : ∀ f : k[X], (f.eval₂ ι π).1 = aeval π.1 f := fun f => hom_eval₂ f ι O.subtype π
  have key : ∀ s : Finset K, (LinearIndependent k fun i : s => i.1) → ∀ f : s → k[X], ∑ i, aeval π.1 (f i) * y i = 0 → ∀ i, f i = 0 := fun s h f e i => by
    have e : ∑ i, (f i).eval₂ ι π * y i = 0 := O.subtype_injective (by simpa [ev] using e)
    ext n
    induction n using Nat.strong_induction_on generalizing f i with | _ n ih =>
    have z : ∀ i, (f i).coeff 0 = 0 := Fintype.linearIndependent_iff.1 h _ (by simpa [hom_eval₂, p1, hy, ri, Algebra.smul_def] using congrArg r e)
    rcases n with _ | n
    · exact z i
    choose g hg using fun i => X_dvd_iff.2 (z i)
    have e' : ∑ i, (g i).eval₂ ι π * y i = 0 := by simpa [hg, mul_assoc, ← Finset.mul_sum, p0] using e
    rw [hg, coeff_X_mul]
    exact ih n n.lt_succ_self g (by simpa [ev] using congrArg O.subtype e') i e'
  have := finiteDimensional_adjoin_of_trdeg_eq_one fg td (t := π.1) (transcendental_iff.2 fun f e => key {1} (linearIndependent_unique_iff.2 (by simp)) (fun _ => f) (by simp [e]) default)
  refine Module.rank_lt_aleph0_iff.1 ((rank_le (n := finrank k⟮π.1⟯ L) fun s h => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
  have : LinearIndependent (Algebra.adjoin k {π.1}) fun i : s => (y i).1 := Fintype.linearIndependent_iff.2 fun g e i => by
    choose f hf using fun i => (Algebra.adjoin_singleton_eq_range_aeval k π.1).le (g i).2
    exact Subtype.ext ((hf i).symm.trans ((congrArg _ (key s h f (by simpa [show ∀ i, aeval _ (f i) = _ from hf, Subalgebra.smul_def] using e) i)).trans (map_zero _)))
  simpa using ((LinearIndependent.iff_fractionRing _ k⟮π.1⟯).1 this).fintype_card_le_finrank
theorem r2_holds : R2 := by
  intro k L I _ _ _ _ v ⟨⟨P⟩, c1, c2, _, c3, c, c4⟩
  classical
  have me : ∀ (D : I →₀ ℤ) a, a ∈ RiemannRochSpace₂ k v D ↔ ∀ x, v x a ≤ exp (D x) := fun D a => ⟨fun h x => span_induction (fun _ h => h x) (by simp) (fun _ _ _ _ => (v x).map_add_le)
    (fun t a _ h => by rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (c1 x t)).trans h) h, fun h => subset_span h⟩
  have dg : ∀ D E : I →₀ ℤ, D ≤ E → D.degree ≤ E.degree := fun D E h => sub_nonneg.1 (map_sub Finsupp.degree E D ▸ Finset.sum_nonneg fun x _ => sub_nonneg.2 (h x))
  have bt : ∀ D : I →₀ ℤ, D.degree < 0 → RiemannRochSpace₂ k v D = ⊥ := fun D h => eq_bot_iff.2 fun a m => by_contra fun z => by
    obtain ⟨E, e1, e2⟩ := c3 a z
    exact h.not_ge (e2 ▸ dg E D fun x => exp_le_exp.1 (e1 x ▸ (me D a).1 m x))
  have lo : ∀ (D : I →₀ ℤ) x, ∀ a ∈ RiemannRochSpace₂ k v (D + .single x 1), v x a ≠ exp (D x + 1) → a ∈ RiemannRochSpace₂ k v D := fun D x a m h => (me D a).2 fun y => by
    have := (me _ a).1 m y
    by_cases e : y = x
    · subst e
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
      by_cases z : v y a = 0
      · simp [z]
      rw [← exp_log z, exp_le_exp] at this ⊢
      rw [← exp_log z, exp_injective.ne_iff] at h
      omega
    · simpa [e] using this
  have st : ∀ (D : I →₀ ℤ) x, Module.Finite k (RiemannRochSpace₂ k v D) → Module.Finite k (RiemannRochSpace₂ k v (D + .single x 1)) ∧ finrank k (RiemannRochSpace₂ k v (D + .single x 1)) ≤ finrank k (RiemannRochSpace₂ k v D) + 1 := fun D x f => by
    obtain ⟨a, h⟩ : ∃ a, RiemannRochSpace₂ k v (D + .single x 1) ≤ RiemannRochSpace₂ k v D ⊔ span k {a} := by
      by_cases h : ∃ a ∈ RiemannRochSpace₂ k v (D + .single x 1), v x a = exp (D x + 1)
      · obtain ⟨a, m, h⟩ := h
        have z : a ≠ 0 := by rintro rfl; exact exp_ne_zero (h.symm.trans (map_zero _))
        refine ⟨a, fun b n => ?_⟩
        obtain ⟨t, e⟩ := c2 x (b / a) (by rw [map_div₀, h]; exact div_le_one_of_le₀ (by simpa using (me _ b).1 n x) zero_le)
        refine mem_sup.2 ⟨b - t • a, lo D x _ (sub_mem n (smul_mem _ t m)) ?_, _, mem_span_singleton.2 ⟨t, rfl⟩, sub_add_cancel _ _⟩
        rw [show b - t • a = (b / a - algebraMap k L t) * a by rw [Algebra.smul_def]; field_simp, map_mul, h]
        exact fun u => e.ne (mul_eq_right₀ exp_ne_zero |>.1 u)
      · exact ⟨0, fun b n => mem_sup_left (lo D x b n fun e => h ⟨b, n, e⟩)⟩
    exact ⟨finiteDimensional_of_le h, (finrank_mono h).trans ((finrank_add_le_finrank_add_finrank _ _).trans (by simpa using finrank_span_le_card (R := k) {a}))⟩
  have up : ∀ (n : ℕ) (D E : I →₀ ℤ), D ≤ E → E.degree = D.degree + n → Module.Finite k (RiemannRochSpace₂ k v D) → Module.Finite k (RiemannRochSpace₂ k v E) ∧ finrank k (RiemannRochSpace₂ k v E) ≤ finrank k (RiemannRochSpace₂ k v D) + n := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro D E h e f
    obtain rfl | u := h.eq_or_lt
    · exact ⟨f, le_self_add⟩
    obtain ⟨x, u⟩ := (Finsupp.lt_def.1 u).2
    have h' : D + .single x 1 ≤ E := fun y => by by_cases e : y = x <;> simp [e, h y, u]
    have := dg _ _ h'
    rw [map_add, Finsupp.degree_single] at this
    obtain ⟨a, b⟩ := ih (n - 1) (by omega) _ E h' (by rw [map_add, Finsupp.degree_single]; omega) (st D x f).1
    exact ⟨a, by have := (st D x f).2; omega⟩
  have fi : ∀ D, Module.Finite k (RiemannRochSpace₂ k v D) := fun D => (up (D.degree.toNat + 1) (D - .single P (D.degree.toNat + 1)) D (sub_le_self _ (Finsupp.single_nonneg.2 (by omega))) (by simp)
    (by rw [bt _ (by rw [map_sub, Finsupp.degree_single]; omega)]; infer_instance)).1
  obtain ⟨_, ⟨D₀, rfl⟩, mx⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ D : I →₀ ℤ, z = D.degree - finrank k (RiemannRochSpace₂ k v D)) ⟨c, by rintro _ ⟨D, rfl⟩; have := c4 D; omega⟩ ⟨_, 0, rfl⟩
  have big : ∀ D : I →₀ ℤ, D₀.degree + c < D.degree → D₀.degree - finrank k (RiemannRochSpace₂ k v D₀) ≤ D.degree - finrank k (RiemannRochSpace₂ k v D) := fun D h => by
    obtain ⟨a, m, z⟩ := exists_mem_ne_zero_of_ne_bot (p := RiemannRochSpace₂ k v (D - D₀)) fun e => by have := c4 (D - D₀); rw [e, map_sub, finrank_bot] at this; omega
    obtain ⟨E, e1, e2⟩ := c3 a z
    have h' : D₀ ≤ D - E := le_sub_comm.1 fun x => exp_le_exp.1 (e1 x ▸ (me _ a).1 m x)
    have d := dg _ _ h'
    have := (up ((D - E).degree - D₀.degree).toNat _ _ h' (by omega) (fi _)).2
    have := fi (D - E)
    have := LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.mulRight k a⁻¹).restrict (p := RiemannRochSpace₂ k v D) (q := RiemannRochSpace₂ k v (D - E)) fun b n => (me _ _).2 fun x => by
      simpa [e1, div_eq_mul_inv] using (me _ b).1 n x) fun _ _ e => Subtype.ext (mul_left_injective₀ (inv_ne_zero z) (congrArg Subtype.val e))
    rw [map_sub] at *; omega
  have ex : ∀ D : I →₀ ℤ, D₀.degree + c + 2 ≤ D.degree → ∀ x, ∃ a ∈ RiemannRochSpace₂ k v D, v x a = exp (D x) := fun D h x => by
    obtain ⟨D, rfl⟩ := add_right_surjective (.single x 1) D
    by_contra! u
    have := fi D
    have := finrank_mono (R := k) fun a m => lo D x a m (by simpa using u a m)
    have := mx _ ⟨D + .single x 1, rfl⟩
    simp only [map_add, Finsupp.degree_single] at h this
    have := big D (by omega)
    omega
  refine ⟨?_, fun D => ⟨fi D, me D, bt D, fun x => (st D x (fi D)).2⟩, _, ex⟩
  obtain ⟨b, -, hb⟩ := ex (.single P ((D₀.degree + c + 2).toNat + 1)) (by rw [Finsupp.degree_single]; omega) P
  have b1 : ∀ t, 1 < v P (b - algebraMap k L t) := fun t => by
    have : 1 < v P b := by rw [hb, ← exp_zero, exp_lt_exp, Finsupp.single_eq_same]; omega
    rwa [(v P).map_sub_eq_of_lt_left ((c1 P t).trans_lt this)]
  choose y hy using fun t => show ∃ y, v y (b - algebraMap k L t) < 1 by
    by_contra! u
    obtain ⟨E, e1, e2⟩ := c3 (b - algebraMap k L t) fun e => by simpa [e] using b1 t
    have := dg (.single P 1) E fun x => by
      have h1 := u x; have h2 := b1 t
      rw [e1, ← exp_zero] at h1 h2
      by_cases e : x = P
      · simpa [e] using Int.add_one_le_iff.2 (exp_lt_exp.1 h2)
      · simpa [e] using exp_le_exp.1 h1
    simp [e2] at this
  refine .of_injective y fun s t e => by_contra fun u => ?_
  have := mul_lt_one_of_lt_of_le ((v (y t)).map_sub_lt (e ▸ hy s) (hy t)) (c1 (y t) (t - s)⁻¹)
  rw [sub_sub_sub_cancel_left, ← map_sub, ← map_mul, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm u))] at this
  simp at this
end ProPGrothendieck.MarkedExtensions₂

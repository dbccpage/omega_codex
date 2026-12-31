import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerValueStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative WithZero Module Submodule
open MvPolynomial in
theorem pt_is (is : PointsWithoutTangentVector) {k L A J : Type} [Field k] [Field L] [Algebra k L] [Finite A] (W : A → Submodule k L) (fi : ∀ a, Module.Finite k (W a)) (o : A → L) (a b c d : J → A) (m : ℕ) :
    {u : A → L | (∀ i, u i - o i ∈ W i) ∧ (∀ j, u (a j) * u (b j) ^ (m + 1) = u (c j) * u (d j)) ∧ ∀ w : A → L, (∀ i, w i ∈ W i) →
      (∀ j, w (a j) * u (b j) ^ (m + 1) + u (a j) * ((m + 1) * u (b j) ^ m * w (b j)) = w (c j) * u (d j) + u (c j) * w (d j)) → w = 0}.Finite := by
  classical
  have := Fintype.ofFinite A
  let σ := Σ i, Fin (finrank k (W i))
  let s (z : σ → k) (i : A) : L := ((finBasis k (W i)).equivFun.symm fun l => z ⟨i, l⟩ :)
  let q (i : A) : MvPolynomial σ L := C (o i) + ∑ l, C (finBasis k (W i) l).1 * X ⟨i, l⟩
  have q1 : ∀ z i, (q i).eval (algebraMap k L ∘ z) = o i + s z i := fun z i => by simp [q, s, Algebra.smul_def, mul_comm]
  have q2 : ∀ z ξ i, ∑ l, ξ l • ((q i).pderiv l).eval (algebraMap k L ∘ z) = s ξ i := fun z ξ i => by
    simp only [q, s, map_add, map_sum, pderiv_C, zero_add, Finset.smul_sum, pderiv_C_mul, pderiv_X, map_mul, eval_C, Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => (Fintype.sum_eq_single ⟨i, l⟩ fun x h => by simp [h.symm]).trans (by simp)
  refine ((is k L J σ fun j => q (a j) * q (b j) ^ (m + 1) - q (c j) * q (d j)).image fun z i => o i + s z i).subset fun u ⟨h1, h2, h3⟩ => ?_
  let z : σ → k := fun x => (finBasis k (W x.1)).equivFun ⟨_, h1 x.1⟩ x.2
  have e : ∀ i, o i + s z i = u i := fun i => add_eq_of_eq_sub' (congrArg Subtype.val ((finBasis k (W i)).equivFun.symm_apply_apply ⟨_, h1 i⟩))
  refine ⟨z, ⟨fun j => by simp [q1, e, h2], fun ξ h => funext fun x => ?_⟩, funext e⟩
  refine congrFun ((finBasis k (W x.1)).equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (congrFun (h3 (s ξ) (fun i => Subtype.prop _) fun j => ?_) x.1))) x.2
  rw [← sub_eq_zero, ← h j]
  simp only [← q2 z, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, map_add, smul_eq_mul, map_mul, map_pow, nsmul_eq_mul, map_natCast, q1, e, Algebra.smul_def (ξ l), Nat.add_sub_cancel]
  push_cast; ring
theorem pt_of (r2 : R2) (is : PointsWithoutTangentVector) : CurvePowerClasses := by
  intro p hp k L I _ _ _ _ v h0 pd
  classical
  obtain ⟨-, r, N, ex⟩ := r2 k L I v pd
  obtain ⟨⟨P⟩, c1, c2, -, c3, c, c4⟩ := pd
  have me := fun D => (r D).2.1
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  have vc : ∀ x (t : k), t ≠ 0 → v x (algebraMap k L t) = 1 := fun x t z => eq_one_of_one_le_mul_left (c1 x t) (c1 x t⁻¹) (by rw [← map_mul, ← map_mul, mul_inv_cancel₀ z]; simp)
  let G (j : ℤ) (f : L) : Prop := ∃ F : I →₀ ℤ, (∀ x, v x f = exp ((m + 2) * F x)) ∧ F ≤ .single P j ∧ F P = j ∧ F.degree = 0 ∧ RiemannRochSpace₂ k v (.single P (j - 1) - F) = ⊥
  have core : ∀ j f₀, {f | G j f ∧ f - f₀ ∈ RiemannRochSpace₂ k v (.single P ((m + 2) * j - 1))}.Finite := fun j f₀ => by
    obtain ⟨n, b, hb⟩ := fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 (r (.single P (N + j))).1)
    refine (Set.finite_iUnion fun T : Set (Fin n) => (pt_is is (A := Option (Fin n ⊕ Fin n × Fin n)) (J := Fin n × Fin n)
      (Option.elim · (RiemannRochSpace₂ k v (.single P ((m + 2) * j - 1))) (Sum.elim (fun _ => span k (b '' T)) fun _ => RiemannRochSpace₂ k v (.single P ((m + 2) * N))))
      (by rintro (_ | _ | _); exacts [(r _).1, .span_of_finite _ (T.toFinite.image b), (r _).1]) (Option.elim · f₀ (Sum.elim b 0))
      (fun z => some (.inl z.1)) (fun z => some (.inl z.2)) (fun _ => none) (fun z => some (.inr z)) m).image (· none)).subset ?_
    rintro f ⟨⟨F, f1, f2, f3, f4, f5⟩, f6⟩
    let U := RiemannRochSpace₂ k v (.single P N + F)
    obtain ⟨T, -, -, t1, t2⟩ := exists_linearIndepOn_extension (linearIndepOn_empty k (U.mkQ ∘ b)) (Set.empty_subset .univ)
    have dj : ∀ x ∈ span k (b '' T), x ∈ U → x = 0 := fun x a u => by
      obtain ⟨l, a', rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 a
      rw [linearIndepOn_iff.1 t2 l a' (by rw [← Finsupp.apply_linearCombination]; simpa using u), map_zero]
    choose y y1 y2 using fun i => show U.mkQ (b i) ∈ (span k (b '' T)).map U.mkQ by rw [map_span, ← Set.image_comp]; exact t1 ⟨i, trivial, rfl⟩
    obtain ⟨g, g1, g2⟩ : ∃ g : Fin n → L, (∀ i, g i ∈ U) ∧ ∀ i, g i - b i ∈ span k (b '' T) := ⟨fun i => b i - y i, fun i => (Submodule.Quotient.eq U).1 (y2 i).symm, fun i => by simpa using y1 i⟩
    have s1 : ∀ x, (.single P (N + j) : I →₀ ℤ) x = (.single P N : I →₀ ℤ) x + (.single P j : I →₀ ℤ) x := fun x => by simp
    have s2 : ∀ x, (.single P ((m + 2) * N) : I →₀ ℤ) x = (m + 2) * (.single P N : I →₀ ℤ) x := fun x => by by_cases e : x = P <;> simp [e]
    have gv : ∀ i x, v x (g i) ≤ exp ((.single P N : I →₀ ℤ) x + F x) := fun i => (me _ _).1 (g1 i)
    have ge : ∀ x, ∃ i, v x (g i) = exp ((.single P N : I →₀ ℤ) x + F x) := fun x => by
      by_contra! u
      obtain ⟨a, a1, a2⟩ := ex (.single P N + F) (by simp [f4]) x
      obtain ⟨l, rfl⟩ := (mem_span_range_iff_exists_fun k).1 (hb.ge ((me _ a).2 fun y => ((me _ a).1 a1 y).trans (exp_le_exp.2 (s1 y ▸ add_le_add_right (f2 y) _))))
      rw [← sub_eq_zero.1 (dj (∑ i, l i • g i - _) (by simpa [← Finset.sum_sub_distrib, ← smul_sub] using sum_smul_mem _ l fun i _ => g2 i) (sub_mem (sum_smul_mem _ l fun i _ => g1 i) a1))] at a2
      exact ((v x).map_sum_lt exp_ne_zero fun i _ => by rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (c1 x _)).trans_lt ((gv i x).lt_of_ne (u i))).ne a2
    have f0 : f ≠ 0 := fun e => exp_ne_zero ((f1 P).symm.trans (by simp [e]))
    refine Set.mem_iUnion.2 ⟨T, (Option.elim · f (Sum.elim g fun z => g z.1 * g z.2 ^ (m + 1) / f)), ⟨?_, fun z => (mul_div_cancel₀ _ f0).symm, fun w w1 w2 => ?_⟩, rfl⟩
    · rintro (_ | i | z)
      exacts [f6, g2 i, (me _ _).2 fun x => by
        simp only [Option.elim, Sum.elim_inr, Pi.zero_apply, sub_zero, map_div₀, map_mul, map_pow, f1, s2]
        refine ((div_le_iff₀ exp_pos).2 ((mul_le_mul' (gv _ x) (pow_le_pow_left' (gv _ x) _)).trans_eq ?_))
        rw [← exp_nsmul, ← exp_add, ← exp_add]; congr 1; simp; ring]
    have w2 : ∀ i l, w (some (.inl i)) * g l ^ (m + 1) + g i * ((m + 1) * g l ^ m * w (some (.inl l))) = w none * (g i * g l ^ (m + 1) / f) + f * w (some (.inr (i, l))) := fun i l => w2 (i, l)
    have hv : ∀ z x, v x (f * w (some (.inr z))) ≤ exp ((.single P N : I →₀ ℤ) x + F x) ^ (m + 2) := fun z x => by
      rw [map_mul, f1]
      refine (mul_le_mul_right ((me _ _).1 (w1 (some (.inr z))) x) _).trans_eq ?_
      rw [s2, ← exp_nsmul, ← exp_add]; congr 1; simp; ring
    have nv : ∀ x (t : ℕ), v x (t : L) ≤ 1 := fun x t => by simpa using c1 x t
    have pv : ∀ x, v x ((m : L) + 2) = 1 := fun x => by simpa [map_ofNat] using vc x _ h0
    have z0 : w none = 0 := (div_eq_zero_iff.1 (f5.le ((me _ (w none / f)).2 fun x => by
      by_cases e : x = P
      · rw [e, map_div₀, f1, div_le_iff₀ exp_pos, ← exp_add]
        exact ((me _ _).1 (w1 none) P).trans_eq (by simp only [Finsupp.sub_apply, Finsupp.single_eq_same, f3]; congr 1; ring)
      obtain ⟨l, hl⟩ := ge x
      have a := (me _ _).1 (hb.le (span_mono (Set.image_subset_range _ _) (w1 (some (.inl l))))) x
      have b := hv (l, l) x
      have d := exp_le_exp.2 (f2 x)
      simp only [Finsupp.single_eq_of_ne e, Finsupp.sub_apply, zero_add, zero_sub, exp_zero, exp_neg] at hl a b d ⊢
      refine le_of_mul_le_mul_right (a := exp (F x) ^ (m + 2)) ?_ (pow_pos exp_pos _)
      rw [pow_succ' _ (m + 1), inv_mul_cancel_left₀ exp_ne_zero, ← pow_succ', ← hl, ← map_pow, ← map_mul,
        show w none / f * g l ^ (m + 1 + 1) = (m + 2) * w (some (.inl l)) * g l ^ (m + 1) - f * w (some (.inr (l, l))) by linear_combination -w2 l l]
      exact (v x).map_sub_le (by rw [map_mul, map_mul, map_pow, pv, one_mul]; exact mul_le_of_le_one_left' a) (hl ▸ b.trans (pow_le_pow_right_of_le_one' d (by omega)))))).resolve_right f0
    have z1 : ∀ i, w (some (.inl i)) = 0 := fun i => dj _ (w1 (some (.inl i))) ((me _ _).2 fun x => by
      obtain ⟨l, hl⟩ := ge x
      have k1 : ∀ y, v x (y * g l ^ (m + 1)) ≤ exp ((.single P N : I →₀ ℤ) x + F x) ^ (m + 2) → v x y ≤ exp ((.single P N : I →₀ ℤ) x + F x) := fun y h => by
        rw [map_mul, map_pow, hl, pow_succ' _ (m + 1)] at h
        exact le_of_mul_le_mul_right h (pow_pos exp_pos _)
      have a := k1 ((m + 2) * w (some (.inl l))) (by rw [show (m + 2) * w (some (.inl l)) * g l ^ (m + 1) = f * w (some (.inr (l, l))) by linear_combination w2 l l + (g l * g l ^ (m + 1) / f) * z0]; exact hv _ x)
      rw [map_mul, pv, one_mul] at a
      refine k1 _ ?_
      rw [show w (some (.inl i)) * g l ^ (m + 1) = f * w (some (.inr (i, l))) - (m + 1 : ℕ) * (g i * (g l ^ m * w (some (.inl l)))) by push_cast; linear_combination w2 i l + (g i * g l ^ (m + 1) / f) * z0]
      refine (v x).map_sub_le (hv _ x) ?_
      rw [map_mul, map_mul, map_mul, map_pow, hl, pow_succ', pow_succ]
      exact (mul_le_of_le_one_left' (nv x _)).trans (mul_le_mul' (gv i x) (mul_le_mul_right a _)))
    funext a
    obtain _ | i | z := a
    exacts [z0, z1 i, by simpa [z0, z1, f0] using w2 z.1 z.2]
  choose! o ho using fun j (h : ∃ f, G j f) => h
  refine ⟨((Set.finite_Icc 0 (c + 1)).biUnion fun j _ => core j (o j)).toFinset, fun f ⟨D, hD⟩ => ?_⟩
  have f0 : f ≠ 0 := fun e => exp_ne_zero ((hD P).symm.trans (by simp [e]))
  have d0 : D.degree = 0 := by
    obtain ⟨E, e1, e2⟩ := c3 f f0
    rw [show E = (m + 2) • D from Finsupp.ext fun x => by simpa using exp_injective ((e1 x).symm.trans (hD x)), map_nsmul] at e2
    exact (nsmul_eq_zero_iff.1 e2).resolve_right (by omega)
  have top : RiemannRochSpace₂ k v (.single P (c + 1) - D) ≠ ⊥ := fun e => by have := c4 (.single P (c + 1) - D); rw [e] at this; simp [d0] at this
  obtain ⟨j, j1, j2⟩ := Int.exists_least_of_bdd (P := fun j => RiemannRochSpace₂ k v (.single P j - D) ≠ ⊥) ⟨0, fun j h => not_lt.1 fun u => h ((r _).2.2.1 (by simpa [d0]))⟩
    ⟨c + 1, top⟩
  have j3 : RiemannRochSpace₂ k v (.single P (j - 1) - D) = ⊥ := not_not.1 fun h => by have := j2 _ h; omega
  have gd : ∀ a ∈ RiemannRochSpace₂ k v (.single P j - D), a ≠ 0 → G j (a ^ (m + 2) * f) := fun a u z => by
    obtain ⟨A, a1, a2⟩ := c3 a z
    have le : A + D ≤ .single P j := le_sub_iff_add_le.1 fun x => exp_le_exp.1 (a1 x ▸ (me _ a).1 u x)
    have bt : RiemannRochSpace₂ k v (.single P (j - 1) - (A + D)) = ⊥ := eq_bot_iff.2 fun y h => (mul_eq_zero.1 (j3.le ((me _ (a * y)).2 fun x => by
      rw [map_mul, a1]; exact (mul_le_mul_right ((me _ _).1 h x) _).trans_eq (by rw [← exp_add]; congr 1; simp; ring)))).resolve_left z
    refine ⟨A + D, fun x => by rw [map_mul, map_pow, a1, hD, ← exp_nsmul, ← exp_add]; congr 1; simp; ring, le, by_contra fun e => one_ne_zero (bt.le ((me _ 1).2 fun x => ?_)), by simp [a2, d0], bt⟩
    have := le x
    rw [map_one, ← exp_zero, exp_le_exp, Finsupp.sub_apply]
    by_cases u : x = P
    · subst u; rw [Finsupp.single_eq_same] at *; omega
    · rw [Finsupp.single_eq_of_ne u] at *; omega
  obtain ⟨a, a1, a2⟩ := exists_mem_ne_zero_of_ne_bot j1
  obtain ⟨F, f1, f2, f3, -⟩ := gd a a1 a2
  obtain ⟨E, e1, e2, e3, -⟩ := ho j ⟨_, gd a a1 a2⟩
  have u1 : v P (o j / (a ^ (m + 2) * f)) = 1 := by rw [map_div₀, e1, f1, e3, f3, div_self exp_ne_zero]
  obtain ⟨t, ht⟩ := c2 P _ u1.le
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hp.out.pos
  have t0 : t ≠ 0 := by rintro rfl; simp [u1] at ht
  refine ⟨(t • a) ^ (m + 2) * f, (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion (x := j) ⟨not_lt.1 fun u => j1 ((r _).2.2.1 (by simpa [d0])), j2 _ top⟩
    ⟨gd _ (smul_mem _ t a1) (smul_ne_zero t0 a2), (me _ _).2 fun x => ?_⟩), (t • a)⁻¹, by rw [inv_pow, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (smul_ne_zero t0 a2)), one_mul]⟩
  rw [smul_pow, smul_mul_assoc, Algebra.smul_def]
  by_cases u : x = P
  · have z := mul_ne_zero (pow_ne_zero (m + 2) a2) f0
    rw [u, ← div_mul_cancel₀ (o j) z, ← sub_mul, map_mul, f1, f3, Valuation.map_sub_swap, Finsupp.single_eq_same, sub_eq_neg_add _ (1 : ℤ), exp_add]
    refine mul_le_mul_left ?_ _
    generalize v P _ = y at ht
    by_cases y0 : y = 0
    · simp [y0]
    rw [← exp_log y0, ← exp_zero, exp_lt_exp] at ht
    rw [← exp_log y0, exp_le_exp]; omega
  · have b1 := f2 x
    have b2 := e2 x
    rw [Finsupp.single_eq_of_ne u] at *
    exact (v x).map_sub_le (by rw [map_mul, f1]; exact (mul_le_of_le_one_left' (c1 x _)).trans (exp_le_exp.2 (by nlinarith))) (e1 x ▸ exp_le_exp.2 (by nlinarith))
end ProPGrothendieck.MarkedExtensions₂

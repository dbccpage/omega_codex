import Gln.GaussianModel.AllRanks.ShtukaLowerBound.SubmodularExcess

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {ι κ : Type} [Finite ι] [Finite κ] {A B : Ω.Sub ι} {C : Ω.Sub Unit} {M : Sys Ω} {d t μ ε : ℝ}

theorem apply_mem_pow {f : Ω.Map ι κ} (i : Indep f.graph C) {x} (m : x ∈ C.pow ι) : f x ∈ C.pow κ := by
  obtain ⟨v, ⟨g, c⟩, rfl⟩ := mem_map.1 ((map_inf_pow i .fst).ge ⟨by simp, m⟩)
  exact (Lin.Map.mem_graph.1 g).symm.subst (motive := (· ∈ C.pow κ)) (mem_pow.2 fun _ => mem_pow.1 c _) |> (by simpa using ·)

theorem apply_mem {f : Ω.Map Unit Unit} (i : Indep f.graph C) {x} (m : x ∈ C) : f x ∈ C := by
  simpa only [pow_unit] using apply_mem_pow i (x := x) (by rwa [pow_unit])

theorem inf_pow_of_isCompl {K : Ω.Sub Unit} (i : Indep A K) (j : Indep A C) (co : IsCompl K C) : A ⊓ C.pow ι = (A ⊔ K.pow ι) ⊓ C.pow ι := by
  have u := inf_pow_sup (X := (⊤ : Ω.Sub ι)) (Q := K) (Q' := C) Indep.top_left Indep.top_left
  have v := rk_sup_add_inf (A ⊔ K.pow ι) (C.pow ι)
  have w := rk_sup_add_inf K C
  simp only [co.sup_eq_top, co.inf_eq_bot, top_pow, top_inf_eq, rk_top, rk_bot, Nat.card_unique, Nat.cast_one] at u w
  rw [sup_assoc A _ (C.pow ι), ← u, sup_top_eq, rk_top, rk_sup_pow i, rk_pow] at v
  exact eq_of_le_of_rk_le (by order) (le_of_eq (by rw [rk_inf_pow j]; linear_combination v + (rk A - Nat.card ι) * w))

theorem Cost.pow_le (h : Cost k) (C : Ω.Sub Unit) : h (C.pow ι) ≤ Nat.card ι * h C := by
  let _ := Fintype.ofFinite ι
  simpa [pow, inter] using (h.finsetInf_le ..).trans (Finset.sum_le_sum (s := .univ) fun (i : ι) _ => h.comap_le (.pull fun _ => i) C)

theorem exists_cancel_near (i : Indep A C) (p : 0 < rk C) (near : dist B (A ⊓ C.pow ι) ≤ d * rk C) (t0 : 0 < t) :
    ∃ A', dist A' A ≤ (t + 1) * d + Nat.card ι / t ∧ ∀ h : Cost k, h A' * rk C ≤ (t + 1) * h B := by
  obtain ⟨S, T, s, c, o, a, b⟩ := i.exists_countable
  have main (q : ℕ) : ∃ (A' : _) (C' : Ω.Sub Unit), Indep A C' ∧ rk C' = 1 - (1 - rk C) ^ q ∧ dist A' (A ⊓ C'.pow ι) ≤ q * (d * rk C) ∧
      ∀ h : Cost k, h A' ≤ q * h B := by
    induction q with
    | zero => exact ⟨⊥, ⊥, by simp, by simp [rk_bot], by simp [show (⊥ : Ω.Sub Unit).pow ι = ⊥ by ext; simp [funext_iff]], fun h => by simp [h.const k.bot]⟩
    | succ q ih =>
      obtain ⟨A', C', j, e, l, m⟩ := ih
      obtain ⟨U, u, v⟩ := exists_on C'
      obtain ⟨g, f, w⟩ := exists_copy s c u o
      have x := On.fixed a f
      have y : Indep A (perm g C) := x ▸ i.perm g
      refine ⟨A' ⊔ perm g B, C' ⊔ perm g C, j.sup_right y, ?_, ?_, fun h => ?_⟩
      · rw [(On.indep v (On.image b g) w).rk_sup, e]; simp [pow_succ]
      · rw [← (perm g).dist_eq, Hom.map_inf, Lax.map_pow] at near
        rw [inf_pow_sup j y]; grw [dist_sup_sup, l]; simp only [x] at near; push_cast; linarith
      · grw [h.sup_le, m, h.perm_eq]; push_cast; linarith
  obtain ⟨A', C', j, e, l, m⟩ := main ⌈t / rk C⌉₊
  have lo := (div_le_iff₀ p).1 (Nat.le_ceil (t / rk C))
  have one := rk_le_one C
  have hi : ⌈t / rk C⌉₊ * rk C ≤ t + 1 := by grw [(Nat.ceil_lt_add_one (by positivity)).le, add_mul, div_mul_cancel₀ _ p.ne']; linarith
  generalize ⌈t / rk C⌉₊ = q at *
  have d0 : 0 ≤ d := nonneg_of_mul_nonneg_left (dist_nonneg.trans near) p
  have small : (1 - rk C) ^ q ≤ t⁻¹ := by
    grw [Real.one_sub_le_exp_neg (rk C), ← Real.exp_nat_mul, mul_neg, Real.exp_neg, ← Real.add_one_le_exp] <;> [gcongr; skip] <;> linarith
  refine ⟨A', ?_, fun h => by grw [m, mul_right_comm, hi]; exact h.nonneg _⟩
  grw [dist_triangle _ (A ⊓ C'.pow ι), l, dist_of_le inf_le_left, rk_inf_pow j, e, mul_sub, mul_one, sub_sub_cancel, small, rk_le_card A, ← hi]
  · exact le_of_eq (by ring)
  · exact rk_nonneg _

variable [Complete Ω]

theorem exists_near_le_mul_sys (r : k.Rich) (s : k.Swaps ⊤) (m : M.Over k F) (μ0 : 0 < μ) (e : 0 < ε) (e1 : ε ≤ 1) (lo : (1 - ε) * μ ≤ M.hull k μ)
    (hi : M.hull k (μ / ε) + excess M r (div_pos μ0 e).le A ≤ (1 + ε) * μ) (t0 : 0 < t) :
    ∃ A', dist A' A ≤ (t + 1) * (6 * (Nat.card ι + 1) * ε) + Nat.card ι / t ∧ ∀ h : Cost k, h A' ≤ (t + 1) * Nat.card ι * h.sys M := by
  have l := (div_pos μ0 e).le
  obtain ⟨g, i⟩ := exists_indep A (full M k)
  have ex : excess M r l A = _ := excessOf_eq i
  have J : 1 - rk (perm g (full M k)) = M.rank := by simpa [excess_top_eq_card_sub_rk] using rankExcess_top_full r m
  have raw {Λ} (l : 0 ≤ Λ) : rawHull k Λ ⊤ (perm g (full M k)) = M.rank * M.hull k Λ := by rw [← rawHull_full r l m, ← unnormalisedHull_perm g Λ ⊤ (full M k)]; simp
  have cost (h : Cost k) := (h.perm_eq g _).trans_le (cost_apply_full_le_sys_mul_rank r m h)
  have p := m.pos
  rw [rankExcess_top_full r m, eq_div_iff p.ne', independentExcess, raw l] at ex
  generalize perm g (full M k) = K at i ex J raw cost
  obtain ⟨S, T, c, -, o, a, b⟩ := i.exists_countable
  obtain ⟨C, kc, oc, co⟩ := r.exists_isCompl_off (le_baseConstants_of_swaps s (X := K) trivial) c (On.compl b o)
  have j := On.indep_compl a oc
  have rC : rk C = M.rank := by have := rk_sup_add_inf K C; simp [co.sup_eq_top, co.inf_eq_bot, rk_bot] at this; linarith
  have rA := rk_sup_pow i
  have meet := inf_pow_of_isCompl i j co
  have min := isMinimiser k.top l (A ⊔ K.pow ι)
  generalize minimiser k (μ / ε) ⊤ (A ⊔ K.pow ι) = R at min
  have near : dist (R ⊔ K.pow ι) (A ⊔ K.pow ι) ≤ 6 * (Nat.card ι + 1) * ε * rk C := by
    have u := (le_rawHull_pow r μ0.le (A := (⊥ : Ω.Sub ι)) (K := K) k.top Indep.top_left Indep.bot_left).trans (rawHull_le μ0.le min.mem)
    have mono := Sys.hull_mono (X := M) (k := k) μ0.le (le_div_self μ0.le e e1)
    have z := (excess M r l).nonneg A
    have v : exc ⊤ R + μ / ε * exc R (A ⊔ K.pow ι) ≤ (exc ⊤ A * (1 + ε) + 2 * ε) * M.rank * μ := by
      have x : M.hull k (μ / ε) ≤ (1 + ε) * μ := by linarith
      have y : excess M r l A ≤ 2 * ε * μ := by linarith
      rw [← min.eq]
      linarith [mul_le_mul_of_nonneg_left x (mul_nonneg (exc_nonneg ⊤ A) p.le), mul_le_mul_of_nonneg_left y p.le]
    rw [raw μ0.le, bot_sup_eq, excess_bot₂, rk_top] at u
    grw [← lo] at u
    have x : exc R (A ⊔ K.pow ι) ≤ (exc ⊤ A * (1 + ε) + 2 * ε) * M.rank * ε :=
      le_of_mul_le_mul_left (((le_add_of_nonneg_left (exc_nonneg ..)).trans v).trans_eq (by field_simp)) (div_pos μ0 e)
    have y : Nat.card ι * (1 - ε) * M.rank ≤ (exc ⊤ A * (1 + ε) + 2 * ε) * M.rank + exc R (K.pow ι) :=
      le_of_mul_le_mul_left (by linarith [mul_nonneg l (exc_nonneg R (A ⊔ K.pow ι))]) μ0
    rw [dist_eq_two_mul_excess, rA, rC, J, show exc (R ⊔ K.pow ι) (A ⊔ K.pow ι) = exc R (A ⊔ K.pow ι) by rw [exc, exc, ← sup_sup_distrib_right, sup_assoc]]
    rw [excess_top_eq_card_sub_rk] at x y
    rw [exc, rk_pow] at y
    have w := mul_nonneg p.le e.le
    linarith [mul_nonneg w (rk_nonneg A), mul_nonneg (mul_nonneg w (sub_nonneg.2 e1)) (sub_nonneg.2 (rk_le_card A)), mul_nonneg w (sub_nonneg.2 e1)]
  obtain ⟨A', x, y⟩ := exists_cancel_near (k := k) (B := (R ⊔ K.pow ι) ⊓ C.pow ι) j (rC ▸ p) (by grw [meet, dist_inf_inf, dist_self, add_zero, near]) t0
  refine ⟨A', x, fun h => le_of_mul_le_mul_right ?_ p⟩
  conv_lhs => rw [← rC]
  grw [y, h.inf_le, h.sup_le, h.const min.mem, h.const (k.pow kc), h.pow_le, cost]
  exact le_of_eq (by ring)

theorem Cost.le_of_near (h : Cost k) (r : k.Rich) (s : k.Swaps ⊤) (x : Auto Ω) {A}
    (sub : h (x.1.graph ⊔ A) + h (x.1.graph ⊓ A) ≤ h x.1.graph + h A) : (1 - dist A x.1.graph) * h x.1.graph ≤ h A + 2 * h (matrixClass x / matrixClass x).graph := by
  obtain ⟨C, kc, c⟩ := r.exists_isCompl (le_baseConstants_of_swaps s (X := (x.1.graph ⊓ A).map .fst) trivial)
  obtain ⟨E, ke, e⟩ := r.exists_isCompl (le_baseConstants_of_swaps s (X := (x.1.graph ⊔ A).comap .inr) trivial)
  obtain ⟨S, n, o₁, o₂, o₃⟩ := Site.exists_large ((eventually_on x.1.graph).and ((eventually_on C).and (eventually_on E)))
  obtain ⟨y, o, same⟩ := (matrixClass x).exists_off n
  have i := On.indep_compl o₁ o
  have iC := (On.indep_compl o₂ o).symm
  have iE := (On.indep_compl o₃ o).symm
  have hy : h y.1.graph = h x.1.graph := by rw [← h.apply_graph_matrixClass, same, h.apply_graph_matrixClass]
  have pow (Q : Ω.Sub Unit) (v w) : (Q.pow (Unit ⊕ Unit)).Rel v w ↔ v ∈ Q ∧ w ∈ Q := by simp [Lin.Sub.Rel, Unique.forall_iff]
  have inv (v) : y⁻¹.1 (y.1 v) = v := DFunLike.congr_fun y.inv_mul v
  have inv' (v) : y.1 (y⁻¹.1 v) = v := DFunLike.congr_fun y.mul_inv v
  have e₁ : x.1.graph = x.1.graph ⊓ A ⊔ (x * y⁻¹).1.graph.relComp (y.1.graph ⊓ C.pow _) := by
    refine le_antisymm (rel_le_iff.2 fun v w m => ?_) (_root_.sup_le inf_le_left (rel_le_iff.2 fun v w m => ?_))
    · obtain ⟨a, p, b, q, rfl⟩ := mem_sup.1 (c.sup_eq_top.ge (mem_top (x := v)))
      obtain ⟨a', p⟩ := mem_map_fst.1 p
      rw [← Lin.Map.rel_graph.1 m, map_add, Lin.Map.rel_graph.1 (rel_inf.1 p).1]
      exact (rel_le_iff.1 le_sup_left _ _ p).add (rel_le_iff.1 le_sup_right _ _ (rel_relComp.2 ⟨y.1 b, by simp [pow, q, apply_mem iC q], by simp [inv]⟩))
    · obtain ⟨z, p, q⟩ := rel_relComp.1 m
      simpa [← Lin.Map.rel_graph.1 (rel_inf.1 p).1, inv] using q
  have e₂ : x.1.graph = (x.1.graph ⊔ A) ⊓ (y.1.graph ⊔ E.pow _).relComp (y⁻¹ * x).1.graph := by
    refine le_antisymm (le_inf le_sup_left (rel_le_iff.2 fun v w m => ?_)) (rel_le_iff.2 fun v w m => ?_)
    · exact rel_relComp.2 ⟨_, Lin.Map.rel_graph.2 rfl, rel_le_iff.1 le_sup_left _ _ (by simpa [inv'] using m)⟩
    obtain ⟨p, q⟩ := rel_inf.1 m
    obtain ⟨z, u, q⟩ := rel_relComp.1 q
    obtain ⟨a, ha, b, hb, q⟩ := mem_sup.1 q
    obtain rfl := eq_sub_of_add_eq q
    rw [mem_iff_rel, pow] at hb
    have ha : y.1 (z - fun i => b (.inl i)) = w - fun i => b (.inr i) := Lin.Map.mem_graph.1 ha
    rw [map_sub, ← Lin.Map.rel_graph.1 u, Units.val_mul, Lin.Map.mul_apply, inv'] at ha
    refine Lin.Map.rel_graph.2 (sub_eq_zero.1 (mem_bot.1 (e.inf_eq_bot.le ⟨?_, ?_⟩))).symm
    · simpa [Lin.Sub.Rel] using p.sub (rel_le_iff.1 le_sup_left v _ (Lin.Map.rel_graph.2 rfl))
    · exact (sub_eq_sub_iff_sub_eq_sub.1 ha.symm).symm.subst (motive := (· ∈ E)) (sub_mem hb.2 (apply_mem iE hb.1))
  have u := (congrArg (fun X => h X) e₁).le
  have v := (congrArg (fun X => h X) e₂).le
  beta_reduce at u v
  grw [h.sup_le, h.relComp_le, h.inf_pow_le kc iC, ← h.apply_graph_matrixClass (x * y⁻¹), matrixClass_mul_of_indep (Auto.indep_inv i.symm).symm, matrixClass_inv, same, hy] at u
  grw [h.inf_le, h.relComp_le, h.sup_pow_le r ke iE, ← h.apply_graph_matrixClass (y⁻¹ * x), matrixClass_mul_of_indep (Auto.indep_inv i.symm), matrixClass_inv, same, hy, mul_comm _ (matrixClass x)] at v
  have rC : rk C = exc x.1.graph A := by
    have a := rk_sup_add_inf ((x.1.graph ⊓ A).map .fst) C
    have b := rk_map_fst_add (x.1.graph ⊓ A)
    simp [c.sup_eq_top, c.inf_eq_bot, rk_bot, comap_inf, excess_eq_rank_sub_rank_inf₂] at a b ⊢; linarith
  have rE : 1 - rk E = exc A x.1.graph := by
    have a := rk_sup_add_inf ((x.1.graph ⊔ A).comap .inr) E
    have b := rk_map_fst_add (x.1.graph ⊔ A)
    simp [e.sup_eq_top, e.inf_eq_bot, rk_bot, Lin.Sub.map_sup, exc, sup_comm A] at a b ⊢; linarith
  rw [dist_eq_excess_add_excess, ← rC, ← rE, div_eq_mul_inv]; linarith

end Grand.Lower

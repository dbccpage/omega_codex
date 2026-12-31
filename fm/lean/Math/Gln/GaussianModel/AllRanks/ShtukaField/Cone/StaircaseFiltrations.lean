import Gln.GaussianModel.AllRanks.ShtukaField.Cone.Slab
import Gln.GaussianModel.AllRanks.AmbientModel.LucasCongruence

noncomputable section
namespace Grand.Tangent
open GaussianFoundations Maass Filter Polynomial Line Ordinary Finset
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)
open scoped TensorProduct

variable {σ : Scale} {L : Lin} [World L] {W : AllFields σ L} {Q : Width σ} {F F' : W.ordinary.Frame Q} (P : Pair F F') {α : Type} {s t : ℝ} {M : ℕ}

theorem exists_step (Q : Width σ) (p : 0 < t) (m : 2 ≤ M) : ∀ᶠ i in σ.𝒰, ∀ u v, u + v < Q.len (t * (1 - 2 / M)) i →
    ∃ k ∈ range (M + 1), u < Q.len (t * (k / M)) i ∧ v < Q.len (t * (1 - k / M)) i := by
  filter_upwards [((tendsto_natCast_atTop_atTop.comp Q.tendsto).const_mul_atTop (r := t / M) (by positivity)).eventually_ge_atTop 1] with i (o : 1 ≤ _ * (Q i : ℝ)) u v
  simp only [Width.len, Nat.lt_iff_add_one_le, Nat.le_floor_iff' (Nat.add_one_ne_zero _), mem_range, add_le_add_iff_right]; push_cast
  have d := one_pos.trans_le o
  have a := (div_le_iff₀ d).1 (Nat.le_ceil ((u + 1) / (t / M * Q i)))
  have b := (lt_div_iff₀ d).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (a := (u + 1) / (t / M * Q i)) (by positivity)))
  have e : M * (t / M * Q i) = t * Q i := by field_simp
  exact fun l => ⟨⌈(u + 1) / (t / M * Q i)⌉₊, Nat.ceil_le.2 ((div_le_iff₀ d).2 (by linear_combination l - e + 2 * d.le + v.cast_nonneg (α := ℝ))),
    by linear_combination a, by linear_combination l + b.le + o⟩

theorem step_mem (z : 0 ≤ t) (l : t ≤ 1) {k} (m : k ∈ range (M + 1)) : t * (k / M) ∈ Set.Icc 0 1 ∧ t * (1 - k / M) ∈ Set.Icc 0 1 ∧
    ∀ (Q : Width σ) i, Q.len (t * (k / M)) i + Q.len (t * (1 - k / M)) i ≤ Q.len t i := by
  have a : 0 ≤ (k / M : ℝ) := by positivity
  have b : (k / M : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (mem_range_succ_iff.1 m)) M.cast_nonneg
  exact ⟨⟨by positivity, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, fun Q i => (Q.len_add_le (by positivity) (by nlinarith) i).trans (Q.len_mono (by linarith) i)⟩

variable [Q.Linear] (p : 0 < Q.scale)
include p

theorem rankExcess_slab_ker_le (z : 0 ≤ s) (o : s ≤ t) (l : t ≤ 1) (c c') : exc ⊤ (homogeneousPartsMap P c c' s t).ker ≤ t * (t - s) := by
  rw [← Lin.Map.rk_image]
  refine (rk_mono ((Stands.top P).image_homogeneousParts_le p z o l (.X_pow (Q.ratio_const 0)) (Q.ratio_len (z.trans o))
    (.of_forall fun i f _ _ d ⟨_, _⟩ => ⟨by simp, degree_coeff_cone (by omega)⟩))).trans ((rk_mono (inf_le_inf_right _ inf_le_left)).trans_eq ?_)
  rw [(On.indep F.on_polys (on_kernel F' (by simp) ..) P.disjoint).rk_inf, F.rk_polys (z.trans o) (by simpa), F'.rk_kernel (by simp) z o (by simpa)]

variable (z : 0 < t) (l : t ≤ 1) (m : 2 ≤ M)
include z l m

theorem dist_triangle_le : dist (triangle P t) ((range (M + 1)).sup fun k => F.polys Unit (t * (k / M)) ⊓ F'.polys Unit (t * (1 - k / M))) ≤ 2 / M := by
  have st (k) (m : k ∈ range (M + 1)) := (stands_left P (Q.ratio_len (step_mem (σ := σ) z.le l m).1.1)).inf (stands_right P (Q.ratio_len (step_mem (σ := σ) z.le l m).2.1.1))
  have o : t * (1 - 2 / M) ≤ t := mul_le_of_le_one_right z.le (sub_le_self _ (by positivity))
  have hi := Finset.sup_le fun k m => (st k m).le (stands_triangle P t) <| .of_forall fun i f _ h => degree_iff.2 fun u v x =>
    (add_lt_add (h.1 u v x) (h.2 u v x)).trans_le ((step_mem z.le l m).2.2 Q i)
  have lo := (stands_triangle P (t * (1 - 2 / M))).le_sup st <| (exists_step Q z m).mono fun i e f mem h => by
    rw [← rem₂_of_mem mem, ← sum_coeff₂]
    refine sum_mem fun u _ => (eq_or_ne (coeff₂ u.1 u.2 f) 0).elim (by simp +contextual) fun x => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨tmul_mem_rect (one_dvd _) (one_dvd _) (by simp) (by simp), (e _ _ (degree_iff.1 h _ _ x)).imp fun k => .imp_right (by simp +contextual)⟩
  rw [dist_comm, dist_of_le hi]
  grw [← lo, triangle_eq P o l, ← rankExcess_eq_sub_inf, le_top (a := triangle P t),
    rankExcess_slab_ker_le P p (s := t * (1 - 2 / M)) (step_mem (σ := σ) (k := 2) z.le l (by grind)).2.1.1 o l]
  exact le_of_eq_of_le (b := t ^ 2 * (2 / M)) (by ring) (mul_le_of_le_one_left (by positivity) (pow_le_one₀ z.le l))

theorem dist_order_le [Fintype α] [DecidableEq α] (c : α → Qbar) :
    dist (order P c t) ((range (M + 1)).inf fun k => box F F' c (t * (k / M)) (t * (1 - k / M))) ≤ (Fintype.card α * t) ^ 2 * (2 / M) := by
  have st (k) (m : k ∈ range (M + 1)) := stands_boxes P p c (step_mem (σ := σ) z.le l m).1 (step_mem (σ := σ) z.le l m).2.1
  have o : t * (1 - 2 / M) ≤ t := mul_le_of_le_one_right z.le (sub_le_self _ (by positivity))
  have lo := Finset.le_inf fun k m => (stands_order P c l).le (st k m) <| .of_forall fun i f _ h u j x j' y =>
    coeff_cone_eq_zero.1 (h u _ ((add_lt_add x y).trans_le ((step_mem z.le l m).2.2 Q i))) j j' rfl
  have hi := (Stands.finsetInf (S := (range (M + 1)).attach) fun k => st k k.2).le (stands_order P c (o.trans l)) <| (exists_step Q z m).mono
    fun i e f _ h u d x => coeff_cone_eq_zero.2 fun j j' y => let ⟨k, m, a, b⟩ := e j j' (y ▸ x); h ⟨k, m⟩ (mem_attach ..) u j a j' b
  rw [inf_attach (f := fun k : ℕ => box F F' c (t * (k / M)) (t * (1 - k / M)))] at hi
  rw [dist_of_le lo]
  grw [hi, order_eq P c o l, ← rankExcess_eq_sub_inf, show order P c _ ≤ univ.inf fun _ : α × α => ⊤ by simp, exc_finsetInf_le_sum₂,
    sum_le_sum fun u _ => rankExcess_slab_ker_le P p (s := t * (1 - 2 / M)) (step_mem (σ := σ) (k := 2) z.le l (by grind)).2.1.1 o l _ _]
  apply le_of_eq; simp; ring

omit p z l m in
include P in
theorem box_eq {S : Finset α} {c : α → Qbar} (i : Set.InjOn c S) (s t) :
    box F F' (fun u : S => c u) s t = (F.model 1 S c fun _ => s) ⊔ F'.model 1 S c fun _ => t := by
  have d : (S : Set α).Pairwise fun t u => Distinct (Adm (τ := σ)) (c t) (c u) := fun t a u b n => by simpa using i.ne a b n
  unfold box
  refine le_antisymm (P.le_model_sup (by simp) (by simp) d d fun t a u b => ?_) (Finset.le_inf fun u _ => ?_)
  · exact inf_le_of_le (mem_univ ((⟨t, a⟩, ⟨u, b⟩) : S × S)) (by dsimp only; rfl)
  rw [F.model_eq_finsetInf (by simp) d, F'.model_eq_finsetInf (by simp) d]
  exact sup_le_sup (inf_le_of_right_le (inf_le_of_le u.1.2 le_rfl)) (inf_le_of_right_le (inf_le_of_le u.2.2 le_rfl))

end Grand.Tangent

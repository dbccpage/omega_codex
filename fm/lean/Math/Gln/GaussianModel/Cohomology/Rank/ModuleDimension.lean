import Gln.GaussianModel.Cohomology.Rank.Basic

noncomputable section
namespace GaussianCohomology.Dimension
open Function Submodule
open scoped ENNReal
variable {R L M N : Type} [Ring R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {A B : Submodule R M} {x : M}
  {l m : List M}

variable (R) in
def sp (l : List M) : Submodule R M := span R {x | x ∈ l}

@[simp] theorem listSpan_nil : sp R ([] : List M) = ⊥ := by simp [sp]
@[simp] theorem listSpan_cons : sp R (x :: l) = (R ∙ x) ⊔ sp R l := by rw [sp, sp, ← span_insert]; congr 1; simp [Set.ext_iff]
@[simp] theorem listSpan_append : sp R (l ++ m) = sp R l ⊔ sp R m := by induction l <;> simp [*, sup_assoc]
@[simp] theorem listSpan_map (f : M →ₗ[R] N) : sp R (l.map f) = (sp R l).map f := by induction l <;> simp [*, map_span]
theorem fg_listSpan (l : List M) : (sp R l).FG := fg_span l.finite_toSet
theorem exists_listSpan_eq (h : A.FG) : ∃ l, sp R l = A := let ⟨s, e⟩ := h; ⟨s.toList, by simpa [sp]⟩

variable [Norm R]

def ord (A : Submodule R M) (x : M) : ℝ≥0∞ := ⨅ p : {p : R // x - p • x ∈ A}, .ofReal ‖p.1‖

@[simp] def sumOfOrders (A : Submodule R M) : List M → ℝ≥0∞
  | [] => 0
  | x :: l => ord A x + sumOfOrders (A ⊔ R ∙ x) l

variable (R M) in
def tot : ℝ≥0∞ := ⨆ l, sumOfOrders (⊥ : Submodule R M) l

def rk (f : M →ₗ[R] N) : ℝ≥0∞ := tot R f.range

theorem ord_le (p : R) (h : x - p • x ∈ A) : ord A x ≤ .ofReal ‖p‖ := iInf_le_of_le ⟨p, h⟩ le_rfl
theorem ord_anti (h : A ≤ B) : ord B x ≤ ord A x := le_iInf fun p => ord_le _ (h p.2)

theorem sumOrders_anti (h : A ≤ B) : sumOfOrders B l ≤ sumOfOrders A l := by
  induction l generalizing A B with
  | nil => rfl
  | cons x l k => exact add_le_add (ord_anti h) (k (sup_le_sup_right h _))

theorem sumOrders_append : sumOfOrders A (l ++ m) = sumOfOrders A l + sumOfOrders (A ⊔ sp R l) m := by induction l generalizing A <;> simp [*, sup_assoc, add_assoc]

theorem sumOrders_map (f : L →ₗ[R] M) (l : List L) : sumOfOrders A (l.map f) = sumOfOrders (A.comap f) l := by
  induction l generalizing A with
  | nil => rfl
  | cons x l k =>
    rw [List.map_cons, sumOfOrders, k, sumOfOrders]
    congr 1
    · simp [ord, iInf_subtype]
    · congr 1; ext y; simp [sup_comm _ (R ∙ _), mem_sup, mem_span_singleton, ← eq_sub_iff_add_eq']

theorem iInf_sumOrders_le {ι : Type*} [Nonempty ι] {A : ι → Submodule R M} (d : Directed (· ≤ ·) A) : ⨅ i, sumOfOrders (A i) l ≤ sumOfOrders (⨆ i, A i) l := by
  induction l generalizing A with
  | nil => simp
  | cons x l k =>
    simp only [sumOfOrders]
    rw [← ENNReal.iInf_add_iInf fun i j => (d i j).imp fun _ h => add_le_add (ord_anti h.1) (sumOrders_anti (sup_le_sup_right h.2 _)), iSup_sup]
    refine add_le_add (le_iInf fun p => ?_) (k (d.mono_comp _ (g := (· ⊔ R ∙ x)) fun _ _ h => sup_le_sup_right h _))
    obtain ⟨i, h⟩ := (mem_iSup_of_directed A d).1 p.2
    exact iInf_le_of_le i (ord_le _ h)

theorem iInf_sumOrders_range_le (f : L →ₗ[R] M) : ⨅ m, sumOfOrders ((sp R m).map f) l ≤ sumOfOrders f.range l :=
  (iInf_sumOrders_le fun a b => ⟨a ++ b, by simp⟩).trans (sumOrders_anti (by rintro _ ⟨x, rfl⟩; exact mem_iSup_of_mem [x] ⟨x, subset_span (by simp), rfl⟩))

theorem tot_eq (f : M →ₗ[R] N) (s : Surjective f) : tot R N = ⨆ l, sumOfOrders f.ker l := by simp [tot, ← s.list_map.iSup_comp, sumOrders_map]
theorem rk_eq (f : M →ₗ[R] N) : rk f = ⨆ l, sumOfOrders f.ker l := by rw [rk, tot_eq _ f.surjective_rangeRestrict, f.ker_rangeRestrict]
theorem rk_of_surjective (f : M →ₗ[R] N) (s : Surjective f) : rk f = tot R N := (rk_eq f).trans (tot_eq f s).symm
theorem rk_of_injective (f : M →ₗ[R] N) (i : Injective f) : rk f = tot R M := by rw [rk_eq, f.ker_eq_bot_of_injective i, tot]
theorem rk_le_of_ker {f : M →ₗ[R] N} {g : M →ₗ[R] L} (h : g.ker ≤ f.ker) : rk f ≤ rk g := by simpa only [rk_eq] using iSup_mono fun _ => sumOrders_anti h
theorem rk_comp_le_right (g : M →ₗ[R] N) (f : L →ₗ[R] M) : rk (g ∘ₗ f) ≤ rk f := rk_le_of_ker (f.ker_le_ker_comp g)

theorem rk_comp_le_left (g : M →ₗ[R] N) (f : L →ₗ[R] M) : rk (g ∘ₗ f) ≤ rk g := by
  rw [rk_eq, rk_eq]; exact iSup_le fun l => le_iSup_of_le _ (sumOrders_map (A := g.ker) f l).ge

theorem rk_le (f : M →ₗ[R] N) : rk f ≤ tot R N := (rk_comp_le_left .id f).trans (rk_of_injective _ injective_id).le

theorem tot_le_fg : tot R M ≤ ⨆ (A : Submodule R M) (_ : A.FG), tot R A := iSup_le fun l => le_iSup₂_of_le _ (fg_listSpan l) <|
  le_iSup_of_le (l.attachWith (· ∈ sp R l) fun _ h => subset_span h) (by rw [← (sp R l).ker_subtype, ← comap_bot, ← sumOrders_map]; exact (congrArg _ (List.attachWith_map_subtype_val _)).ge)

variable [Neumann R]

theorem sumOrders_eq_zero (h : sp R l ≤ A) : sumOfOrders A l = 0 := by
  induction l generalizing A with
  | nil => rfl
  | cons x l k =>
    rw [listSpan_cons, sup_le_iff, span_singleton_le_iff_mem] at h
    simpa [k (le_sup_of_le_left h.2)] using ord_le (A := A) (x := x) 0 (by simpa using h.1)

theorem ord_swap (A : Submodule R M) (x y : M) : ord A x + ord (A ⊔ R ∙ x) y ≤ ord A y + ord (A ⊔ R ∙ y) x := by
  refine ENNReal.le_iInf_add_iInf fun ⟨q, hq⟩ ⟨p, hp⟩ => ?_
  obtain ⟨z, hz, _, m, e⟩ := mem_sup.1 hp
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 m
  obtain ⟨w, r⟩ := Neumann.regular (c * q)
  have h : (1 - p) • x - (c * q) • y ∈ A := by
    convert add_mem hz (smul_mem _ c hq) using 1; rw [sub_smul, one_smul, ← e, smul_sub, mul_smul]; abel
  refine (add_le_add (ord_le (p + c * q * (w * (1 - p))) ?_) (ord_le (q * (1 - w * (c * q))) ?_)).trans ?_
  · convert smul_mem _ (1 - c * q * w) h using 1
    rw [smul_sub, smul_smul, smul_smul, one_sub_mul _ (c * q), r]; simp [sub_smul, add_smul, mul_smul, sub_sub]
  · convert add_mem (mem_sup_left (sub_mem hq (smul_mem _ (q * w) h))) (mem_sup_right (smul_mem _ (q * w * (1 - p)) (mem_span_singleton_self x))) using 1
    simp only [mul_smul, sub_smul, smul_sub, one_smul]; abel
  · have F := Neumann.frobenius c q (1 - w * (c * q))
    rw [mul_one_sub (c * q), ← mul_assoc (c * q), r, sub_self, Neumann.norm_zero] at F
    simp only [← ENNReal.ofReal_add (Neumann.nonneg (R := R) _) (Neumann.nonneg (R := R) _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [Neumann.add_le p (c * q * (w * (1 - p))), Neumann.mul_le_left (c * q) (w * (1 - p))])

theorem orderSum_eq_of_perm (h : l.Perm m) : sumOfOrders A l = sumOfOrders A m := by
  induction h generalizing A with
  | nil => rfl
  | cons x _ k => simp [k]
  | swap x y l => simp only [sumOfOrders, ← add_assoc, (ord_swap A x y).antisymm (ord_swap A y x), sup_right_comm]
  | trans _ _ a b => exact a.trans b

theorem rank_eq_orderSum_ker (f : M →ₗ[R] N) (h : sp R l = ⊤) : rk f = sumOfOrders f.ker l := (rk_eq f).trans <| (le_iSup _ l).antisymm' <| iSup_le fun m =>
  le_self_add.trans (sumOrders_append.symm.trans ((orderSum_eq_of_perm (List.perm_append_comm (l₂ := l))).trans (by simp [sumOrders_append, h, sumOrders_eq_zero]))).le

theorem tot_exact {f : L →ₗ[R] M} {g : M →ₗ[R] N} (e : Exact f g) : tot R M = rk f + rk g := by
  have k (l : List L) (m) : sumOfOrders (⊥ : Submodule R M) (l.map f ++ m) = sumOfOrders f.ker l + sumOfOrders ((sp R l).map f) m := by simp [sumOrders_append, sumOrders_map]
  rw [rk_eq, rk_eq, e.linearMap_ker_eq]
  refine le_antisymm (iSup_le fun m => ?_) (ENNReal.iSup_add_iSup_le fun l m =>
    le_iSup_of_le _ ((add_le_add le_rfl (sumOrders_anti LinearMap.map_le_range)).trans (k l m).ge))
  refine le_trans ?_ (add_le_add le_rfl (le_iSup_of_le m (iInf_sumOrders_range_le f)))
  rw [ENNReal.add_iInf]
  exact le_iInf fun l => le_trans (by rw [← k, orderSum_eq_of_perm List.perm_append_comm, sumOrders_append]; exact le_self_add) (add_le_add (le_iSup _ l) le_rfl)

theorem rk_ring (f : R →ₗ[R] R) : rk f = .ofReal ‖f 1‖ := by
  have k (p : R) : 1 - p • 1 ∈ f.ker ↔ f 1 = p * f 1 := by rw [LinearMap.sub_mem_ker_iff, map_smul]; rfl
  obtain ⟨y, h⟩ := Neumann.regular (f 1)
  rw [rank_eq_orderSum_ker (l := [1]) f (by simp), sumOfOrders, sumOfOrders, add_zero]
  exact le_antisymm (Neumann.mul_quasi h ▸ ord_le _ ((k _).2 h.symm))
    (le_iInf fun p => ENNReal.ofReal_le_ofReal (by rw [(k _).1 p.2]; exact Neumann.mul_le_left ..))

theorem tot_zero [Subsingleton M] : tot R M = 0 := ENNReal.iSup_eq_zero.2 fun _ => sumOrders_eq_zero (Subsingleton.le ..)

@[simp] theorem rk_zero : rk (0 : M →ₗ[R] N) = 0 := by simp [rk_eq, sumOrders_eq_zero]
theorem rk_sub_rev (f g : M →ₗ[R] N) : rk (f - g) = rk (g - f) := by rw [← neg_sub, rk, LinearMap.range_neg, rk]

theorem rk_add_le (f g : M →ₗ[R] N) : rk (f + g) ≤ rk f + rk g := by
  refine ((rk_comp_le_right (f.range.subtype.coprod g.range.subtype) (f.rangeRestrict.prod g.rangeRestrict)).trans (rk_le _)).trans ?_
  rw [tot_exact (Exact.inl_snd (R := R)), rk_of_injective _ LinearMap.inl_injective]
  exact add_le_add le_rfl (rk_le _)

theorem rk_triangle (f g h : M →ₗ[R] N) : rk (f - h) ≤ rk (f - g) + rk (g - h) := by simpa using rk_add_le (f - g) (g - h)

end GaussianCohomology.Dimension

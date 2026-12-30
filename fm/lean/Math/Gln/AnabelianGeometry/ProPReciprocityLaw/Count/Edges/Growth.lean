import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Edges
open Filter Submodule

open Classical in
def monomials (T G : Finset ℂ) (k : ℕ) : Finset ℂ :=
  Finset.image₂ (fun (e : T → ℕ) y => (∏ t : T, t.val ^ e t) * y)
    (Fintype.piFinset fun _ => Finset.Iic k) G

variable {T G : Finset ℂ}

lemma mem_monomials {k : ℕ} {x : ℂ} : x ∈ monomials T G k ↔
    ∃ e : T → ℕ, (∀ t, e t ≤ k) ∧ ∃ y ∈ G, (∏ t : T, t.val ^ e t) * y = x := by
  simp only [monomials, Finset.mem_image₂, Fintype.mem_piFinset, Finset.mem_Iic]

lemma card_monomials_le (k : ℕ) : (monomials T G k).card ≤ (k + 1) ^ T.card * G.card :=
  (Finset.card_image₂_le _ _ _).trans (by simp)

lemma mul_mem_of_mem_span {S : Set ℂ} {W : Submodule ℚ ℂ} {z x : ℂ} (hx : x ∈ span ℚ S)
    (h : ∀ y ∈ S, z * y ∈ W) : z * x ∈ W :=
  (span_le (p := W.comap (LinearMap.mulLeft ℚ z))).2 h hx

lemma monomial_mul_mem {k k' : ℕ} {x : ℂ} (hx : x ∈ span ℚ (monomials T G k : Set ℂ)) (e : T → ℕ)
    (he : ∀ t, e t + k ≤ k') : (∏ t : T, t.val ^ e t) * x ∈ span ℚ (monomials T G k' : Set ℂ) := by
  refine mul_mem_of_mem_span hx fun z hz => subset_span ?_
  obtain ⟨e', he', y, hy, rfl⟩ := mem_monomials.1 hz
  exact mem_monomials.2 ⟨e + e', fun t => (Nat.add_le_add_left (he' t) _).trans (he t), y, hy, by
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_assoc]⟩

lemma eventually_mem_span {x : ℂ} (hx : x ∈ span (Algebra.adjoin ℚ (T : Set ℂ)) (G : Set ℂ)) :
    ∀ᶠ k in atTop, x ∈ span ℚ (monomials T G k : Set ℂ) := by
  classical
  induction hx using span_induction with
  | mem y hy => exact .of_forall fun k => subset_span (mem_monomials.2 ⟨0, by simp, y, hy, by simp⟩)
  | zero => simp
  | add x y _ _ hx hy => filter_upwards [hx, hy] with k using add_mem
  | smul a x hx h =>
    clear hx
    obtain ⟨a, ha⟩ := a
    change ∀ᶠ k in atTop, a * x ∈ _
    induction ha using Algebra.adjoin_induction generalizing x with
    | mem t ht =>
      obtain ⟨k, hk⟩ := h.exists
      filter_upwards [eventually_ge_atTop (1 + k)] with k' hk'
      simpa using monomial_mul_mem (k' := k') hk (fun u => if u = ⟨t, ht⟩ then 1 else 0)
        fun u => by split_ifs <;> omega
    | algebraMap q => exact h.mono fun k hk => Algebra.smul_def q x ▸ smul_mem _ q hk
    | add a b _ _ ha hb =>
      filter_upwards [ha x h, hb x h] with k h₁ h₂ using add_mul a b x ▸ add_mem h₁ h₂
    | mul a b _ _ ha hb => exact mul_assoc a b x ▸ ha _ (hb x h)

variable {ι : Type} [Finite ι] (x : ι → ℂ)

lemma exists_growth_of_isIntegral (hx : ∀ i, IsIntegral (Algebra.adjoin ℚ (T : Set ℂ)) (x i)) :
    ∃ C, ∀ δ, ∃ B : Finset ℂ, B.card ≤ C * (δ + 1) ^ T.card ∧
      ∀ s : Fin δ → ι, ∏ a, x (s a) ∈ span ℚ (B : Set ℂ) := by
  obtain ⟨G, hG⟩ := fg_adjoin_of_finite (Set.finite_range x) (Set.forall_mem_range.2 hx)
  have h₁ := eventually_mem_span (hG.ge (Subalgebra.one_mem _))
  have h₂ (i : ι) (y : G) := eventually_mem_span (hG.ge (Subalgebra.mul_mem _
    (Algebra.subset_adjoin (Set.mem_range_self i)) (hG.le (subset_span y.2))))
  obtain ⟨k, h₁, h₂⟩ := (h₁.and (eventually_all.2 fun i => eventually_all.2 (h₂ i))).exists
  refine ⟨(k + 1) ^ T.card * G.card, fun δ => ⟨monomials T G (k * (δ + 1)), ?_, ?_⟩⟩
  · refine (card_monomials_le _).trans ?_
    rw [mul_right_comm, ← mul_pow]
    gcongr
    nlinarith
  induction δ with
  | zero => simpa using h₁
  | succ δ ih =>
    intro s
    rw [Fin.prod_univ_succ]
    refine mul_mem_of_mem_span (ih _) fun z hz => ?_
    obtain ⟨e, he, y, hy, rfl⟩ := mem_monomials.1 hz
    rw [mul_left_comm]
    exact monomial_mul_mem (h₂ _ ⟨y, hy⟩) e fun t => by linarith [he t]

theorem exists_growth (hx : ∀ i, x i ∈ algebraicOver T) :
    ∃ C, ∀ (δ : ℕ) (z : ℂ), ∃ B : Finset ℂ, B.card ≤ C * (δ + 1) ^ T.card ∧
      ∀ s : Fin δ → ι, z * ∏ a, x (s a) ∈ span ℚ (B : Set ℂ) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨y, hy, h⟩ : ∃ y : Algebra.adjoin ℚ (T : Set ℂ), y ≠ 0 ∧
      ∀ i, IsIntegral (Algebra.adjoin ℚ (T : Set ℂ)) (y • x i) := by
    choose y hy h using fun i =>
      (IntermediateField.isAlgebraic_adjoin_iff.1 (hx i)).exists_integral_multiple
    refine ⟨∏ i, y i, Finset.prod_ne_zero_iff.2 fun i _ => hy i, fun i => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
    exact (h i).smul _
  obtain ⟨C, hC⟩ := exists_growth_of_isIntegral (fun i => y.val * x i) h
  refine ⟨C, fun δ z => ?_⟩
  obtain ⟨B, hB, h⟩ := hC δ
  refine ⟨B.image (z / y.val ^ δ * ·), Finset.card_image_le.trans hB, fun s => ?_⟩
  have hy : y.val ≠ 0 := by simpa using hy
  have : z * ∏ a, x (s a) = z / y.val ^ δ * ∏ a, y.val * x (s a) := by
    rw [Finset.prod_mul_distrib, Fin.prod_const]
    field_simp
  exact this ▸ mul_mem_of_mem_span (h s) fun w hw => subset_span (Finset.mem_image_of_mem _ hw)

end MainClauses.AnabelianReciprocity.ProP.Count.Edges

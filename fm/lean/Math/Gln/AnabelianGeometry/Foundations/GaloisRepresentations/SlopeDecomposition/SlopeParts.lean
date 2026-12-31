import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.UnitPowers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.FrobeniusPoints
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.SlopeParts
open TraceDivisibilityCharacters.KOfA TraceDivisibilityCharacters.KOfC TorsionDistinctUnits
variable {p : ℕ} [Fact p.Prime]
def UnitNormQuotientRoots (A : Multiset (PadicAlgCl p)) (w : PadicAlgCl p) : Multiset (PadicAlgCl p) := (A.map (· / w)).filter (‖·‖ = 1)
theorem unitNormQuotientRoots_sum (A : Multiset (PadicAlgCl p)) (w : PadicAlgCl p) : (UnitNormQuotientRoots A w).sum = (A.map fun a => if ‖a / w‖ = 1 then a / w else 0).sum := by
  unfold UnitNormQuotientRoots
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, ← ih, Multiset.filter_cons]; split_ifs <;> simp
theorem unitNormQuotientRoots_pow (A : Multiset (PadicAlgCl p)) (w : PadicAlgCl p) (i : ℕ) (hi : 1 ≤ i) : UnitNormQuotientRoots (A.map (· ^ i)) (w ^ i) = (UnitNormQuotientRoots A w).map (· ^ i) := by
  unfold UnitNormQuotientRoots
  have : (A.map (· ^ i)).map (· / w ^ i) = (A.map (· / w)).map (· ^ i) := by simp [div_pow]
  rw [this, Multiset.filter_map]
  congr 1
  exact Multiset.filter_congr fun x _ => by simp [pow_eq_one_iff_of_nonneg (norm_nonneg x) (by omega : i ≠ 0)]
theorem unitNormQuotientRoots_div_sum (A : Multiset (PadicAlgCl p)) (w v : PadicAlgCl p) (hv : ‖v‖ = 1) : (UnitNormQuotientRoots A (w / v)).sum = v * (UnitNormQuotientRoots A w).sum := by
  rw [unitNormQuotientRoots_sum, unitNormQuotientRoots_sum, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [norm_div, hv, div_one]
  split_ifs
  · rw [div_div_eq_mul_div]; ring
  · simp
theorem unitNormQuotientRoots_map_mul (A : Multiset (PadicAlgCl p)) (w : PadicAlgCl p) (hw : w ≠ 0) : (UnitNormQuotientRoots A w).map (w * ·) = A.filter (‖·‖ = ‖w‖) := by
  unfold UnitNormQuotientRoots
  rw [Multiset.filter_map, Multiset.map_map]
  have : ((w * ·) ∘ (· / w)) = id := by funext a; simp; field_simp
  rw [this, Multiset.map_id]
  exact Multiset.filter_congr fun x _ => by simp [div_eq_one_iff_eq (norm_ne_zero_iff.2 hw)]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {dg : (n : ℕ+) → G →* Multiplicative (ZMod n)} {I : Set G} {X : Type} {γ : X → G} {m : X → ℕ} {pw : X → ℕ → X}
omit [IsTopologicalGroup G] in
theorem ident (h5 : E5) (P : Pts dg I γ m pw) {ι κ : Type} [Fintype κ] (s : Finset ι) (y : ι → (PadicAlgCl p)ˣ) (c : ι → PadicAlgCl p)
    (A : X → Multiset (PadicAlgCl p)) (hA : ∀ x i, 1 ≤ i → A (pw x i) = (A x).map (· ^ i)) (U : κ → MatrixRepresentation₂ (PadicAlgCl p) G) (hU : ∀ i, (U i).HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p I))
    (a : κ → PadicAlgCl p) (ga : κ → (PadicAlgCl p)ˣ) (ρ : ℝ) (hρ : 0 ≤ ρ) (n₀ : ℕ)
    (H : ∀ x, n₀ ≤ m x → ‖(∑ k ∈ s, c k * (y k).1 ^ m x) * (A x).sum - ∑ i, a i * (ga i).1 ^ m x * (U i).tr (γ x)‖ ≤ ρ ^ m x)
    (w : (PadicAlgCl p)ˣ) (hw : ρ < ‖w.1‖) (x : X) : ∑ k ∈ s, c k * (UnitNormQuotientRoots (A x) ((w / y k).1 ^ m x)).sum =
      ∑ i, if ‖(ga i / w).1‖ = 1 then a i * ((ga i / w).1 ^ m x * (U i).tr (γ x)) else 0 := by
  have hm := P.pos x
  have := cut h5 s Finset.univ c a (fun k => (A x).map ((y k).1 ^ m x * ·)) (fun i => ((U i).charpolyRoots₂ (γ x)).map ((ga i).1 ^ m x * ·)) (ρ ^ m x) (by positivity) (n₀ + 1)
    (fun j hj => by
      have hj' : 1 ≤ j := by omega
      have := H (pw x j) (by rw [P.pw2 x j hj']; nlinarith)
      rw [P.pw2 x j hj', P.pw1 x j hj', hA x j hj'] at this
      simpa only [Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left, MatrixRepresentation₂.tr_pow, pow_mul, Finset.sum_mul, mul_assoc] using this)
    (fun z => if ‖z / w.1 ^ m x‖ = 1 then z / w.1 ^ m x else 0) (fun z hz => if_neg fun e => by
      rw [norm_div, div_eq_one_iff_eq (by simp), norm_pow] at e
      have := pow_lt_pow_left₀ hw hρ (by omega : m x ≠ 0)
      linarith)
  convert this using 2 with k _ i _
  · rw [unitNormQuotientRoots_sum, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun a _ => ?_
    have : a / (w / y k).1 ^ m x = (y k).1 ^ m x * a / w.1 ^ m x := by simp [div_pow]; field_simp
    simp only [this, Function.comp]
  · have h1 : (U i).tr (γ x) = (((U i).charpolyRoots₂ (γ x)).map id).sum := by simpa using MatrixRepresentation₂.tr_pow (U i) (γ x) 1
    rw [Multiset.map_map, Multiset.map_congr rfl (g := fun b => (if ‖(ga i / w).1‖ = 1 then (ga i / w).1 ^ m x else 0) * id b), Multiset.sum_map_mul_left, ← h1]
    · split_ifs <;> simp
    · intro b hb
      have : (ga i).1 ^ m x * b / w.1 ^ m x = (ga i / w).1 ^ m x * b := by simp [div_pow]; field_simp
      simp only [Function.comp, this, norm_mul, eq1 h5 _ (hU i) _ b hb, mul_one, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : m x ≠ 0), id]
      split_ifs <;> simp

omit [CompactSpace G] in
theorem twist (P : Pts dg I γ m pw) (Z : Subring (PadicAlgCl p)) (U : MatrixRepresentation₂ (PadicAlgCl p) G) (hU : U.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p I)) (u : PadicAlgCl p) (a : Z) :
    ∃ f ∈ TraceFunctionSpan I Z, ∀ x, f (γ x) = if ‖u‖ = 1 then a * (u ^ m x * U.tr (γ x)) else 0 := by
  by_cases hu : ‖u‖ = 1
  · obtain ⟨χ, h1, h2, -⟩ := exists_character_eq_pow_profiniteDegree dg (fun n => (P.sur n).2) (P.den.mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, P.deg x⟩)) u hu
      (KrasnerApproximation.exists_norm_pow_sub_one_le_of_isCompact u hu _ (cpt _ (fd1 u)) fun n => ⟨pow_mem (IntermediateField.mem_adjoin_simple_self _ u) n, by simp [hu]⟩)
    refine ⟨a • (U.tw χ).tr, Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, MatrixRepresentation₂.tw_in hU ⟨h1.1, h1.2.1, fun g hg => h1.2.2 g (P.ine g hg)⟩, rfl⟩), fun x => ?_⟩
    simp [hu, MatrixRepresentation₂.tw_tr, h2 _ _ (P.deg x), Subring.smul_def]
  · exact ⟨0, Submodule.zero_mem _, by simp [hu]⟩
omit [IsTopologicalGroup G] [CompactSpace G] in
theorem exists_mem_Sp_eq_mul_sum_of_Vr (Z : Subring (PadicAlgCl p)) {B : X → Multiset (PadicAlgCl p)} (h : IsVirtualEigenvalueFamily I γ B) (c : ℤ) : ∃ f ∈ TraceFunctionSpan I Z, ∀ x, f (γ x) = c * (B x).sum := by
  obtain ⟨U, U', a, b, e⟩ := h
  have h0 : ∀ U : MatrixRepresentation₂ (PadicAlgCl p) G, U.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p I) → U.tr ∈ TraceFunctionSpan I Z := fun U a => Submodule.subset_span ⟨_, a, rfl⟩
  refine ⟨c • (U.tr - U'.tr), zsmul_mem (sub_mem (h0 _ a) (h0 _ b)) _, fun x => ?_⟩
  have h1 : ∀ U : MatrixRepresentation₂ (PadicAlgCl p) G, U.tr (γ x) = (U.charpolyRoots₂ (γ x)).sum := fun U => by simpa using MatrixRepresentation₂.tr_pow U (γ x) 1
  simp [h1, ← e]

theorem main [TotallyDisconnectedSpace G] (h5 : E5) (hK : Key) (P : Pts dg I γ m pw) (Z : Subring (PadicAlgCl p)) (hZ : ∃ φ : Z →+ ℤ, φ 1 = 1)
    {ι κ : Type} [Fintype κ] (s : Finset ι) (y : ι → (PadicAlgCl p)ˣ) (c : ι → ℤ) (hs : s.Nonempty)
    (h : ∀ i ∈ s, ∀ k ∈ s, IsOfFinOrder (y i / y k) → i = k) (hc : ∀ k ∈ s, IsUnit (c k)) (A : X → Multiset (PadicAlgCl p)) (r : ℕ) (lo hi : ℝ) (hlo : 0 < lo) (hhi : 0 < hi)
    (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (hE : FiniteDimensional ℚ_[p] E) (hB : ∀ x, (A x).card ≤ r ∧ ∀ y ∈ A x, y ∈ E ∧ lo ^ m x ≤ ‖y‖ ∧ ‖y‖ ≤ hi ^ m x)
    (hA : ∀ x i, 1 ≤ i → A (pw x i) = (A x).map (· ^ i)) (U : κ → MatrixRepresentation₂ (PadicAlgCl p) G) (hU : ∀ i, (U i).HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p I))
    (a : κ → Z) (ga : κ → (PadicAlgCl p)ˣ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ∀ k ∈ s, ρ < lo * ‖(y k).1‖) (n₀ : ℕ)
    (H : ∀ x, n₀ ≤ m x → ‖(∑ k ∈ s, c k * (y k).1 ^ m x) * (A x).sum - ∑ i, a i * (ga i).1 ^ m x * (U i).tr (γ x)‖ ≤ ρ ^ m x) :
    ∃ (T : Finset ℝ) (π : ℝ → (PadicAlgCl p)ˣ) (B : ℝ → X → Multiset (PadicAlgCl p)), (∀ t ∈ T, IsVirtualEigenvalueFamily I γ (B t)) ∧ ∀ x, A x = ∑ t ∈ T, (B t x).map ((π t).1 ^ m x * ·) := by
  obtain ⟨k0, hk0, hmax⟩ := s.exists_max_image (fun k => ‖(y k).1‖) hs
  have np : ∀ u : (PadicAlgCl p)ˣ, 0 < ‖u.1‖ := fun u => norm_pos_iff.2 u.ne_zero
  set u := fun k => y k / y k0 with hu
  have u1 : ∀ k ∈ s, ‖(u k).1‖ ≤ 1 := fun k hk => by simpa [hu, div_le_one (np _)] using hmax k hk
  obtain ⟨η, ⟨η1, η2⟩, η3⟩ : ∃ η : ℝ, ((∀ k ∈ s, ‖(u k).1‖ ≠ 1 → ‖(u k).1‖ < η) ∧ η < 1) ∧ 0 < η := by
    have : ∀ᶠ η in nhds (1 : ℝ), ∀ k ∈ s, ‖(u k).1‖ ≠ 1 → ‖(u k).1‖ < η := (Filter.eventually_all_finset _).2 fun k hk => by
      by_cases e : ‖(u k).1‖ = 1
      · simp [e]
      · exact (lt_mem_nhds (lt_of_le_of_ne (u1 k hk) e)).mono fun _ h _ => h
    exact (((this.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 1))).and self_mem_nhdsWithin).and ((lt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds)).exists
  have ind : ∀ n : ℕ, ∃ T : Finset ℝ, ∀ π : (PadicAlgCl p)ˣ, lo ≤ ‖π.1‖ → hi * η ^ n < ‖π.1‖ →
      IsVirtualEigenvalueFamily I γ (fun x => UnitNormQuotientRoots (A x) (π.1 ^ m x)) ∧ (‖π.1‖ ∉ T → ∀ x, UnitNormQuotientRoots (A x) (π.1 ^ m x) = 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅, fun π _ h2 => ?_⟩
      have : ∀ x, UnitNormQuotientRoots (A x) (π.1 ^ m x) = 0 := fun x => Multiset.filter_eq_nil.2 fun b hb e => by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hb
        rw [norm_div, div_eq_one_iff_eq (by simp), norm_pow] at e
        have := pow_lt_pow_left₀ (by simpa using h2 : hi < ‖π.1‖) hhi.le (Nat.one_le_iff_ne_zero.1 (P.pos x))
        linarith [((hB x).2 z hz).2.2]
      exact ⟨⟨⟨0, 1⟩, ⟨0, 1⟩, fun u => u.elim0, fun u => u.elim0, fun x => by simp [this]⟩, fun _ => this⟩
    | succ n ih =>
      obtain ⟨T, hT⟩ := ih
      refine ⟨Finset.univ.image (fun i => ‖(ga i / y k0).1‖) ∪ (T ×ˢ s).image fun z => z.1 * ‖(u z.2).1‖, fun π h1 h2 => ?_⟩
      have low : ∀ k ∈ s.filter (fun k => ¬ ‖(u k).1‖ = 1), _ := fun k hk => hT (π / u k) (by
          rw [Units.val_div_eq_div_val, norm_div, le_div_iff₀ (np _)]
          exact (mul_le_of_le_one_right hlo.le (u1 k (Finset.mem_filter.1 hk).1)).trans h1) (by
          rw [Units.val_div_eq_div_val, norm_div, lt_div_iff₀ (np _)]
          refine lt_trans ?_ h2
          rw [pow_succ, ← mul_assoc]
          exact mul_lt_mul_of_pos_left (η1 k (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk).2) (by positivity))
      have id : ∀ x, (∑ k ∈ s.filter (fun k => ‖(u k).1‖ = 1), (c k : PadicAlgCl p) * (u k).1 ^ m x) * (UnitNormQuotientRoots (A x) (π.1 ^ m x)).sum =
          (∑ i, if ‖(ga i / (π * y k0)).1‖ = 1 then a i * ((ga i / (π * y k0)).1 ^ m x * (U i).tr (γ x)) else 0) -
          ∑ k ∈ s.filter (fun k => ¬ ‖(u k).1‖ = 1), c k * (UnitNormQuotientRoots (A x) ((π / u k).1 ^ m x)).sum := fun x => by
        rw [← ident h5 P s y (fun k => c k) A hA U hU (fun i => a i) ga ρ hρ n₀ H (π * y k0) (by
          rw [Units.val_mul, norm_mul]; exact (hρ' k0 hk0).trans_le (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) x,
          ← Finset.sum_filter_add_sum_filter_not s (fun k => ‖(u k).1‖ = 1)]
        have : ∀ k, π * y k0 / y k = π / u k := fun k => by rw [hu, div_div_eq_mul_div]
        simp only [this, add_sub_cancel_right, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Units.val_div_eq_div_val π, div_pow, unitNormQuotientRoots_div_sum _ _ _ (by rw [norm_pow, (Finset.mem_filter.1 hk).2, one_pow]), mul_assoc]
      have s0 : (s.filter fun k => ‖(u k).1‖ = 1).Nonempty := ⟨k0, by simp [hk0, hu]⟩
      have hd : ∀ i ∈ s.filter (fun k => ‖(u k).1‖ = 1), ∀ k ∈ s.filter (fun k => ‖(u k).1‖ = 1), IsOfFinOrder (u i / u k) → i = k :=
        fun i hi k hk e => h i (Finset.mem_filter.1 hi).1 k (Finset.mem_filter.1 hk).1 (by simpa [hu] using e)
      have bp : ∀ x i, 1 ≤ i → UnitNormQuotientRoots (A (pw x i)) (π.1 ^ m (pw x i)) = (UnitNormQuotientRoots (A x) (π.1 ^ m x)).map (· ^ i) := fun x i hi => by
        rw [hA x i hi, P.pw2 x i hi, pow_mul, unitNormQuotientRoots_pow _ _ _ hi]
      constructor
      · choose f f1 f2 using fun i => twist P Z (U i) (hU i) (ga i / (π * y k0)).1 (a i)
        choose! g g1 g2 using fun k hk => exists_mem_Sp_eq_mul_sum_of_Vr Z (low k hk).1 (c k)
        have := fd1 π.1
        refine virtual_of_weighted_power_sum hK P Z hZ _ u c s0 hd (fun k hk => ⟨hc k (Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2⟩) _ r (E ⊔ .adjoin _ {π.1}) inferInstance
          (fun x => ⟨(Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simpa using (hB x).1), fun b hb => ?_, bp x⟩)
          (∑ i, f i - ∑ k ∈ _, g k) (sub_mem (sum_mem fun i _ => f1 i) (sum_mem g1)) fun x => ?_
        · obtain ⟨hb, e⟩ := Multiset.mem_filter.1 hb
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hb
          exact ⟨div_mem (le_sup_left (a := E) ((hB x).2 z hz).1) (pow_mem (le_sup_right (a := E) (IntermediateField.mem_adjoin_simple_self _ _)) _), e⟩
        · rw [id, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_congr rfl fun k hk => g2 k hk x]
          simp only [f2]
      · intro hn x
        refine cancel _ (fun k => u k ^ m x) (fun k => c k) s0 (pow_ratio_finOrder_injective hd (P.pos x)) (fun k hk => by exact_mod_cast (hc k (Finset.mem_filter.1 hk).1).ne_zero) _ _
          (by simp [UnitNormQuotientRoots]) (by simp) fun j hj => ?_
        have := id (pw x j)
        rw [bp x j hj, Finset.sum_eq_zero (s := Finset.univ), Finset.sum_eq_zero (s := s.filter fun k => ¬ ‖(u k).1‖ = 1), P.pw2 x j hj] at this
        · simpa only [pow_mul, Units.val_pow_eq_pow_val, sub_zero, Multiset.map_zero, Multiset.sum_zero, mul_zero] using this
        · intro k hk
          rw [(low k hk).2 fun ht => hn (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(_, k), Finset.mem_product.2 ⟨ht, (Finset.mem_filter.1 hk).1⟩, ?_⟩))]
          · simp
          · rw [← norm_mul, ← Units.val_mul, div_mul_cancel]
        · refine fun i _ => if_neg fun e => hn (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩))
          rw [← one_mul ‖π.1‖, ← e, ← norm_mul, ← Units.val_mul]
          congr 2
          rw [mul_comm π, ← div_div, div_mul_cancel]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hlo hhi) η2
  rw [lt_div_iff₀' hhi] at hn
  obtain ⟨T, hT⟩ := ind n
  choose! π hπ using fun (t : ℝ) (h : ∃ π : (PadicAlgCl p)ˣ, ‖π.1‖ = t ∧ lo ≤ t) => h
  refine ⟨T.filter fun t => ∃ π : (PadicAlgCl p)ˣ, ‖π.1‖ = t ∧ lo ≤ t, π, fun t x => UnitNormQuotientRoots (A x) ((π t).1 ^ m x), fun t ht => ?_, fun x => ?_⟩
  · obtain ⟨e, e'⟩ := hπ t (Finset.mem_filter.1 ht).2
    exact (hT (π t) (e.symm ▸ e') (e.symm ▸ hn.trans_le e')).1
  · have hm : m x ≠ 0 := Nat.one_le_iff_ne_zero.1 (P.pos x)
    rw [Finset.sum_congr rfl fun t _ => unitNormQuotientRoots_map_mul _ _ (pow_ne_zero _ (π t).ne_zero)]
    ext b
    rw [Multiset.count_sum']
    by_cases hb : b ∈ A x
    · obtain ⟨v, rfl⟩ := IsAlgClosed.exists_pow_nat_eq b (P.pos x)
      have l : lo ≤ ‖v‖ := le_of_pow_le_pow_left₀ hm (norm_nonneg _) (by simpa using ((hB x).2 _ hb).2.1)
      have v0 : v ≠ 0 := norm_pos_iff.1 (hlo.trans_le l)
      have ex : ∃ π : (PadicAlgCl p)ˣ, ‖π.1‖ = ‖v‖ ∧ lo ≤ ‖v‖ := ⟨.mk0 v v0, rfl, l⟩
      rw [Finset.sum_eq_single_of_mem ‖v‖ (Finset.mem_filter.2 ⟨?_, ex⟩) fun t ht e => Multiset.count_filter_of_neg fun e' => e ?_,
        Multiset.count_filter_of_pos (by simp [(hπ _ ex).1])]
      · by_contra hh
        exact Multiset.filter_eq_nil.1 ((hT (.mk0 v v0) l (hn.trans_le l)).2 hh x) _ (Multiset.mem_map_of_mem _ hb) (by simp [v0])
      · rw [norm_pow, norm_pow, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm] at e'
        rw [e', (hπ t (Finset.mem_filter.1 ht).2).1]
    · simp [Multiset.count_filter, Multiset.count_eq_zero.2 hb]
end PadicSections.G.FunctionFieldLanglands.SlopeParts

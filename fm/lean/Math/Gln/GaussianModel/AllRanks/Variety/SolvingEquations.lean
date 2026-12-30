import Gln.GaussianModel.AllRanks.Variety.StructureModule
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F I E α ι β : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {n : ℕ} {ε r : ℝ}

theorem exists_trim [Countable I] [Fintype β] {U : Ultrafilter I} [GaussianFoundations.Unbounded (U : Filter I)] {κ : I → ℕ} (p : ∀ i, 0 < κ i) {z : β → I → F}
    (h : ∀ b, Ambient.mk K U κ (z b) = 0) :
    ∃ c : I → K, UltraPower.mk U c = 1 ∧ ∀ ε > 0, ∀ᶠ i in U, ∀ b, κ i * ‖cut K F (κ i) * (z b i * emb K F (c i))‖ ≤ ε := by
  refine (GaussianFoundations.exists_diagonal_pos (l := U) (A := fun _ => K) (p := fun ε i c => ‖c - 1‖ ≤ ε ∧ ∀ b, κ i * ‖cut K F (κ i) * (z b i * emb K F c)‖ ≤ ε)
    (fun ε q => ?_) fun _ l h => ⟨h.1.trans l, fun b => (h.2 b).trans l⟩).imp fun c h => ⟨?_, fun ε q => (h ε q).mono fun _ => And.right⟩
  · obtain ⟨δ, d, l⟩ := exists_pos_mul_lt q (Fintype.card β + 1)
    filter_upwards [eventually_all.2 fun b => (Ambient.mk_eq_zero.1 (h b)).eventually_lt_const d] with i h
    have k : (0 : ℝ) < κ i := by simpa using p i
    have this b : ∃ c : K, ‖c‖ < δ ∧ κ i * ‖cut K F (κ i) * z b i - op c • (cut K F (κ i) * z b i)‖ ≤ δ := by
      obtain ⟨y, r, z, e, l⟩ := exists_of_excess_lt ((lt_div_iff₀' k).2 (h b))
      rw [lt_div_iff₀' k] at l
      refine (exists_of_Rk_lt (e.trans_lt ((ENNReal.ofReal_lt_ofReal_iff d).2 (by nlinarith [norm_nonneg y])))).imp fun c h => ⟨h.1, ?_⟩
      obtain ⟨w, e⟩ : y ∣ _ := by simpa only [Submodule.span_empty, bot_sup_eq, mem_ideal] using h.2
      grw [e, rank_mul_le_left]; nlinarith
    choose c n e using this
    obtain ⟨w, f, m⟩ := exists_fix_all .univ c
    refine ⟨1 - w, ?_, fun b => le_trans ?_ ((e b).trans (by nlinarith [(Fintype.card β).cast_nonneg (α := ℝ)]))⟩
    · have := m.trans (Finset.sum_le_card_nsmul _ _ δ fun b _ => (n b).le); simp at this ⊢; linarith
    grw [← rank_mul_le_left (_ - op (c b) • _) (emb K F (1 - w))]
    simp [mul_sub, sub_mul, mul_assoc, ← map_mul, f]
  · rw [← map_one (UltraPower.mk U), UltraPower.mk_eq_mk, Metric.nhds_basis_closedBall.tendsto_right_iff]
    exact fun ε q => (h ε q).mono fun _ h => by simpa using h.1

variable (K) in
theorem exists_fullSupportLabelSampler [Serves K F] [Fintype α] (p : 0 < n) (z : α → F) : ∃ S : (α → F) →+ F, (∀ s z, ev s * S z = S fun a => ev s * z a) ∧
    (∀ A z, (∀ a, z a ∈ span Kᵐᵒᵖ (ev '' A)) → S z ∈ span Kᵐᵒᵖ (ev '' A)) ∧ (∀ z, ‖S z‖ ≤ ∑ a, n * ‖cut K F n * z a‖) ∧
      ∃ w, (∀ a, w ∣ cut K F n * z a) ∧ n * ‖w‖ ≤ ‖S z‖ := by
  obtain ⟨u, v, e⟩ : ∃ u v : Fin n → K, ∀ k l, v k * u l = if k = l then corner K n else 0 := by
    have := Fin.pos_iff_nonempty.1 p
    obtain ⟨E, e, -, r⟩ := exists_matrix_units K (Fin n)
    obtain ⟨a, b, h⟩ := exists_factor (x := corner K n) (y := E ⟨0, p⟩ ⟨0, p⟩) (by simp [r, corner_spec.2])
    exact ⟨(E · ⟨0, p⟩ * b), (a * E ⟨0, p⟩ ·), fun k l => by rw [mul_assoc, ← mul_assoc _ _ b, e]; simp [← h, mul_assoc]⟩
  obtain ⟨w, m, d⟩ := exists_sample K (finite_range (cut K F n * z ·))
  obtain ⟨y, i, k⟩ := exists_sample K (finite_range fun q : α × Fin n => od (emb K F (u q.2)) * (cut K F n * z q.1))
  obtain ⟨c, i⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 i
  refine ⟨.mk' (fun z => ∑ q, c q • (od (emb K F (u q.2)) * (cut K F n * z q.1))) (by simp [mul_add, add_mul, Finset.sum_add_distrib]), fun s z => ?_,
    fun A z m => sum_mem fun q _ => Submodule.smul_mem _ _ ?_, fun z => ?_, w, fun a => d _ ⟨a, rfl⟩, ?_⟩
  · simp [Finset.mul_sum, mul_assoc, (commute_evenEmbedding_oddEmbedding s _).left_comm]
  · have (c : K) {x : F} (m : x ∈ span Kᵐᵒᵖ (ev '' A)) : od (emb K F c) * x ∈ span Kᵐᵒᵖ (ev '' A) := map_oddEmbedding (emb K F) c ▸
      const_mul_mem ((lies_range_odd_oddEmbedding c).mono disjoint_halves.subset_compl_left) (forall_mem_image.2 fun s _ => lies_ev s) m
    exact this _ (this _ (m _))
  · exact (norm_sum_le_of_le _ fun q _ => rank_mul_le_mid ..).trans (by simp [Fintype.sum_prod_type])
  refine le_of_le_of_eq ?_ (congrArg norm i.symm)
  have a l : y ∣ od (emb K F (u l)) * w := (span_le (p := (ideal K y).comap (lmul K _))).2 (range_subset_iff.2 fun a => k _ ⟨(a, l), rfl⟩) m
  obtain ⟨x, b⟩ : cut K F n ∣ w := (span_le (p := ideal K _)).2 (range_subset_iff.2 fun a => dvd_mul_right ..) m
  replace b : cut K F n * w = w := by simp only [b, ← mul_assoc, ← map_mul, corner_spec.1]
  have := (Rk.mono_left (Y := ⊥) (X := .pi univ fun _ : Fin n => img w) <| by
    rw [← Submodule.iSup_map_single, iSup_le_iff]
    refine fun l => Submodule.map_le_iff_le_comap.2 (img_le.2 ⟨_, mem_img.2 (a l), funext fun k => ?_⟩)
    by_cases h : k = l <;> simp [← mul_assoc, ← map_mul, e, h, b]).trans
      ((Rk.map_bot (.pi fun k => DistribSMul.toLinearMap Fᵐᵒᵖ F (od (emb K F (v k)))) (img y)).trans_le (Rk.anti_right bot_le))
  rw [← Submodule.pi_univ_bot, Rk.pi] at this
  simpa using ENNReal.toReal_mono (by simp) this

namespace Pads

variable {X : Pads K E} [Fintype ι] {D : ι → Val E → ℝ}

theorem exists_limit {P : ℝ → ℕ → (ι → X.F) → Prop} (mono : ∀ {ε δ n b}, ε ≤ δ → P ε n b → P δ n b)
    (h : ∀ U : ι → Set (Set X.F), (∀ j, U j ∈ X.sections (D j)) → ∀ ε > 0, ∀ᶠ n in late, ∃ b, (∀ j, {b j} ∈ U j) ∧ P ε n b) :
    ∃ b : ι → ℕ → X.F, (∀ j, UltraPower.mk late (b j) ∈ X.𝒜 (D j)) ∧ ∀ ε > 0, ∀ᶠ n in late, P ε n (b · n) := by
  choose U basis using fun j => (X.sections (D j)).exists_antitone_basis
  obtain ⟨b, k⟩ := GaussianFoundations.exists_diagonal_nat (l := late) (A := fun _ => ι → X.F) (p := fun k n b => (∀ j, {b j} ∈ U j k) ∧ P (1 / (k + 1)) n b) fun k =>
    (h (U · k) (fun j => (basis j).mem k) _ (Nat.one_div_pos_of_nat (n := k))).mono fun n ⟨b, m, p⟩ =>
      ⟨b, fun _ l => ⟨fun j => (basis j).antitone l (m j), mono (by gcongr) p⟩⟩
  exact ⟨swap b, fun j => X.mk_mem ((basis j).1.tendsto_right_iff.2 fun m _ => (k m).mono fun _ h => h.1 j), fun ε p =>
    let ⟨m, l⟩ := exists_nat_one_div_lt p; (k m).mono fun _ h => mono l.le h.2⟩

theorem sum_mk (g b : ι → ℕ → F) : ∑ j, UltraPower.mk late (g j) * .mk late (b j) = .mk late fun n => ∑ j, g j n * b j n := by
  simp only [← map_mul, ← map_sum, Finset.sum_fn]; rfl

variable (X) in
def inside (w : ℕ × ℕ → X.F) : Submodule (Values K)ᵐᵒᵖ X.Amb := Ambient.lim _ _ fun q => (ideal K (w q)).comap (lmul K (cut K X.F (X.κ q.2)))

namespace Axioms

variable (h : X.Axioms) [Finite β] {g : β → ι → X.Lim} {p : ι → X.Lim}
include h

theorem exists_sections [Fintype α] {ξ : α → ι → X.Amb} (m : ∀ a j, ξ a j ∈ X.Γ (D j)) (e : ∀ a k, ∑ j, g k j • ξ a j = 0)
    (share : ∀ w, (∀ a, ∑ j, p j • ξ a j ∈ X.inside w) → ∀ ε > 0, ∀ᶠ q in iteratedPairUltrafilter, r ≤ X.κ q.2 * ‖w q‖ + ε) :
    ∃ b : ι → X.Lim, (∀ j, b j ∈ X.𝒜 (D j)) ∧ (∀ k, ∑ j, g k j * b j = 0) ∧ r ≤ ‖∑ j, p j * b j‖ := by
  have := Fintype.ofFinite β
  obtain ⟨g, rfl⟩ := (UltraPower.mk_surjective (F := X.F) late).comp_left.comp_left g
  obtain ⟨p, rfl⟩ := (UltraPower.mk_surjective (F := X.F) late).comp_left p
  suffices ∃ b : ι → ℕ → X.F, (∀ j, UltraPower.mk late (b j) ∈ X.𝒜 (D j)) ∧
      ∀ ε > 0, ∀ᶠ n in late, (∀ k, ‖∑ j, g k j n * b j n‖ ≤ ε) ∧ r ≤ ‖∑ j, p j n * b j n‖ + ε by
    obtain ⟨b, m, k⟩ := this
    refine ⟨_, m, fun c => (sum_mk ..).trans ((UltraPower.mk_eq_zero _).2 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε q =>
      (k ε q).mono fun _ h => by simpa using h.1 c)), le_of_forall_pos_le_add fun ε q => ?_⟩
    simp only [comp_apply, sum_mk]
    exact ge_of_tendsto ((UltraPower.tendsto_rank late _).add_const ε) ((k ε q).mono fun _ => And.right)
  refine exists_limit (P := fun ε n b => (∀ k, ‖∑ j, g k j n * b j‖ ≤ ε) ∧ r ≤ ‖∑ j, p j n * b j‖ + ε)
    (fun l h => ⟨fun k => (h.1 k).trans l, by linarith [h.2]⟩) fun U u ε q => ?_
  obtain ⟨t, t0, u⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => X.eventually_mem_sections (X.eventually_span (u j)))).exists
  choose z m k using fun a j => (X.space_eq (D j + t • X.H)).le (X.Γ_le_space t0 (fun _ => le_rfl) (m a j))
  have sum (s : ι → ℕ → X.F) a : ∑ j, UltraPower.mk late (s j) • ξ a j = Ambient.mk K _ _ fun q => ∑ j, ev (ev (s j q.1)) * z a j q := by
    simp only [← k, mk_smul, ← map_sum, Finset.sum_fn]
  obtain ⟨c, one, small⟩ := exists_trim (fun q : ℕ × ℕ => X.κ_pos q.2) fun b : α × β => (sum (g b.2) b.1).symm.trans (e ..)
  choose S comm mem norm w dvd le using fun q : ℕ × ℕ => exists_fullSupportLabelSampler K (X.κ_pos q.2) fun a => (∑ j, ev (ev (p j q.1)) * z a j q) * emb K X.F (c q)
  replace share := share w (fun a => ⟨_, (dvd · a), (Ambient.op_smul ..).symm.trans (by simp [one, sum])⟩) ε q
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt q (Fintype.card α)
  refine (eventually_pair_iff_eventually_eventually.1 (share.and (small δ d))).mono fun n k => ?_
  obtain ⟨i, ⟨share, small⟩, u⟩ := (k.and (eventually_all.2 fun j => (h.tendsto_pad _).eventually_mem (u j))).exists
  obtain ⟨γ, a⟩ := exists_move_on (GaussianFoundations.TestsBoundedBy.even.trans GaussianFoundations.TestsBoundedBy.even) (countable_range (Sum.elim (p · n) fun b : β × ι => g b.1 b.2 n))
  simp only [forall_mem_range, Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, ← move_move'] at a
  have eq {s : ι → X.F} (e : ∀ j, ev (ev (s j)) = γ • s j) : ‖∑ j, s j * γ⁻¹ • S (n, i) fun a => z a j (n, i) * emb K X.F (c (n, i))‖ =
      ‖S (n, i) fun a => (∑ j, ev (ev (s j)) * z a j (n, i)) * emb K X.F (c (n, i))‖ := by
    rw [← rank_smul γ]; simp only [Finset.smul_sum, smul_mul', smul_inv_smul, ← e, comm, ← map_sum, Finset.sum_fn, Finset.sum_mul, mul_assoc]
  refine ⟨_, fun j => ?_, fun k => (eq (a.2 k)).trans_le ?_, by rw [eq a.1]; linarith [le (n, i)]⟩
  · obtain ⟨σ, e⟩ := exists_move_on (GaussianFoundations.TestsBoundedBy.odd.trans GaussianFoundations.TestsBoundedBy.even) (X.finite_pad (D j + t • X.H) i).countable
    refine u j (σ⁻¹ * γ) _ (by simp) ?_
    have := copy_mem_span σ⁻¹ (mem (n, i) _ _ fun a => Submodule.smul_mem _ (op (c (n, i))) (m a j (n, i)))
    rw [image_image ev, image_congr (f := fun s => ev (od s)) fun s m => (move_move' ..).trans (e s m)] at this
    simpa [-image_smul, image_image, mul_smul] using this
  · exact (norm ..).trans ((Finset.sum_le_card_nsmul _ _ δ fun a _ => small (a, k)).trans (by simpa using l.le))

theorem share_one {t : ℚ} (p : 0 < t) {w} (l : X.space ((t : ℝ) • X.H) ≤ X.inside w) (q : 0 < ε) : ∀ᶠ q in iteratedPairUltrafilter, 1 ≤ X.κ q.2 * ‖w q‖ + ε := by
  obtain ⟨v, z, s⟩ := h.stable t p
  obtain ⟨c, d⟩ := h.dimLe ((t : ℝ) • X.H)
  filter_upwards [Ambient.eventually_cut_le (r := v * (ε / 2)) (fun _ => (X.finite_pad ..).image _) d z
    ((Rk.eq_zero ((X.space_eq _).ge.trans l)).trans_lt (by positivity)),
    tendsto_snd_pairFilter.eventually ((s v z).eventually_const_le (u := 1 - ε / 2) (by simp [z.ne', q]))] with i a b
  set c := lmul K (cut K X.F (X.κ i.2))
  have e Λ T : excess K Λ (c '' (ideal K (w i)).comap c) T ≤ ‖w i‖ := excess_le_norm (image_subset_iff.2 fun _ m => Submodule.mem_sup_right m)
  grw [← excess_image_oddEmbedding (X.finite_pad ..) finite_empty, excess_le_cut (X.κ_pos i.2) ((X.finite_pad ..).image _) (by simp),
    excess_triangle _ (c '' (ideal K (w i)).comap c), e] at b
  rw [mul_comm _ v, mul_assoc, mul_le_mul_iff_right₀ z, mul_comm v] at a
  linarith

theorem exists_solution {a : β → X.Lim} (e : ∀ᶠ n : ℕ in atTop, ∀ ξ ∈ X.Γ ((n : ℝ)⁻¹ • X.H), ∃ η : ι → X.Amb,
    (∀ j, η j ∈ X.Γ (D j + (n : ℝ)⁻¹ • X.H)) ∧ ∀ k, ∑ j, g k j • η j = a k • ξ) :
    ∃ b : ι → X.Lim, (∀ j, b j ∈ X.𝒜 (D j)) ∧ ∀ k, ∑ j, g k j * b j = a k := by
  choose g' hg using fun k j => UltraPower.mk_surjective late (g k j)
  choose a' ha using fun k => UltraPower.mk_surjective late (a k)
  have iff (b : ι → ℕ → X.F) k : ∑ j, g k j * .mk late (b j) = a k ↔ ∀ ε > 0, ∀ᶠ n in late, ‖∑ j, g' k j n * b j n - a' k n‖ ≤ ε := by
    simp [← hg, ← ha, sum_mk, UltraPower.mk_eq_mk, Metric.nhds_basis_closedBall.tendsto_right_iff]
  refine (exists_limit (D := D) (P := fun ε n b => ∀ k, ‖∑ j, g' k j n * b j - a' k n‖ ≤ ε) (fun l h k => (h k).trans l) fun U u ε q => ?_).elim
    fun b m => ⟨_, m.1, fun k => (iff b k).2 fun ε q => (m.2 ε q).mono fun _ h => h k⟩
  obtain ⟨s, s0, u⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => X.eventually_basis (u j))).exists
  choose δ d u using u
  obtain ⟨n, ⟨n0, e⟩, ⟨-, lt⟩, small⟩ := (((eventually_gt_atTop 0).and e).and (tendsto_inv_nat.eventually (Eventually.and (Ioo_mem_nhdsGT s0)
    (eventually_all.2 fun j => (h.tendsto_Rk (s • X.H)).eventually_lt_const (ENNReal.ofReal_pos.2 (d j)))))).exists
  obtain ⟨_, ξ, sp⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (h.fg_Γ ((n : ℝ)⁻¹ • X.H))
  choose η m e using fun c => e (ξ c) (sp.le (subset_span ⟨c, rfl⟩))
  obtain ⟨b, m, e, l⟩ := h.exists_sections (ι := Option ι) (D := (·.elim 0 D + (n : ℝ)⁻¹ • X.H)) (g := fun k j => j.elim (-a k) (g k)) (p := (·.elim 1 0))
    (ξ := fun c j => j.elim (ξ c) (η c)) (r := 1) (fun c => Option.forall.2 ⟨by simpa using sp.le (subset_span ⟨c, rfl⟩), m c⟩) (by simp [e]) fun w i ε =>
      h.share_one (t := (n : ℚ)⁻¹) (by simpa) ((X.space_le_Γ _).trans (by simpa [← sp, span_le, range_subset_iff] using i))
  obtain ⟨σ, k⟩ : IsUnit (b none) := isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one _).antisymm (by simpa using l))
  choose c hc using fun j => UltraPower.mk_surjective late (b (some j) * σ⁻¹.1)
  have near j := h.eventually_excess (s := c j) (D := s • X.H) (D' := D j + (2 * s) • X.H) <| lt_of_le_of_lt (by
    refine le_trans ((Rk.map_left ..).trans_le (Rk.mono (X.space_le_Γ _) ?_)) (h.Rk_map_le ⟨σ, k⟩ (by simpa using m none) _)
    rintro _ ⟨ξ, i, rfl⟩
    refine X.Γ_le_space (sub_pos.2 lt) (fun G => ?_) (mem_of_eq_of_mem (by simp [hc, ← k, ← mul_smul]) (m (some j) _ ξ i))
    dsimp; linarith) (small j)
  filter_upwards [eventually_all.2 near, eventually_all.2 fun k' => (iff c k').1 (by
    simpa [hc, ← mul_assoc, ← Finset.sum_mul, Units.mul_inv_eq_iff_eq_mul, k, neg_add_eq_zero, eq_comm (a := a k' * _)] using e k') ε q] with n a b
  exact ⟨(c · n), fun j => u j _ (by simp) (a j), b⟩

theorem exists_isUnit {ξ : ι → X.Amb} (scalar : ∀ k j s, Commute (g k j) s) (scalar' : ∀ j s, Commute (p j) s) (m : ∀ j, ξ j ∈ X.Γ (D j))
    (e : ∀ k, ∑ j, g k j • ξ j = 0) (n : ∑ j, p j • ξ j ≠ 0) :
    ∃ b : ι → X.Lim, (∀ j, b j ∈ X.𝒜 (D j)) ∧ (∀ k, ∑ j, g k j * b j = 0) ∧ IsUnit (∑ j, p j * b j) := by
  obtain ⟨z, k⟩ := Ambient.mk_surjective K _ _ (∑ j, p j • ξ j)
  obtain ⟨r, q, big⟩ : ∃ r > 0, ∀ᶠ q in iteratedPairUltrafilter, r ≤ size K (X.κ q.2) (z q) := by
    simpa [← k, Ambient.mk_eq_zero, Metric.tendsto_nhds, abs_of_nonneg, size_nonneg, Ultrafilter.frequently_iff_eventually] using n
  obtain ⟨b, m, e, l⟩ := h.exists_sections (α := Unit) (p := p) (r := r) (fun _ => m) (fun _ => e) fun w i ε q =>
    (big.and (Ambient.exists_of_mem (mem_of_eq_of_mem k (i ())) q)).mono <| by
      rintro i ⟨l, b, ⟨c, d⟩, e⟩
      grw [l, ← add_sub_cancel b (z i), size_add_le, e, size_le_norm, ← rank_mul_le_left (w i) c, ← d]; rfl
  let Z : Submodule (UltraPower K late)ᵐᵒᵖ X.Lim := {
    carrier := {x | ∃ b : ι → X.Lim, (∀ j, b j ∈ X.𝒜 (D j)) ∧ (∀ k, ∑ j, g k j * b j = 0) ∧ ∑ j, p j * b j = x}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := fun ⟨b, m, e, k⟩ ⟨c, n, f, l⟩ => ⟨b + c, fun j => add_mem (m j) (n j), by simp [mul_add, Finset.sum_add_distrib, e, f, k, l]⟩
    smul_mem' := fun c _ ⟨b, m, e, k⟩ => ⟨(b · * emb _ _ c.unop), fun j => by simpa using X.mul_mem (m j) (X.const_mem c.unop),
      by simp [← mul_assoc, ← Finset.sum_mul, e, k]⟩ }
  have left c : emb (UltraPower K late) X.Lim c * ∑ j, p j * b j ∈ Z := ⟨(emb _ _ c * b ·), fun j => by simpa using X.mul_mem (X.const_mem c) (m j),
    by simp [(scalar ..).left_comm, ← Finset.mul_sum, e], by simp [(scalar' ..).left_comm, ← Finset.mul_sum]⟩
  generalize ∑ j, p j * b j = x at left l
  have this (n : ℕ) : ∃ y ∈ Z, min 1 (n * r) ≤ ‖y‖ := by
    induction n with
    | zero => exact ⟨0, Z.zero_mem, by simp⟩
    | succ n i =>
      obtain ⟨y, m, i⟩ := i
      obtain ⟨w, reg⟩ := OpField.regular y
      have idem : y * w * (y * w) = y * w := by rw [← mul_assoc, reg]
      obtain ⟨c, e⟩ := exists_rank_mul_const (UltraPower K late) (1 - y * w) x
      obtain ⟨z, s, d⟩ := exists_sample (UltraPower K late) (toFinite {y, emb _ X.Lim c * x})
      obtain ⟨⟨u, a⟩, v, b⟩ : z ∣ y ∧ z ∣ emb _ X.Lim c * x := by simpa using d
      refine ⟨z, span_le.2 (pair_subset m (left c)) s, ?_⟩
      have := rank_mul_le_left ((1 - y * w) * z) v
      rw [mul_assoc, ← b, ← mul_assoc, e, rank_one_sub_mul idem (y := u * w) (by rw [← mul_assoc, ← a]), rank_one_sub idem, rank_mul_quasi reg] at this
      push_cast; grind
  obtain ⟨n, l⟩ := exists_nat_ge (1 / r)
  obtain ⟨_, ⟨b, m, e, rfl⟩, k⟩ := this n
  exact ⟨b, m, e, isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one _).antisymm (le_trans (le_min le_rfl ((div_le_iff₀ q).1 l)) k))⟩

end Axioms

end Pads

end Grand.Variety

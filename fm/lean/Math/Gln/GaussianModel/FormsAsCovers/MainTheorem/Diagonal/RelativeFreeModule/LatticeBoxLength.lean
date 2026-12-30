import Gln.GaussianModel.AllRanks.Variety.Pivot
import Gln.GaussianModel.AllRanks.Variety.Product
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.RuzsaCovering
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Defs

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Seeds

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set MulOpposite Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (Close)
open Toric (seg lin)
open Submodule (span subset_span span_le mem_sup mem_sup_left mem_sup_right)
open scoped Pointwise ENNReal

variable {K Ω F E ι : Type} [OpField K] [OpField F] [Consts K F] {W A A' G B V : Set F} {q g : F} {ε δ r r' r₀ s x k α Λ Γ : ℝ}

theorem exists_real (f : A.Finite) (Y) : ∃ r : ℝ, 0 ≤ r ∧ Rk (span Kᵐᵒᵖ A) Y = .ofReal r := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (Rk_ne_top f Y)).symm⟩

theorem tens_lmul (q : F) (A B : Set F) : tens ((q * ·) '' A) B = (ev q * ·) '' tens A B := by simp [tens_eq, image_image2, image2_image_left, mul_assoc]

theorem lmul_tens (q : F) (A B : Set F) : tens A ((q * ·) '' B) = (od q * ·) '' tens A B := by
  simp [tens_eq, image_image2, image2_image_right, (commute_evenEmbedding_oddEmbedding _ q).left_comm]

theorem single_tens (q : F) (B : Set F) : tens {q} B = (ev q * ·) '' (od '' B) := by rw [tens, image_singleton, singleton_mul]

theorem le_Rk_tens_of_excess (p : 0 < Λ) (f : A.Finite) (h : 1 - ε ≤ excess K Λ A ∅) (q y : F) : .ofReal (Λ * (‖q‖ - ‖y‖ - ε)) ≤ Rk (span Kᵐᵒᵖ (tens {q} A)) (ideal K y) := by
  rw [← excess_image_oddEmbedding f finite_empty, image_empty] at h
  simpa only [single_tens, norm_hom] using le_Rk_mul_image_of_excess p h (ev q) y

theorem liouville_few_of_tiling [Algebra ℚ K] [Serves K F] [Fintype ι] [Nonempty ι] {M : ι → F} (w : W.Finite) (a : A.Finite) (a' : A'.Finite) (fG : G.Finite) (b : B.Finite)
    (ann : Ann q g) (fix : ∀ i, Lies ∅ (M i)) (α0 : 0 < α) (Λ0 : 0 < Λ) (s0 : 0 < s) (hexcessA : 1 - ε ≤ excess K α A ∅) (hexcessALambda : 1 - ε ≤ excess K Λ A' ∅)
    (hexcessB : 1 - ε ≤ excess K (Fintype.card ι * Λ) B ∅) (fewG : HasFewFunctions K ε Γ G) (dA : Close K ε r₀ (tens W A) (od '' G)) (dg : Close K ε r₀ (tens {g} A') (od '' G))
    (sub : B ⊆ range M * G) (few : HasFewFunctions K δ (Fintype.card ι * r) (range M * (q * ·) '' W)) (lt : s * r + Γ + 2 * r₀ < x + Λ * (1 - 8 * ε - δ)) :
    HasFewFunctions K (x / α + 4 * ε) (x / s) ((q * ·) '' W) := by
  obtain ⟨⟨Γ0, y₁, n₁, hG⟩, ⟨r0, y₂, n₂, hA⟩, -, y₃, n₃, hg⟩ := And.intro (fewG.of (.move odd fG)) (And.intro dA dg)
  obtain ⟨y₄, l₁, l₂, n₄⟩ := exists_ideal_sup K y₁ y₂
  obtain ⟨y, l₄, l₃, n⟩ := exists_ideal_sup K y₄ y₃
  obtain ⟨t, ft, inside, size, σ, -, co, cover⟩ := exists_cover (K := K) (w.image (q * ·)) a finite_empty (ev q * y) s0.le (sub_pos.2 lt)
  rw [Submodule.span_empty, bot_sup_eq] at co cover
  obtain ⟨pos, y₅, n₅, hM⟩ := few.tens (⟨s0.le, 0, norm_zero.le, by simpa⟩ : HasFewFunctions K 0 s t)
  obtain ⟨z, l₅, l₆, nz⟩ := exists_ideal_sup K y₅ (ev q * y)
  have ny := rank_mul_le_right (ev q) y
  set Y := ideal K (ev q * y) with eY
  set 𝒳 := span Kᵐᵒᵖ (tens ((q * ·) '' W) t)
  have fq := finite_tens (finite_singleton q) fG
  obtain ⟨u, u0, eu : Rk 𝒳 Y = _⟩ := exists_real (finite_tens (w.image (q * ·)) ft) Y
  obtain ⟨⟨v, v0, ev'⟩, c, c0, ec⟩ := And.intro (exists_real fq Y) (exists_real fq (𝒳 ⊔ Y))
  have first : Λ * (‖g‖ - ‖y‖ - ε) + v ≤ Γ + r₀ := by
    grw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg Γ0 r0), ENNReal.ofReal_add Γ0 r0, ENNReal.ofReal_add_le, le_Rk_tens_of_excess Λ0 a' hexcessALambda g y, ← ev', single_tens q, eY,
      (ann.map ev).Rk_eq, ← hG, ← hg, l₁, l₄, l₃]
    refine le_trans ?_ (Rk.sup_left ..).le
    rw [sup_comm (span _ _), Rk.sup_left, sup_comm]
    exact add_le_add le_rfl (Rk.anti_right (sup_le_sup_right (span_le.2 (tens_subset.2 fun _ (e : _ = g) _ _ => e ▸ dvd_mul_right ..)) _))
  have second : u + c ≤ v + r₀ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg v0 r0), ENNReal.ofReal_add v0 r0, ENNReal.ofReal_add u0 c0, ← eu, ← ec, ← Rk.sup_left, sup_comm, Rk.sup_left, ev']
    grw [← hA, l₂, l₄, ← Rk.map_le (lmul K (ev q)) (span _ (tens W A)), Submodule.map_sup, map_ideal, ← span_lmul, ← span_lmul, ← single_tens, ← tens_lmul,
      ← span_le.2 (tens_subset_span subset_span inside)]
  have k0 : (0 : ℝ) < Fintype.card ι := by positivity
  have third : Fintype.card ι * Λ * (‖q‖ - ‖z‖ - ε) ≤ Fintype.card ι * c + Fintype.card ι * r * s := by
    have comm (i) (z : F) : Commute (M i) z := ((fix i).apart (Nominal.lies z) (empty_disjoint _)).commute
    have same (i J) : moveHom J (M i) = M i := (move_eq (g := 1) J (fix i) (by simp)).trans (one_smul ..)
    grw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add (by positivity) pos, le_Rk_tens_of_excess (mul_pos k0 Λ0) b hexcessB q z,
      Rk.triangle _ (span _ (tens (range M * (q * ·) '' W) t) ⊔ ideal K z), Rk.sup_self, ← hM]
    refine add_le_add (le_trans (Rk.mono_left ?_) ((Rk.iSup_le_sum (fun i => (span Kᵐᵒᵖ (tens {q} G)).map (lmul K (M i))) _).trans
      ((Finset.sum_le_card_nsmul _ _ (.ofReal c) fun i _ => ?_).trans (by simp [ENNReal.ofReal_mul])))) (Rk.anti_right l₅)
    · refine span_le.2 (tens_subset.2 fun _ e _ m => ?_)
      obtain ⟨_, ⟨i, rfl⟩, z, j, rfl⟩ := sub m
      exact Submodule.mem_iSup_of_mem i ⟨_, subset_span (mul_mem_tens e j), by rw [map_mul od, show od (M i) = _ from same ..]; exact (comm ..).left_comm _⟩
    grw [← ec, ← Rk.map_le (lmul K (M i)) _ (𝒳 ⊔ Y), Submodule.map_sup, ← l₆]
    gcongr
    · rw [← span_lmul, ← show ev (M i) = _ from same .., ← tens_lmul]; exact Submodule.span_mono (tens_mono (image_subset_image2_right ⟨i, rfl⟩) le_rfl)
    · rw [eY, map_ideal, (comm ..).eq]; exact ideal_mono (dvd_mul_right ..)
  replace third : Λ * (‖q‖ - ‖z‖ - ε) ≤ c + r * s := le_of_mul_le_mul_left (by linarith) k0
  have main : u + (x + Λ * (1 - 8 * ε - δ) - (s * r + Γ + 2 * r₀)) ≤ x := by
    have : Λ * (1 - 8 * ε - δ) ≤ Λ * (‖g‖ - ‖y‖ - ε + (‖q‖ - ‖z‖ - ε)) := mul_le_mul_of_nonneg_left (by linarith [ann.norm]) Λ0.le
    linarith
  have x0 : 0 ≤ x := by linarith
  replace main := (ENNReal.ofReal_add u0 (sub_pos.2 lt).le).ge.trans (ENNReal.ofReal_le_ofReal main)
  refine ⟨by positivity, σ, ?_, ?_⟩
  · have : α * (‖σ‖ - ‖ev q * y‖ - ε) ≤ x := by
      grw [← ENNReal.ofReal_le_ofReal_iff x0, le_Rk_tens_of_excess α0 a hexcessA σ (ev q * y), Rk.triangle _ (𝒳 ⊔ Y), cover, Rk.sup_self, eu, add_comm, main]
    linarith [(le_div_iff₀' α0).2 this]
  · grw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 s0).ne' (by simp), co, eu, main, ← ENNReal.ofReal_mul s0.le, mul_div_cancel₀ _ s0.ne']

variable [AddCommGroup E] [Module ℚ E] {Q : Val E → ℝ} {n e : ℕ}

theorem exists_tile [Fintype ι] (p : IsPolytope Q) (φ : ι → E) (z : 0 < n) {ψ : E} (h : lin ψ ≤ Q + (n : ℝ) • ∑ i, seg (φ i)) :
    ∃ j : ι → Fin n, lin (ψ - ∑ i, (j i).1 • φ i) ≤ Q + ∑ i, seg (φ i) := by
  classical
  simp only [Finset.smul_sum, Nat.cast_smul_eq_nsmul, ← Toric.seg_nsmul] at h
  generalize (Finset.univ : Finset ι) = s at h
  induction s using Finset.induction_on generalizing ψ with
  | empty => exact ⟨fun _ => ⟨0, z⟩, by simpa using h⟩
  | insert i s no ih =>
    rw [Finset.sum_insert no, add_left_comm, ← Toric.mem_points, Toric.points_add (by fun_prop) (by fun_prop)] at h
    obtain ⟨_, m, χ, l, rfl⟩ := h
    obtain ⟨⟨t, ⟨t0, t1⟩, rfl⟩, j, l⟩ := And.intro (Toric.mem_points_seg.1 m) (ih l)
    obtain ⟨k, a⟩ : ∃ k : Fin n, t * n - k.1 ∈ Icc (0 : ℚ) 1 := by
      rcases t1.eq_or_lt with rfl | t1
      · exact ⟨⟨n - 1, by omega⟩, by simp [z]⟩
      exact ⟨⟨⌊t * n⌋₊, (Nat.floor_lt (by positivity)).2 (mul_lt_of_lt_one_left (by positivity) t1)⟩, sub_nonneg.2 (Nat.floor_le (by positivity)),
        (Nat.self_sub_floor_lt_one _).le⟩
    refine ⟨Function.update j i k, le_of_eq_of_le ?_ ((add_le_add (Toric.mem_points_seg (φ := φ i) |>.2 ⟨_, a, rfl⟩) l).trans_eq (by rw [Finset.sum_insert no, add_left_comm]))⟩
    rw [← map_add, Finset.sum_insert no, Function.update_self, Finset.sum_congr rfl fun a m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m no)]]
    congr 1; dsimp only; module

theorem eventually_tiles [Fintype ι] (X : Pads K E) (p : IsPolytope Q) (φ : ι → E) (z : 0 < n) : ∀ᶠ m in late,
    X.pad (Q + (n : ℝ) • ∑ i, seg (φ i)) m ⊆ (range fun j : ι → Fin n => X.x (∑ i, (j i).1 • φ i)) * X.pad (Q + ∑ i, seg (φ i)) m := by
  filter_upwards [eventually_all.2 fun j : ι → Fin n => X.mem_grid (∑ i, (j i).1 • φ i)]
  rintro m h _ ⟨_, ⟨ψ, ⟨i, l⟩, rfl⟩, b, k, rfl⟩
  obtain ⟨j, l⟩ := exists_tile p φ z l
  exact ⟨_, ⟨j, rfl⟩, _, ⟨_, ⟨_, ⟨sub_mem i (h j), l⟩, rfl⟩, b, k, rfl⟩, by simp only [← mul_assoc, ← AddChar.map_add_eq_mul, add_sub_cancel]⟩

theorem HasFewFunctions.close : HasFewFunctions K δ r B → Close K ε r' A B → HasFewFunctions K (ε + δ) (r' + r) A := fun h k => by simpa [HasFewFunctions, Close] using k.trans (C := ∅) (by simpa [HasFewFunctions, Close] using h)

theorem HasFewFunctions.biUnion (s : Finset ι) {A : ι → Set F} {δ r : ι → ℝ} (h : ∀ i ∈ s, HasFewFunctions K (δ i) (r i) (A i)) : HasFewFunctions K (∑ i ∈ s, δ i) (∑ i ∈ s, r i) (⋃ i ∈ s, A i) := by
  induction s using Finset.cons_induction with
  | empty => simp [HasFewFunctions]
  | cons i s _ ih => simpa using (h i (by simp)).union (ih fun j m => h j (by simp [m]))

theorem close_lmul (l : F) : Close K ε r A B → Close K ε r ((l * ·) '' A) ((l * ·) '' B) := fun ⟨p, y, n, h⟩ =>
  ⟨p, l * y, (rank_mul_le_right ..).trans n, by grw [span_lmul, span_lmul, ← map_ideal, ← Submodule.map_sup, Rk.map_le, h]⟩

theorem close_map [OpField Ω] [Consts K Ω] (φ : Ω →+* F) (t : ∀ a, φ (emb K Ω a) = emb K F a) {A B : Set Ω} : Close K ε r A B → Close K ε r (φ '' A) (φ '' B) :=
  fun ⟨p, y, n, h⟩ => ⟨p, φ y, by simpa, (Rk_image_le (.id K) φ.toAddMonoidHom (by simp [t]) A fun _ m => let ⟨_, i, d⟩ := mem_share.1 m
    mem_share.2 ⟨_, map_mem_span (.id K) φ.toAddMonoidHom (by simp [t]) i, by simpa using map_dvd φ d⟩).trans h⟩

theorem HasFewFunctions.exists_exact : HasFewFunctions K δ r A → ∃ q g : F, Ann q g ∧ ‖g‖ ≤ δ ∧ Rk (span Kᵐᵒᵖ ((q * ·) '' A)) ⊥ ≤ .ofReal r := fun ⟨_, y, n, h⟩ =>
  let ⟨q, a⟩ := exists_ann y; ⟨q, y, a, n, by rwa [span_lmul, Rk.map_bot, a.ker]⟩

theorem Ann.under (h : Ann q g) (A : Set F) : Under K ‖g‖ A ((q * ·) '' A) := let ⟨a, b, o⟩ := h.one
  ⟨a, g, 1, le_rfl, fun x m => ⟨_, subset_span ⟨x, m, rfl⟩, b * x, by rw [one_smul, sub_eq_iff_eq_add', ← mul_assoc, ← mul_assoc, ← add_mul, o, one_mul]⟩⟩

theorem vol_mono (X : Variety K E e) : Monotone X.vol := fun _ _ l => ENNReal.toReal_mono (by simp [X.Rk_Γ]) (Rk.mono_left (X.Γ_mono l))

end FormsAsCovers.Summit.Diagonal.Seeds

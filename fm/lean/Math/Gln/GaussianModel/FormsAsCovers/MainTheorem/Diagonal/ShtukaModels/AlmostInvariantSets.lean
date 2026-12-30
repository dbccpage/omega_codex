import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ThickPointRank
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SharpLaw.GenericFibre
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Bounded

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Filter Topology Powers FormsAsCovers.Blur.Thick.Ladder
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open Grand.Volume (Counter Apt Exact tail)
open FormsAsCovers.Blur.True (Close)
open scoped Pointwise Grand.Volume

section
variable {k F : Type} [OpField k] [OpField F] [Consts k F] {𝓒 : Counter k F late} {W P : ℕ → Finset F} {κ : ℕ → ℝ} {ε v : ℝ}

theorem eventually_even (w : 𝓒.HasMult W v) (r : Volume.Reads k late 𝓒.tail P κ W) (z : 0 < v) (q : 0 < ε) :
    ∀ᶠ i in late, 1 - ε ≤ excess k (v * κ i) ↑(W i * P i) (∅ : Set F) ∧ Close k ε (v * κ i * (1 + ε)) ↑(W i * P i) (∅ : Set F) := by
  have p : 0 < v * (1 + ε) / ε := by positivity
  refine ((r.tendsto z).eventually_const_le (by nlinarith [w v z, min_self v])).and (((r.tendsto p).eventually_lt_const (u := ε) ?_).mono fun i l =>
    (Close.of_excess (mul_pos p (r.pos i)).le l).weaken le_rfl (le_of_eq (by field_simp)))
  exact lt_of_mul_lt_mul_left ((w _ p).trans_lt ((min_le_left ..).trans_lt (by rw [div_mul_cancel₀ _ q.ne']; nlinarith))) p.le

theorem excess_apart {S T : Finset F} (h : Volume.Sep S T) : excess k v (tens S T) (od '' (T : Set F)) = excess k v ↑(S * T) (T : Set F) := by
  obtain ⟨g, a, b⟩ := exists_tens h
  rw [← excess_copy (K := k) (Λ := v) g ((S * T : Finset F) : Set F) T, Finset.coe_mul, tens, ← Set.image_congr a, ← Set.image_congr b]
  exact congrArg (excess k v · _) (Set.image_mul (MulSemiringAction.toRingHom 𝔖 F g)).symm

variable (k) in
structure IsWide (ε μ : ℝ) (S A : Set F) : Prop where
  finite : A.Finite
  pos : 0 < μ
  large : 1 ≤ ε * μ
  many : 1 - ε ≤ excess k μ A ∅
  few : Close k ε (μ * (1 + ε)) A ∅
  keeps : excess k μ (tens S A) (od '' A) < ε

variable (wide : ∀ S : Finset F, ∀ ε > 0, ∃ μ A, IsWide k ε μ (S : Set F) A)
include wide

theorem isAmenable_of_wide : IsAmenable k F := isAmenable_of_systems fun S ε q => by
  obtain ⟨μ, A, h⟩ := wide S (ε / 3) (by positivity)
  have p := h.pos
  have up := Nat.le_ceil (μ * (1 + ε / 3))
  have le : μ ≤ ⌈μ * (1 + ε / 3)⌉₊ := up.trans' (by nlinarith)
  refine ⟨A, _, h.finite, by positivity, h.few.weaken (by linarith) up, le_excess fun y r z l => ?_, (Close.of_excess p.le h.keeps).weaken (by linarith) (by nlinarith)⟩
  have := h.many.trans (excess_le (r := r * (1 + 2 * (ε / 3))) (by positivity) (l.trans (ENNReal.ofReal_le_ofReal (by
    grw [Nat.ceil_lt_add_one (by positivity)]; nlinarith [h.large]))))
  obtain o | o := le_total r 1 <;> nlinarith [norm_nonneg y]

theorem exists_cofinal [Serves k F] {T : Set F} (count : T.Countable) (gen : Powers.Generates k T) :
    ∃ A : ℕ → Finset F, ∀ S : Finset F, ∀ ε > 0, ∀ᶠ m in atTop, Under k ε (S : Set F) (A m) := by
  obtain ⟨f, sub⟩ := Set.countable_iff_exists_subset_range.1 count
  choose μ A h using fun m : ℕ => wide (.image f (.range m)) _ (Nat.one_div_pos_of_nat (n := m))
  have small {ε : ℝ} (q : 0 < ε) := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q
  refine ⟨fun m => (h m).finite.toFinset, fun S ε q => ?_⟩
  obtain ⟨θ, z, under⟩ := exists_under k F q
  refine ((gen.eventually_le (P := A) (Λ := μ) (.of_forall fun m => ⟨(h m).finite, (h m).pos⟩) (fun ε q => ?_) (.id F) (fun _ => rfl) (fun s m ε q => ?_) S.finite_toSet z).and
    (small z)).mono fun m l => by simpa using under S.finite_toSet (h m).finite (h m).finite (h m).pos (by linarith [(h m).many]) (by simpa using l.1.trans_eq' (by rw [show ⇑(OpHom.id F) = id from rfl, Set.image_id]))
  · refine ⟨max 1 (4 / ε), le_max_left .., ((small (half_pos q)).and (small one_pos)).mono fun m l => ?_⟩
    have := (h m).pos
    grw [excess_le_close ((h m).few.weaken l.1 (mul_le_mul_of_nonneg_left (add_le_add le_rfl l.2) this.le)) (by positivity), ← le_max_right]
    field_simp; norm_num
  obtain ⟨i, rfl⟩ := sub m
  exact ((small q).and (eventually_gt_atTop i)).mono fun m l =>
    (drift_le_of_mem (Submodule.subset_span (Finset.mem_image_of_mem f (Finset.mem_range.2 l.2)))).trans ((h m).keeps.le.trans l.1)

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {φ : Powers.Flow k} {𝓣 : Smallness φ} {W X : ℕ → Sys Ω} {𝓢 : 𝓣.Stable late W}
  {E : Type} [AddCommGroup E] [Module ℚ E] {𝓜 : Volume.Monos E 𝓢.counter} {P : Set E} {d : ℕ} {ε : ℝ}

theorem exists_isWide (R : Rungs 𝓜 P d) (dim : 𝓢.D = d) (pos : d ≠ 0) (fills : Vol.Fills 𝓜 X P) (bounded : ∀ Y : Sys Ω, Y.Over k ⊤ → 𝓣.Bounded late fun _ => Y)
    (S : Finset (Op Ω)) (q : 0 < ε) : ∃ T ≥ (0 : ℚ), ∃ M, 𝓜.Below M (T • P) ∧ ∀ᶠ i in late, ∃ μ, IsWide (Op k.lin) ε μ (S : Set (Op Ω)) (M i) := by
  obtain ⟨Y, rep⟩ := Volume.exists_sys k (insert 1 S)
  obtain ⟨V, r, o, f⟩ := fills 1 one_pos
  have mult := R.hasMult one_pos f
  rw [Flow.along_one] at r; rw [Rat.cast_one, one_pow] at mult
  have sys : Count.Systems k late X := .of_forall fun i => (r i).over (Finset.one_subset.1 (o i))
  obtain ⟨δ, z, small⟩ := 𝓢.small sys zero_le_two (half_pos q)
  obtain ⟨T, tiny, T0, big⟩ := ((tendsto_inv_atTop_nhdsGT_zero.eventually (bounded Y (rep.over (Finset.mem_insert_self ..)) δ z)).and ((eventually_gt_atTop 0).and
    ((((tendsto_pow_atTop pos).comp (tendsto_ratCast_atTop_iff.2 tendsto_id)).const_mul_atTop q).eventually_ge_atTop 2))).exists
  obtain ⟨U, u, o', f⟩ := fills T T0
  obtain ⟨g, ap⟩ := Volume.exists_separatedFamilies_smul U fun _ => insert 1 S
  replace u i : Volume.Rep k _ ((g • U) i) := (u i).copy (g i)
  replace f := f.copy g; replace o' := Volume.one_le_copy o' g
  generalize g • U = U at *
  have v : 0 < (T : ℝ) ^ d := by positivity
  have le : U ≤ (fun _ => insert 1 S) * U := fun _ => Finset.subset_mul_right _ (by simp)
  have near := 𝓢.flow (N := φ.along T⁻¹ (fun _ => Y) * X) ((tiny.and sys).mono fun _ h => (𝓣.over h.1).mul h.2) zero_le_two T0
  rw [map_mul, φ.along_along_inv T0, dim, Real.rpow_natCast, mul_two, ← 𝓢.tail_eq (X := (fun _ => Y) * φ.along T X)
    (M := (fun _ => insert 1 S) * U) (fun i => rep.mul (u i) (ap.symm.1 i)) (o'.trans le) (by positivity)] at near
  obtain ⟨B, κ, one, null, reads⟩ := 𝓢.counter.bases (Set.countable_range ![U, (fun _ => insert 1 S) * U, V])
  replace reads i := (reads _ ⟨i, rfl⟩).1
  refine ⟨T, T0.le, U * B, f.below.of_sub (.of_base one null (reads 0).apart), ?_⟩
  filter_upwards [eventually_even (R.hasMult T0 f) (reads 0) v q, ((reads 2).tendsto two_pos).eventually_lt_const (show 𝓢.counter.tail V 2 < 1 by linarith [mult 2 two_pos, min_le_left (1 : ℝ) 2]),
    (R.hasMult T0 f).eventually_excess_lt (θ := ε) le (reads 0) (reads 1) v (by
      grw [near, small _ tiny, ← 𝓢.tail_eq r o two_pos, mult 2 two_pos, min_le_left]; nlinarith)] with i even large keeps
  have κ0 := (reads 0).pos i
  refine ⟨_, Finset.finite_toSet _, mul_pos v κ0, ?_, even.1, even.2, keeps.trans_le' ?_⟩
  · grw [← mul_assoc, ← show 2 ≤ ε * (T : ℝ) ^ d from big]
    exact le_of_not_ge fun l => large.not_ge ((Volume.tail_one (Finset.one_subset.1 (o.trans (Volume.le_mul_of_one one V) i))).ge.trans (excess_mono l le_rfl le_rfl))
  rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, ← excess_apart (T := U i * B i) ((ap.mul ((reads 1).apart.mono (Volume.le_mul_of_one o' _)).symm).symm.1 i)]
  exact excess_mono le_rfl (tens_mono (by simp) le_rfl) le_rfl

end FormsAsCovers.Summit.Diagonal.True

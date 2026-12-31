import Gln.GaussianModel.AllRanks.Variety.SystemProducts
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped ENNReal

variable {K F I M : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup M] [Module Kᵐᵒᵖ M] {U : Ultrafilter I} {κ : I → ℕ} {n : ℕ} {r Λ : ℝ}
  {S T : Set F}

theorem exists_generators {X Y : Submodule Kᵐᵒᵖ M} (g : X.FG) (p : 0 < n) (l : Rk X Y ≤ n) :
    ∃ z : Fin n → M, (∀ k, z k ∈ X) ∧ Rk X (span Kᵐᵒᵖ (range z) ⊔ Y) = 0 := by
  have := Module.Finite.iff_fg.2 g
  let C := Rk.closure (Y.comap X.subtype)
  obtain ⟨m, e, i, ⟨f⟩⟩ := ((tendsto_id.const_mul_atTop' p).eventually
    (Bezout.eventually_equiv (Saturated.quotient (Y := C) (Rk.closed_closure _)))).exists
  replace f : (X ⧸ C) ≃ₗ[Kᵐᵒᵖ] Fin n → Fin m → K ⧸ img e := f.trans ((LinearEquiv.funCongrLeft _ _ finProdFinEquiv).trans (.curry ..))
  obtain ⟨w, t⟩ := exists_eq_span (X := (⊤ : Submodule Kᵐᵒᵖ (Fin m → K ⧸ img e))) Module.Finite.fg_top
    (have := (saturated_img i).isLat; saturated_bot) <| by
      rw [← Rk.top_comap_subtype, ← Rk.closure_right, ← Rk.top_bot_quotient, Rk.congr f, ← Submodule.pi_top univ, ← Submodule.pi_univ_bot, Rk.pi] at l
      exact (ENNReal.mul_le_mul_iff_right (a := n) (by simpa using p.ne') (by simp)).1 (by simpa using l)
  choose z h using fun k => C.mkQ_surjective (f.symm (Pi.single k w))
  have u : C ⊔ span Kᵐᵒᵖ (range z) = ⊤ := (Submodule.map_mkQ_eq_top ..).1 <| top_unique fun x _ => by
    rw [← f.symm_apply_apply x, ← Finset.univ_sum_single (f x), map_sum]
    refine sum_mem fun k _ => ?_
    obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 (t.le (x := f x k) trivial)
    rw [← e, Pi.single_smul', map_smul, ← h]
    exact Submodule.smul_mem _ _ ⟨_, subset_span ⟨k, rfl⟩, rfl⟩
  refine ⟨(z ·), fun k => (z k).2, ?_⟩
  rw [← Rk.top_comap_subtype, ← u, ← Rk.le_closure_iff]
  refine sup_le (Rk.closure_mono (Submodule.comap_mono le_sup_right)) (le_trans ?_ (Rk.le_closure _))
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_span, ← range_comp]; exact le_sup_left

variable (K F) in
abbrev cut (n : ℕ) : F := od (emb K F (corner K n))

theorem excess_le_cut (p : 0 < n) (s : S.Finite) (t : T.Finite) :
    excess K Λ S T ≤ n * excess K Λ (lmul K (cut K F n) '' (ev '' S)) (lmul K (cut K F n) '' (ev '' T)) := by
  obtain ⟨a, b, e⟩ := exists_compression (x := corner K n) (n := n) (by simp [corner_spec.2, p.ne'])
  let A k (S : Set F) := (od (emb K F (a k)) * ·) '' (lmul K (cut K F n) '' (ev '' S))
  rw [← excess_ev s t]
  refine (excess_le_of_span (S' := ⋃ k, A k S) (image_subset_iff.2 fun s m => ?_) subset_span).trans <| (excess_iUnion ..).trans <|
    (Finset.sum_le_card_nsmul _ _ _ fun k _ => (excess_le_of_span (T' := A k T) subset_span ?_).trans (excess_lmul ..)).trans (by simp)
  · have : ev s = ∑ k, op (od (b k)) • (od (emb K F (a k)) * (cut K F n * ev s)) := by
      simpa [Finset.mul_sum, ← mul_assoc, ← (commute_evenEmbedding_oddEmbedding s _).eq, (commute_evenEmbedding_oddEmbedding s _).symm.right_comm] using congrArg (fun c => ev s * od (emb K F c)) e.symm
    rw [mem_preimage, this]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (subset_span (mem_iUnion.2 ⟨k, _, ⟨_, ⟨s, m, rfl⟩, rfl⟩, rfl⟩))
  · rintro _ ⟨_, ⟨_, ⟨s, m, rfl⟩, rfl⟩, rfl⟩
    refine mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (op (od (a k * corner K n))) (subset_span (mem_image_of_mem ev m)))
    simp [← (commute_evenEmbedding_oddEmbedding s _).eq, ← mul_assoc]

variable (K) in
def fat (n : ℕ) (T : Set F) (y : F) : Submodule Kᵐᵒᵖ F := span Kᵐᵒᵖ (ev '' T) ⊔ (ideal K (cut K F n * ev y)).comap (lmul K (cut K F n))

theorem ev_mem_span {s : F} (m : s ∈ span Kᵐᵒᵖ S) : ev s ∈ span Kᵐᵒᵖ (ev '' S) := map_mem_span (ev (F := K)) (ev (F := F)).toAddMonoidHom (by simp) m

theorem Rk_fat_le_inv_mul (n : ℕ) (S T : Set F) (y : F) :
    Rk (span Kᵐᵒᵖ (ev '' S)) (fat K n T y) ≤ .ofReal (n : ℝ)⁻¹ * Rk (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ T ⊔ ideal K y) := by
  have e : (fat K n T y) ⊔ (lmul K (cut K F n)).ker = fat K n T y := sup_eq_left.2 (le_sup_of_le_right (LinearMap.ker_le_comap _))
  rw [← e, ← Rk.map_map, Submodule.map_span]
  refine le_trans (Rk.mono_left (Submodule.span_mono (t := tens S {emb K F (corner K n)}) ?_)) (Rk_tens_le (Z := ⊥) ?_ (by simp [-Submodule.mem_map]) ?_)
  · rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩; exact mem_tens.2 ⟨s, m, _, rfl, (commute_evenEmbedding_oddEmbedding s _).eq⟩
  · rintro x m _ rfl
    obtain ⟨s, i, t, j, rfl⟩ := Submodule.mem_sup.1 m
    rw [(commute_evenEmbedding_oddEmbedding ..).eq, ← lmul_apply K]
    refine Submodule.mem_map_of_mem ?_
    rw [map_add]
    refine Submodule.add_mem_sup (ev_mem_span i) ?_
    rw [Submodule.mem_comap, mem_ideal, lmul_apply]; exact mul_dvd_mul_left _ (map_dvd ev j)
  · simpa [corner_spec.2] using Rk_smul_le (corner K n) (1 : F) ⊥

theorem mul_norm_cut_le (y : F) : n * ‖cut K F n * ev y‖ ≤ ‖y‖ := by
  grw [(evenEmbedding_apart_oddEmbedding y _).symm.rank_mul, norm_hom, norm_hom, OpHom.rank_map, corner_spec.2, ← mul_assoc, mul_inv_le_one, one_mul]

variable (K U κ) in
def DimLe (A B : I → Set F) (r : ℝ) : Prop := ∀ Λ > 0, ∀ ε > 0, ∀ᶠ i in U, Λ * excess K (κ i * Λ) (A i) (B i) ≤ r + ε

variable {A B : I → Set F}

theorem DimLe.near (h : DimLe K U κ A B r) {ε} (p : 0 < ε) :
    ∀ᶠ i in U, ∃ y : F, ‖y‖ ≤ ε ∧ Rk (span Kᵐᵒᵖ (A i)) (span Kᵐᵒᵖ (B i) ⊔ ideal K y) ≤ .ofReal (κ i * (r + ε)) := by
  obtain ⟨Λ, q, l⟩ := exists_pos_lt_mul p (r + ε)
  filter_upwards [h Λ q _ (half_pos p)] with i h
  obtain ⟨y, s, z, e, k⟩ := exists_of_excess_lt (K := K) (Λ := κ i * Λ) (S := A i) (T := B i) (c := (r + ε) / Λ) ((lt_div_iff₀' q).2 (by linarith))
  rw [lt_div_iff₀' q] at k
  exact ⟨y, by nlinarith, e.trans (by rw [mul_assoc]; gcongr; nlinarith [norm_nonneg y])⟩

theorem DimLe.of_near (p : 0 ≤ r) (h : ∀ ε > 0, ∀ᶠ i in U, ∃ y : F, ‖y‖ ≤ ε ∧
    Rk (span Kᵐᵒᵖ (A i)) (span Kᵐᵒᵖ (B i) ⊔ ideal K y) ≤ .ofReal (κ i * (r + ε))) : DimLe K U κ A B r := fun Λ q ε e => by
  filter_upwards [h (ε / (Λ + 1)) (by positivity)] with i ⟨y, n, l⟩
  grw [excess_le (r := (r + ε / (Λ + 1)) / Λ) (by positivity) (l.trans_eq (by rw [mul_assoc, mul_div_cancel₀ _ q.ne'])), n]
  exact le_of_eq (by field_simp; ring)

theorem dimLe_zero (h : ∀ ε > 0, ∀ᶠ i in U, excess K (κ i) (A i) (B i) ≤ ε) : DimLe K U κ A B 0 := .of_near le_rfl fun ε p =>
  (h _ (half_pos p)).mono fun i h =>
    let ⟨y, s, z, e, k⟩ := exists_of_excess_lt (h.trans_lt (half_lt_self p)); ⟨y, by linarith, e.trans (by gcongr; linarith [norm_nonneg y])⟩

theorem DimLe.exists_eventually_rk_fat_le_of_dimLe [GaussianFoundations.Unbounded (U : Filter I)] (h : DimLe K U κ A B r) :
    ∃ y : I → F, ∀ ε > 0, ∀ᶠ i in U, ‖y i‖ ≤ ε ∧ Rk (span Kᵐᵒᵖ (ev '' A i)) (fat K (κ i) (B i) (y i)) ≤ .ofReal (r + ε) := by
  refine GaussianFoundations.exists_diagonal_pos (A := fun _ => F) (p := fun ε i y => ‖y‖ ≤ ε ∧ Rk (span Kᵐᵒᵖ (ev '' A i)) (fat K (κ i) (B i) y) ≤ .ofReal (r + ε))
    (fun ε p => (h.near p).mono fun i ⟨y, n, l⟩ => ⟨y, n, ?_⟩) fun _ l h => ⟨h.1.trans l, h.2.trans (by gcongr)⟩
  grw [Rk_fat_le_inv_mul, l, ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_le_one]; simp

namespace Ambient

variable [Countable I] {X Y : I → Submodule Kᵐᵒᵖ F} {z w : I → F}

variable (K U κ) in
abbrev of (A : I → Set F) := lim U κ fun i => span Kᵐᵒᵖ (ev '' A i)

theorem mk_mem (h : ∀ i, z i ∈ X i) : mk K U κ z ∈ lim U κ X := ⟨z, h, rfl⟩

theorem of_empty : of K U κ (fun _ => (∅ : Set F)) = ⊥ := bot_unique <| by
  rintro _ ⟨z, m, rfl⟩; simp [show z = 0 from funext (by simpa using m)]

theorem lim_mono (h : ∀ i, X i ≤ Y i) : lim U κ X ≤ lim U κ Y := fun _ ⟨z, m, e⟩ => ⟨z, fun i => h i (m i), e⟩

theorem lim_sup : lim U κ (fun i => X i ⊔ Y i) = lim U κ X ⊔ lim U κ Y := by
  refine le_antisymm ?_ (sup_le (lim_mono fun _ => le_sup_left) (lim_mono fun _ => le_sup_right))
  rintro _ ⟨z, m, rfl⟩
  choose a i b j e using fun i => Submodule.mem_sup.1 (m i)
  exact Submodule.mem_sup.2 ⟨_, mk_mem i, _, mk_mem j, (map_add ..).symm.trans (congrArg _ (funext e))⟩

theorem exists_of_mem (h : mk K U κ z ∈ lim U κ X) {ε} (p : 0 < ε) : ∀ᶠ i in U, ∃ b ∈ X i, size K (κ i) (z i - b) ≤ ε :=
  let ⟨b, m, e⟩ := h; ((mk_eq_zero (z := z - b).1 (by simp [e])).eventually_le_const p).mono fun i l => ⟨b i, m i, l⟩

theorem exists_of_Rk_lt (h : Rk ((UltraPower K U)ᵐᵒᵖ ∙ mk K U κ z) (lim U κ X) < .ofReal r) : ∀ᶠ i in U, ∃ b ∈ X i, size K (κ i) (z i - b) ≤ r := by
  obtain ⟨a, l, m⟩ := Variety.exists_of_Rk_lt h
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective U a
  obtain ⟨s, l, k⟩ := exists_between l
  rw [op_smul, ← map_sub] at m
  filter_upwards [exists_of_mem m (sub_pos.2 k), (UltraPower.tendsto_rank U a).eventually_le_const l] with i ⟨b, m, e⟩ l
  refine ⟨b, m, le_trans (by simp [sub_right_comm]) ((size_add_le _ _).trans ((add_le_add e ((size_mul_le_norm (z i) _).trans l)).trans (by simp)))⟩

theorem Rk_lim_le {c} (h : ∀ᶠ i in U, Rk (X i) (Y i) ≤ c) : Rk (lim U κ X) (lim U κ Y) ≤ c := by
  classical
  have one (z : I → F) Y : Rk ((UltraPower K U)ᵐᵒᵖ ∙ mk K U κ z) (lim U κ Y) ≤ liminf (fun i => Rk (Kᵐᵒᵖ ∙ z i) (Y i)) U := by
    refine le_of_forall_gt_imp_ge_of_dense fun c l => ?_
    obtain ⟨r, -, l, k⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
    have f := Ultrafilter.frequently_iff_eventually.1 (frequently_lt_of_liminf_lt (by isBoundedDefault) l)
    have this i : ∃ a : K, z i - op a • z i ∈ Y i ∧ (Rk (Kᵐᵒᵖ ∙ z i) (Y i) < .ofReal r → ‖a‖ ≤ r) := by
      by_cases h : Rk (Kᵐᵒᵖ ∙ z i) (Y i) < .ofReal r
      exacts [(Variety.exists_of_Rk_lt h).imp fun _ h => ⟨h.2, fun _ => h.1.le⟩, ⟨1, by simp, (absurd · h)⟩]
    choose a m n using this
    refine (Rk_span_le_norm (a := UltraPower.mk U a) ?_).trans (le_trans ?_ k.le)
    · rw [op_smul, ← map_sub]; exact mk_mem m
    · exact ENNReal.ofReal_le_ofReal (le_of_tendsto (UltraPower.tendsto_rank U a) (f.mono n))
  have many (t : Finset (I → F)) Y :
      Rk (span (UltraPower K U)ᵐᵒᵖ (mk K U κ '' t)) (lim U κ Y) ≤ liminf (fun i => Rk (span Kᵐᵒᵖ ((fun z : I → F => z i) '' t)) (Y i)) U := by
    induction t using Finset.induction generalizing Y with
    | empty => simp
    | insert z t _ h =>
      simp only [Finset.coe_insert, image_insert_eq, Submodule.span_insert, Rk.sup_left]
      refine (add_le_add (one z Y) ((Rk.anti_right ?_).trans (h fun i => Kᵐᵒᵖ ∙ z i ⊔ Y i))).trans ?_
      · rintro _ ⟨w, m, rfl⟩
        simp only [Submodule.mem_sup, Submodule.mem_span_singleton, exists_exists_eq_and] at m
        choose a b m e using m
        exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton.2 ⟨_, op_smul (fun i => (a i).unop) z⟩, _, mk_mem m,
          (map_add ..).symm.trans (congrArg _ (funext e))⟩
      have t (f : I → ℝ≥0∞) : Tendsto f U (𝓝 (liminf f U)) := by have := (U.map f).le_nhds_lim; rwa [Tendsto.liminf_eq this]
      exact ((t _).add (t _)).liminf_eq.ge
  refine Rk.le_of_fg fun _ l ⟨s, e⟩ => ?_
  obtain ⟨t, m, rfl⟩ := Finset.subset_set_image_iff.1 (show ↑s ⊆ mk K U κ '' {z | ∀ i, z i ∈ X i} from span_le.1 (e ▸ l))
  rw [← e, Finset.coe_image]
  exact (many t Y).trans (liminf_le_of_frequently_le' (h.mono fun i => (Rk.mono_left (span_le.2 (image_subset_iff.2 fun _ h => m h i))).trans).frequently)

theorem eventually_excess_cut (t : Finset (I → F)) (Y : I → Submodule Kᵐᵒᵖ F) (q : 0 < Λ) (h : Rk (span (UltraPower K U)ᵐᵒᵖ (mk K U κ '' t)) (lim U κ Y) < .ofReal r) :
    ∀ᶠ i in U, κ i * Λ * excess K (κ i * Λ) (lmul K (cut K F (κ i)) '' ((fun z : I → F => z i) '' t)) (lmul K (cut K F (κ i)) '' Y i) ≤ r := by
  classical
  induction t using Finset.induction generalizing Y r with
  | empty => simpa [excess_eq_zero] using (ENNReal.ofReal_pos.1 h.bot_lt).le
  | insert z t _ k =>
    simp only [Finset.coe_insert, image_insert_eq, Submodule.span_insert, Rk.sup_left] at h ⊢
    obtain ⟨s, z0, a, b⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_tsub_iff_right.2 h)
    rw [lt_tsub_comm, ← ENNReal.ofReal_sub _ z0] at b
    obtain ⟨a, l, m⟩ := Variety.exists_of_Rk_lt a
    obtain ⟨a, rfl⟩ := UltraPower.mk_surjective U a
    obtain ⟨s', l, l'⟩ := exists_between l
    rw [op_smul, ← map_sub] at m
    filter_upwards [k (fun i => Kᵐᵒᵖ ∙ z i ⊔ Y i) ((Rk.anti_right (sup_le ((Submodule.span_singleton_le_iff_mem ..).2
      (mk_mem fun i => Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))) (lim_mono fun _ => le_sup_right))).trans_lt b),
      exists_of_mem m (div_pos (sub_pos.2 l') (add_pos q one_pos)), (UltraPower.tendsto_rank U a).eventually_le_const l] with i k ⟨b, m, e⟩ l
    obtain p | p := (κ i).eq_zero_or_pos
    · simp only [p, Nat.cast_zero, zero_mul] at k ⊢; linarith
    set c := lmul K (cut K F (κ i))
    have u : κ i * Λ * excess K (κ i * Λ) {c (op (a i) • z i)} ∅ ≤ s' := by
      rw [← le_div_iff₀' (by positivity), map_smul]
      exact (excess_le (y := 0) (r := ‖a i‖ / (κ i * Λ)) (by positivity) ((Rk_smul_le _ (_ : F) _).trans (by rw [mul_div_cancel₀ _ (by positivity)]))).trans
        (by grw [l]; simp)
    have v : κ i * Λ * excess K (κ i * Λ) {c (z i - op (a i) • z i - b)} ∅ ≤ s - s' := by
      refine le_trans ?_ ((le_div_iff₀ (by positivity)).1 e)
      grw [excess_le_mul (c := (Λ + 1) / Λ) (by rw [one_le_div q]; simp), excess_mono (Λ' := κ i) (by field_simp; linarith) subset_rfl subset_rfl]
      exact le_of_eq (by simp [size, c]; field_simp)
    have w : excess K (κ i * Λ) (insert (c (z i)) (c '' ((fun z : I → F => z i) '' t))) (c '' Y i) ≤ excess K (κ i * Λ) ({c (op (a i) • z i)} ∪ {c (z i - op (a i) • z i - b)}) ∅ +
        excess K (κ i * Λ) (c '' ((fun z : I → F => z i) '' t)) (c '' ↑(Kᵐᵒᵖ ∙ z i ⊔ Y i)) := excess_le_add fun W => by
      rw [Submodule.span_insert, Rk.sup_left]
      refine add_le_add (le_trans (Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 ?_)) ((Rk.sup_self ..).trans_le (Rk.anti_right (by simp)))) ?_
      · exact Submodule.mem_sup.2 ⟨_, add_mem (subset_span (.inl rfl)) (subset_span (.inr rfl)), _, Submodule.mem_sup_left (subset_span ⟨b, m, rfl⟩),
          by simp only [map_sub]; abel⟩
      · simp only [← Submodule.map_coe, Submodule.span_eq, Submodule.map_sup, Submodule.map_span, image_singleton, sup_assoc, le_rfl]
    grw [w, excess_union]; linarith

variable [GaussianFoundations.Unbounded (U : Filter I)]

theorem mk_mem_of_near (h : ∀ ε > 0, ∀ᶠ i in U, ∃ b ∈ X i, size K (κ i) (z i - b) ≤ ε) : mk K U κ z ∈ lim U κ X := by
  obtain ⟨b, h⟩ := GaussianFoundations.exists_diagonal_pos (l := U) (A := (X ·)) (p := fun ε i b => size K (κ i) (z i - b.1) ≤ ε) (by simpa using h) fun _ l h => h.trans l
  refine ⟨(b ·), fun i => (b i).2, (sub_eq_zero.1 ((map_sub ..).symm.trans (mk_eq_zero.2 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 ?_)))).symm⟩
  simpa [abs_of_nonneg, size_nonneg] using h

theorem saturated_lim (X : I → Submodule Kᵐᵒᵖ F) : Saturated (lim U κ X) := fun Z h => (mk_surjective K U κ).forall.2 fun z m =>
  mk_mem_of_near fun ε p => exists_of_Rk_lt ((Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 m)).trans_lt (by simpa [h]))

theorem saturated_bot : Saturated (⊥ : Submodule (UltraPower K U)ᵐᵒᵖ (Ambient K F U κ)) := of_empty (K := K) (F := F) (κ := κ) ▸ saturated_lim _

theorem lim_sup_comap_ideal_le {y : I → F} (h : ∀ ε > 0, ∀ᶠ i in U, ‖y i‖ ≤ ε) :
    lim U κ (fun i => X i ⊔ (ideal K (cut K F (κ i) * ev (y i))).comap (lmul K (cut K F (κ i)))) ≤ lim U κ X := by
  rintro _ ⟨z, m, rfl⟩
  refine mk_mem_of_near fun ε p => (h ε p).mono fun i l => ?_
  obtain ⟨b, n, w, ⟨c, d⟩, e⟩ := Submodule.mem_sup.1 (m i)
  refine ⟨b, n, ?_⟩
  grw [← e, add_sub_cancel_left, size_le_norm, ← l, ← mul_norm_cut_le (K := K) (n := κ i) (y i), ← rank_mul_le_left (_ * ev _) c, ← d]; rfl

theorem Rk_of_le (h : DimLe K U κ A B r) : Rk (of K U κ A) (of K U κ B) ≤ .ofReal r := by
  obtain ⟨y, h⟩ := h.exists_eventually_rk_fat_le_of_dimLe
  refine ENNReal.le_of_forall_pos_le_add fun ε p _ => (Rk.anti_right (lim_sup_comap_ideal_le fun ε p => (h ε p).mono fun _ => And.left)).trans ?_
  exact (Rk_lim_le ((h ε p).mono fun _ => And.right)).trans (ENNReal.ofReal_add_le.trans (by simp))

theorem of_le_of (h : ∀ ε > 0, ∀ᶠ i in U, excess K (κ i) (A i) (B i) ≤ ε) : of K U κ A ≤ of K U κ B :=
  saturated_lim _ (by simpa using Rk_of_le (dimLe_zero h))

omit [Countable I] in
theorem exists_finset (f : ∀ i, (A i).Finite) (h : DimLe K U κ A (fun _ => ∅) r) : ∃ (t : Finset (I → F)) (y : I → F),
    (∀ z ∈ t, ∀ i, z i ∈ span Kᵐᵒᵖ (ev '' A i)) ∧ (∀ ε > 0, ∀ᶠ i in U, ‖y i‖ ≤ ε) ∧ ∀ᶠ i in U,
      Rk (span Kᵐᵒᵖ (ev '' A i)) (span Kᵐᵒᵖ ((fun z : I → F => z i) '' t) ⊔ (ideal K (cut K F (κ i) * ev (y i))).comap (lmul K (cut K F (κ i)))) = 0 := by
  classical
  obtain ⟨y, h⟩ := h.exists_eventually_rk_fat_le_of_dimLe
  have this i : ∃ z : Fin (⌈r⌉₊ + 1) → F, (∀ k, z k ∈ span Kᵐᵒᵖ (ev '' A i)) ∧ (Rk (span Kᵐᵒᵖ (ev '' A i)) (fat K (κ i) ∅ (y i)) ≤ .ofReal (r + 1) →
      Rk (span Kᵐᵒᵖ (ev '' A i)) (span Kᵐᵒᵖ (range z) ⊔ fat K (κ i) ∅ (y i)) = 0) := by
    by_cases h : Rk (span Kᵐᵒᵖ (ev '' A i)) (fat K (κ i) ∅ (y i)) ≤ .ofReal (r + 1)
    · exact (exists_generators (Submodule.fg_span ((f i).image ev)) (Nat.succ_pos ⌈r⌉₊)
        (h.trans (ENNReal.ofReal_le_natCast.2 (by simp [Nat.le_ceil])))).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, by simp, (absurd · h)⟩
  choose z m e using this
  replace e := (h 1 one_pos).mono fun i h => e i h.2
  refine ⟨.image (fun k i => z i k) .univ, y, by simp [m], fun ε p => (h ε p).mono fun _ => And.left, ?_⟩
  simpa [fat, ← range_comp, comp_def] using e

theorem fg_of (f : ∀ i, (A i).Finite) (h : DimLe K U κ A (fun _ => ∅) r) : (of K U κ A).FG := by
  obtain ⟨t, y, m, n, e⟩ := exists_finset f h
  convert Submodule.fg_span (R := (UltraPower K U)ᵐᵒᵖ) (t.finite_toSet.image (mk K U κ))
  refine le_antisymm ((saturated_lim _ (le_zero_iff.1 (Rk_lim_le (e.mono fun _ => le_of_eq)))).trans ((lim_sup_comap_ideal_le n).trans ?_))
    (span_le.2 (image_subset_iff.2 fun z i => mk_mem (m z i)))
  rintro _ ⟨z, m, rfl⟩
  choose a e using fun i => (Submodule.mem_span_image_finset_iff_exists_fun' _).1 (m i)
  rw [show z = ∑ w ∈ t, fun i => w i * emb K F (a i w).unop from funext fun i => by simp [← e i], map_sum]
  exact sum_mem fun w m => op_smul (U := U) (κ := κ) (fun i => (a i w).unop) w ▸ Submodule.smul_mem _ _ (subset_span ⟨w, m, rfl⟩)

theorem eventually_cut_le {c} (f : ∀ i, (A i).Finite) (h : DimLe K U κ A (fun _ => ∅) c) (q : 0 < Λ) (l : Rk (of K U κ A) (lim U κ Y) < .ofReal r) :
    ∀ᶠ i in U, κ i * Λ * excess K (κ i * Λ) (lmul K (cut K F (κ i)) '' (ev '' A i)) (lmul K (cut K F (κ i)) '' Y i) ≤ r := by
  obtain ⟨t, y, m, n, k⟩ := exists_finset f h
  obtain ⟨s, -, l, e⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  filter_upwards [k, n _ (div_pos (sub_pos.2 (ENNReal.ofReal_lt_ofReal_iff'.1 e).1) q), eventually_excess_cut (κ := κ) t Y q <|
    (Rk.mono_left (span_le.2 (image_subset_iff.2 fun z i => mk_mem (m z i)))).trans_lt l] with i k n l
  set c := lmul K (cut K F (κ i))
  have u : excess K (κ i * Λ) (c '' (ev '' A i)) (c '' ((fun z : I → F => z i) '' t)) ≤ 0 + ‖cut K F (κ i) * ev (y i)‖ := excess_le le_rfl <| by
    refine le_trans ?_ (((Rk.map_le c _ _).trans k.le).trans bot_le)
    rw [Submodule.map_sup, Submodule.map_span, Submodule.map_span]; exact Rk.anti_right (sup_le_sup_left (Submodule.map_comap_le ..) _)
  rw [le_div_iff₀' q] at n
  grw [← mul_norm_cut_le (K := K) (n := κ i)] at n
  grw [excess_triangle _ (c '' ((fun z : I → F => z i) '' t)), u]; linarith

theorem dimLe_of_Rk {c} (p : ∀ i, 0 < κ i) (f : ∀ i, (A i).Finite) (g : ∀ i, (B i).Finite) (h : DimLe K U κ A (fun _ => ∅) c) (z : 0 ≤ r)
    (l : Rk (of K U κ A) (of K U κ B) ≤ .ofReal r) : DimLe K U κ A B r := fun Λ q ε e => by
  filter_upwards [eventually_cut_le f h q (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg z).2 (lt_add_of_pos_right r e)))] with i l
  grw [excess_le_cut (p i) (f i) (g i), ← l, ← mul_assoc, mul_comm Λ]
  exact mul_le_mul_of_nonneg_left (excess_le_of_span subset_span (Submodule.image_span_subset_span ..)) (by positivity)

end Ambient

end Grand.Variety

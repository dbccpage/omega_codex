import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Basic

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Seeds

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le mem_sup mem_sup_left mem_sup_right)
open scoped Pointwise ENNReal

variable {K F : Type} [OpField K] [OpField F] [Consts K F] [Algebra ℚ K] {A B V : Set F} {T : Set Site} {n : ℕ} {ε δ r s Λ : ℝ}

section

variable (f : A.Finite) (lies : ∀ a ∈ A, Lies T a) (sub : T ⊆ range even) (V Y : Submodule Kᵐᵒᵖ F) (z : 0 < n) {ε : ℝ≥0∞} (p : ε ≠ 0)
include f lies sub z p

theorem exists_kernel : ∃ t ∈ V, Lies Tᶜ t ∧ n * Rk (Kᵐᵒᵖ ∙ t) ⊥ ≤ 1 ∧ ∃ Z ≤ span Kᵐᵒᵖ A, Rk (span Kᵐᵒᵖ A) Z ≤ n * Rk ((span Kᵐᵒᵖ A).map (lmul K t)) Y ∧
    ∀ v ∈ V, Lies Tᶜ v → Rk (Z.map (lmul K v)) ((span Kᵐᵒᵖ A).map (lmul K t) ⊔ Y) ≤ ε := by
  set M := span Kᵐᵒᵖ A
  have o (c : K) : Lies Tᶜ (od c) := (lies_range_odd_oddEmbedding c).mono fun _ o e => disjoint_halves.notMem_of_mem_left (sub e) o
  let G := V.toAddSubgroup ⊓ (lying F Tᶜ).toAddSubgroup
  have mem {v} (m : v ∈ G) (c) : v * emb K F (od c) ∈ G := ⟨V.smul_mem (op _) m.1, (lying F Tᶜ).mul_mem m.2 ((emb K F).lies_iff.2 (o c))⟩
  let φ : G →+ M →ₗ[Kᵐᵒᵖ] F ⧸ Y := .mk' (fun t => Y.mkQ ∘ₗ lmul K (t * emb K F (od (corner K n))) ∘ₗ M.subtype) fun _ _ => by ext; simp [add_mul]
  obtain ⟨t, h⟩ := Free.exists_greatest (by rw [Rk.top_bot_subtype]; exact Rk_ne_top f _) φ (ε := ε / n) (by simpa)
  obtain ⟨a, b, one⟩ := exists_compression (x := corner K n) (n := n) (by simp [corner_spec.2, z.ne'])
  let L (k) : M →ₗ[Kᵐᵒᵖ] M := (lmul K (emb K F (od (b k)))).restrict fun _ m => const_mul_mem (o _) lies m
  have range : (φ t).range = (M.map (lmul K (t * emb K F (od (corner K n))))).map Y.mkQ := by
    simp only [φ, AddMonoidHom.mk'_apply, LinearMap.range_comp, M.range_subtype]
  refine ⟨_, (mem t.2 (corner K n)).1, (mem t.2 _).2, ?_, (⨅ k, (φ t ∘ₗ L k).ker).map M.subtype, M.map_subtype_le _, ?_, fun v m l => ?_⟩
  · refine (mul_le_mul_right (Rk_smul_le (od (corner K n)) t.1 ⊥) _).trans ?_
    rw [norm_hom, corner_spec.2, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]; exact ENNReal.mul_inv_le_one _
  · rw [← Rk.top_comap_subtype M, Submodule.comap_map_eq_of_injective M.injective_subtype]
    refine (Rk.iInf_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (Rk (φ t).range ⊥) fun k _ => ?_).trans (by simp [range, Rk.map_bot Y.mkQ]))
    rw [← Rk.map_bot, Submodule.map_top]; exact Rk.mono_left (LinearMap.range_comp_le_range ..)
  have e (A B) := Rk.map_map Y.mkQ A B
  rw [Y.ker_mkQ] at e
  rw [← e, ← range]
  refine le_trans (Rk.mono_left ?_) ((Rk.iSup_le_sum ..).trans ((Finset.sum_le_sum fun k _ => h ⟨_, mem (v := v) ⟨m, l⟩ (a k)⟩).trans
    (by simpa using ENNReal.mul_div_le)))
  rintro _ ⟨_, ⟨_, ⟨x, m, rfl⟩, rfl⟩, rfl⟩
  refine mem_of_eq_of_mem ?_ (Submodule.sum_mem_iSup fun k => Submodule.mem_map_of_mem (r := L k x) (by exact (Submodule.mem_iInf _).1 m k))
  refine (congrArg Y.mkQ ?_).trans (map_sum Y.mkQ (fun k => v * emb K F (od (a k)) * emb K F (od (corner K n)) * (emb K F (od (b k)) * x)) _)
  simpa [Finset.mul_sum, Finset.sum_mul, mul_assoc] using congr(v * emb K F (od $one.symm) * x)

theorem exists_kernels (m : ℕ) : ∃ t : Set F, t.Finite ∧ (∀ v ∈ t, v ∈ V ∧ Lies Tᶜ v) ∧ n * Rk (span Kᵐᵒᵖ t) ⊥ ≤ m ∧ ∃ Z ≤ span Kᵐᵒᵖ A,
    m * Rk (span Kᵐᵒᵖ A) Z ≤ n * Rk (span Kᵐᵒᵖ (t * A)) Y ∧ ∀ v ∈ V, Lies Tᶜ v → Rk (Z.map (lmul K v)) (span Kᵐᵒᵖ (t * A) ⊔ Y) ≤ ε := by
  induction m with
  | zero => exact ⟨∅, by simp, by simp, by simp, ⊥, by simp⟩
  | succ m ih =>
    obtain ⟨t, ft, mem, size, Z, le, co, h⟩ := ih
    obtain ⟨v, mv, lv, one, Z', le', co', h'⟩ := exists_kernel f lies sub V (span Kᵐᵒᵖ (t * A) ⊔ Y) z p
    refine ⟨insert v t, ft.insert v, forall_mem_insert.2 ⟨⟨mv, lv⟩, mem⟩, by grw [Submodule.span_insert, Rk.sup_le_add, mul_add, one, size, add_comm, Nat.cast_succ], ?_⟩
    rw [← union_singleton, union_mul, Submodule.span_union, singleton_mul, span_lmul, Rk.sup_left, mul_add, Nat.cast_succ]
    rcases le_total (Rk (span Kᵐᵒᵖ A) Z) (Rk (span Kᵐᵒᵖ A) Z') with l | l
    · exact ⟨Z, le, by grw [add_one_mul, co, l, co'], fun v m k => (Rk.anti_right (sup_le_sup_right le_sup_left _)).trans (h v m k)⟩
    · exact ⟨Z', le', by grw [add_one_mul, ← co, ← l, ← co'], fun v m k => (Rk.anti_right (le_of_eq (by ac_rfl))).trans (h' v m k)⟩

end

variable [Serves K F]

theorem exists_cover (a : A.Finite) (v : V.Finite) (b : B.Finite) (y : F) (pos : 0 ≤ s) (p : 0 < ε) :
    ∃ t : Set F, t.Finite ∧ t ⊆ span Kᵐᵒᵖ V ∧ Rk (span Kᵐᵒᵖ t) ⊥ ≤ .ofReal s ∧ ∃ σ ∈ span Kᵐᵒᵖ A,
      .ofReal s * Rk (span Kᵐᵒᵖ A) (ideal K σ) ≤ Rk (span Kᵐᵒᵖ (tens A t)) (span Kᵐᵒᵖ B ⊔ ideal K y) + .ofReal ε ∧
      Rk (span Kᵐᵒᵖ (tens {σ} V)) (span Kᵐᵒᵖ (tens A t) ⊔ (span Kᵐᵒᵖ B ⊔ ideal K y)) < .ofReal ε := by
  have e0 := (ENNReal.ofReal_pos.2 p).ne'
  have h0 := (ENNReal.half_pos e0).ne'
  obtain ⟨S, cS, lies⟩ := exists_lies_all (((a.image ev).union ((v.image od).union b)).insert y).countable
  simp only [forall_mem_insert, mem_union, or_imp, forall_and] at lies
  obtain ⟨ly, lA, lV, lB⟩ := lies
  set T := S ∩ range even
  have cT : T.Countable := cS.mono inter_subset_left
  have lT : ∀ x ∈ ev '' A, Lies T x := fun x m => (lA x m).inter (let ⟨_, _, e⟩ := m; e ▸ lies_ev _)
  have fin := Rk_ne_top (K := K) (a.image ev)
  obtain ⟨n, z, large⟩ := ENNReal.exists_nat_pos_mul_gt h0 (fin ⊥)
  have := v.fintype
  obtain ⟨η, η0, tiny⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := Fintype.card V) (by simp) e0
  obtain ⟨θ, θ0, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := .ofReal s) (by simp) h0
  obtain ⟨t, ft, mem, size, Z, le, co, h⟩ := exists_kernels (a.image ev) lT inter_subset_right (span Kᵐᵒᵖ (od '' V)) (span Kᵐᵒᵖ B ⊔ ideal K y) z
    (ε := η) (mod_cast η0.ne') ⌊n * s⌋₊
  obtain ⟨_, sub, ⟨u, rfl⟩, near⟩ := Rk.exists_fg_near (ne_top_of_le_ne_top (fin ⊥) (Rk.mono_left le)) (ε := θ) (mod_cast θ0.ne')
  obtain ⟨x, mx, sample⟩ := exists_sample K u.finite_toSet
  have := ft.to_subtype
  obtain ⟨γ, fγ, od'⟩ := Free.exists_into (x := fun j : t => j.1) cS (lies_pi.2 fun j => (mem _ j.2).2) odd
  choose w k using fun j => exists_oddEmbedding_eq ((od'.mono (union_subset (fun t m => (TestsBoundedBy.even_or_odd t).resolve_left (m.2 ⟨m.1, ·⟩)) le_rfl)).apply j)
  obtain ⟨g, fg, ev'⟩ := Free.exists_into cT (Nominal.lies x) even
  obtain ⟨σ, eσ⟩ := Rate.exists_ev (ev'.mono (union_subset (fun _ m => m.1.2) le_rfl))
  obtain ⟨_, ⟨c, rfl⟩, off, swap⟩ := Serves.out (K := K) (γ⁻¹ * g) T (fun _ => x) cT fun i m => by
    rw [Equiv.Perm.mul_apply, fg i m, Equiv.Perm.inv_eq_iff_eq, fγ i m.1]
  replace swap : emb K F c * x = γ⁻¹ • ev σ * emb K F c := by rw [eσ, ← mul_smul]; exact swap 0
  have fix {N : Set F} {S} {γ : 𝔖} (h : ∀ x ∈ N, Lies S x) (f : ∀ s ∈ S, γ s = s) : (γ • ·) '' N = N := (image_congr fun x m => (h x m).fixed f).trans (image_id _)
  have et : (γ • ·) '' t = od '' range w := by rw [← range_comp, image_eq_range]; exact congrArg _ (funext k).symm
  have eA : (γ • ·) '' (t * ev '' A) = tens A (range w) := by
    rw [show (γ • ·) '' (t * ev '' A) = (γ • ·) '' t * (γ • ·) '' (ev '' A) from image_mul (MulSemiringAction.toRingHom 𝔖 F γ), et, fix lA fγ, tens]
    simp only [← image2_mul, image2_image_left, image2_image_right]
    exact (image2_swap ..).trans (image2_congr' fun _ _ => (commute_evenEmbedding_oddEmbedding ..).symm)
  have copy (γ : 𝔖) (N M : Set F) (y : F) := (Rk_copy (K := K) γ N M y).antisymm (by simpa [image_image] using Rk_copy (K := K) γ⁻¹ ((γ • ·) '' N) ((γ • ·) '' M) (γ • y))
  have back {J} {N : Set F} {x : F} (f : N.Finite) (m : move J x ∈ span Kᵐᵒᵖ (move J '' N)) : x ∈ span Kᵐᵒᵖ N := by
    obtain ⟨γ, e⟩ := exists_move_on J (f.insert x).countable
    rw [e x (.inl rfl), image_congr (e · <| .inr ·)] at m
    simpa [image_image] using copy_mem_span γ⁻¹ m
  have under_move_image {J} {N : Set F} (f : N.Finite) (x : F) : Rk (span Kᵐᵒᵖ N) (ideal K x) = Rk (span Kᵐᵒᵖ (move J '' N)) (ideal K (move J x)) := by
    obtain ⟨γ, e⟩ := exists_move_on J (f.insert x).countable
    simpa [e x (.inl rfl), image_congr (e · <| .inr ·)] using (copy γ N ∅ x).symm
  have n0 : (n : ℝ≥0∞) ≠ 0 := mod_cast z.ne'
  have ns : (n : ℝ≥0∞) * .ofReal s = .ofReal (n * s) := by simp [ENNReal.ofReal_mul]
  refine ⟨range w, finite_range w, range_subset_iff.2 fun j => back (J := odd) v ?_, ?_, σ, back (J := even) a ?_, ?_, ?_⟩
  · change od (w j) ∈ span _ (od '' V)
    rw [k, ← fix lV fγ]; exact copy_mem_span γ (mem _ j.2).1
  · have := under_move_image (J := odd) (finite_range w) 0
    change _ = Rk (span _ (od '' _)) (ideal K (od (0 : F))) at this
    have e := copy γ t ∅ 0
    simp only [map_zero, ideal_zero, smul_zero, image_empty, Submodule.span_empty, sup_idem, et] at this e
    grw [this, e, ← ENNReal.mul_le_mul_iff_right n0 (by simp), size, ns, ← ENNReal.ofReal_natCast, Nat.floor_le (by positivity)]
  · change ev σ ∈ span _ (ev '' A)
    rw [eσ, ← fix lT fg]; exact copy_mem_span g (le (sub mx))
  · have e := copy g (ev '' A) ∅ x
    have e' := copy γ (t * ev '' A) B y
    simp only [fix lT fg, ← eσ, image_empty, Submodule.span_empty, bot_sup_eq, eA, fix lB fγ, ly.fixed fγ] at e e'
    grw [(under_move_image (J := even) a σ).trans e, e', Rk.triangle _ Z, mul_add, (Rk.anti_right (X := Z) (Y := ideal K x) (sup_le (span_le.2 sample) bot_le)).trans near.le,
      mul_comm _ (θ : ℝ≥0∞), small, ← ENNReal.add_halves (.ofReal ε), ← add_assoc, ENNReal.add_halves]
    gcongr ?_ + _
    grw [← ENNReal.mul_le_mul_iff_right n0 (by simp), ← mul_assoc, ns, Nat.lt_floor_add_one (n * s), ← Nat.cast_succ, ENNReal.ofReal_natCast, Nat.cast_succ, add_one_mul,
      co, mul_add, ← large, Rk.anti_right (bot_le (a := Z))]
  have e := copy γ ((γ⁻¹ • ·) '' tens {σ} V) (t * ev '' A ∪ B) y
  simp only [image_image, smul_inv_smul, image_id', image_union, eA, fix lB fγ, ly.fixed fγ, Submodule.span_union, sup_assoc] at e
  rw [e]
  refine lt_of_le_of_lt (le_trans (Rk.mono_left ?_) ((Rk.iSup_le_sum ..).trans (Finset.sum_le_sum fun (j : V) _ => h (od j.1 * emb K F c)
    (Submodule.smul_mem _ (op c.1) (subset_span ⟨j, j.2, rfl⟩)) ((lying F Tᶜ).mul_mem ((lies_range_odd_oddEmbedding _).mono fun _ o e => disjoint_halves.notMem_of_mem_left e.2 o)
      ((emb K F).lies_iff.2 off))))) (by simpa [mul_comm] using tiny)
  refine span_le.2 (image_subset_iff.2 (tens_subset.2 ?_))
  rintro _ rfl j m
  refine Submodule.mem_iSup_of_mem ⟨j, m⟩ ⟨_, Z.smul_mem (op ↑c⁻¹) (sub mx), ?_⟩
  change od j * emb K F c * (x * emb K F ↑c⁻¹) = γ⁻¹ • (ev _ * od j)
  rw [(commute_evenEmbedding_oddEmbedding _ j).eq, smul_mul', inv_smul_eq_iff.2 ((lV _ ⟨j, m, rfl⟩).fixed fγ).symm, mul_assoc, ← mul_assoc _ x, swap, mul_assoc, ← map_mul]
  simp

theorem exists_denominator (a : A.Finite) (v : V.Finite) (b : B.Finite) {y : F} (z : 0 ≤ r) (h : Rk (span Kᵐᵒᵖ (tens A V)) (span Kᵐᵒᵖ B ⊔ ideal K y) ≤ .ofReal r)
    (l : 0 < Λ) (pos : 0 < s) (lt : r < s * (Λ * δ)) (p : 0 < ε) : ∃ t : Set F, t.Finite ∧ t ⊆ span Kᵐᵒᵖ V ∧ HasFewFunctions K 0 s t ∧ ∃ σ ∈ span Kᵐᵒᵖ A,
      excess K Λ A ∅ ≤ δ + ‖σ‖ ∧ ∃ w : F, ‖w‖ < ε ∧ ∀ x ∈ V, ev σ * od x ∈ span Kᵐᵒᵖ (tens A t ∪ B) ⊔ ideal K y ⊔ ideal K w := by
  obtain ⟨t, f, sub, size, σ, m, co, k⟩ := exists_cover (K := K) a v b y pos.le (lt_min p (sub_pos.2 lt))
  obtain ⟨w, n, le⟩ := exists_absorb (finite_tens (finite_singleton σ) v) k
  refine ⟨t, f, sub, ⟨pos.le, 0, by simp, by simpa⟩, σ, m, excess_le (pos_of_mul_pos_right (pos_of_mul_pos_right (z.trans_lt lt) pos.le) l.le).le ?_,
    w, n.trans_le (min_le_left ..), fun x m => by simpa only [Submodule.span_union, sup_assoc] using le (subset_span (mul_mem_tens rfl m))⟩
  grw [Submodule.span_empty, bot_sup_eq, ← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 pos).ne' (by simp), co,
    span_le.2 (tens_subset_span subset_span sub), h, min_le_right, ← ENNReal.ofReal_add z (sub_pos.2 lt).le, add_sub_cancel, ENNReal.ofReal_mul pos.le]

end FormsAsCovers.Summit.Diagonal.Seeds

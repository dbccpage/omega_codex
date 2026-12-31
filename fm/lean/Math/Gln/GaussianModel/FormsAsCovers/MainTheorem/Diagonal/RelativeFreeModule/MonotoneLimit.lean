import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeBoxLength

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Seeds

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le mem_sup mem_sup_left mem_sup_right)
open scoped Pointwise ENNReal

variable {K Ω F : Type} [OpField K] [OpField F] [Consts K F] {A B N V W : Set F} {y y' z : F} {ε δ θ η r s Λ : ℝ} {J : ℕ}

def copies (N : Set F) : ℕ → Set F
  | 0 => ∅
  | j + 1 => od '' copies N j ∪ ev '' N

theorem finite_copies (f : N.Finite) : ∀ j, (copies N j).Finite
  | 0 => finite_empty
  | j + 1 => ((finite_copies f j).image _).union (f.image _)

theorem under_copies (f : N.Finite) {i j : ℕ} (l : i ≤ j) : Under K 0 (copies N i) (copies N j) :=
  Nat.le_induction (.of_subset le_rfl) (fun j _ h => (h.right (.under_move_image odd (finite_copies f j))).right (.of_subset subset_union_left)) j l

def rest : ℕ → Site ↪ Site
  | 0 => .refl _
  | j + 1 => (rest j).trans odd

theorem move_rest (j) (x : F) : move (rest (j + 1)) x = od (move (rest j) x) := (move_move' ..).symm

theorem copies_apart {j} {a : F} (m : a ∈ copies N j) (x : F) : a ⫫ move (rest j) x := by
  induction j generalizing a with
  | zero => cases m
  | succ j ih =>
    rw [move_rest]
    obtain ⟨b, i, rfl⟩ | ⟨b, -, rfl⟩ := m
    · obtain ⟨γ, e⟩ := exists_move_on (S := {b, move (rest j) x}) odd (to_countable _)
      exact (congrArg₂ (· ⫫ ·) (e _ (.inl rfl)) (e _ (.inr rfl))).mpr ((ih i).smul γ)
    · exact evenEmbedding_apart_oddEmbedding ..

variable (K) in
def cost (Λ : ℝ) (W : Set F) (y : F) : ℝ := (Rk (span Kᵐᵒᵖ W) (ideal K y)).toReal / Λ + ‖y‖

theorem cost_excess_le_value_at_share (p : 0 < Λ) (f : W.Finite) (y : F) : excess K Λ W ∅ ≤ cost K Λ W y := excess_le (by positivity) (by simp [mul_div_cancel₀ _ p.ne', Rk_ne_top f])

variable [Serves K F]

variable (K) in
theorem exists_join (y y' : F) : ∃ z ∈ span Kᵐᵒᵖ {y, y'}, ideal K z = ideal K y ⊔ ideal K y' := (exists_sample K (toFinite {y, y'})).imp fun z ⟨m, d⟩ => ⟨m, by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 m
  exact le_antisymm (fun _ ⟨w, e⟩ => mem_sup.2 ⟨_, dvd_mul_right y _, _, dvd_mul_right y' _, by simp only [e, smul_eq, add_mul, mul_assoc]; rfl⟩)
    (sup_le (ideal_mono (d _ (.inl rfl))) (ideal_mono (d _ (.inr rfl))))⟩

theorem cost_exists_mem_span_lt_of_excess_lt (p : 0 < Λ) (f : W.Finite) (h : excess K Λ W ∅ < θ) : ∃ y ∈ span Kᵐᵒᵖ W, cost K Λ W y < θ := by
  obtain ⟨y, r, r0, l, lt⟩ := exists_of_excess_lt h
  have gap := sub_pos.2 lt
  obtain ⟨_, sub, ⟨u, rfl⟩, near⟩ := Rk.exists_fg_near (X := span Kᵐᵒᵖ W ⊓ ideal K y) (ne_top_of_le_ne_top (Rk_ne_top f ⊥) (Rk.mono_left inf_le_left))
    (ENNReal.ofReal_pos.2 (mul_pos p (half_pos gap))).ne'
  obtain ⟨z, m, d⟩ := exists_sample K u.finite_toSet
  obtain ⟨w, e⟩ := (sub m).2
  have : Rk (span Kᵐᵒᵖ W) (ideal K z) ≤ .ofReal (Λ * (r + (θ - (r + ‖y‖)) / 2)) := by
    grw [← inf_le_right (a := ideal K y) (b := ideal K z), Rk.inf_right, mul_add, ENNReal.ofReal_add (by positivity) (by positivity), ← l, ← near]
    gcongr <;> simp [span_le, subset_def, d] at d ⊢ <;> exact d
  exact ⟨z, (sub m).1, by grw [cost, (div_le_iff₀' p).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) this), e, rank_mul_le_left]; linarith⟩

omit [Serves K F] in
theorem cost_submodular_of_ideal_eq_sup (p : 0 < Λ) (f : W.Finite) (sub : V ⊆ W) (e : ideal K z = ideal K y ⊔ ideal K y') :
    cost K Λ W z + excess K Λ V ∅ ≤ cost K Λ W y' + cost K Λ V y := by
  obtain ⟨q, a⟩ := exists_ann y
  obtain ⟨k, b⟩ := exists_ker (q * y')
  obtain ⟨_, i, w, o⟩ := mem_share.1 (e.le dvd_rfl)
  have n : ‖q * z‖ ≤ ‖q * y'‖ := by grw [eq_add_of_sub_eq o, mul_add, a.iff.2 i, add_zero, ← mul_assoc, rank_mul_le_left]
  have m := rank_frobenius q y' k
  rw [b.zero, norm_zero] at m
  have l : Rk (span Kᵐᵒᵖ W) (ideal K z) + Rk (span Kᵐᵒᵖ V) (ideal K (y' * k)) ≤ Rk (span Kᵐᵒᵖ W) (ideal K y') + Rk (span Kᵐᵒᵖ V) (ideal K y) := by
    have : ideal K y ⊓ ideal K y' ≤ ideal K (y' * k) := by rintro _ ⟨i, x, rfl⟩; exact mul_dvd_mul_left y' (b.iff.1 ((mul_assoc ..).trans (a.iff.2 i)))
    grw [← this, Rk.inf_right, add_comm (Rk (span _ V) _), ← add_assoc, e]
    gcongr ?_ + _
    refine le_trans ?_ ((Rk.sup_left (span Kᵐᵒᵖ V ⊓ ideal K y) (span Kᵐᵒᵖ W) _).ge.trans (Rk.mono_left (sup_le (inf_le_left.trans (Submodule.span_mono sub)) le_rfl)))
    rw [add_comm]; gcongr; exact inf_le_right
  have fin := Rk_ne_top (K := K) f
  have fin' := Rk_ne_top (K := K) (f.subset sub)
  replace l := div_le_div_of_nonneg_right (ENNReal.toReal_mono (by simp [fin, fin']) l) p.le
  simp only [ENNReal.toReal_add (fin _) (fin' _), add_div] at l
  have := cost_excess_le_value_at_share (K := K) p (f.subset sub) (y' * k)
  unfold cost at *
  linarith [rank_sylvester q z, a.norm]

omit [Serves K F] in
theorem cost_Rk_span_ideal_le_of_few (p : 0 < Λ) (f : W.Finite) (sub : V ⊆ W) (h : cost K Λ W y ≤ excess K Λ W ∅ + η) (few : HasFewFunctions K δ r V) :
    Rk (span Kᵐᵒᵖ V) (ideal K y) ≤ .ofReal (r + Λ * (δ + η)) := by
  obtain ⟨r0, y', n, l⟩ := few
  obtain ⟨z, a, b, s⟩ := exists_ideal_sup K y y'
  have : Rk (span Kᵐᵒᵖ V) (ideal K y) + Rk (span Kᵐᵒᵖ W) (ideal K z) ≤ .ofReal r + Rk (span Kᵐᵒᵖ W) (ideal K y) := by
    rw [← inf_eq_right.2 a, Rk.inf_right, Rk.inf_right, add_assoc, add_comm _ (Rk (span _ W) _)]
    gcongr
    exact (Rk.anti_right b).trans l
  have fin := Rk_ne_top (K := K) f
  replace this := ENNReal.toReal_mono (by simp [fin]) this
  rw [ENNReal.toReal_add (Rk_ne_top (f.subset sub) _) (fin _), ENNReal.toReal_add (by simp) (fin _), ENNReal.toReal_ofReal r0] at this
  grw [cost_excess_le_value_at_share p f z] at h
  replace h := mul_le_mul_of_nonneg_left h p.le
  simp only [cost, mul_add, mul_div_cancel₀ _ p.ne'] at h
  exact (ENNReal.ofReal_toReal (Rk_ne_top (f.subset sub) _)).ge.trans (ENNReal.ofReal_le_ofReal (by nlinarith))

theorem exists_trim (p : 0 < Λ) (n : N.Finite) (a : A.Finite) (b : B.Finite) (J0 : 0 < J) (η0 : 0 < η) (one : θ + η < 1)
    (h : excess K Λ (tens (copies N J) A) ∅ < θ) (few : HasFewFunctions K δ r (tens N A)) : ∃ j ≤ J, ∃ γ : 𝔖, (∀ x ∈ copies N j, ∀ z ∈ B, γ • x ⫫ z) ∧
      ∃ y ∈ span Kᵐᵒᵖ ((γ • ·) '' copies N j * A), ‖y‖ ≤ θ + η ∧ ∃ w : F, ‖w‖ ≤ (J : ℝ)⁻¹ ∧
        Rk (span Kᵐᵒᵖ (tens N A)) (ideal K (od y) ⊔ ideal K w) ≤ .ofReal (r + Λ * (δ + η)) := by
  let W (j) := copies N j * move (rest j) '' A
  have f (j) : (W j).Finite := (finite_copies n j).mul (a.image _)
  have succ (j) : W (j + 1) = od '' W j ∪ tens N (move (rest j) '' A) := by simp only [W, copies, union_mul, image_mul, tens, image_image, move_rest]
  have small {j} (l : j ≤ J) : excess K Λ (W j) ∅ < θ := by
    obtain ⟨γ, e, o⟩ := exists_standard (finite_copies n j) (a.image (move (rest j))) fun _ m => forall_mem_image.2 fun _ _ => copies_apart m _
    obtain ⟨y, r, r0, le, lt⟩ := exists_of_excess_lt h
    have u : Under K 0 (W j) (tens (copies N j) (move (rest j) '' A)) :=
      .of 1 γ⁻¹ fun _ ⟨x, i, z, k, q⟩ => ⟨_, subset_span (mul_mem_tens i k), by simp [← e x i, ← o z k, q]⟩
    refine (((HasFewFunctions.under (r := Λ * r) ⟨by positivity, y, le_rfl, by simpa only [Submodule.span_empty, bot_sup_eq] using le⟩
      ((under_copies n l).tens (.move (rest j) a))).of u).excess_le p).trans_lt (by simpa [p.ne'])
  have norm (W) (y : F) : ‖y‖ ≤ cost K Λ W y := le_add_of_nonneg_left (by positivity)
  have part {j} (l : j ≤ J) : j / J * η ≤ η := mul_le_of_le_one_left η0.le (div_le_one_of_le₀ (mod_cast l) J.cast_nonneg)
  by_contra no
  suffices ∀ j ≤ J, ∃ y ∈ span Kᵐᵒᵖ (W j), j / J ≤ ‖y‖ ∧ cost K Λ (W j) y ≤ excess K Λ (W j) ∅ + j / J * η by
    obtain ⟨y, -, l, c⟩ := this J le_rfl
    linarith [norm (W J) y, small le_rfl, part le_rfl, div_self (a := (J : ℝ)) (by positivity)]
  intro j l
  induction j with
  | zero => exact ⟨0, by simp [cost, W, copies]⟩
  | succ j ih =>
    have l' : j ≤ J := by omega
    obtain ⟨y, m, large, c⟩ := ih l'
    obtain ⟨y', m', c'⟩ := cost_exists_mem_span_lt_of_excess_lt (K := K) p (f (j + 1)) (lt_add_of_pos_right _ (by positivity : 0 < 1 / J * η))
    obtain ⟨z, i, e⟩ := exists_join K (od y) y'
    have left := subset_union_left.trans (succ j).ge
    have best : cost K Λ (W (j + 1)) z ≤ excess K Λ (W (j + 1)) ∅ + (j + 1 : ℕ) / J * η := by
      have u := cost_submodular_of_ideal_eq_sup p (f (j + 1)) left e
      have v : cost K Λ (od '' W j) (od y) ≤ cost K Λ (W j) y := by
        grw [cost, cost, norm_hom, ENNReal.toReal_mono (Rk_ne_top (f j) _) (Rk_hom (od : K →+* K) (od : F →+* F) (by simp) _ y)]
      rw [← image_empty od, excess_image_oddEmbedding (f j) finite_empty] at u
      rw [Nat.cast_succ, add_div]; linarith
    refine ⟨z, span_le.2 (pair_subset (Submodule.span_mono left (od_mem_span_image m)) m') i, not_lt.1 fun stop => no ?_, best⟩
    obtain ⟨γ, eγ⟩ := exists_move_on (rest j) (a.union b).countable
    obtain ⟨⟨π, eπ⟩, q, ann⟩ := And.intro (exists_halves (F := F) 1 γ⁻¹) (exists_ann (od y))
    obtain ⟨w, nw, le⟩ := exists_comap K q (q * z)
    have eA : move (rest j) '' A = (γ • ·) '' A := image_congr (eγ · <| .inl ·)
    refine ⟨j, l', γ⁻¹, fun x i z k => by simpa [eγ z (.inr k)] using (copies_apart i z).smul γ⁻¹, γ⁻¹ • y, ?_,
      by rw [rank_smul]; linarith [norm (W j) y, small l', part l'], π • w, ?_, le_trans ?_ (cost_Rk_span_ideal_le_of_few p (f _) (subset_union_right.trans (succ j).ge)
        (best.trans (add_le_add le_rfl (part l))) (few.of ((Under.move _ a).tens_left N)))⟩
    · simp only [W, eA] at m
      simpa [← image2_mul, image_image2, image2_image_left, image2_image_right, -image_smul] using copy_mem_span γ⁻¹ m
    · grw [rank_smul, nw, ann.norm_mul (e.ge (mem_sup_left dvd_rfl)), stop, norm_hom, ← large]; simp [add_div]
    refine le_trans (le_of_eq ?_) (Rk_image_le (MulSemiringAction.toRingHom 𝔖 K π) (DistribSMul.toAddMonoidHom F π) (by simp [map_smul]) _
      (Y' := ideal K (od (γ⁻¹ • y)) ⊔ ideal K (π • w)) fun x d => ?_)
    · simp [eA, tens_eq, image_image2, image2_image_right, eπ, -image_smul]
    · obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := mem_sup.1 (ann.ker (K := K) ▸ le (mul_dvd_mul_left q d))
      exact mem_sup.2 ⟨_, dvd_mul_right _ (π • v), _, dvd_mul_right _ (π • u), by simp [eπ, add_comm]⟩

variable [Algebra ℚ K]

theorem exists_unit_cover (a : A.Finite) (v : V.Finite) (b : B.Finite) (z : 0 ≤ r) (h : Rk (span Kᵐᵒᵖ (tens A V)) (span Kᵐᵒᵖ (tens A B) ⊔ ideal K y) ≤ .ofReal r)
    (l : 0 < Λ) (rich : 3 / 4 ≤ excess K Λ A ∅) (lt : 4 * r < s * Λ) (p : 0 < ε) : ∃ t : Set F, t.Finite ∧ t ⊆ span Kᵐᵒᵖ V ∧ HasFewFunctions K 0 s t ∧ ∃ c : K,
      ∃ z ∈ span Kᵐᵒᵖ (A ∪ (emb K F c * ·) '' A), IsUnit z ∧ ∃ w : F, ‖w‖ ≤ ε ∧ ∀ x ∈ V,
        ev z * od x ∈ span Kᵐᵒᵖ (tens (A ∪ (emb K F c * ·) '' A) (t ∪ B)) ⊔ (ideal K y ⊔ ideal K (ev (emb K F c) * y)) ⊔ ideal K w := by
  obtain ⟨t, f, sub, few, σ, m, large, w, n, k⟩ := exists_denominator (s := s) (δ := 1 / 4) a v (finite_tens a b) z h l (by nlinarith) (by linarith) (half_pos p)
  obtain ⟨c, e, unit⟩ := exists_double K (σ := σ) (by linarith)
  obtain ⟨w', i, j, sum⟩ := exists_ideal_sup K w (ev (emb K F c) * w)
  refine ⟨t, f, sub, few, c, _, add_mem (Submodule.span_mono subset_union_left m) (Submodule.smul_mem _ (op e) (Submodule.span_mono subset_union_right (mul_mem_span _ m))),
    unit, w', by linarith [rank_mul_le_right (ev (emb K F c)) w], fun x m => ?_⟩
  simp only [tens_eq, ← image2_union_right] at k
  rw [map_add, add_mul]
  refine add_mem (sup_le_sup (sup_le_sup (Submodule.span_mono ((tens_eq ..).ge.trans (tens_mono subset_union_left le_rfl))) le_sup_left) i (k x m))
    (mem_of_eq_of_mem (by simp [mul_assoc, (commute_evenEmbedding_oddEmbedding (emb K F e) x).eq]) (Submodule.smul_mem _ (op (ev e)) (x := ev (emb K F c) * (ev σ * od x)) ?_))
  have := Submodule.mem_map_of_mem (f := lmul K (ev (emb K F c))) (k x m)
  simp only [Submodule.map_sup, map_ideal, ← span_lmul, ← tens_eq, ← tens_lmul] at this
  exact sup_le_sup (sup_le_sup (Submodule.span_mono (tens_mono subset_union_right le_rfl)) le_sup_right) j this

end FormsAsCovers.Summit.Diagonal.Seeds

import Gln.GaussianModel.AllRanks.Variety.GenericPoints.Main

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Function MulOpposite Finset
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)

variable {K F Ω ι : Type} [OpField K] [OpField F] [OpField Ω] {N n : ℕ} {E : ℕ → Ω}

variable (Ω) in
def beyond (N : ℕ) : Submodule Ωᵐᵒᵖ (ℕ → Ω) := ⨅ l < N, (LinearMap.proj l).ker

@[simp] theorem mem_beyond {x : ℕ → Ω} : x ∈ beyond Ω N ↔ ∀ l < N, x l = 0 := by simp [beyond]

theorem Rk_beyond (X : Submodule Ωᵐᵒᵖ (ℕ → Ω)) (N) : Rk X (beyond Ω N) = ∑ j ∈ range N, Rk ((X ⊓ beyond Ω j).map (.proj j)) ⊥ := by
  induction N with
  | zero => simp [beyond]
  | succ N h => rw [sum_range_succ, ← h, Rk.map_bot, ← Rk.inf_right, beyond, Nat.iInf_lt_succ]; rfl

theorem le_Rk_triangular {X : Submodule Ωᵐᵒᵖ (ℕ → Ω)} (x : ℕ → ℕ → Ω) (m : ∀ j, x j ∈ X) (z : ∀ j, ∀ l < j, x j l = 0) (N) :
    .ofReal (∑ j ∈ range N, ‖x j j‖) ≤ Rk X (beyond Ω N) := by
  rw [Rk_beyond, ENNReal.ofReal_sum_of_nonneg (by simp)]
  exact sum_le_sum fun j _ => (Rk_img _).ge.trans (Rk.mono_left (img_le.2 (Submodule.mem_map_of_mem (f := .proj j) (Submodule.mem_inf.2 ⟨m j, mem_beyond.2 (z j)⟩))))

theorem exists_pivots {X : Submodule Ωᵐᵒᵖ (ℕ → Ω)} (g : X.FG) : ∃ x : ℕ → ℕ → Ω, (∀ j, x j ∈ X) ∧ (∀ j, ∀ l < j, x j l = 0) ∧
    (∀ j, x j j * x j j = x j j) ∧ ∀ N, (Rk X (beyond Ω N)).toReal = ∑ j ∈ range N, ‖x j j‖ := by
  have sat j : Saturated (beyond Ω j) := .iInf fun l => .iInf fun _ => (saturated_bot (A := Ω) (M := Ω)).comap (LinearMap.proj l : (ℕ → Ω) →ₗ[Ωᵐᵒᵖ] Ω)
  have this j : ∃ x ∈ X ⊓ beyond Ω j, x j * x j = x j ∧ (X ⊓ beyond Ω j).map (LinearMap.proj j : (ℕ → Ω) →ₗ[Ωᵐᵒᵖ] Ω) = img (x j) := by
    obtain ⟨e, i, h⟩ := saturated_iff_img.1 (saturated_iff_fg.2 (((sat j).fg_inf g).map (LinearMap.proj j : (ℕ → Ω) →ₗ[Ωᵐᵒᵖ] Ω)))
    obtain ⟨x, m, rfl⟩ := Submodule.mem_map.1 (h.ge (self_mem_img e))
    exact ⟨x, m, i, h⟩
  choose x m i h using this
  refine ⟨x, fun j => (m j).1, fun j => mem_beyond.1 (m j).2, i, fun N => ?_⟩
  rw [Rk_beyond]; simp [h, ENNReal.toReal_sum]

theorem exists_sum_factor {x y : Ω} (p : 0 < n) (l : ‖x‖ ≤ n * ‖y‖) : ∃ b a : ℕ → Ω, ∑ k ∈ range n, b k * (y * a k * x) = x := by
  obtain ⟨w, reg⟩ := OpField.regular x
  obtain ⟨g, ap⟩ := exists_apart_copy (corner Ω n) (x * w)
  obtain ⟨⟨u, v⟩, e, k⟩ := ap.exists_fresh (P := fun q : (Fin n → Ω) × (Fin n → Ω) => ∑ k, q.1 k * g • corner Ω n * q.2 k = 1)
    (Prod.exists.2 (exists_compression (by simp [corner_spec.2, p.ne']))) fun h f q e => by simpa [smul_sum, f] using congrArg (h • ·) e
  obtain ⟨b, a, f⟩ := exists_factor (x := g • corner Ω n * (x * w)) (y := y)
    (by rwa [ap.rank_mul, rank_smul, corner_spec.2, rank_mul_quasi reg, inv_mul_le_iff₀ (by simpa)])
  refine ⟨fun k => if h : k < n then u ⟨k, h⟩ * b else 0, fun k => if h : k < n then a * v ⟨k, h⟩ else 0, ?_⟩
  conv_rhs => rw [← reg, ← one_mul (x * w), ← e, sum_mul, sum_mul]
  refine (sum_range _).trans (sum_congr rfl fun i _ => ?_)
  simp only [i.2, dite_true, Fin.eta]
  linear_combination (norm := noncomm_ring) u i * f * v i * x - u i * g • corner Ω n * ((prod_apart.1 k).2.apply i).commute.eq * x

structure IsWeights (N : ℕ) (E : ℕ → Ω) : Prop where
  mul : ∀ j < N, ∀ l < N, E j * E l = if j = l then E j else 0
  sum : ∑ j ∈ range N, E j = 1

theorem sum_mul_weight (h : ∀ j < N, ∀ l < N, E j * E l = if j = l then E j else 0) {l} (i : l < N) :
    (∑ j ∈ range N, E j) * E l = E l ∧ E l * ∑ j ∈ range N, E j = E l := by
  rw [sum_mul, mul_sum, sum_congr rfl fun j m => h j (mem_range.1 m) l i, sum_congr rfl fun j m => h l i j (mem_range.1 m)]; simp [i]

variable (Ω) in
theorem exists_weights {w : ℕ → ℝ} (p : ∀ j, 0 ≤ w j) (s : ∑ j ∈ range N, w j = 1) : ∃ E : ℕ → Ω, IsWeights N E ∧ ∀ j < N, ‖E j‖ = w j := by
  suffices ∀ f : Ω, f * f = f → ∑ j ∈ range N, w j = ‖f‖ → ∃ E : ℕ → Ω, (∀ j < N, ∀ l < N, E j * E l = if j = l then E j else 0) ∧
      ∑ j ∈ range N, E j = f ∧ ∀ j < N, ‖E j‖ = w j from (this 1 (by simp) (by simpa)).imp fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  clear s
  induction N with
  | zero => exact fun f _ h => ⟨0, by simpa [eq_comm] using h⟩
  | succ N h =>
    intro f i s
    rw [sum_range_succ] at s
    obtain ⟨e, j, a, b, r⟩ := exists_part i (sum_nonneg fun j (_ : j ∈ range N) => p j) (by linarith [p N])
    obtain ⟨E, m, k, n⟩ := h e j r.symm
    have c {l} (i : l < N) : (f - e) * E l = 0 ∧ E l * (f - e) = 0 := by
      obtain ⟨u, v⟩ := k ▸ sum_mul_weight m i
      exact ⟨by linear_combination (norm := noncomm_ring) a * E l - f * u, by linear_combination (norm := noncomm_ring) E l * b - v * f⟩
    have d : ‖f - e‖ = w N := by have := rank_one_sub_mul j a; rw [sub_mul, one_mul, b] at this; linarith
    refine ⟨fun j => if j < N then E j else f - e, ?_, by simp [sum_range_succ, sum_ite_of_true, k], ?_⟩ <;> simp only [Nat.forall_lt_succ_right]
    · exact ⟨fun j h => ⟨fun l k => by simp [h, k, m], by simp [h, h.ne, c]⟩, fun l h => by simp [h, h.ne', c], by simp [sub_mul, mul_sub, i, j, a, b]⟩
    · simp +contextual [n, d]

namespace IsWeights

variable (h : IsWeights N E)
include h

theorem mix_mul (m x : ℕ → Ω) :
    (∑ j ∈ range N, od (E j) * ev (m j)) * ∑ j ∈ range N, od (E j) * x j = ∑ j ∈ range N, od (E j) * (ev (m j) * x j) := by
  rw [sum_mul_sum]
  refine sum_congr rfl fun j i => (sum_eq_single_of_mem j i fun l k n => ?_).trans ?_ <;>
    rw [(commute_evenEmbedding_oddEmbedding ..).mul_mul_mul_comm, ← map_mul, h.mul _ (mem_range.1 ‹_›) _ (mem_range.1 ‹_›)]
  exacts [by simp [n.symm], by simp]

def mix : (ℕ → Ω) →+* Ω :=
  .mk' ⟨⟨fun m => ∑ j ∈ range N, od (E j) * ev (m j), by simpa using congrArg od h.sum⟩, fun _ _ => by simp [h.mix_mul]⟩ (by simp [mul_add, sum_add_distrib])

theorem mix_apply (m) : h.mix m = ∑ j ∈ range N, od (E j) * ev (m j) := rfl

theorem exists_pivot (z : Ω) : ∃ e, e * e = e ∧ ‖e‖ = ‖z‖ ∧ ‖e * z‖ = ‖z‖ ∧ ∀ m, Commute (od e) (h.mix m) := by
  let L : Ω →ₗ[Ωᵐᵒᵖ] ℕ → Ω := .pi fun j => DistribSMul.toLinearMap _ _ (if j < N then E j else 0)
  have rk y : Rk ((img y).map L) (beyond Ω N) = .ofReal ‖y‖ := by
    rw [Rk.map_left, bot_unique (a := Submodule.comap ..) fun x m => ?_, Rk_img]; rfl
    rw [← one_mul x, ← h.sum, sum_mul]
    exact sum_eq_zero fun j i => by simpa [L, mem_range.1 i] using mem_beyond.1 m j (mem_range.1 i)
  obtain ⟨x, m, zero, idem, sum⟩ := exists_pivots ((Submodule.fg_span_singleton z).map L)
  replace sum := sum N
  rw [← img, rk, ENNReal.toReal_ofReal (by simp)] at sum
  choose y m eq using fun j => Submodule.mem_map.1 (m j)
  replace eq j l (i : l < N) : E l * y j = x j l := by simpa [L, i] using congrFun (eq j) l
  have left j (i : j < N) l (k : l < N) : E j * x l l = if j = l then x j j else 0 := by
    rw [← eq l l k, ← mul_assoc, h.mul j i l k]; split <;> simp [*]
  obtain ⟨e, he⟩ : ∃ e, e = ∑ j ∈ range N, x j j * E j := ⟨_, rfl⟩
  have a j (i : j < N) : E j * e = x j j * E j := by
    rw [he, mul_sum, sum_congr rfl fun l k => by rw [← mul_assoc, left j i l (mem_range.1 k)]]; simp [i]
  have b j (i : j < N) : e * E j = x j j * E j := by
    rw [he, sum_mul, sum_congr rfl fun l k => by rw [mul_assoc, h.mul l (mem_range.1 k) j i]]; simp [i]
  have u : ‖e‖ ≤ ‖z‖ := he ▸ sum ▸ norm_sum_le_of_le _ fun _ _ => rank_mul_le_left ..
  have v : ‖z‖ ≤ ‖e * z‖ := by
    have k j l (i : l < N) : L (e * y j) l = x l l * x j l := by simp [L, i, ← mul_assoc, a l i, ← eq j l i]
    have := le_Rk_triangular (X := (img (e * z)).map L) (fun j => L (e * y j)) (fun j => ⟨_, mem_img.2 (mul_dvd_mul_left e (mem_img.1 (m j))), rfl⟩)
      (fun j l i => by by_cases c : l < N; exacts [by simp [k j l c, zero j l i], by simp [L, c]]) N
    rwa [rk, ENNReal.ofReal_le_ofReal_iff (by simp), sum_congr rfl fun j i => by rw [k j j (mem_range.1 i), idem], ← sum] at this
  refine ⟨e, ?_, by linarith [rank_mul_le_left e z], by linarith [rank_mul_le_left e z], fun m => Commute.sum_right _ _ _ fun j i =>
    (Commute.map ((b j (mem_range.1 i)).trans (a j (mem_range.1 i)).symm) od).mul_right (commute_evenEmbedding_oddEmbedding ..).symm⟩
  nth_rw 1 3 [he]
  rw [sum_mul]; exact sum_congr rfl fun j i => by rw [mul_assoc, a j (mem_range.1 i), ← mul_assoc, idem]

theorem exists_combination {g : Fin n → 𝔖} {w : ℝ} (z : 0 ≤ w) (small : ∀ j < N, ‖E j‖ ≤ w) (fix : ∀ k t, g k (even t) = even t)
    (ap : Pairwise fun k l => ∀ i j, g k • od (E i) ⫫ g l • od (E j)) (total : ∑ j ∈ range N, ‖E j‖ = 1) {m : ι → ℕ → Ω} {d : ι → Ω}
    (solve : ∀ τ : Fin n → ℕ, Injective τ → ∃ l : Fin n → Ω, ∀ b, ∑ k, l k * m b (τ k) = d b) :
    ∃ L : Fin n → Ω, ∀ b, ‖∑ k, L k * g k • h.mix (m b) - ev (d b)‖ ≤ n ^ 2 * w := by
  classical
  replace fix k (s : Ω) : g k • ev s = ev s := (lies_ev s).fixed (Set.forall_mem_range.2 (fix k))
  let f k (j : Fin N) := g k • od (E j)
  have mul k (i j : Fin N) : f k i * f k j = if i = j then f k i else 0 := by
    simp only [f, ← smul_mul', ← map_mul, h.mul i i.2 j j.2, Fin.val_inj]; split <;> simp
  have := Subring.isMulCommutative_closure (s := .range (uncurry f)) <| by
    rintro _ ⟨⟨k, i⟩, rfl⟩ _ ⟨⟨l, j⟩, rfl⟩ -
    obtain rfl | n := eq_or_ne k l
    exacts [by by_cases e : i = j <;> simp [commute_iff_eq, mul, e, eq_comm (a := j)], (ap n i j).commute]
  obtain ⟨P, sum, pf, comm⟩ : ∃ P : (Fin n → Fin N) → Ω, ∑ τ, P τ = 1 ∧ (∀ τ k j, P τ * f k j = if τ k = j then P τ else 0) ∧ ∀ τ s, Commute (ev s) (P τ) := by
    let e k j : Subring.closure (.range (uncurry f)) := ⟨f k j, Subring.subset_closure ⟨(k, j), rfl⟩⟩
    let _ : CommRing (Subring.closure (.range (uncurry f))) := { mul_comm := this.1.1 }
    refine ⟨fun τ => Subring.subtype _ (∏ k, e k (τ k)), ?_, fun τ k j => ?_, fun τ s => ?_⟩
    · rw [← map_sum, ← Fintype.prod_sum, prod_eq_one fun k _ => Subtype.ext (by simpa [e, f, sum_range, smul_sum] using congrArg (g k • od ·) h.sum), map_one]
    · simp only [← prod_erase_mul _ _ (mem_univ k), map_mul, mul_assoc]; simp only [Subring.subtype_apply, e, mul, mul_ite, mul_zero]
    · refine (Subring.closure_le (t := .centralizer {ev s})).2 ?_ (∏ k, e k (τ k)).2 _ rfl
      rintro _ ⟨⟨k, j⟩, rfl⟩ _ rfl; simpa [fix] using! congrArg (g k • ·) (commute_evenEmbedding_oddEmbedding s (E j)).eq
  choose! l hl using fun (τ : Fin n → Fin N) (i : Injective τ) => solve (τ ·) (Fin.val_injective.comp i)
  obtain ⟨y, hy, ny⟩ := exists_fix_all univ.offDiag fun q : Fin n × Fin n => ∑ j, f q.1 j * f q.2 j
  refine ⟨fun k => ∑ τ, P τ * ev (l τ k), fun b => le_trans ?_ (ny.trans ((sum_le_card_nsmul _ _ w fun q i => ?_).trans ?_))⟩
  · suffices e : _ = ∑ τ, ev (∑ k, l τ k * m b (τ k) - d b) * P τ * y from (congrArg norm (e.trans (sum_mul ..).symm)).trans_le (rank_mul_le_right ..)
    rw [← mul_one (ev (d b)), ← sum, mul_sum]
    simp only [sum_mul]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun τ _ => .trans (b := ev (∑ k, l τ k * m b (τ k) - d b) * P τ) ?_ ?_
    · have e k : P τ * g k • h.mix (m b) = ev (m b (τ k)) * P τ := by
        simp only [mix_apply, sum_range, smul_sum, smul_mul', fix, mul_sum, ← mul_assoc]; simp only [f] at pf; simp [pf, (comm ..).eq]
      simp only [← (comm ..).eq, mul_assoc, e, map_sub, map_sum, map_mul, sub_mul, sum_mul]
    by_cases i : Injective τ
    · simp [hl τ i]
    obtain ⟨k, k', e, n⟩ := not_injective_iff.1 i
    have : P τ * ∑ j, f k j * f k' j = P τ := by simp [mul_sum, ← mul_assoc, pf, e]
    rw [mul_assoc, ← this, mul_assoc, hy (k, k') (by simpa)]
  · rw [← one_mul w, ← total, sum_mul, sum_range]
    exact norm_sum_le_of_le _ fun j _ => by grw [(ap (mem_offDiag.1 i).2.2 j j).rank_mul, ← small j j.2]; simp
  · grw [nsmul_eq_mul, card_le_univ]; simp [sq]

end IsWeights

variable [Consts K F] {j : K →ₒ Ω} {p : ℕ → F →ₒ Ω}

theorem exists_complement [Serves K F] {M : Type} [AddCommGroup M] [Module Fᵐᵒᵖ M] (v : ι → M) (s : Finset ι) : ∃ q : ι → K,
    Rk (span Fᵐᵒᵖ (v '' s)) ⊥ = .ofReal (∑ a ∈ s, ‖q a‖) ∧ .ofReal (∑ a ∈ s, ‖q a‖) ≤ Rk (span Fᵐᵒᵖ ((fun a => op (emb K F (q a)) • v a) '' s)) ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s n h =>
    obtain ⟨q, e, l⟩ := h
    let f : F →ₗ[Fᵐᵒᵖ] M := ⟨⟨(op · • v a), by simp [add_smul]⟩, by simp [mul_smul]⟩
    obtain ⟨w, idem, k⟩ := saturated_iff_img.1 (Rk.closed_closure ((span Fᵐᵒᵖ (v '' s)).comap f))
    have rk (x : F) : Rk (Fᵐᵒᵖ ∙ op x • v a) (span Fᵐᵒᵖ (v '' s)) = .ofReal ‖(1 - w) * x‖ := by
      rw [show Fᵐᵒᵖ ∙ op x • v a = (img x).map f by rw [img, Submodule.map_span, Set.image_singleton]; rfl, Rk.map_left]
      exact Bezout.Rk_img_of_le idem (k ▸ Rk.le_closure _) (k ▸ Rk.closure_self _) x
    obtain ⟨c, -, r⟩ := exists_idempotent K (norm_nonneg (1 - w)) (GaussianFoundations.Laurent.rank_le_one _)
    obtain ⟨γ, g⟩ := exists_rank_mul_const K (1 - w) (emb K F c)
    rw [OpHom.rank_map, r, min_self, mul_assoc, ← map_mul] at g
    replace r : ‖γ * c‖ = ‖1 - w‖ := (r ▸ rank_mul_le_right ..).antisymm (g.ge.trans ((rank_mul_le_right ..).trans_eq (OpHom.rank_map ..)))
    have u b (m : b ∈ s) : update q a (γ * c) b = q b := update_of_ne (ne_of_mem_of_not_mem m n) ..
    refine ⟨update q a (γ * c), ?_⟩
    simp only [coe_insert, Set.image_insert_eq, Submodule.span_insert, sum_insert n, update_self, sup_comm (span _ {_}), Rk.sup_left, sup_bot_eq]
    rw [sum_congr rfl fun b m => congrArg norm (u b m), Set.image_congr (s := (s : Set ι)) fun b m => congrArg (fun x => op (emb K F x) • v b) (u b m),
      add_comm ‖_‖, ENNReal.ofReal_add (by positivity) (by simp), r]
    refine ⟨by simpa [e] using rk 1, add_le_add l ((g ▸ rk _).ge.trans (Rk.anti_right (span_le.2 ?_)))⟩
    rintro _ ⟨b, m, rfl⟩; exact Submodule.smul_mem _ _ (subset_span ⟨b, m, rfl⟩)

theorem IsGeneric.exists_interpolation [Serves K F] [Fintype ι] [DecidableEq ι] (h : IsGeneric j p) (V : ι → F) (n : ℕ) : ∃ q : ι → K,
    rankAt p (range n) (.range V) = ∑ a, ‖q a‖ ∧ ∀ a (τ : Fin n → ℕ), Injective τ →
      ∃ l : Fin n → Ω, ∀ b, ∑ k, l k * p (τ k) (V b * emb K F (q b)) = if a = b then j (q a) else 0 := by
  obtain ⟨G, _, _, i, _, e, -, lift⟩ := exists_serves j
  choose P hP c using fun k => lift F (p k) (h.const k)
  have eq (V : ι → F) : rankAt p (range n) (.range V) = rankAt P (range n) (.range V) := by
    rw [rankAt_range, rankAt_range, ← rowRank_map i.toRingHom (Set.toFinite _)]; simp [Set.image_image, hP]
  obtain ⟨q, rk, l⟩ := exists_complement (K := K) (F := G) (fun a (k : range n) => P k (V a)) univ
  rw [coe_univ, Set.image_univ] at rk l
  refine ⟨q, by rw [eq, rankAt, values, ← Set.range_comp]; exact (congrArg _ rk).trans (ENNReal.toReal_ofReal (by positivity)), fun a τ inj => ?_⟩
  replace l : ∑ a, ‖q a‖ ≤ rankAt p (univ.image τ) (.range fun b => V b * emb K F (q b)) := by
    rw [h.even (B' := range n) (Set.finite_range _) (by simp [card_image_of_injective _ inj]), eq, rankAt, ← ENNReal.ofReal_le_iff_le_toReal (by simp)]
    simpa [values, ← Set.range_comp, comp_def, c, Pi.smul_def] using l
  let M : Matrix (Fin n) ι Ω := .of fun k b => p (τ k) (V b * emb K F (q b))
  let Q := Matrix.diagonal fun a => j (q a)
  rw [rankAt_range, coe_image, coe_univ, Set.image_univ, ← Set.range_comp, rowRank_range] at l
  have ker : Mx.ker Q = Mx.ker M := by
    refine (saturated_bot_pi.comap _).eq_of_le' (fun x m => ?_) le_top ?_ (by simp)
    · rw [show M = Matrix.of (fun k b => p (τ k) (V b)) * Q by ext; simp [M, Q, h.const], Mx.mem_ker, ← Matrix.mulVec_mulVec, Mx.mem_ker.1 m]; simp
    refine (Rk.range_left ..).ge.trans <| (Rk.mono_left (Mx.img_diagonal _).le).trans <| le_trans ?_ ((ENNReal.ofReal_le_of_le_toReal l).trans (Rk.range_left ..).le)
    simp [Mx.Rk_pi_bot, ENNReal.ofReal_sum_of_nonneg]
  obtain ⟨W, reg, -⟩ := Mx.regular M
  have : Q * W * M = Q := Mx.lin_injective <| LinearMap.ext fun x => by
    simpa [Matrix.mulVec_sub, sub_eq_zero, Matrix.mul_assoc] using ker.ge (x := (W * M).mulVec x - x) (by simp [Matrix.mulVec_sub, ← Matrix.mul_assoc, reg])
  exact ⟨(Q * W) a, congrFun₂ this a⟩

end Grand.Variety

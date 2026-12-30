import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LosTheorem

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Fibration

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model Pairing
open MulOpposite (op)
open FormsAsCovers.Blur.True (Close)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (Z : B.Seed) (S : B.Square) {D D' : P → ℝ} {γ ε δ μ K : ℝ} {k : ℕ}

local notation "𝔽" => X.self.Fn

variable (X) in
structure _root_.FormsAsCovers.Summit.Diagonal.Seeds.Entry (D : P → ℝ) (k : ℕ) where
  (a b : Fin k → ℕ × ℕ → X.F)
  mem (l) : mk₂ (a l) ∈ secs X D ∧ mk₂ (b l) ∈ secs X D

def Square.value (e : Entry X D k) (q : ℕ × ℕ) : S.G := ∑ l, S.x (e.a l q) * S.y (e.b l q)

theorem Square.isShort_value (e : Entry X D k) : S.IsShort (S.value e) := by
  simpa only [Finset.sum_fn] using! Square.IsShort.sum (s := .univ) fun l _ => (Square.IsShort.x (S := S) (e.a l)).mul_y (e.b l)

theorem Square.mk_value (e : Entry X D k) : mk₂ (S.value e) = ∑ l, twice S.x (mk₂ (e.a l)) * twice S.y (mk₂ (e.b l)) := by
  simp only [twice_mk, ← map_mul, ← map_sum, Finset.sum_fn]; rfl

namespace Seed

theorem eventually_entry {f} (m : f ∈ (Z.pairing S).poly D D) : ∀ᶠ k in atTop, ∃ e : Entry X D k, mk₂ (S.value e) = f := by
  induction m using AddSubmonoid.closure_induction_left with
  | zero => exact .of_forall fun _ => ⟨⟨0, 0, by simp⟩, by simp [S.mk_value]⟩
  | add_left f m g _ ih =>
    obtain ⟨a, i, b, j, rfl⟩ := m
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (mk₂_surjective a) (mk₂_surjective b)
    rw [← map_add_atTop_eq_nat 1]
    exact ih.mono fun k ⟨e, h⟩ => ⟨⟨Fin.cons a e.a, Fin.cons b e.b, Fin.cases ⟨i, j⟩ e.mem⟩, by rw [S.mk_value, Fin.sum_univ_succ, ← h, S.mk_value]; rfl⟩

theorem image_images (𝒵 𝒵' : Set (ℕ × ℕ → S.G)) : (Z.pairing S).image (mk₂ '' 𝒵) (Z.images S 𝒵') = Z.images S (𝒵 * 𝒵') := by
  simp only [Pairing.image, images, iSup_image, ← image2_mul, iSup_image2, Submodule.map_iSup, map_mul, mul_smul]; rfl

theorem _root_.FormsAsCovers.Summit.Diagonal.Pairing.Rk_image_le_card (S : Pairing X) {g : Set S.E} (f : g.Finite) (W W') : Rk (S.image g W) (S.image g W') ≤ g.ncard * Rk W W' := by
  lift g to Finset S.E using f
  exact (Rk.mono_left (g.sup_eq_iSup _).ge).trans ((Rk.finsetSup_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun _ m =>
    (Rk.anti_right (le_image m)).trans (Rk.map_le ..)).trans (by simp)))

theorem exists_multipliers {𝒵 : Set (ℕ × ℕ → S.G)} (f : 𝒵.Finite) (c : IsConvex D) {T : Set Site} (t : T.Countable) {W r}
    (h : Rk W ((Z.pairing S).image (mk₂ '' 𝒵) ((Z.pairing S).gen D)) < r) :
    ∃ A : Set (ℕ × ℕ → X.F), A.Finite ∧ (∀ a ∈ A, Lies Tᶜ a) ∧ (∀ a ∈ A, mk₂ a ∈ secs X D) ∧ Rk W (Z.images S (𝒵 * S.xs A)) < r := by
  obtain ⟨ε, p, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := (mk₂ '' 𝒵).ncard) (by simp) (tsub_pos_of_lt h).ne'
  obtain ⟨A, off, fin, m, near⟩ := Z.exists_images S (good := {a | Lies Tᶜ a})
    (fun A f => have := f.to_subtype; (exists_copy_off (Subtype.val : A → _) t).imp fun _ h a m => h.apply ⟨a, m⟩) c (ENNReal.coe_pos.2 p)
  refine ⟨A, fin, off, m, (Rk.triangle ..).trans_lt (lt_tsub_iff_left.1 (lt_of_le_of_lt ?_ small))⟩
  grw [← image_images, Rk_image_le_card _ (f.image _), near, mul_comm]

theorem le_map_den (p : (Z.pairing S).Rule) (D) :
    ((Z.pairing S).gen D).map ((Z.pairing S).act (twice S.x p.σ)) ≤ ((Z.pairing S).gen D).map ((Z.pairing S).act p.den) := by
  rintro _ ⟨v, m, rfl⟩
  refine ⟨_, (Z.isFree S).y_mem p.τ⁻¹.1 D ⟨v, m, rfl⟩, (mul_smul p.den.1 ..).symm.trans (congrArg (· • v) ?_)⟩
  rw [p.val_den, mul_assoc, ← map_mul, p.τ.mul_inv, map_one, mul_one]

end Seed

namespace Square.Slight

variable {S} (C : S.Slight)

theorem Thick.le {C : S.Slight} {R A M : Set X.F} {N} (h : C.Thick γ R μ) (u : Under X.k ε R A) (n : C.Is γ N) (fN : N.Finite) (f : (A ∪ M).Finite)
    (ap : ∀ g ∈ N, ∀ a ∈ A ∪ M, g ⫫ a) {w : X.F} (small : ‖w‖ + ε ≤ γ) :
    .ofReal (γ * μ) ≤ Rk (span X.Fᵐᵒᵖ (S.x '' A)) (span X.Fᵐᵒᵖ (N * S.x '' M) ⊔ ideal X.F (S.x w)) := by
  obtain ⟨π, e, o⟩ := exists_standard fN (f.image S.x) fun g m => forall_mem_image.2 fun a i => (S.x.apart (ap g m a i).symm).symm
  obtain ⟨l, y, g, ny, u⟩ := u
  obtain ⟨θ, k⟩ := exists_halves (F := S.G) 1 g
  obtain ⟨z, a, b, sum⟩ := exists_ideal_sup X.k (od l * (θ * π) • w) (od y)
  have move {a} (m : a ∈ A ∪ M) : (θ * π) • S.x a = od (S.x (g • a)) := by rw [mul_smul, o _ ⟨a, m, rfl⟩, (k _).2, map_smul S.x]
  refine (h N fN n z (by grw [sum, rank_mul_le_right, rank_smul, norm_hom, ny, small])).trans (le_trans ?_ ((Rk.map_le (lmul X.F (S.x (od l))) ..).trans (Rk_copy (θ * π) ..)))
  rw [Submodule.map_sup, Seeds.map_ideal, ← span_lmul, ← span_lmul]
  refine le_trans (Rk.mono_left ?_) ((Rk.sup_self ..).trans_le (Rk.anti_right (sup_le_sup (Submodule.span_mono ?_) (ideal_mono (by simpa [map_smul] using map_dvd S.x (a dvd_rfl))))))
  · refine span_le.2 (image_subset_iff.2 (image_subset_iff.2 fun r m => ?_))
    obtain ⟨c, i, d⟩ := u r m
    have mem := mul_mem_span (S.x (od l)) (od_mem_span_image (copy_mem_span g (S.mem_span (span_tower B.ground_le i))))
    rw [← sup_assoc]
    refine mem_share.2 ⟨_, Submodule.mem_sup_left (Submodule.span_mono (image_mono ?_) mem), by simpa [map_smul S.x] using map_dvd S.x (mem_ideal.1 (b (map_dvd od d)))⟩
    rintro _ ⟨_, ⟨_, ⟨a, m, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, m, rfl⟩, (move (.inl m)).trans (by rw [map_smul S.x])⟩
  · rintro _ ⟨_, ⟨_, ⟨f, i, _, ⟨m, j, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact mem_tens.2 ⟨f, i, _, ⟨l * g • m, rfl⟩, by dsimp only; rw [smul_mul', move (.inr j), mul_smul, e f i, (k _).1]; simp [ev_left_comm]⟩

theorem Thick.le_close {C : S.Slight} {R A M V : Set X.F} {N} {σ : X.Fˣ} {T : Set Site} {Λ θ r : ℝ} (h : C.Thick γ R μ) (u : Under X.k (γ / 2) R A) (n : C.Is γ N)
    (fN : N.Finite) (fA : A.Finite) (fM : M.Finite) (fV : V.Finite) (lN : ∀ g ∈ N, Lies T g) (lσ : Lies T σ.1) (lM : ∀ a ∈ M, Lies Tᶜ a)
    (sub : insert (S.x σ) (N * S.x '' M) ⊆ span X.Fᵐᵒᵖ (S.x '' V)) (p : 0 < Λ) (z : 0 < θ) (few : excess B.L Λ (tens V A) ∅ < γ / 2)
    (close : Close X.F θ r (tens {S.x σ} (S.x '' A)) (tens (N * S.x '' M) (S.x '' A))) : γ * μ ≤ r + Λ * (θ + θ) := by
  obtain ⟨⟨w, nw, tame⟩, r0, y, ny, rank⟩ := And.intro (S.exists_descent (finite_tens fV fA) p few z) close
  have inside {W} (l : W ⊆ insert (S.x σ) (N * S.x '' M)) : span X.Fᵐᵒᵖ (tens W (S.x '' A)) ≤ span _ (S.x '' tens V A) :=
    image_tens S.x V A ▸ span_le.2 (tens_subset_span (l.trans sub) subset_span)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add r0 (by positivity)]
  refine (h.le (M := tens M A) (w := ev σ⁻¹.1 * w) (u.right (.under_move_image TestsBoundedBy.odd fA)) (N := ev '' ((S.x σ⁻¹.1 * ·) '' N)) ?_ ((fN.image _).image _)
    ((fA.image _).union (finite_tens fM fA)) ?_ (by linarith [rank_mul_le_right (ev σ⁻¹.1) w])).trans
    (le_of_eq_of_le ?_ ((Rk.map_le (lmul X.F (ev (S.x σ⁻¹.1))) (span _ (tens {S.x σ} (S.x '' A))) (span _ (tens (N * S.x '' M) (S.x '' A)) ⊔ ideal X.F (S.x w))).trans ?_))
  · obtain ⟨g, e⟩ := exists_move_on TestsBoundedBy.even (fN.image (S.x σ⁻¹.1 * ·)).countable
    exact C.mono le_rfl (image_congr e).le (C.copy g (C.mul _ n))
  · rintro _ ⟨_, ⟨g, i, rfl⟩, rfl⟩ a m
    refine (S.x.apart_iff.1 (.symm ?_)).symm
    obtain ⟨a, -, rfl⟩ | m := m
    · exact map_oddEmbedding S.x a ▸ evenEmbedding_apart_oddEmbedding ..
    obtain ⟨b, j, a, -, rfl⟩ := mem_tens.1 m
    rw [map_mul S.x, map_ev, map_oddEmbedding]
    exact (((lies_move _ (S.x.lies_iff.2 (lM b j))).apart (lies_move _ ((lying S.G T).mul_mem (S.x.lies_iff.2 (lies_inv lσ)) (lN g i)))
      ((disjoint_image_iff TestsBoundedBy.even.injective).2 disjoint_compl_left)).mul (evenEmbedding_apart_oddEmbedding ..).symm).symm
  · rw [Submodule.map_sup, Seeds.map_ideal, ← span_lmul, ← span_lmul, ← tens_lmul, ← tens_lmul, image_singleton, ← map_mul, σ.inv_mul, map_one, map_mul, map_ev]
    congr 2
    · exact (image_comm (map_oddEmbedding S.x)).trans one_tens.symm
    · rw [image_tens, tens, tens, ← singleton_mul, ← singleton_mul]; simp only [image_mul, mul_assoc]
  grw [Rk.triangle _ ((span _ (tens (N * S.x '' M) (S.x '' A)) ⊔ ideal X.F y) ⊓ span _ (S.x '' tens V A)), Rk.inf_le_add, rank,
    Rk.eq_zero (inside (singleton_subset_iff.2 (.inl rfl))), add_zero, sup_inf_assoc_of_le _ (inside (subset_insert ..)), Rk.sup_sup, Rk.self, zero_add, inf_comm, tame, ny]

theorem _root_.FormsAsCovers.Summit.Diagonal.Fibration.Square.value_mul_mem (S : B.Square) {e : Entry X D k} {T : Set Site} {a : X.F} {V : Set X.F} (lies : Lies T e.b) (off : Lies Tᶜ a)
    {q} (m : ∀ l, e.a l q * a ∈ V) : S.value e q * S.x a ∈ span X.Fᵐᵒᵖ (S.x '' V) := by
  rw [value, Finset.sum_mul]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [mul_assoc, (commute_of_lies (S.y.lies_iff.2 ((lies.apply l).apply q)) (S.x.lies_iff.2 off)).eq, ← mul_assoc, ← map_mul]
  exact Submodule.smul_mem _ (op (e.b l q)) (subset_span ⟨_, m l, rfl⟩)

theorem le_of_terms {U} {ι : Type} [Finite ι] (z : 0 < γ) (K0 : 0 < K) (like : ∀ᶠ m in late, B.Like X (C.Thick γ) U (γ / 2) K (Z.κ m) (Z.A m)) {e : ι → Entry X D k}
    {σ : ℕ × ℕ → X.Fˣ} {M : Set (ℕ × ℕ → X.F)} {T : Set Site} {r : ℝ} (c : IsConvex D) (c' : IsConvex D') (deg : mk₂ (σ · |>.1) ∈ secs X D')
    (h : C.Exact (γ / 2) (mk₂ '' range (S.value <| e ·))) (lies : Lies T (fun f => S.value (e f), fun f => (e f).b, fun q => (σ q).1)) (fM : M.Finite)
    (off : ∀ a ∈ M, Lies Tᶜ a) (mem : ∀ a ∈ M, mk₂ a ∈ secs X D) (lt : Rk (Z.images S {(S.x <| σ ·)}) (Z.images S (range (S.value <| e ·) * S.xs M)) < .ofReal r) :
    γ / K ≤ r := by
  refine not_lt.1 fun up => ?_
  simp only [lies_prod] at lies
  have fin := finite_range (S.value <| e ·)
  have big : IsConvex (D' ⊔ (D + D)) := Divisors.sup_mem c' (Divisors.add_mem c c)
  have fV := ((finite_range fun x : ι × Fin k => (e x.1).a x.2).mul fM).insert (σ · |>.1)
  have lim := tendsto_terms big fV <| by
    rintro _ (rfl | ⟨_, ⟨x, rfl⟩, a, m, rfl⟩)
    · exact sections_mono₂ le_sup_left deg
    · exact mem_of_eq_of_mem (map_mul mk₂ ((e x.1).a x.2) a) (sections_mono₂ (le_sup_right (a := D')) (mul_mem_sections₂ ((e x.1).mem x.2).1 (mem a m)))
  obtain ⟨s, few⟩ := Z.exists_eventually_few_tensor big
  obtain ⟨Λ, Λ0, price : s / Λ < γ / 4⟩ := ((eventually_gt_atTop (0 : ℝ)).and (((tendsto_const_nhds (x := s)).div_atTop tendsto_id).eventually_lt_const
    (by positivity : 0 < γ / 4))).exists
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (sub_pos.2 up) (2 * Λ)
  have close := eventually_outer.1 (Z.eventually_close S (𝒵 := {(S.x <| σ ·)}) (𝒵' := range (S.value <| e ·) * S.xs M) (finite_singleton _) (fin.mul (fM.image _)) lt θ0)
  clear lt
  simp only [Seed.terms, outer, image_singleton, Prod.mk.eta] at close
  obtain ⟨q, close, slight, few⟩ := (close.and
    ((h.eventually fin (forall_mem_range.2 fun f => S.isShort_value (e f)) (half_lt_self z)).and (lim.eventually (few (γ / 4) (by positivity))))).exists
  obtain ⟨m, close, few, R, -, -, μ, thick, ratio, -, under, -⟩ := (close.and (few.and like)).exists
  have κ0 : (0 : ℝ) < Z.κ m := mod_cast Z.pos m
  rw [show (· q) '' (range (S.value <| e ·) * S.xs M) = (· q) '' range (S.value <| e ·) * S.x '' ((· q) '' M) from
    (image_mul (Pi.evalRingHom (fun _ => S.G) q)).trans (by simp only [image_image]; rfl)] at close
  replace few := (few.excess_le (mul_pos Λ0 κ0)).trans_lt (show _ < γ / 2 by rw [mul_div_mul_right _ _ κ0.ne']; linarith)
  have lN : ∀ g ∈ (· q) '' range (S.value <| e ·), Lies T g := forall_mem_image.2 (forall_mem_range.2 fun f => (lies.1.apply f).apply q)
  have lM : ∀ a ∈ (· q) '' M, Lies Tᶜ a := forall_mem_image.2 fun a m => (off a m).apply q
  have := Thick.le_close (σ := σ q) thick under slight (fin.image _) (Z.finite m) (fM.image _) (fV.image _) lN (lies.2.2.apply q) lM ?_ (mul_pos Λ0 κ0) θ0 few close
  · linarith [mul_lt_mul_of_pos_left ((lt_div_iff₀ K0).1 (show r + 2 * Λ * θ < γ / K by linarith)) κ0, mul_le_mul_of_nonneg_left this K0.le, mul_le_mul_of_nonneg_left ratio z.le]
  rintro _ (rfl | ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, _, ⟨_, ⟨a, i, rfl⟩, rfl⟩, rfl⟩)
  · exact subset_span ⟨σ q, ⟨(σ · |>.1), .inl rfl, rfl⟩, rfl⟩
  exact S.value_mul_mem (lies.2.1.apply f) ((off a i).apply q) fun l => ⟨(e f).a l * a, .inr (mul_mem_mul ⟨(f, l), rfl⟩ i), rfl⟩

theorem le_Rk_ker {U} (z : 0 < γ) (K0 : 0 < K) (like : ∀ᶠ m in late, B.Like X (C.Thick γ) U (γ / 2) K (Z.κ m) (Z.A m)) (p : (Z.pairing S).Rule) (h : C.Exact (γ / 2) p.B) :
    .ofReal (γ / K) ≤ Rk ((Z.pairing S).gen 0) p.ker := by
  refine not_lt.1 fun no => ?_
  obtain ⟨r, r0, lt, up⟩ := ENNReal.lt_iff_exists_real_btwn.1 no
  obtain ⟨⟨D, c, -, poly, lt⟩, D', c', deg, -⟩ := And.intro (p.exists_bottom (Z.finite_gen S convex_zero) lt) p.deg
  obtain ⟨k, entry⟩ := (p.finite.eventually_all.2 fun _ m => Z.eventually_entry S (poly m)).exists
  choose e eq using fun f : p.B => entry f f.2
  have := p.finite.to_subtype
  rw [show p.B = mk₂ '' range (S.value <| e ·) by simp [← range_comp', eq]] at h lt
  obtain ⟨σ, eσ⟩ : ∃ σ : ℕ × ℕ → X.Fˣ, mk₂ (σ · |>.1) = p.σ := by
    obtain ⟨σ, e⟩ := mk₂_surjective p.σ.1
    choose c l u k using fun q => exists_isUnit_add X.k (σ q)
    exact ⟨u, e ▸ mk₂_eq_iff.2 (squeeze_zero (fun _ => norm_nonneg _) (fun q => by simpa [k] using l q)
      (by simpa [e, isUnit_iff_rank.1 p.σ.isUnit] using (tendsto_mk₂ σ).const_sub 1))⟩
  obtain ⟨T, t, lies⟩ := exists_lies (fun f => S.value (e f), fun f => (e f).b, fun q => (σ q).1)
  obtain ⟨M, fM, off, mem, lt⟩ := Z.exists_multipliers S (finite_range _) c t lt
  refine (ENNReal.ofReal_lt_ofReal_iff'.1 up).1.not_ge (C.le_of_terms Z z K0 like c c' (by rwa [eσ]) h lies fM off mem
    ((Rk.mono_left (le_trans ?_ (Z.le_map_den S p 0))).trans_lt lt))
  rw [Seed.images, iSup_singleton, ← eσ, twice_mk]
  exact Submodule.map_mono (span_le.2 fun v m => lat_subset (S := Z.pairing S) ⟨1, one_mem_secs_of_nonneg le_rfl, v, (Z.isPlain S).subset_seed m, by simp⟩)

theorem exists_contacts {U} (z : 0 < γ) (G : B.Grows (C.Thick γ)) (u : U ∈ X.systems 0) (p : 0 < ε) : ∃ (Z : B.Seed) (T : (Z.pairing S).Contacts), T.Slight = C.Exact ∧
    ∃ K > 0, ∀ᶠ m in late, B.Like X (C.Thick γ) U ε K (Z.κ m) (Z.A m) := by
  obtain ⟨Z, K, K0, like⟩ := G.exists_seed u (lt_min (half_pos z) p)
  have weak {δ} (l : min (γ / 2) ε ≤ δ) := like_of_trims (.of_forall fun _ => ⟨.of_subset le_rfl, .of_subset le_rfl⟩) like le_rfl ((add_zero _).trans_le l)
  exact ⟨Z, ⟨C.Exact, .empty, fun l k h => h.mono l k, .union, fun γ _ _ h => h.copy γ, _, lt_min (half_pos z) (div_pos z K0), 0, fun r h => by
    grw [zero_smul, min_le_right, C.le_Rk_ker Z z K0 (weak (min_le_left ..)) r (h.mono (min_le_left ..))]⟩, rfl, K, K0, weak (min_le_right ..)⟩

end Square.Slight

end FormsAsCovers.Summit.Diagonal.Fibration

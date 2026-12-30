import Gln.GaussianModel.RankTwo.Planes.Polynomials.Main
import Gln.GaussianModel.AllRanks.AmbientModel.Defs

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Polynomial Finset Topology
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {α β κ κ' : Type} [Finite κ] [Finite κ'] {R : (τ → Qbar) → Prop} {Q : Width τ} {L L' : Lin} {w w' r r' : ℝ} {S S' : Finset α}
  {s s' : α → Qbar} {ψ ψ' : α → ℝ} {m m' : τ → Qbar[X]} {a c : Qbar}

theorem Width.len_of_nonpos (Q : Width τ) (h : r ≤ 0) (i) : Q.len r i = 0 := Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (by positivity))

@[simp] theorem Width.len_max (Q : Width τ) (r i) : Q.len (max r 0) i = Q.len r i := by
  rcases le_total r 0 with h | h <;> simp [h, Q.len_of_nonpos]

@[simp] theorem Width.equation_max (Q : Width τ) : Q.equation S s (fun t => max (ψ t) 0) = Q.equation S s ψ := by
  funext i; simp [equation, root]

theorem IsMonic.model [PolyClosed R] [Q.Linear] (p : ∀ t ∈ S, Powers R (s t)) (ψ : α → ℝ) : IsMonic R Q (Q.equation S s ψ) (∑ t ∈ S, max (ψ t) 0) := by
  simpa using IsMonic.equation (Q := Q) (ε := fun t => max (ψ t) 0) p fun _ _ => le_max_right ..

namespace Acts
variable (𝒜 : Acts Q R L)

def model (w : ℝ) (S : Finset α) (s : α → Qbar) (ψ : α → ℝ) : L.Sub Unit := 𝒜.multiples Unit w (Q.equation S s ψ)

theorem mem_multiples_iff {x} : x ∈ 𝒜.multiples κ w m ↔ x ∈ 𝒜.polys κ w ∧ 𝒜.rem κ m x = 0 := by simp [multiples]

theorem model_le_polys : 𝒜.model w S s ψ ≤ 𝒜.polys Unit w := inf_le_left

theorem model_eq_of_equation {T : Finset β} {s' χ} (e : ∀ i, ∏ t ∈ S, Q.root (s t) (ψ t) i = ∏ t ∈ T, Q.root (s' t) (χ t) i) :
    𝒜.model w S s ψ = 𝒜.model w T s' χ := by
  rw [model, model, show Q.equation S s ψ = Q.equation T s' χ from funext e]

theorem model_congr (e : ∀ t ∈ S, s t = s' t) (e' : ∀ t ∈ S, ψ t = ψ' t) : 𝒜.model w S s ψ = 𝒜.model w S s' ψ' :=
  𝒜.model_eq_of_equation fun _ => prod_congr rfl fun t m => by rw [e t m, e' t m]

theorem model_max : 𝒜.model w S s (fun t => max (ψ t) 0) = 𝒜.model w S s ψ := by simp [model]

theorem model_subset (l : S ⊆ S') (z : ∀ t ∈ S', t ∉ S → ψ t ≤ 0) : 𝒜.model w S s ψ = 𝒜.model w S' s ψ :=
  𝒜.model_eq_of_equation fun _ => prod_subset l fun t m n => by simp [Width.root, Q.len_of_nonpos (z t m n)]

theorem model_support (h : ∀ t, 0 < ψ t → (t ∈ S ↔ t ∈ S')) : 𝒜.model w S s ψ = 𝒜.model w S' s ψ := by
  classical
  rw [𝒜.model_subset (subset_union_left (s₂ := S')), 𝒜.model_subset (S := S') (subset_union_right (s₁ := S))] <;> grind

theorem model_finsetMap (e : β ↪ α) (T : Finset β) : 𝒜.model w (T.map e) s ψ = 𝒜.model w T (fun t => s (e t)) fun t => ψ (e t) :=
  𝒜.model_eq_of_equation fun _ => prod_map ..

theorem map_model [RingClosed R] (φ : Hom L L') : (𝒜.map φ).model w S s ψ = φ (𝒜.model w S s ψ) := 𝒜.map_multiples φ

variable [PolyClosed R] [Q.Linear]

theorem oper_eq_zero_of_rem {T x} (h : IsOper R T) (q : IsMonic R Q m r) (e : ∀ᶠ i in τ.𝒰, ∀ p, T i (m i * p) = 0) (z : 𝒜.rem κ m x = 0) :
    𝒜.oper κ κ' T x = 0 := by
  rw [𝒜.oper_congr (S := fun i p => T i (p %ₘ m i)) h, ← 𝒜.oper_rem h q, z, map_zero]
  filter_upwards [e] with i e p
  rw [modByMonic_eq_sub_mul_div, (h.linear i).map_sub, e, sub_zero]

variable [Ranked L]

theorem polys_min_one (w : ℝ) : 𝒜.polys Unit (min w 1) = 𝒜.polys Unit w := by
  rcases le_total w 1 with h | h
  · rw [min_eq_left h]
  · rw [𝒜.polys_eq_top (by simpa), 𝒜.polys_eq_top (by simpa)]

theorem multiples_min_one (w : ℝ) : 𝒜.multiples Unit (min w 1) m = 𝒜.multiples Unit w m := by simp [multiples, polys_min_one]

theorem model_min_one : 𝒜.model (min w 1) S s ψ = 𝒜.model w S s ψ := 𝒜.multiples_min_one w

theorem multiples_eq_bot (q : IsMonic R Q m r) (l : w ≤ r) : 𝒜.multiples κ w m = ⊥ :=
  le_bot_iff.1 fun x h => by rw [mem_multiples_iff] at h; rw [← 𝒜.rem_of_mem q (𝒜.polys_mono l h.1), h.2]; exact zero_mem _

theorem rk_multiples_eq (q : IsMonic R Q m r) (w) : rk (𝒜.multiples Unit w m) = max (min w 1 - r) 0 := by
  rw [← multiples_min_one]
  rcases le_total (min w 1) r with h | h
  · rw [𝒜.multiples_eq_bot q h, rk_bot, max_eq_right (sub_nonpos.2 h)]
  · rw [𝒜.rk_multiples q h (by simp), max_eq_left (sub_nonneg.2 h)]

theorem multiples_le_of_dvd (q : IsMonic R Q m r) (q' : IsMonic R Q m' r') (l : w ≤ w') (d : ∀ᶠ i in τ.𝒰, m' i ∣ m i) :
    𝒜.multiples κ w m ≤ 𝒜.multiples κ w' m' := fun x h => by
  rw [mem_multiples_iff] at h ⊢; exact ⟨𝒜.polys_mono l h.1, by rw [← 𝒜.rem_rem q' q d, h.2, map_zero]⟩

theorem multiples_eq_of_dvd (q : IsMonic R Q m r) (q' : IsMonic R Q m' r) (d : ∀ᶠ i in τ.𝒰, m' i ∣ m i) :
    𝒜.multiples Unit w m = 𝒜.multiples Unit w m' :=
  eq_of_le_of_rk_le (𝒜.multiples_le_of_dvd q q' le_rfl d) (by rw [𝒜.rk_multiples_eq q, 𝒜.rk_multiples_eq q'])

theorem model_eq_inf : 𝒜.model w S s ψ = 𝒜.polys Unit w ⊓ 𝒜.model 1 S s ψ := by
  simp [model, multiples, 𝒜.polys_eq_top (κ := Unit) (v := 1)]

omit [Ranked L] in
theorem model_of_nonpos (z : ∀ t ∈ S, ψ t ≤ 0) : 𝒜.model w S s ψ = 𝒜.polys Unit w := by
  rw [← 𝒜.model_subset (empty_subset S) fun t m _ => z t m]
  ext; simp [model, mem_multiples_iff, rem, Width.equation]

omit [Ranked L] in
@[simp] theorem model_zero : 𝒜.model w S s 0 = 𝒜.polys Unit w := 𝒜.model_of_nonpos fun _ _ => le_rfl

section
variable (p : ∀ t ∈ S, Powers R (s t))
include p

theorem model_mono (l : w ≤ w') (h : ∀ t ∈ S, ψ' t ≤ ψ t) : 𝒜.model w S s ψ ≤ 𝒜.model w' S s ψ' :=
  𝒜.multiples_le_of_dvd (.model p _) (.model p _) l (.of_forall fun i => prod_dvd_prod_of_dvd _ _ fun t m => pow_dvd_pow _ (Q.len_mono (h t m) i))

theorem rk_model_eq (w ψ) : rk (𝒜.model w S s ψ) = max (min w 1 - ∑ t ∈ S, max (ψ t) 0) 0 := 𝒜.rk_multiples_eq (.model p _) w

theorem rk_model (l : w ≤ 1) (z : ∀ t ∈ S, 0 ≤ ψ t) : rk (𝒜.model w S s ψ) = max (w - ∑ t ∈ S, ψ t) 0 := by
  rw [𝒜.rk_model_eq p, min_eq_left l, sum_congr rfl fun t m => max_eq_left (z t m)]

theorem exc_model_le_add_sum (w w' ψ ψ') : exc (𝒜.model w S s ψ) (𝒜.model w' S s ψ') ≤ max (w - w') 0 + ∑ t ∈ S, max (ψ' t - ψ t) 0 := by
  grw [← 𝒜.model_mono (ψ := fun t => max (ψ t) (ψ' t)) (ψ' := ψ') p (min_le_right w w') fun _ _ => le_sup_right]
  rw [excess_of_ge₂ (𝒜.model_mono p (min_le_left ..) fun _ _ => le_sup_left), 𝒜.rk_model_eq p, 𝒜.rk_model_eq p]
  have a : ∑ t ∈ S, max (max (ψ t) (ψ' t)) 0 ≤ ∑ t ∈ S, max (ψ t) 0 + ∑ t ∈ S, max (ψ' t - ψ t) 0 := by
    rw [← sum_add_distrib]; exact sum_le_sum fun t _ => by grind
  have b : 0 ≤ ∑ t ∈ S, max (ψ' t - ψ t) 0 := by positivity
  grind

theorem dist_model_le (w w' ψ ψ') : dist (𝒜.model w S s ψ) (𝒜.model w' S s ψ') ≤ |w - w'| + ∑ t ∈ S, |ψ t - ψ' t| := by
  grw [dist_eq_excess_add_excess, 𝒜.exc_model_le_add_sum p, 𝒜.exc_model_le_add_sum p, add_add_add_comm, ← sum_add_distrib]
  exact add_le_add (by grind) (sum_le_sum fun _ _ => by grind)

theorem multiples_eq_model {n : α → τ → ℕ} (r : ∀ t ∈ S, Q.Ratio (n t) (max (ψ t) 0)) :
    (𝒜.multiples Unit w fun i => ∏ t ∈ S, (X - C (s t)) ^ n t i) = 𝒜.model w S s ψ := by
  have q := IsMonic.prod fun t m => IsMonic.pow (Q := Q) (n := fun i => min (n t i) (Q.len (max (ψ t) 0) i)) (t := max (ψ t) 0) (p t m)
    (by simpa only [Width.Ratio, Nat.cast_min, min_self, min_div_div_right (Nat.cast_nonneg (α := ℝ) _)] using (r t m).min (Q.ratio_len (le_max_right (ψ t) 0)))
  exact (𝒜.multiples_eq_of_dvd (.prod fun t m => .pow (p t m) (r t m)) q (.of_forall fun _ => prod_dvd_prod_of_dvd _ _ fun _ _ => pow_dvd_pow _ (by simp))).trans
    (𝒜.multiples_eq_of_dvd (.model p ψ) q (.of_forall fun _ => prod_dvd_prod_of_dvd _ _ fun _ _ => pow_dvd_pow _ (by simp))).symm

theorem model_merge [DecidableEq α] {T : Finset β} {f : β → α} {χ : β → ℝ} (into : ∀ b ∈ T, f b ∈ S) (z : ∀ b ∈ T, 0 ≤ χ b) :
    𝒜.model w S s (fun t => ∑ b ∈ T with f b = t, χ b) = 𝒜.model w T (fun b => s (f b)) χ := by
  refine 𝒜.multiples_eq_of_dvd (r := ∑ b ∈ T, χ b) ?_ (.equation (fun b m => p _ (into b m)) z) (.of_forall fun i => ?_)
  · rw [← sum_fiberwise_of_maps_to into]; exact .equation p fun _ _ => sum_nonneg fun b m => z b (mem_filter.1 m).1
  rw [Width.equation, ← prod_fiberwise_of_maps_to into]
  refine prod_dvd_prod_of_dvd _ _ fun t _ => ?_
  rw [prod_congr rfl (g := fun b => (X - C (s t)) ^ Q.len (χ b) i) fun b m => by rw [(mem_filter.1 m).2]; rfl, prod_pow_eq_pow_sum]
  refine pow_dvd_pow _ (Nat.le_floor ?_)
  rw [Nat.cast_sum, sum_mul]
  exact sum_le_sum fun b m => Nat.floor_le (mul_nonneg (z b (mem_filter.1 m).1) (by positivity))

theorem affine_mem_model (u : Powers R a) (v : Powers R c) {x} (h : x ∈ 𝒜.model w S (fun t => a * s t + c) ψ) :
    𝒜.affine Unit a c x ∈ 𝒜.model w S s ψ := by
  have q := IsMonic.model (Q := Q) p ψ
  have q' := IsMonic.model (Q := Q) (fun t m => (u.mul (p t m)).add v) ψ
  rcases le_total w 0 with z | z
  · rw [model, 𝒜.multiples_eq_bot q' (z.trans q'.nonneg), Lin.Sub.mem_bot] at h; rw [h, map_zero]; exact zero_mem _
  rw [model, mem_multiples_iff] at h ⊢
  refine ⟨𝒜.affine_mem_polys u v z h.1, ?_⟩
  rw [rem, 𝒜.oper_affine q.rem u v]
  refine 𝒜.oper_eq_zero_of_rem (q.rem.comp (.affine u v)) q' (.of_forall fun i f => ?_) h.2
  rw [modByMonic_eq_zero_iff_dvd (q.monic i), mul_comp]
  refine Dvd.dvd.mul_right ?_ _
  simp only [Width.equation, Polynomial.prod_comp, Width.root, pow_comp]
  exact prod_dvd_prod_of_dvd _ _ fun t _ => pow_dvd_pow_of_dvd ⟨C a, by simp; ring⟩ _

variable (d : (S : Set α).Pairwise fun t u => Distinct R (s t) (s u))
include d

theorem mem_model_iff {x} : x ∈ 𝒜.model w S s ψ ↔ x ∈ 𝒜.polys Unit w ∧ ∀ t ∈ S, 𝒜.jet Unit (s t) (ψ t) x = 0 := by
  rw [← model_max, model, mem_multiples_iff, 𝒜.rem_equation_eq_zero_iff p (fun _ _ => le_max_right ..) d]
  simp [jet]

theorem model_eq_finsetInf : 𝒜.model w S s ψ = 𝒜.polys Unit w ⊓ S.inf fun t => 𝒜.kernel Unit 1 (s t) (ψ t) := by
  ext; simp [𝒜.mem_model_iff p d, kernel, 𝒜.polys_eq_top (κ := Unit) (v := 1)]

theorem model_sup : 𝒜.model w S s (ψ ⊔ ψ') = 𝒜.model w S s ψ ⊓ 𝒜.model w S s ψ' := by
  refine le_antisymm (le_inf (𝒜.model_mono p le_rfl fun _ _ => le_sup_left) (𝒜.model_mono p le_rfl fun _ _ => le_sup_right)) fun x h => ?_
  simp only [Lin.Sub.mem_inf, 𝒜.mem_model_iff p d] at h ⊢
  refine ⟨h.1.1, fun t m => ?_⟩
  rcases le_total (ψ t) (ψ' t) with l | l <;> simp [l, h.1.2 t m, h.2.2 t m]

end

theorem bijective_affine (n : a ≠ 0) (u : Powers R a) (u' : Powers R a⁻¹) (v : Powers R c) : Function.Bijective (𝒜.affine κ a c) := by
  refine Function.bijective_iff_has_inverse.2 ⟨𝒜.affine κ a⁻¹ (-(a⁻¹ * c)), fun x => ?_, fun x => ?_⟩
  · simp [𝒜.affine_affine u' (u'.mul v).neg u v, n]
  · simp [𝒜.affine_affine u v u' (u'.mul v).neg, n]

theorem image_affine_model (p : ∀ t ∈ S, Powers R (s t)) (n : a ≠ 0) (u : Powers R a) (u' : Powers R a⁻¹) (v : Powers R c) :
    (𝒜.affine Unit a c).image (𝒜.model w S (fun t => a * s t + c) ψ) = 𝒜.model w S s ψ :=
  eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun _ h => Lin.Map.mem_preimage.2 (𝒜.affine_mem_model p u v h)) (by
    rw [Lin.Map.rk_image_eq _ _ (𝒜.bijective_affine n u u' v).1, 𝒜.rk_model_eq p, 𝒜.rk_model_eq fun t m => (u.mul (p t m)).add v])

end Acts

namespace Frame
variable [World L] {W : AllFields τ L} (F : Frame W Q) {V : L.Div}

theorem model_move (g) : (F.move g).model w S s ψ = perm g (F.model w S s ψ) := F.map_model _
theorem model_map [World L'] (φ : Ext L L') : (F.map φ).model w S s ψ = φ (F.model w S s ψ) := F.map_model _

variable [Q.Linear]

theorem on_model : On F.sites (F.model w S s ψ) :=
  (On _).inf F.on_polys ((On _).relPreimage (F.on_oper (IsMonic.model (Q := Q) (by simp) ψ).rem) (On _).bot)

theorem bdl_model_and_ht_le_scale_mul (w S s) (ψ : α → ℝ) :
    Bdl (F.model w S s ψ) ∧ ht (F.model w S s ψ) ≤ Q.scale * ∑ t ∈ S, max (ψ t) 0 * ddeg (taylorSize W (s t)) := by
  classical
  have into : ∀ t ∈ S, s t ∈ S.image s := fun _ => mem_image_of_mem s
  rw [← F.model_max, ← F.model_merge (s := fun c => c) (by simp) into fun _ _ => le_max_right ..,
    F.model_eq_finsetInf (by simp) fun _ _ _ _ n => distinct_adm.2 n, ← sum_fiberwise_of_maps_to into]
  induction S.image s using Finset.induction with
  | empty => simpa using And.intro (F.neutral_polys (κ := Unit) (v := w)).1 F.neutral_polys.2.le
  | insert c T n h =>
    rw [inf_insert, inf_left_comm, sum_insert n, _root_.mul_add]
    refine ⟨Bdl.inf F.bdl_frame_kernel h.1, (ht_inf_le F.bdl_frame_kernel h.1).trans (add_le_add ((F.ht_kernel_le zero_le_one (by positivity)).trans_eq ?_) h.2)⟩
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun t m => by rw [(mem_filter.1 m).2]; ring

theorem bdl_monomialModel : Bdl (F.model w S s ψ) := (F.bdl_model_and_ht_le_scale_mul w S s ψ).1

theorem red_model [Fact (W.infty ⊓ V = 0)] (p : ∀ t ∈ S, Powers (W.Integral V) (s t)) : red V (F.model w S s ψ) = (F.mod V).model w S s ψ := by
  rw [Acts.model, Acts.model, ← F.multiples_min_one, ← (F.mod V).multiples_min_one]
  rcases le_total (min w 1) (∑ t ∈ S, max (ψ t) 0) with h | h
  · rw [F.multiples_eq_bot (.model (by simp) ψ) h, (F.mod V).multiples_eq_bot (.model p ψ) h]; exact (red V).map_bot
  · exact F.red_multiples (.model p ψ) h (by simp)

end Frame

theorem Levels.on_model [World L] {W : AllFields τ L} (Λ : Levels W) {l} : On Λ.sites ((Λ.frame l).model w S s ψ) :=
  Λ.sites_frame l ▸ (Λ.frame l).on_model

end RankTwoForms.Planes

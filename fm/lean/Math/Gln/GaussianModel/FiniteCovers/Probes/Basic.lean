import Gln.GaussianModel.FiniteCovers.Probes.Defs

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type*} {w : ℕ} {ψ φ β : Z → ℝ} {N : Z → L.Sub Unit} {X Y : L.Sub Unit}
  {R R' ε ε' S S' : ℝ}

namespace NearBoundedHeightSubbundle

theorem of_isBundle_of_height_le (b : Bdl X) (h : ht X ≤ R) (e : 0 ≤ ε) : NearBoundedHeightSubbundle R ε X := ⟨X, b, h, by simpa⟩

theorem mono (h : NearBoundedHeightSubbundle R ε X) (r : R ≤ R') (e : ε ≤ ε') : NearBoundedHeightSubbundle R' ε' X := let ⟨Y, a, b, c⟩ := h; ⟨Y, a, b.trans r, c.trans e⟩

theorem of_dist (h : NearBoundedHeightSubbundle R ε X) (d : dist Y X ≤ ε') : NearBoundedHeightSubbundle R (ε' + ε) Y :=
  let ⟨X', a, b, c⟩ := h; ⟨X', a, b, (dist_triangle ..).trans (add_le_add d c)⟩

theorem inf (h : NearBoundedHeightSubbundle R ε X) (k : NearBoundedHeightSubbundle R' ε' Y) : NearBoundedHeightSubbundle (R + R') (ε + ε') (X ⊓ Y) :=
  let ⟨_, a, b, c⟩ := h; let ⟨_, a', b', c'⟩ := k
  ⟨_, Class.inf _ a a', (ht_inf_le a a').trans (add_le_add b b'), (dist_inf_inf ..).trans (add_le_add c c')⟩

theorem sup (h : NearBoundedHeightSubbundle R ε X) (k : NearBoundedHeightSubbundle R' ε' Y) : NearBoundedHeightSubbundle (R + R') (ε + ε') (X ⊔ Y) :=
  let ⟨_, a, b, c⟩ := h; let ⟨_, a', b', c'⟩ := k
  ⟨_, Class.sup _ a a', (ht_sup_le a a').trans (add_le_add b b'), (dist_sup_sup ..).trans (add_le_add c c')⟩

theorem finsetInf {s : Finset ι} {X : ι → L.Sub Unit} (h : ∀ i ∈ s, NearBoundedHeightSubbundle R ε (X i)) : NearBoundedHeightSubbundle (s.card * R) (s.card * ε) (s.inf X) := by
  induction s using Finset.cons_induction with
  | empty => exact of_isBundle_of_height_le (Class.top _) (by simp) (by simp)
  | cons i s n ih => rw [Finset.forall_mem_cons] at h; rw [Finset.card_cons]; simpa [add_mul, add_comm] using h.1.inf (ih h.2)

theorem finsetSup {s : Finset ι} {X : ι → L.Sub Unit} (h : ∀ i ∈ s, NearBoundedHeightSubbundle R ε (X i)) : NearBoundedHeightSubbundle (s.card * R) (s.card * ε) (s.sup X) := by
  induction s using Finset.cons_induction with
  | empty => exact of_isBundle_of_height_le (Class.bot _) (by simp) (by simp)
  | cons i s n ih => rw [Finset.forall_mem_cons] at h; rw [Finset.card_cons]; simpa [add_mul, add_comm] using h.1.sup (ih h.2)

end NearBoundedHeightSubbundle

namespace Plane
variable (P : Plane L Z)

theorem fibred (o : IsOpenProfile ψ) (m : mass ψ < w) : Fibred (P.K w) ψ w P.IsSubspaceOfW := by
  have p : (0 : ℝ) < w := (mass_nonneg o.profile).trans_lt m
  have n : 0 < w := by exact_mod_cast p
  have le {φ} (l : φ ≤ ψ) (z : 0 ≤ φ) : mass φ ≤ w := (integral_mono_of_nonneg (.of_forall z) o.profile.integrable (.of_forall l)).trans m.le
  have l (U : Set Z) : U.indicator ψ ≤ ψ := indicator_le_self' fun z _ => o.nonneg z
  refine ⟨o, p, by simp, fun u => P.rk_K n (o.onOpen u).profile (le (l _) (o.onOpen u).nonneg),
    fun u v s => P.K_anti w (o.onOpen u).profile (o.onOpen v).profile (indicator_le_indicator_of_subset s o.nonneg), fun {U V} u v d => ?_,
    isLat_class _, fun φ x => (On.indep x (P.on_K w φ) disjoint_compl_left).rk_inf⟩
  rw [← P.K_inf n (o.onOpen u).profile (o.onOpen v).profile (le (sup_le (l _) (l _)) (le_sup_of_le_left (o.onOpen u).nonneg)), ← P.K_zero w]
  congr 1; ext z
  by_cases a : z ∈ U
  · simpa [disjoint_left.1 d a] using (o.onOpen u).nonneg z
  · simpa [a] using (o.onOpen v).nonneg z

theorem ae_fibred {p} (g : p ∈ P.good) : ∀ᵐ v ∂placesOver P.D p, ∀ ⦃w : ℕ⦄ ⦃ψ : Z → ℝ⦄ (ξ : ℝ), IsOpenProfile ψ → mass ψ < w →
    (∀ z, ψ z ≠ 0 → Z.pos z ∈ Ioo ξ (ξ + log p)) → ∀ a > 0, Fibred (fun φ => redAt v a (P.K w φ)) ψ w (On P.sitesᶜ ·) := by
  filter_upwards [ae_liesOver P.D p, P.M.apart_all p g] with v r h w ψ ξ o m s a pa
  have f := P.fibred o m
  have l (U : Set Z) : U.indicator ψ ≤ ψ := indicator_le_self' fun z _ => o.nonneg z
  refine ⟨o, f.pos, by simp, fun u => ((redAt v a).rk_eq _).trans (f.rk_K u), fun u u' s => (redAt v a).mono (f.anti u u' s), fun {U V} u u' d => ?_,
    isLat_class _, fun φ x => by rw [rk_inf_redAt x (by simp), Spec.rk_eq]⟩
  refine r.regular.sup_eq_top pa (h w ξ _ _ (o.onOpen u) (o.onOpen u') (lt_of_le_of_lt ?_ m) (funext fun z => ?_)
    fun z k => s z (k.trans_le (sup_le (l U) (l V) z)).ne')
  · exact integral_mono_of_nonneg (.of_forall fun z => le_sup_of_le_left ((o.onOpen u).nonneg z)) o.profile.integrable (.of_forall (sup_le (l U) (l V)))
  by_cases a : z ∈ U
  · simpa [disjoint_left.1 d a] using (o.onOpen u).nonneg z
  · simpa [a] using (o.onOpen u').nonneg z

theorem ht_cellwise_le (o : IsOpenProfile ψ) (m : mass ψ < w) (n : Stepwise N) (p : ∀ z, P.ConstW (N z)) {s : Finset ι} {U : ι → Set Z}
    (c : IsPartition ψ s U) (x : ∀ i ∈ s, ∀ z ∈ U i, ∀ z' ∈ U i, ψ z ≠ 0 → ψ z' ≠ 0 → N z = N z') {E : ℝ} (e0 : 0 ≤ E)
    (e : ∑ i ∈ s, P.energy ((U i).indicator ψ) ≤ .ofReal E) :
    Bdl (cellwise (P.K w) ψ N) ∧ ht (cellwise (P.K w) ψ N) ≤ (∫ z, Z.exp z * ψ z * (1 - rk (N z))) + E / w := by
  have f := P.fibred o m
  have pw : 0 < w := by exact_mod_cast f.pos
  have o' (i) := (o.onOpen (c.isOpen i)).profile
  have : ∀ i ∈ s, ∃ z₀, ∀ z ∈ U i, ψ z ≠ 0 → N z = N z₀ := fun i l => by
    by_cases k : ∃ z ∈ U i, ψ z ≠ 0
    · obtain ⟨z₀, a, b⟩ := k; exact ⟨z₀, fun z u k => x i l z u z₀ a k b⟩
    · exact ⟨1, fun z a b => (k ⟨z, a, b⟩).elim⟩
  choose! z₀ x using this
  have t (i) (l : i ∈ s) : P.energy ((U i).indicator ψ) ≠ ⊤ := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top e) i l
  have fin (i l) := P.energy_ne_top.1 (t i l)
  have e : ∑ i ∈ s, P.E ((U i).indicator ψ) ≤ E := le_trans (by
    rw [ENNReal.toReal_sum t]; exact Finset.sum_le_sum fun i l => by simp [P.energy_eq (fin i l), ENNReal.toReal_ofReal']) (ENNReal.toReal_le_of_le_ofReal e0 e)
  have u (z) := P.neutral_of_const (p z).1
  have b (i l) : Bdl (N (z₀ i) ⊔ P.K w ((U i).indicator ψ)) := Class.sup _ (u _).1 (P.isBundle_K w (fin i l))
  have int : Integrable fun z => Z.exp z * ψ z :=
    (integrableOn_iff_integrable_of_support_subset ((Function.support_mul_subset_right ..).trans (subset_tsupport ψ))).1
      (o.profile.integrable.integrableOn.continuousOn_mul (by unfold Flow.exp; fun_prop) o.compact)
  rw [f.cellwise_eq_glue n (fun z => (p z).2) c x,
    (c.mono fun _ => right_ne_zero_of_mul).integral_eq int (c := fun i => 1 - rk (N (z₀ i))) fun i l z a b => by rw [x i l z a (right_ne_zero_of_mul b)]]
  refine ⟨Class.finsetInf _ b, (ht_finsetInf_le b).trans ?_⟩
  grw [← e, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i l => ?_
  have k : ht (P.K w _) ≤ _ + (P.energy _).toReal / w := P.M.ht_K_le (o.onOpen (c.isOpen i))
    ((integral_mono (o' i).integrable o.profile.integrable (indicator_le_self' fun z _ => o.nonneg z)).trans_lt m) (t i l)
  have z := (fin i l).nonneg
  rw [P.energy_eq (fin i l), ENNReal.toReal_ofReal z] at k
  rw [(On.indep (p _).2 (P.on_K w _) disjoint_compl_left).ht_sup (u _).1 (P.isBundle_K w (fin i l)), (u _).2,
    show mass ((U i).indicator fun z => Z.exp z * ψ z) = comass ((U i).indicator ψ) by simp only [mass, comass, indicator_mul_right]]
  nlinarith [rk_nonneg (N (z₀ i)), rk_le_one (N (z₀ i)), div_nonneg z f.pos.le]

variable {P} {H H' : Nat.Primes → L.Place → Prop}

theorem Mostly.mono (h : P.Mostly S H) (l : S ≤ S') (k : ∀ p ∈ P.good, ∀ᵐ v ∂placesOver P.D p, H p v → H' p v) : P.Mostly S' H' := fun s g =>
  (Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ((k p (g m)).mono fun _ => mt))) (log_natCast_nonneg _)).trans ((h s g).trans l)

theorem Mostly.and (h : P.Mostly S H) (k : P.Mostly S' H') : P.Mostly (S + S') fun p v => H p v ∧ H' p v := fun s g => by
  grw [← h s g, ← k s g, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  simp only [← mul_add, not_and_or]; exact mul_le_mul_of_nonneg_left (measureReal_union_le ..) (log_natCast_nonneg _)

theorem Mostly.forall {s : Finset ι} {H : ι → Nat.Primes → L.Place → Prop} (h : ∀ i ∈ s, P.Mostly S (H i)) :
    P.Mostly (s.card * S) fun p v => ∀ i ∈ s, H i p v := by
  induction s using Finset.cons_induction with
  | empty => simp [Mostly]
  | cons i s n ih =>
    simp only [Finset.forall_mem_cons, Finset.card_cons] at h ⊢
    convert h.1.and (ih h.2) using 1; push_cast; ring

theorem Mostly.cost_liouville_inequality_of_depth_ge {f : L.Place → ℝ → ℝ} (c : HasTotalLengthLeCost R f) {Δ η : ℝ} (d : 0 < Δ) (e : 0 < η) :
    P.Mostly (R / η / Δ) fun p v => ∀ x ≥ Δ, f v (x * log p * P.D.ord p v) ≤ η := fun s _ => by
  have l (p : Nat.Primes) := log_natCast_nonneg p
  rw [le_div_iff₀' d, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (c.sum_measure_le P.D (S := s) (Δ := fun p => Δ * log p) e fun p _ => mul_nonneg d.le (l p))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left (measureReal_mono fun v m => ?_) (mul_nonneg d.le (l p))
  obtain ⟨x, a, b⟩ : ∃ x ≥ Δ, η < f v (x * log p * P.D.ord p v) := by simpa using m
  exact ⟨_, mul_le_mul_of_nonneg_right a (l p), b⟩

end Plane
end FiniteCoverTheory

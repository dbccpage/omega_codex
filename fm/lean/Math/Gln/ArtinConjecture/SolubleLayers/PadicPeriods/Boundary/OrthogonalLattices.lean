import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.TeichmullerDigits

open Filter Topology WittVector

set_option linter.unusedSectionVars false
namespace ArtinSoluble.P.Bdry
open Phase
variable {p : ℕ} [hp : Fact p.Prime] {k F ι : Type} [Field k] [CharP k p] [PerfectRing k p] [NormedField F] [IsUltrametricDist F]
  [Fintype ι] {φ : WittVector p k →+* F} {x : WittVector p k} {e : ι → F}

structure Emb (φ : WittVector p k →+* F) : Prop where
  le : ∀ x, ‖φ x‖ ≤ 1
  norm_p : ‖(p : F)‖ = (p : ℝ)⁻¹

theorem Emb.unit (h : Emb φ) (u : (WittVector p k)ˣ) : ‖φ u‖ = 1 := le_antisymm (h.le _) <| by
  simpa only [← norm_mul, ← map_mul, u.mul_inv, map_one, norm_one] using mul_le_of_le_one_right (norm_nonneg (φ u)) (h.le ↑u⁻¹)

theorem Emb.pow_mul (h : Emb φ) (n : ℕ) (x : WittVector p k) : ‖φ (p ^ n * x)‖ = (p : ℝ)⁻¹ ^ n * ‖φ x‖ := by
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, h.norm_p]

theorem Emb.exists_norm (h : Emb φ) (hx : x ≠ 0) : ∃ n, ‖φ x‖ = (p : ℝ)⁻¹ ^ n := by
  obtain ⟨n, u, rfl⟩ := exists_eq_pow_p_mul' x hx
  exact ⟨n, by rw [h.pow_mul, h.unit, mul_one]⟩

theorem Emb.dvd_iff (h : Emb φ) {n : ℕ} : (p : WittVector p k) ^ n ∣ x ↔ ‖φ x‖ ≤ (p : ℝ)⁻¹ ^ n := by
  refine ⟨by rintro ⟨y, rfl⟩; rw [h.pow_mul]; exact mul_le_of_le_one_right (by positivity) (h.le y), fun l => ?_⟩
  obtain rfl | hx := eq_or_ne x 0
  · exact dvd_zero _
  obtain ⟨m, u, rfl⟩ := exists_eq_pow_p_mul' x hx
  rw [h.pow_mul, h.unit, mul_one, pow_le_pow_iff_right_of_lt_one₀ q0 q1] at l
  exact (pow_dvd_pow _ l).mul_right _

theorem norm_sum_dom {f : ι → F} {i : ι} (h : ∀ j, j ≠ i → ‖f j‖ < ‖f i‖) : ‖∑ j, f j‖ = ‖f i‖ := by
  classical
  obtain z | pos := (norm_nonneg (f i)).eq_or_lt
  · rw [Fintype.sum_eq_single i fun j n => norm_le_zero_iff.1 ((h j n).le.trans z.ge)]
  refine neq ?_
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  exact Finset.sum_induction _ (‖·‖ < ‖f i‖) (fun a b x y => (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt x y))
    (by rwa [norm_zero]) fun j m => h j (Finset.ne_of_mem_erase m)

variable (p) in
def Dist (e : ι → F) : Prop := ∀ i j (a b : ℕ), ‖e i‖ * (p : ℝ)⁻¹ ^ a = ‖e j‖ * (p : ℝ)⁻¹ ^ b → i = j

variable (p) in
structure Orth (e : ι → F) : Prop where
  one : ∀ i, 1 ≤ ‖e i‖
  dist : Dist p e

noncomputable def comb (φ : WittVector p k →+* F) (e : ι → F) : (ι → WittVector p k) →+ F :=
  .mk' (fun z => ∑ i, e i * φ (z i)) fun a b => by simp [mul_add, Finset.sum_add_distrib]
theorem comb_apply (z : ι → WittVector p k) : comb φ e z = ∑ i, e i * φ (z i) := rfl
theorem comb_smul (z : ι → WittVector p k) : comb φ e (x • z) = φ x * comb φ e z := by
  simp only [comb_apply, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm]

theorem Orth.exists_dom (o : Orth p e) (h : Emb φ) {z : ι → WittVector p k} (hz : z ≠ 0) :
    ∃ i, ∀ j, j ≠ i → ‖e j * φ (z j)‖ < ‖e i * φ (z i)‖ := by
  obtain ⟨i, hi, m⟩ := Set.exists_max_image {i | z i ≠ 0} (fun i => ‖e i * φ (z i)‖) (Set.toFinite _) (Function.ne_iff.1 hz)
  obtain ⟨a, ha⟩ := h.exists_norm hi
  refine ⟨i, fun j n => ?_⟩
  by_cases hj : z j = 0
  · rw [hj, map_zero, mul_zero, norm_zero, norm_mul, ha]; exact mul_pos (one_pos.trans_le (o.one i)) (pow_pos q0 _)
  obtain ⟨b, hb⟩ := h.exists_norm hj
  exact (m j hj).lt_of_ne fun e => n (o.dist j i b a (by rwa [norm_mul, norm_mul, ha, hb] at e))

theorem Orth.le (o : Orth p e) (h : Emb φ) (z : ι → WittVector p k) (j : ι) : ‖φ (z j)‖ ≤ ‖comb φ e z‖ := by
  obtain rfl | hz := eq_or_ne z 0
  · simp
  obtain ⟨i, d⟩ := o.exists_dom h hz
  refine (le_mul_of_one_le_left (norm_nonneg _) (o.one j)).trans ?_
  rw [comb_apply, norm_sum_dom d, ← norm_mul]
  obtain rfl | n := eq_or_ne j i
  exacts [le_rfl, (d j n).le]

theorem Orth.isClosed_range (o : Orth p e) (h : Emb φ) : IsClosed (Set.range (comb φ e)) := isClosed_of_closure_subset fun x hx => by
  choose z hz using fun n : ℕ => Metric.mem_closure_range_iff.1 hx _ (pow_pos (q0 (p := p)) n)
  simp only [dist_eq_norm] at hz
  have md : ∀ n (a b : WittVector p k), a ≡ b [SMOD (Ideal.span {(p : WittVector p k)} ^ n • ⊤ : Ideal (WittVector p k))] ↔
      ‖φ (a - b)‖ ≤ (p : ℝ)⁻¹ ^ n := fun n a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, h.dvd_iff]
  choose Z hZ using fun i => IsPrecomplete.prec (I := Ideal.span {(p : WittVector p k)}) inferInstance (f := (z · i)) fun {m n} l =>
    (md _ _ _).2 ((o.le h (z m - z n) i).trans (by
      rw [map_sub]; exact norm_sub_le_trans_ultrametric₂ ((norm_sub_rev _ _).trans_le (hz m).le) ((hz n).le.trans (qle l))))
  have t : ∀ {u : ℕ → F} {a}, (∀ n, ‖u n - a‖ ≤ (p : ℝ)⁻¹ ^ n) → Tendsto u atTop (𝓝 a) := fun h =>
    tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm h tendsto_inv_prime_pow_zero₃)
  simp only [md, map_sub] at hZ
  exact ⟨Z, tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => (t (hZ i)).const_mul (e i))
    (t fun n => (norm_sub_rev _ _).trans_le (hz n).le)⟩

theorem Emb.isClosed (h : Emb φ) : IsClosed (Set.range φ) := by
  have : Set.range φ = Set.range (comb φ fun _ : Unit => 1) := Set.ext fun x =>
    ⟨fun ⟨a, h⟩ => ⟨fun _ => a, by simpa [comb_apply] using h⟩, fun ⟨a, h⟩ => ⟨a (), by simpa [comb_apply] using h⟩⟩
  exact this ▸ Orth.isClosed_range ⟨by simp, fun _ _ _ _ _ => rfl⟩ h

theorem Orth.isClosed (o : Orth p e) (h : Emb φ) (O : Subring F) (hφ : ∀ x, φ x ∈ O) (l : ↑O ⊆ Set.range (comb φ e)) :
    IsClosed (O : Set F) := isClosed_of_closure_subset fun x hx => by
  obtain ⟨z, rfl⟩ := closure_minimal l (o.isClosed_range h) hx
  let N : Submodule (WittVector p k) (ι → WittVector p k) := ⟨O.toAddSubgroup.toAddSubmonoid.comap (comb φ e), fun c z hz =>
    show comb φ e (c • z) ∈ O by rw [comb_smul]; exact O.mul_mem (hφ c) hz⟩
  refine (Submodule.Quotient.mk_eq_zero N (x := z)).1 (IsHausdorff.haus (I := IsLocalRing.maximalIdeal (WittVector p k)) inferInstance _ fun n => ?_)
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.1 hx _ (pow_pos (q0 (p := p)) n)
  obtain ⟨y, rfl⟩ := l hy
  rw [dist_eq_norm, ← map_sub] at d
  choose u hu using fun i => h.dvd_iff.2 ((o.le h (z - y) i).trans d.le)
  rw [SModEq.zero, sub_eq_iff_eq_add.1 (show z - y = (p : WittVector p k) ^ n • u from funext hu), Submodule.Quotient.mk_add,
    (Submodule.Quotient.mk_eq_zero N (x := y)).2 hy, add_zero, Submodule.Quotient.mk_smul]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow ((IsLocalRing.mem_maximalIdeal _).2 (WittVector.irreducible p).not_isUnit) n) trivial

theorem Orth.exists_new (o : Orth p e) (h : Emb φ) (res : ∀ c : F, ‖c‖ ≤ 1 → ∃ w, ‖c - φ w‖ < 1) {c : F} (l : ∀ i, ‖c‖ ≤ ‖e i‖)
    (n : c ∉ Set.range (comb φ e)) : ∃ z, ∀ i (a b : ℕ), ‖c - comb φ e z‖ * (p : ℝ)⁻¹ ^ a ≠ ‖e i‖ * (p : ℝ)⁻¹ ^ b := by
  classical
  rw [← (o.isClosed_range h).closure_eq, Metric.mem_closure_range_iff] at n
  push Not at n
  obtain ⟨δ, δ0, hδ⟩ := n
  by_contra! H
  have pos := fun i => one_pos.trans_le (o.one i)
  have H : ∀ z, ‖c - comb φ e z‖ ≤ ‖c‖ → ∃ t : ι × ℕ, ‖c - comb φ e z‖ = ‖e t.1‖ * (p : ℝ)⁻¹ ^ t.2 := fun z hz => by
    obtain ⟨i, a, b, E⟩ := H z
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((pow_le_pow_iff_right_of_lt_one₀ (q0 (p := p)) q1).1
      (le_of_mul_le_mul_left (E.ge.trans (mul_le_mul_of_nonneg_right (hz.trans (l i)) (by positivity))) (pos i)))
    exact ⟨(i, d), mul_right_cancel₀ (pow_pos q0 a).ne' (E.trans (by ring))⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i =>
    ((tendsto_inv_prime_pow_zero₃ (p := p)).const_mul ‖e i‖).eventually_lt_const (u := δ) (by simpa using δ0))
  obtain ⟨⟨i, a⟩, ⟨z, hz, E⟩, mn⟩ := Set.exists_min_image
    {t : ι × ℕ | ∃ z, ‖c - comb φ e z‖ ≤ ‖c‖ ∧ ‖c - comb φ e z‖ = ‖e t.1‖ * (p : ℝ)⁻¹ ^ t.2} (fun t => ‖e t.1‖ * (p : ℝ)⁻¹ ^ t.2)
    ((Set.finite_univ.prod (Set.finite_Iio N)).subset fun t ⟨z, _, E⟩ => ⟨trivial, Set.mem_Iio.2 <| not_le.1 fun g =>
      (hN _ g t.1).not_ge (by rw [← E, ← dist_eq_norm]; exact hδ z)⟩)
    ((H 0 (by simp)).imp fun t E => ⟨0, by simp, E⟩)
  have nd : ‖e i * p ^ a‖ = ‖c - comb φ e z‖ := by rw [E, norm_mul, norm_pow, h.norm_p]
  have d0 : 0 < ‖e i * p ^ a‖ := by rw [nd, E]; exact mul_pos (pos i) (pow_pos q0 _)
  obtain ⟨w, hw⟩ := res ((c - comb φ e z) / (e i * p ^ a)) (by rw [norm_div, nd]; exact div_self_le_one _)
  have : comb φ e (Pi.single i (p ^ a * w)) = e i * p ^ a * φ w := by
    rw [comb_apply, Fintype.sum_eq_single i fun j n => by simp [n]]; simp [mul_assoc]
  rw [div_sub' (norm_pos_iff.1 d0), norm_div, div_lt_one d0, nd, ← this, sub_sub, ← map_add] at hw
  obtain ⟨t, E'⟩ := H _ (hw.le.trans hz)
  exact hw.not_ge (E.trans_le ((mn t ⟨_, hw.le.trans hz, E'⟩).trans E'.ge))

theorem Emb.exists_orth (h : Emb φ) (res : ∀ c : F, ‖c‖ ≤ 1 → ∃ w, ‖c - φ w‖ < 1) (A : Subring F) (hφ : ∀ x, φ x ∈ A)
    (hA : (p : F)⁻¹ ∈ A) (s : Finset F) (hs : ∀ c ∈ s, c ∈ A) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → F), Orth p e ∧ (∀ i, e i ∈ A) ∧ ∀ c ∈ s, c ∈ Set.range (comb φ e) := by
  classical
  suffices ∀ R : ℝ, ∃ (ι : Type) (_ : Fintype ι) (e : ι → F), (∀ i, R ≤ ‖e i‖) ∧ Dist p e ∧ (∀ i, e i ∈ A) ∧
      ∀ c ∈ s, c ∈ Set.range (comb φ e) by
    obtain ⟨ι, _, e, a, b, c⟩ := this 1
    exact ⟨ι, _, e, ⟨a, b⟩, c⟩
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨Empty, inferInstance, Empty.elim, by simp, fun i => i.elim, by simp, by simp⟩
  | insert c s _ ih =>
  intro R
  simp only [Finset.forall_mem_insert] at hs ⊢
  obtain ⟨ι, _, e, l, d, m, sp⟩ := ih hs.2 (max R (max 1 ‖c‖))
  simp only [max_le_iff, forall_and] at l
  by_cases n : c ∈ Set.range (comb φ e)
  · exact ⟨ι, _, e, l.1, d, m, n, sp⟩
  obtain ⟨z, hz⟩ := Orth.exists_new ⟨l.2.1, d⟩ h res l.2.2 n
  let f : Option ι → F := fun i => i.elim (c - comb φ e z) e
  have pos : ∀ i, 0 < ‖f i‖ := by
    rintro (_ | i)
    exacts [norm_sub_pos_iff.2 fun h => n ⟨z, h.symm⟩, one_pos.trans_le (l.2.1 i)]
  obtain ⟨N, hN⟩ := (eventually_all.2 fun i => ((tendsto_inv_prime_pow_zero₃ (p := p)).const_mul R).eventually_le_const (u := ‖f i‖) (by rw [mul_zero]; exact pos i)).exists
  have p0 : (p : F) ≠ 0 := norm_pos_iff.1 (h.norm_p ▸ q0)
  have key : ∀ a y, (c - comb φ e z) * φ a + comb φ e y ∈ Set.range (comb φ fun i => f i / p ^ N) := fun a y =>
    ⟨fun i => p ^ N * i.elim a y, by
      rw [comb_apply]
      simp only [map_mul, map_pow, map_natCast, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero N p0)]
      exact Fintype.sum_option _⟩
  refine ⟨Option ι, inferInstance, fun i => f i / p ^ N, fun i => ?_, fun i j a b E => ?_, fun i => ?_, ?_, fun x hx => ?_⟩
  · rw [norm_div, norm_pow, h.norm_p, le_div_iff₀ (pow_pos q0 _)]; exact hN i
  · rw [norm_div, norm_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_left_inj' (norm_ne_zero_iff.2 (pow_ne_zero N p0))] at E
    obtain _ | i := i <;> obtain _ | j := j
    exacts [rfl, (hz _ _ _ E).elim, (hz _ _ _ E.symm).elim, congrArg _ (d _ _ _ _ E)]
  · simp only [div_eq_mul_inv, ← inv_pow]
    refine mul_mem ?_ (pow_mem hA _)
    obtain _ | i := i
    exacts [A.sub_mem hs.1 (A.sum_mem fun i _ => mul_mem (m i) (hφ _)), m i]
  · simpa only [map_one, mul_one, sub_add_cancel] using key 1 z
  · obtain ⟨y, rfl⟩ := sp x hx
    simpa only [map_zero, mul_zero, zero_add] using key 0 y

open Polynomial in
theorem Emb.residue [IsAlgClosed k] (h : Emb φ) (d : Dense {c : F | IsAlgebraic φ.range c}) (c : F) (hc : ‖c‖ ≤ 1) :
    ∃ w, ‖c - φ w‖ < 1 := by
  obtain ⟨a, ⟨P, P0, hP⟩, l⟩ := d.exists_dist_lt c one_pos
  suffices ∃ w, ‖a - φ w‖ < 1 from this.imp fun w h => by
    rw [← dist_eq_norm] at h ⊢; exact (dist_triangle_max _ a _).trans_lt (max_lt l h)
  have a1 : ‖a‖ ≤ 1 := nle (by rw [← dist_eq_norm']; exact l.le) hc
  by_contra! H
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective _ φ.rangeRestrict_surjective P
  rw [aeval_def, eval₂_map] at hP
  change P.eval₂ φ a = 0 at hP
  obtain ⟨n, Q, nd, rfl⟩ := WfDvdMonoid.max_power_factor' (x := Polynomial.C (p : WittVector p k))
    (show P ≠ 0 by rintro rfl; simp at P0) (mt isUnit_C.1 (WittVector.irreducible p).not_isUnit)
  rw [eval₂_mul, eval₂_pow, eval₂_C, map_natCast] at hP
  have hQ := (mul_eq_zero.1 hP).resolve_left (pow_ne_zero _ (norm_pos_iff.1 (h.norm_p ▸ q0)))
  have dv : ∀ Q : (WittVector p k)[X], Q.map WittVector.constantCoeff = 0 → Polynomial.C (p : WittVector p k) ∣ Q := fun Q z =>
    (C_dvd_iff_dvd_coeff _ _).2 fun i => Ideal.mem_span_singleton.1 ((mem_span_p_iff_coeff_zero_eq_zero _).2 (by
      simpa using congrArg (Polynomial.coeff · i) z))
  obtain ⟨S, e, S1⟩ : ∃ S : (WittVector p k)[X], S.map WittVector.constantCoeff = Q.map WittVector.constantCoeff ∧ 1 ≤ ‖S.eval₂ φ a‖ := by
    have u := (leadingCoeff_ne_zero.2 (mt (dv Q) nd)).isUnit.map (teichmuller p)
    generalize Q.map WittVector.constantCoeff = f at u
    rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := f))]
    induction f.roots using Multiset.induction_on with
    | empty => exact ⟨.C u.unit, by simp, by rw [eval₂_C, h.unit]⟩
    | cons r s ih =>
      obtain ⟨S, e, l⟩ := ih
      exact ⟨(X - .C (teichmuller p r)) * S, by simp [e, mul_left_comm], by
        simpa using one_le_mul_of_one_le_of_one_le (H (teichmuller p r)) l⟩
  obtain ⟨U, hU⟩ := dv (S - Q) (by rw [Polynomial.map_sub, e, sub_self])
  rw [sub_eq_iff_eq_add.1 hU, eval₂_add, hQ, add_zero, eval₂_mul, eval₂_C, map_natCast, eval₂_eq_sum_range] at S1
  exact (S1.trans (nmul' h.norm_p.le (norm_sum_le_of_le_ultrametric zero_le_one fun i _ => nmul (h.le _) (npow a1 _)))).not_gt q1

end ArtinSoluble.P.Bdry

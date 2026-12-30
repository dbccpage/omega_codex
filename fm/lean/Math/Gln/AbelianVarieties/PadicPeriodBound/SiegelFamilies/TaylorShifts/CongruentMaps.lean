import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.TaylorShifts.ShiftsOfMaps

open Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace N
open Amb
variable {q n n' g r : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] {Y : Amb q n g κ} {Y' : Amb q n' g κ}
def Dual (Y' : Amb q n' g κ) {i} (b : Fin g → κ → Y.X.B {i}) (m : ℕ) : Prop := ∀ (F : Hm Y Y') (η : Y.A →+ Y'.A), (∀ x, ‖F x‖ ≤ ‖x‖) →
  (∀ x ∈ Y.X.B {i}, ‖η x‖ ≤ qi q ^ m) → (∀ x ∈ Y.X.B {i}, ∀ y ∈ Y.X.B {i}, ‖η (x * y) - (F x * η y + F y * η x)‖ ≤ qi q ^ (m + 1)) → (∀ x ∈ Y.X.L, η x = 0) →
  ∀ x ∈ Y.X.B {i}, ‖η x - ∑ k, (∑ j, F (b k j) * η (Y.X.u i j)) * F (Y.X.d (zi k) x)‖ ≤ qi q ^ (m + 1)
theorem Dual.up {i} {b : Fin g → κ → Y.X.B {i}} (H : Dual Y' b 0) (m) : Dual Y' b m := by
  intro F η hF h1 h2 h3 x hx
  have e : ∀ (y : Y'.A) k, ‖((q : ℚ_[q]) ^ m)⁻¹ • y‖ ≤ qi q ^ k ↔ ‖y‖ ≤ qi q ^ (m + k) := fun y k => by
    rw [norm_smul, norm_inv, norm_pow, Padic.norm_p, inv_mul_le_iff₀ (pow_pos qi0 _), pow_add]
  have := H F (((q : ℚ_[q]) ^ m)⁻¹ • η) hF (fun x hx => (e _ 0).2 (h1 x hx)) (fun x hx y hy => by
    simpa only [AddMonoidHom.smul_apply, mul_smul_comm, ← smul_add, ← smul_sub] using (e _ 1).2 (h2 x hx y hy)) (fun x hx => by simp [h3 x hx]) x hx
  refine (e _ 1).1 ?_
  simpa only [AddMonoidHom.smul_apply, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, ← smul_sub] using this
variable (h : Y.Ok) (h' : Y'.Ok)
include h h'
theorem om (i) : ∃ b : Fin g → κ → Y.X.B {i}, (∀ k l, ∑ j, b l j * Y.X.d (zi k) (Y.X.u i j) = if k = l then 1 else 0) ∧ ∀ m, Dual Y' b m := by
  obtain ⟨b, hb, H⟩ := h.rules.2.1 i
  refine ⟨b, hb, Dual.up fun F η hF h1 h2 h3 => ?_⟩
  simp only [pow_zero, zero_add, pow_one] at h1 h2 ⊢
  let O := ub h'.odd.2.1
  let I : Ideal O := { (bl Y'.A (qi0 (q := q)).le).comap (O.subtype : O →+ Y'.A) with smul_mem' := fun c x hx => nml c.2 hx }
  have hI : ∀ x y : O, Ideal.Quotient.mk I x = Ideal.Quotient.mk I y ↔ ‖x.1 - y.1‖ ≤ qi q := fun x y => Ideal.Quotient.eq
  let f : Y.X.B {i} →+* O := (F.comp (Y.X.B {i}).subtype).codRestrict O fun x => (hF _).trans (nB h x.2)
  let δ : Y.X.B {i} →+ O := .mk' (fun x => ⟨η x, h1 x x.2⟩) fun x y => Subtype.ext (η.map_add x y)
  obtain ⟨a, ha⟩ := H (O ⧸ I) ((Ideal.Quotient.mk I).comp f) ((Ideal.Quotient.mk I : O →+ O ⧸ I).comp δ)
    ((hI q 0).2 (by simpa [h'.odd.2.1] using (norm_natCast_pow_mul_eq_inv_pow_mul (q := q) 1 (1 : Y'.A)).le))
    (fun x y => (hI (δ (x * y)) (f x * δ y + f y * δ x)).2 (h2 x x.2 y y.2))
    (fun x hx => (hI (δ x) 0).2 (by simpa [δ, h3 x hx] using (qi0 (q := q)).le))
  choose c hc using fun k => Ideal.Quotient.mk_surjective (a k)
  have h4 : ∀ x ∈ Y.X.B {i}, ‖η x - ∑ k, c k * F (Y.X.d (zi k) x)‖ ≤ qi q := fun x hx => by
    have := (hI (δ ⟨x, hx⟩) (∑ k, c k * f ⟨_, dB h hx (zi k)⟩)).1
      ((ha ⟨x, hx⟩ (fun k => ⟨_, dB h hx (zi k)⟩) fun _ => rfl).trans (by simp [hc]))
    rwa [AddSubmonoidClass.coe_finset_sum] at this
  intro x hx
  have h5 : ∀ k, ‖∑ j, F (b k j) * η (Y.X.u i j) - c k‖ ≤ qi q := fun k => by
    rw [← dual hb F (fun k => c k) k, ← Finset.sum_sub_distrib]
    exact nonarchimedean_norm_sum_le₂ qi0.le fun j _ => by rw [← mul_sub]; exact nml ((hF _).trans (nB h (b k j).2)) (h4 _ (uB h (Set.mem_singleton i) j))
  have := nonarchimedean_norm_sub_le (h4 x hx) (nonarchimedean_norm_sum_le₂ (s := Finset.univ) qi0.le fun k _ => norm_mul_le_of_le_one_right (h5 k) ((hF _).trans (nB h (dB h hx (zi k)))))
  simpa only [sub_mul, Finset.sum_sub_distrib, sub_sub_sub_cancel_right] using this

theorem der_span {F : Hm Y Y'} (hF : ∀ x, ‖F x‖ ≤ ‖x‖) {η : Y.A →+ Y'.A} (hη : ∀ x, ‖η x‖ ≤ ‖x‖) (H : ∀ x y, η (x * y) = F x * η y + F y * η x)
    (hL : ∀ x ∈ Y.X.L, η x = 0) : ∃ c : Fin (g + g) → Y'.A, ∀ x, η x = ∑ s, F (Y.X.d s x) * c s := by
  obtain ⟨i⟩ := h.rules.1.coc.1
  obtain ⟨b, hb, D⟩ := om h h' i
  let a := fun l => ∑ j, F (b l j) * η (Y.X.u i j)
  let c : Fin (g + g) → Y'.A := Fin.addCases a fun l => ∑ k, F (Y.X.d (zi k) (Y.X.ph i l)) * a k - η (Y.X.ph i l)
  let ζ : Y.A →+ Y'.A := .mk' (fun x => η x - ∑ s, F (Y.X.d s x) * c s) fun x y => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
  have e : ∀ x, ζ x = η x - ∑ s, F (Y.X.d s x) * c s := fun _ => rfl
  have T : IsTwistedDerivation F F ζ := ⟨(cont hη).sub (continuous_finset_sum _ fun s _ => ((cont hF).comp (isTwistedDerivation_id h s).1).mul continuous_const), fun x y => by
    simp only [e, H, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]; ring⟩
  have eB : ∀ x ∈ Y.X.B {i}, ζ x = η x - ∑ k, a k * F (Y.X.d (zi k) x) := fun x hx => by
    simp only [e, sum_eq_sum_firstHalf_add_secondHalf, dwB h hx, c, Fin.addCases_left, map_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_comm]
  have eL : ∀ x ∈ Y.X.L, ζ x = 0 := fun x hx => by simp [e, hL x hx, h.rules.1.base.1 _ x hx]
  have e0 : ∀ k, ∑ j, F (b k j) * ζ (Y.X.u i j) = 0 := fun k => by
    simp only [eB _ (uB h (Set.mem_singleton i) _), mul_sub, Finset.sum_sub_distrib, dual hb F a k]
    exact sub_self _
  have h1 : ∀ m, ∀ x ∈ Y.X.B {i}, ‖ζ x‖ ≤ qi q ^ (m + 1) := fun m => by
    induction m with
    | zero => exact fun x hx => eB x hx ▸ D 0 F η hF (fun x hx => (hη x).trans (nB h hx)) (fun x _ y _ => by simpa [H] using qi0.le) hL x hx
    | succ m ih => exact fun x hx => by simpa [e0] using D _ F ζ hF ih (fun x _ y _ => by simpa [T.2] using qp0 _) eL x hx
  refine ⟨c, fun x => sub_eq_zero.1 (tw_zero h T i eL (fun j => zero_of (q := q) fun m => (h1 m _ (uB h (Set.mem_singleton i) j)).trans (inv_natCast_pow_le_pow m.le_succ)) (fun l => ?_) x)⟩
  simp only [e, sum_eq_sum_firstHalf_add_secondHalf, c, Fin.addCases_left, Fin.addCases_right, fun i k l => (h.rules.1.dph i k l).1, apply_ite F, ite_mul, map_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, map_neg, map_one]
  ring
omit h' in
theorem coef_mem (F : Hm Y Y') (i) (c : Fin (g + g) → Y'.A) (J : AddSubgroup Y'.A) (hm : ∀ x ∈ Y.X.B {i}, ∀ y ∈ J, F x * y ∈ J)
    (H : ∀ x ∈ Y.X.G {i}, ∑ s, F (Y.X.d s x) * c s ∈ J) (s) : c s ∈ J := by
  obtain ⟨b, hb, -⟩ := h.rules.2.1 i
  have h1 : ∀ l, c (zi l) ∈ J := fun l => by
    rw [← dual hb F (fun k => c (zi k)) l]
    refine sum_mem fun j _ => hm _ (b l j).2 _ ?_
    simpa only [sum_eq_sum_firstHalf_add_secondHalf, dwB h (uB h (Set.mem_univ i) j), map_zero, mul_zero, Finset.sum_const_zero, add_zero, mul_comm] using H _ (chart_subring_le_extended_chart_subring h _ (uB h (Set.mem_singleton i) j))
  refine fcases (c · ∈ J) h1 (fun l => ?_) s
  have := sub_mem (sum_mem fun k (_ : k ∈ Finset.univ) => hm _ (derivation_primitive_mem_chart h i l (zi k)) _ (h1 k)) (H _ (pG h (Set.mem_singleton i) l))
  simpa only [sum_eq_sum_firstHalf_add_secondHalf, fun i k l => (h.rules.1.dph i k l).1, apply_ite F, ite_mul, map_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, map_neg, map_one, sub_add_cancel_left, neg_mul, neg_neg, one_mul] using this
theorem jac_ex {F : Hm Y Y'} (hF : Mp F) : ∃! M, Jac F M := by
  choose c hc using fun τ => der_span h h' hF.1 (η := (Y'.X.d τ : Y'.A →+ Y'.A).comp F) (fun x => ((h'.bd _).1 τ).trans (hF.1 x))
    (fun x y => by simp) fun x hx => h'.rules.1.base.1 τ _ (hF.2 x hx)
  obtain ⟨i⟩ := h.rules.1.coc.1
  refine ⟨Matrix.of fun s τ => c τ s, fun x τ => hc τ x, fun M hM => Matrix.ext fun s τ => sub_eq_zero.1 ?_⟩
  refine coef_mem h F i (fun s => M s τ - c τ s) ⊥ (by rintro _ _ _ rfl; simp) (fun x _ => ?_) s
  simp only [mul_sub, Finset.sum_sub_distrib, ← hM x τ, ← hc τ x]
  exact sub_self _

theorem tay {F F' : Hm Y Y'} {i} {V : Subring Y'.A} (hF : ∀ x, ‖F x‖ ≤ ‖x‖) (hF' : ∀ x, ‖F' x‖ ≤ ‖x‖) (hV : Y'.Sat V)
    (hG : ∀ x ∈ Y.X.G {i}, F x ∈ V ∧ F' x ∈ V) (hL : ∀ x ∈ Y.X.L, F x = F' x) (hu : ∀ j, ‖F (Y.X.u i j) - F' (Y.X.u i j)‖ < 1) :
    ∃ t, Sh F F' t ∧ ∀ s, t s ∈ V := by
  obtain ⟨b, hb, D⟩ := om h h' i
  let P := fun (m : ℕ) (t : Fin (g + g) → Y'.A) => (∀ s, t s ∈ V) ∧ ∃ G, Sh F G t ∧ ∀ j, ‖F' (Y.X.u i j) - G (Y.X.u i j)‖ ≤ qi q ^ (m + 1)
  have lt : ∀ m, qi q ^ (m + 1) ≤ qi q := fun m => (inv_natCast_pow_le_pow (by omega)).trans_eq (pow_one _)
  have step : ∀ m t, ∃ t', P m t → P (m + 1) t' ∧ ‖t' - t‖ ≤ qi q ^ (m + 1) := fun m t => by
    by_cases hP : P m t
    swap
    · exact ⟨t, fun a => absurd a hP⟩
    obtain ⟨hv, G, a, hj⟩ := hP
    have hg := sh_le h h' hF a
    have gV := fun x => sh_mem h h' hF a hV hv (s := {i}) ⟨i, rfl⟩ (fun x hx => (hG x hx).1) (x := x)
    have T := tw_sub hg hF'
    have eL : ∀ x ∈ Y.X.L, F' x - G x = 0 := fun x hx => by rw [← hL x hx, sh_L h a hx, sub_self]
    have h1 : ∀ x ∈ Y.X.B {i}, ‖F' x - G x‖ ≤ qi q ^ (m + 1) := fun x => T.cl (bl _ (qp0 _)) (isClosed_normBall _) (h.gen _).1
      (fun x hx y hy => ⟨nml ((hg x).trans (nB h hx)) hy, nml ((hF' x).trans (nB h hx)) hy⟩) (by
        rintro x (hx | ⟨_, rfl, j, rfl⟩)
        exacts [(congrArg norm (eL x hx)).trans_le (norm_zero.trans_le (qp0 _)), hj j])
    let c : Fin (g + g) → Y'.A := Fin.addCases (fun k => ∑ j, G (b k j) * (F' (Y.X.u i j) - G (Y.X.u i j))) fun _ => 0
    have h2 : ∀ s, ‖c s‖ ≤ qi q ^ (m + 1) ∧ c s ∈ V := fcases _ (fun k => by
      simp only [c, Fin.addCases_left]
      exact ⟨nonarchimedean_norm_sum_le₂ (qp0 _) fun j _ => nml ((hg _).trans (nB h (b k j).2)) (hj j), sum_mem fun j _ => mul_mem (gV _ (chart_subring_le_extended_chart_subring h _ (b k j).2))
        (sub_mem (hG _ (chart_subring_le_extended_chart_subring h _ (uB h (Set.mem_singleton i) j))).2 (gV _ (chart_subring_le_extended_chart_subring h _ (uB h (Set.mem_singleton i) j))))⟩) fun k => by
      simp only [c, Fin.addCases_right, norm_zero]; exact ⟨qp0 _, zero_mem _⟩
    have h3 := (pi_norm_le_iff_of_nonneg (qp0 _)).2 fun s => (h2 s).1
    obtain ⟨G', a'⟩ := sh_ex h h' hg (t := c) ⟨h3.trans (qp1 _), fun k => ((h2 _).1.trans (lt m)).trans_lt qi1⟩
    refine ⟨t + c, fun _ => ⟨⟨fun s => add_mem (hv s) (h2 s).2, G', sh_add h h' hF a a', fun j => ?_⟩, by rwa [add_sub_cancel_left]⟩⟩
    have h4 := D (m + 1) G _ hg h1 (fun x hx y hy => by
      rw [T.2, add_sub_add_left_eq_sub, ← sub_mul, pow_succ']
      exact nmul ((h1 y hy).trans (lt m)) (h1 x hx)) eL _ (uB h (Set.mem_singleton i) j)
    have h5 := norm_shift_first_order_le h h' hg a' (qp0 _) (lt m) (fun k => (h2 _).1) (uB h (Set.mem_univ i) j)
    simp only [c, Fin.addCases_left, ← pow_succ] at h5
    exact (congrArg norm (by simp)).trans_le (nonarchimedean_norm_sub_le h4 h5)
  choose f hf using step
  let t : ℕ → Fin (g + g) → Y'.A := fun m => Nat.rec 0 f m
  have hP : ∀ m, P m (t m) := fun m => by
    induction m with
    | zero => exact ⟨fun _ => zero_mem _, F, sh_zero h, fun j => by simpa [norm_sub_rev] using h'.odd.2.2 _ (hu j)⟩
    | succ m ih => exact (hf m _ ih).1
  have hd : ∀ m k, ‖t (k + m) - t m‖ ≤ qi q ^ (m + 1) := fun m k => by
    induction k with
    | zero => simpa using qp0 _
    | succ k ih =>
      rw [add_right_comm, ← sub_add_sub_cancel _ (t (k + m))]
      exact nonarchimedean_norm_add_le₂ ((hf _ _ (hP (k + m))).2.trans (inv_natCast_pow_le_pow (by omega))) ih
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := t) (qi q) 1 qi1 fun m => by
    rw [dist_comm, dist_eq_norm, one_mul, add_comm m]; exact (hd m 1).trans (inv_natCast_pow_le_pow m.le_succ))
  have h1 : ∀ m, ‖z - t m‖ ≤ qi q ^ (m + 1) := fun m => le_of_tendsto' (((tendsto_add_atTop_iff_nat m).2 hz).sub_const _).norm (hd m)
  have zV : ∀ s, z s ∈ V := fun s => hV.1.mem_of_tendsto (tendsto_pi_nhds.1 hz s) (.of_forall fun m => (hP m).1 s)
  have h0 : ‖z‖ ≤ qi q := by simpa [t] using h1 0
  obtain ⟨G, a⟩ := sh_ex h h' hF (t := z) ⟨h0.trans qi1.le, fun k => ((norm_le_pi_norm z _).trans h0).trans_lt qi1⟩
  have hg := sh_le h h' hF a
  have h2 : ∀ j, F' (Y.X.u i j) - G (Y.X.u i j) = 0 := fun j => zero_of (q := q) fun m => by
    obtain ⟨-, G', a', hj⟩ := hP m
    have := norm_shift_sub_le h h' (sh_le h h' hF a') (sh_add h h' (sh_le h h' hF a') (sh_neg h h' hF a') a) (qp0 _) (lt m)
      (fun k => (norm_le_pi_norm _ _).trans (by rw [neg_add_eq_sub]; exact h1 m)) (uB h (Set.mem_univ i) j)
    exact ((congrArg norm (by simp)).trans_le (nonarchimedean_norm_sub_le (hj j) this)).trans (inv_natCast_pow_le_pow m.le_succ)
  let c : Fin (g + g) → Y'.A := Fin.addCases (fun _ => 0) fun l => G (Y.X.ph i l) - F' (Y.X.ph i l)
  have cz : ∀ k, c (zi k) = 0 := fun k => Fin.addCases_left k
  have cV : ∀ s, c s ∈ V := fcases _ (fun k => cz k ▸ zero_mem _) fun l => by
    simp only [c, Fin.addCases_right]
    exact sub_mem (sh_mem h h' hF a hV zV (s := {i}) ⟨i, rfl⟩ (fun x hx => (hG x hx).1) (pG h (Set.mem_singleton i) l)) (hG _ (pG h (Set.mem_singleton i) l)).2
  obtain ⟨G', a'⟩ := sh_ex h h' hg (t := c) ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => hV.2.1 _ (cV s), fun k => by simp [cz]⟩
  have a'' := sh_add h h' hF a a'
  obtain rfl : F' = G' := RingHom.ext fun x => sub_eq_zero.1 (tw_zero h (tw_sub (sh_le h h' hF a'') hF') i
    (fun x hx => sub_eq_zero.2 ((hL x hx).symm.trans (sh_L h a'' hx))) (fun j => by
      have := norm_le_zero_iff.1 (norm_shift_sub_le h h' hg a' le_rfl qi0.le (fun k => by simp [cz]) (uB h (Set.mem_univ i) j))
      show F' _ - G' _ = 0
      linear_combination h2 j - this) (fun l => by
      show F' _ - G' _ = 0
      simp only [sh_w h h' hg a' cz, c, Fin.addCases_right]; ring) x)
  exact ⟨_, a'', fun s => add_mem (zV s) (cV s)⟩
end N
open N

theorem tayRow_of : TayRow := fun _ _ _ _ _ _ _ _ _ h h' F _ i V hF hF' hV hG =>
  ⟨fun c => N.tay h h' hF.1 hF'.1 hV hG c.1 (c.2 i), jac_ex h h' hF, fun M hM hd s τ =>
    coef_mem h F i (M · τ) V.toAddSubgroup (fun x hx _ hy => V.mul_mem (hG x (chart_subring_le_extended_chart_subring h _ hx)).1 hy) (fun x hx => hM x τ ▸ hd τ _ (hG x hx).1) s⟩

end MumfordTateTateForms.LG.LevelRing

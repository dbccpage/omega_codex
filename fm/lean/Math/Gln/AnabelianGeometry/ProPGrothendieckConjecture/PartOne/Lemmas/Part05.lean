import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Reduction

noncomputable section
open Classical
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.ZeroSetFiniteness PadicSections.G.LocalCurveModels.ValuationChartEvaluation ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf OnK)
theorem gr_cnt {X : Type} (E : X →₀ ℤ) (p : X → Prop) (h : ∀ x, p x → 0 ≤ E x) (e : (E.sum fun x m => if p x then m else 0) = 1) : ∃ r, p r ∧ ∀ x, p x → E x = if x = r then 1 else 0 := by
  have po : ∀ x ∈ E.support, 0 ≤ if p x then E x else 0 := fun x _ => by split_ifs with o; exacts [h x o, le_rfl]
  obtain ⟨r, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
  have q : p r := by_contra fun o => n (if_neg o)
  have a := (Finset.single_le_sum po m).trans_eq e
  have c := h r q
  simp only [if_pos q] at a n
  refine ⟨r, q, fun x o => ?_⟩
  split_ifs with u
  · rw [u]; omega
  · by_contra v
    have := (Finset.add_le_sum po (Finsupp.mem_support_iff.2 v) m u).trans_eq e
    have := h x o
    simp only [if_pos q, if_pos o] at *
    omega
section
variable {k L : Type} [Field k] [Field L] [Algebra k L] {V : HPlace k L} {t f : L} {c : k}
theorem gr_exp (h : IsUnif V t) : StrictAnti fun m : ℤ => V.1.valuation t ^ m := zpow_right_strictAnti₀ (zero_lt_iff.2 (Voc_unif_ne_zero V h)) h.1
theorem place_val_zpow (h : Val V f c) (n : c ≠ 0) : ∀ m : ℤ, Val V (f ^ m) (c ^ m)
  | (m : ℕ) => by simpa only [zpow_natCast] using place_val_pow h m
  | .negSucc m => by simpa only [zpow_negSucc] using place_val_inv (place_val_pow h _) (pow_ne_zero _ n)
theorem gr_v0 (h : Val V f c) : V.1.valuation f < 1 ↔ c = 0 := ⟨fun o => val_uniq h (val_zero_of_lt o), fun o => by simpa [o, PadicSections.V.IsValueAtPlace] using h⟩
theorem gr_push {s : ConstantPreservingAut₃ k L} {g : k ≃+* k} (o : OnK s g) : Val (V.push s) (s.σ f) (g c) ↔ Val V f c := by
  have := HPlace.push_lt_iff s V (s.σ (f - algebraMap k L c)) 1
  rwa [map_one, map_one, map_one, RingEquiv.symm_apply_apply, map_sub, o] at this
end
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {i : Fin M.n} {x y s : F} {W : HPlace κ (M.Fb i)} {w₀ w₁ : M.SpecialFibrePlace} {c z : Ω}
theorem gr_mem {V : ValuationSubring F} (h : V.valuation x = 1) : x ∈ V := (V.valuation_le_one_iff x).1 h.le
theorem gr_inv {V : ValuationSubring F} (h : V.valuation x = 1) : V.valuation x⁻¹ = 1 := by rw [map_inv₀, h, inv_one]
theorem gr_ne : M.red i x ≠ 0 ↔ (M.V i).valuation x = 1 := by
  refine ⟨fun h => ?_, fun h o => ?_⟩
  · have m : x ∈ M.V i := by_contra fun n => h (dif_neg n)
    exact (((M.V i).valuation_le_one_iff x).2 m).eq_of_not_lt fun o => h (gaussModel_red_eq_zero_of_valuation_lt_one M i m o)
  · have := gaussModel_red_mul₄ M i (gr_mem h) (gr_mem (gr_inv h))
    rw [o, zero_mul, mul_inv_cancel₀ (by rintro rfl; simp at h), gaussModel_red_one₃] at this
    exact one_ne_zero this
theorem reduction_pow_of_mem (h : x ∈ M.V i) (m : ℕ) : M.red i (x ^ m) = M.red i x ^ m := by
  induction m with
  | zero => simpa using gaussModel_red_one₃ M i
  | succ m ih => rw [pow_succ, pow_succ, gaussModel_red_mul₄ M i (pow_mem h m) h, ih]
theorem reduction_zpow (h : (M.V i).valuation x = 1) : ∀ m : ℤ, M.red i (x ^ m) = M.red i x ^ m
  | (m : ℕ) => by simpa only [zpow_natCast] using reduction_pow_of_mem (gr_mem h) m
  | .negSucc m => by rw [zpow_negSucc, zpow_negSucc, red_inv_of_valuation_eq_one M (by rw [map_pow, h, one_pow]), reduction_pow_of_mem (gr_mem h)]
theorem valuation_algebraMap_mul_lt_one₂ (h : ‖b.j z‖ < 1) (o : (M.V i).valuation x = 1) : (M.V i).valuation (algebraMap Ω F z * x) < 1 := by
  rw [map_mul, o, mul_one]
  exact (((M.V i).valuation_le_one_iff _).2 (algebraMap_mem_V_of_mem_O M i (LtL_D1_PtA.mem_O h))).lt_of_ne fun e => gr_ne.2 e (by rw [gaussModel_red_algebraMap M i (LtL_D1_PtA.mem_O h), LtL_D1_PtA.r_zero h, map_zero])
theorem gr_nr (h : y ∈ M.V i) (o : (M.V i).valuation x < 1) : M.red i (y - x) = M.red i y := by
  have m := ((M.V i).valuation_le_one_iff x).1 o.le
  rw [gaussModel_red_sub₂ M i h m, gaussModel_red_eq_zero_of_valuation_lt_one M i m o, sub_zero]
theorem valuation_eq_one_of_reduction_ne_zero₂ (h : W.1.valuation (M.red i x) ≠ 0) : (M.V i).valuation x = 1 := gr_ne.1 fun o => h (by rw [o, map_zero])
theorem gr_mul (h : W.1.valuation (M.red i x) = 1) (o : W.1.valuation (M.red i y) = 1) : W.1.valuation (M.red i (x * y)) = 1 := by
  rw [gaussModel_red_mul₄ M i (gr_mem (valuation_eq_one_of_reduction_ne_zero₂ (h.trans_ne one_ne_zero))) (gr_mem (valuation_eq_one_of_reduction_ne_zero₂ (o.trans_ne one_ne_zero))), map_mul, h, o, one_mul]
theorem valuation_reduction_zpow_eq_one (h : W.1.valuation (M.red i x) = 1) (m : ℤ) : W.1.valuation (M.red i (x ^ m)) = 1 := by rw [reduction_zpow (valuation_eq_one_of_reduction_ne_zero₂ (h.trans_ne one_ne_zero)), map_zpow₀, h, one_zpow]
theorem gr_le (h : (M.V i).valuation x = 1) (o : (M.V i).valuation y = 1) : W.1.valuation (M.red i x) ≤ W.1.valuation (M.red i y) ↔ M.red i (x * y⁻¹) ∈ W.1 := by
  rw [gaussModel_red_mul₄ M i (gr_mem h) (gr_mem (gr_inv o)), red_inv_of_valuation_eq_one M o, ← W.1.valuation_le_one_iff, map_mul, map_inv₀,
    mul_inv_le_iff₀ (zero_lt_iff.2 ((map_ne_zero _).2 (gr_ne.2 o))), one_mul]
theorem gr_tr {M' : GaussModel b F} {i' : Fin M'.n} {W' : HPlace κ (M'.Fb i')} (e : M.V i = M'.V i') (h : ∀ x, M.red i x ∈ W.1 ↔ M'.red i' x ∈ W'.1) (u : IsUnif W (M.red i s)) {E} (d : IsPrincipalDivisorOf (M'.red i' x) E) :
    W.1.valuation (M.red i (x * s ^ (-E W'))) = 1 := by
  have t : ∀ x y, (M'.V i').valuation x = 1 → (M'.V i').valuation y = 1 → (W.1.valuation (M.red i x) ≤ W.1.valuation (M.red i y) ↔ W'.1.valuation (M'.red i' x) ≤ W'.1.valuation (M'.red i' y)) :=
    fun x y p q => by rw [gr_le p q, gr_le (by rwa [e]) (by rwa [e]), h]
  have t1 : ∀ x, (M'.V i').valuation x = 1 → (1 ≤ W.1.valuation (M.red i x) ↔ 1 ≤ W'.1.valuation (M'.red i' x)) := fun x p => by
    simpa only [gaussModel_red_one₃, map_one] using t 1 x (map_one _) p
  have s1 : (M'.V i').valuation s = 1 := by rw [← e]; exact valuation_eq_one_of_reduction_ne_zero₂ (Voc_unif_ne_zero W u)
  have u' : IsUnif W' (M'.red i' s) := ⟨not_le.1 (mt (t1 s s1).2 u.1.not_ge), fun a p => by
    obtain ⟨⟨y, m⟩, q⟩ := (M'.rd i').2.2.1 a
    obtain rfl : M'.red i' y = a := (dif_pos m).trans q
    by_cases n : M'.red i' y = 0
    · simp [n]
    exact (t y s (gr_ne.1 n) s1).1 (u.2 _ (not_le.1 (mt (t1 y (gr_ne.1 n)).1 p.not_ge)))⟩
  have v : W'.1.valuation (M'.red i' (x * s ^ (-E W'))) = 1 := by
    rw [gaussModel_red_mul₄ M' i' (gr_mem (gr_ne.1 d.1)) (gr_mem (by rw [map_zpow₀, s1, one_zpow])), reduction_zpow s1, map_mul, map_zpow₀, d.2 _ _ u', ← zpow_add₀ (Voc_unif_ne_zero W' u'), add_neg_cancel, zpow_zero]
  exact le_antisymm ((W.1.valuation_le_one_iff _).2 ((h _).2 (gr_mem v))) ((t1 _ (valuation_eq_one_of_reduction_ne_zero₂ (v.trans_ne one_ne_zero))).2 v.ge)
variable (sm : ∀ w', M.SameChartValues w₀ w' ↔ w' = w₀ ∨ w' = w₁)
include sm
theorem gr_m2 (h : ∀ Q, M.PlaceReducesTo₂ Q w₀ → x ∈ Q.1) (m₀ : x ∈ M.V w₀.1) (m₁ : x ∈ M.V w₁.1) {w} (o : w = w₀ ∨ w = w₁) {Q} (q : M.PlaceReducesTo₂ Q w₀) (v : Val Q x z) :
    ‖b.j z‖ ≤ 1 ∧ (‖b.j z‖ < 1 ↔ w.2.1.valuation (M.red w.1 x) < 1) := by
  obtain ⟨_, p, r⟩ := ((hM2 l Ω κ F b M).2.2 w₀).2.2 x h fun w' e => by
    rcases (sm w').1 e with rfl | rfl
    exacts [m₀, m₁]
  obtain ⟨d, d1, rfl⟩ := r Q q
  obtain rfl := val_uniq v d1
  exact ⟨(b.ok.2.2.1 _).1 d.2, .trans ⟨LtL_D1_PtA.r_zero, DivisorPointSums.small_of_r b d⟩ (gr_v0 (p w ((sm w).2 o))).symm⟩
theorem gr_max (h : ∀ Q, M.PlaceReducesTo₂ Q w₀ → Q.1.valuation x = 1) (u : w₀.2.1.valuation (M.red w₀.1 x) = 1) {Q} (q : M.PlaceReducesTo₂ Q w₀) (v : Val Q x z) : ‖b.j z‖ = 1 := by
  have u1 := valuation_eq_one_of_reduction_ne_zero₂ (u.trans_ne one_ne_zero)
  rcases (M.V w₁.1).mem_or_inv_mem x with m | m
  · have := gr_m2 sm (fun Q o => gr_mem (h Q o)) (gr_mem u1) m (.inl rfl) q v
    exact this.1.eq_of_not_lt (mt this.2.1 u.not_lt)
  · have := gr_m2 sm (fun Q o => gr_mem (gr_inv (h Q o))) (gr_mem (gr_inv u1)) m (.inl rfl) q (place_val_inv v (mt (gr_v0 v).2 (h Q q).not_lt))
    simpa using this.1.eq_of_not_lt (mt this.2.1 (by rw [red_inv_of_valuation_eq_one M u1, gr_inv u]; exact lt_irrefl _))
theorem gr_one (c0 : c ≠ 0) (ne : w₀.1 ≠ w₁.1) (u₀ : IsUnif w₀.2 (M.red _ s)) (u₁ : IsUnif w₁.2 (M.red _ (c • s⁻¹))) (h : ∀ Q, M.PlaceReducesTo₂ Q w₀ → s ∈ Q.1) (z1 : ‖b.j c‖ < ‖b.j z‖) (z2 : ‖b.j z‖ < 1) :
    ∃ R, M.PlaceReducesTo₂ R w₀ ∧ ∀ Q, M.PlaceReducesTo₂ Q w₀ → (Val Q s z ↔ Q = R) ∧ ∀ t, IsUnif Q t → Q.1.valuation (s - algebraMap Ω F z) = Q.1.valuation t ^ (if Q = R then 1 else 0 : ℤ) := by
  have : IsAlgClosed Ω := b.ok.1.1
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨-, hu, hd, -⟩ := PadicSections.V.CBaseT_base Ω F M.ff.1
  obtain ⟨i₀, W₀⟩ := w₀
  obtain ⟨i₁, W₁⟩ := w₁
  have s0 := valuation_eq_one_of_reduction_ne_zero₂ (Voc_unif_ne_zero _ u₀)
  have s1 := valuation_eq_one_of_reduction_ne_zero₂ (Voc_unif_ne_zero _ u₁)
  have r0 : M.red i₀ (s - algebraMap Ω F z) = M.red i₀ s := gr_nr (gr_mem s0) (by simpa using valuation_algebraMap_mul_lt_one₂ z2 (map_one _))
  have a0 : s - algebraMap Ω F z ≠ 0 := fun e => gr_ne.2 s0 (by rw [← r0, e, red_zero])
  have p0 := (norm_nonneg _).trans_lt z1
  have z0 : algebraMap Ω F z ≠ 0 := by simpa using p0
  have c0' : algebraMap Ω F c ≠ 0 := by simpa using c0
  obtain ⟨E, hE⟩ := hd _ a0
  have : ∀ i, ∃ e E', IsPrincipalDivisorOf (M.red i (algebraMap Ω F e * (s - algebraMap Ω F z))) E' ∧ (E'.sum fun W m => if M.SameChartValues ⟨i₀, W₀⟩ ⟨i, W⟩ then m else 0) = if i = i₀ then 1 else 0 := fun i => by
    have dv := (PadicSections.V.CBaseT_base κ _ (M.rd i).1).2.2.1
    by_cases p : i = i₀
    · subst p
      obtain ⟨E', d⟩ := dv _ (gr_ne.2 s0)
      have : ∀ W, M.SameChartValues ⟨i, W₀⟩ ⟨i, W⟩ ↔ W = W₀ := fun W => (sm _).trans ⟨fun o => o.elim (fun o => eq_of_heq (Sigma.mk.inj_iff.1 o).2) fun o => (ne (congrArg Sigma.fst o :)).elim, fun o => .inl (o ▸ rfl)⟩
      refine ⟨1, E', by rw [map_one, one_mul, r0]; exact ⟨gr_ne.2 s0, d⟩, ?_⟩
      simp only [this, if_true]
      exact (Finsupp.sum_ite_self_eq' _ _).trans ((gr_exp u₀).injective ((d _ _ u₀).symm.trans (zpow_one _).symm))
    by_cases q : i = i₁
    · subst q
      refine ⟨-z⁻¹, 0, ?_, by simp [p]⟩
      rw [show algebraMap Ω F (-z⁻¹) * (s - algebraMap Ω F z) = 1 - algebraMap Ω F (c / z) * (c • s⁻¹)⁻¹ by simp only [Algebra.smul_def, map_neg, map_inv₀, map_div₀, mul_inv, inv_inv]; field_simp; ring,
        gr_nr (one_mem _) (valuation_algebraMap_mul_lt_one₂ (by rwa [map_div₀, norm_div, div_lt_one p0]) (gr_inv s1)), gaussModel_red_one₃]
      exact ⟨one_ne_zero, fun _ _ _ => by simp⟩
    obtain ⟨e, he⟩ := (hM1 l Ω κ F b M _ (.inl rfl)).2.1 i _ a0
    obtain ⟨E', d⟩ := dv _ (gr_ne.2 he)
    exact ⟨e, E', ⟨gr_ne.2 he, d⟩, (Finset.sum_eq_zero fun W _ => if_neg fun o => ((sm _).1 o).elim (fun o => p (congrArg Sigma.fst o)) fun o => q (congrArg Sigma.fst o)).trans (if_neg p).symm⟩
  choose e E' d1 d2 using this
  obtain ⟨R, r1, r2⟩ := gr_cnt E (M.PlaceReducesTo₂ · ⟨i₀, W₀⟩) (fun Q o => by
    obtain ⟨t, ht⟩ := hu Q
    exact (gr_exp ht).le_iff_ge.1 (((hE Q t ht).symm.trans_le ((Q.1.valuation_le_one_iff _).2 (sub_mem (h Q o) (Q.2.1 z)))).trans_eq (zpow_zero _).symm))
    ((hCn l Ω κ F b M _ E e E' _ ⟨a0, hE⟩ d1).trans (by simp [d2]))
  refine ⟨R, r1, fun Q o => ⟨?_, fun t ht => by rw [hE Q t ht, r2 Q o]⟩⟩
  obtain ⟨t, ht⟩ := hu Q
  show Q.1.valuation _ < 1 ↔ _
  rw [hE Q t ht, r2 Q o]
  split_ifs with n <;> simp [n, ht.1]
end ProPGrothendieck.PlaceModelReduction.L

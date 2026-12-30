import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.TopDegreeForms

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology
open Norm (Size jet)
open Capelli (Mat)
open scoped ComplexConjugate MatrixGroups

variable {n k : ℕ} {x : Point n} {A B : FormOperator n} {h l : Coef n}

def entry (u : Fin n → Coef n) (i j : Fin n) : Coef n :=
  ((1 - Complex.I) / 2) • ((u i).bar false * (u j).bar true) + ((1 + Complex.I) / 2) • ((u j).bar false * (u i).bar true)

theorem entry_apply (u : Fin n → Coef n) (i j) : entry u i j x = ((u i x * conj (u j x)).re + (u i x * conj (u j x)).im : ℝ) := by
  apply Complex.ext <;> simp [entry] <;> ring

def entryP (a : Fin n × Fin n) : Coef n := entry pC a.2 a.1 * reciprocalLengthCoef ^ 2

def entryS (a : Fin n × Fin n) : Coef n := entry sC a.1 a.2 * (sqC pC * smoothLogCoef 1)

theorem ddc_smul (c : ℂ) : ddc (c • B) = c • ddc B := by simp [ddc, ac, ← smul_sub]

theorem bott_eq : bott sC = ∑ a : Fin n × Fin n, mul (entryS a) * ddc (mul (entryP a)) := FormOperator.ext fun W x hx => by
  let L : Coef n →ₗ[ℂ] ExteriorFockSpace (Idx n) := ⟨⟨fun h => ddc (mul (h * reciprocalLengthCoef ^ 2)) W x, by simp [add_mul, ddc_add, -map_mul]⟩, by simp [ddc_smul, -map_mul]⟩
  have z : linearCoef (sC · x) x = 0 := by simpa [linearCoef_apply, sC, dotProduct] using drop_dot hx
  have a : L ((linearCoef (sC · x)).bar false * (linearCoef (sC · x)).bar true) = reciprocalLengthCoef x ^ 2 • contact false sC (contact true sC W) x := by
    have c (e h l) (V : Forms n) : dm e h (mul l V) = mul l (dm e h V) := by simpa using LinearMap.congr_fun ((isForm_one_wedgeDifferential e h).swap (.coef l)) V
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ddc_mul_coef_mul, wedgeDifferential_mul, differential_linC_bar]
    simp [-map_pow, -map_mul, c, z, contact_apply]
  have b : L ((linearCoef (sC · x)).bar false * (linearCoef (sC · x)).bar true) = ∑ a : Fin n × Fin n, (sC a.1 x * conj (sC a.2 x)) • L ((pC a.1).bar false * (pC a.2).bar true) := by
    simp only [← map_smul, ← map_sum]
    exact congrArg (ddc · W x) (mul_congr fun y _ => by
      simp only [Coef.mul_apply]; congr 1; simp [linearCoef, Fintype.sum_prod_type, sum_mul_sum, mul_mul_mul_comm (sC _ x) (conj _)])
  have c : (2 : ℂ) • ∑ a : Fin n × Fin n, entry sC a.1 a.2 x • L (entry pC a.2 a.1) = (2 : ℂ) • L ((linearCoef (sC · x)).bar false * (linearCoef (sC · x)).bar true) := by
    have s (F : Fin n × Fin n → ExteriorFockSpace (Idx n)) : (2 : ℂ) • ∑ a, F a = ∑ a, (F a + F a.swap) := by
      rw [two_smul, sum_add_distrib]; exact congrArg _ ((Equiv.prodComm ..).sum_comp F).symm
    rw [b, s, s]
    refine sum_congr rfl fun a _ => ?_
    simp only [entry, map_add, map_smul, Prod.fst_swap, Prod.snd_swap]
    match_scalars <;> simp <;> grind [Complex.I_sq]
  replace c := congrArg ((sqC pC x * smoothLogCoef 1 x) • ·) (smul_right_injective _ two_ne_zero c)
  simp only [a, smul_sum, smul_smul] at c
  refine .trans ?_ (c.symm.trans ?_)
  · have := Complex.ofReal_ne_zero.2 (len_pos hx.1).ne'
    simp only [bott, Module.End.mul_apply, mul_apply]; congr 1; simp [sqC_apply]; field_simp
  · simp [entryS, entryP, L, -map_mul, mul_comm (entry sC _ _ x)]

theorem gammaF_eq : gammaF = ∑ a : Fin n × Fin n, ddc (mul (entryS a)) * ddc (mul (entryP a)) := by
  rw [gammaF, bott_eq, ddc_sum]
  refine sum_congr rfl fun a _ => LinearMap.ext fun W => ?_
  have this (e) := LinearMap.congr_fun (commute_del_ddc e (mul (entryP a)))
  generalize ddc (mul (entryP a)) = B at this
  simp only [Module.End.mul_apply] at this; simp [ddc, ac, this]

theorem IsForm.dd (b : IsForm k B) (e X) : IsForm (k + 1) (dd e X * B - (-1 : ℂ) ^ k • (B * dd e X)) := by
  induction b with
  | coef h =>
    simp only [pow_zero, one_smul, Newton.dd, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum fun a => ?_
    convert (coef (h.der e (X a))).wedge (idx e a) using 1
    rw [mul_assoc, wd_mul, ← mul_assoc (Newton.mul h), ← cliff_mul_comm]; noncomm_ring
  | zero => simpa using zero
  | add _ _ a b => simpa [mul_add, add_mul, add_sub_add_comm] using a.add b
  | wedge a _ b =>
    have : Newton.dd e X * cliff (Infinity.wedge a) = -(cliff (Infinity.wedge a) * Newton.dd e X) := by
      simp only [Newton.dd, sum_mul, mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun b _ => by rw [mul_assoc, wd_cliff, ← mul_assoc, cliff_swap]; noncomm_ring
    convert (b.wedge a).neg using 1
    rw [← mul_assoc, this]; simp [mul_sub, pow_succ, mul_assoc]; abel

theorem isForm_hat (h : Coef n) : IsForm 2 (hat (mul h)) := by
  have a := ((IsForm.coef h).dd true fun a => constV (dir a)).add ((IsForm.coef h).dd false slideVectorField).neg
  convert (a.dd false fun a => constV (dir a)).add (a.dd true slideVectorField) using 1
  simp only [hat, d₁, d₂, del_eq, theta_eq, zero_add, pow_one, pow_zero, one_smul, neg_smul]; noncomm_ring

theorem IsForm.exists_at (b : IsForm k B) (x) :
    ∃ L : Module.End ℂ (ExteriorFockSpace (Idx n)), (∀ W, B W x = L (W x)) ∧ ∀ a w, L (Infinity.wedge a w) = (-1 : ℂ) ^ k • Infinity.wedge a (L w) := by
  induction b with
  | coef h => exact ⟨h x • 1, by simp, by simp⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ a b => obtain ⟨L, a, p⟩ := a; obtain ⟨M, b, q⟩ := b; exact ⟨L + M, by simp [a, b], by simp [p, q]⟩
  | wedge a _ b => obtain ⟨L, b, q⟩ := b; exact ⟨(Infinity.wedge a).toLinearMap * L, by simp [b], fun c w => by simp [q, ExteriorFockSpace.wedge_wedge a c, pow_succ]⟩

theorem IsForm.apply (b : IsForm 2 B) (hx : x ∈ dom n) (L : Module.End ℂ (ExteriorFockSpace (Idx n))) (c : ∀ a w, L (Infinity.wedge a w) = Infinity.wedge a (L w))
    (v : B oneForm x = L exteriorUnit) (W) : B W x = L (W x) := by
  obtain ⟨M, p, q⟩ := b.exists_at x
  rw [p] at v ⊢
  induction W x using ExteriorFockSpace.induction with
  | one => rwa [oneForm_apply hx] at v
  | add _ _ a b => simp [a, b]
  | smul _ _ a => simp [a]
  | step a w h => simp [q, c, h]

theorem d_oneForm : d₁ (oneForm : Forms n) = 0 ∧ d₂ (oneForm : Forms n) = 0 := by
  have z (e X) : dd e X (oneForm : Forms n) = 0 := Forms.ext fun x hx => by
    simp [differential_apply₂ _ _ _ hx, wirtinger_congr_dom (G := fun _ => exteriorUnit) (fun _ => oneForm_apply) hx, wirtingerDeriv_const]
  simp [d₁, d₂, del_eq, theta_eq, z]

theorem hat_oneForm {f : Point n → ℂ} (hx : x ∈ dom n) (e : f =ᶠ[𝓝 x] h) : hat (mul h) oneForm x = hessian f x :=
  .trans (by simp [hat, d_oneForm, partOp]) (part_jet (w := fun x => f x • exteriorUnit) (U := mul h oneForm) hx
    (by filter_upwards [e, isOpen_dom.mem_nhds hx] with y e m; simp [e, oneForm_apply m]) 3).symm

def shrink (M : ℕ) (h : Coef n) : Coef n := .of (fun x => h (zoom (scale M)⁻¹ x))
  fun x hx => ContDiffAt.comp (g := h) x (h.smooth (zoom _ x) hx) ((zoom (scale M)⁻¹).restrictScalars ℝ).contDiff.contDiffAt

theorem shrink_apply (M) : shrink M h x = h (zoom (scale M)⁻¹ x) := rfl

abbrev Slot (n : ℕ) := Bool ⊕ Bool × Fin n × Fin n

def smoothSlotCoef : Slot n → Coef n := Sum.elim (cond · logNormSqCoef (smoothLogCoef 0)) fun a => cond a.1 entryP entryS a.2

def slotFunction : Slot n → Point n → ℂ
  | .inl false, x => Real.log (rho x ^ 2)
  | .inl true, x => Real.log (len x.2.1 ^ 2)
  | .inr (false, a), x => entry sC a.1 a.2 x / sqC βC x
  | .inr (true, a), x => entryP a x

def thomPoly {R : Type*} [Ring R] (v : Slot n → R) : R := chern (v (.inl false)) (v (.inl true)) (∑ a, v (.inr (false, a)) * v (.inr (true, a))) (n - 1)

theorem Graded.thomPoly {R S : Type*} [Ring R] [Ring S] {G : ℤ → R → S → Prop} (r : Graded G) {u : Slot n → R} {v} (h : ∀ a, G 1 (u a) (v a)) :
    G (n - 1 : ℕ) (thomPoly u) (thomPoly v) := by
  refine r.chern (h _) (h _) ?_ _
  induction (univ : Finset (Fin n × Fin n)) using Finset.cons_induction with
  | empty => exact r.zero _
  | cons _ _ _ i => rw [sum_cons, sum_cons]; exact r.add (r.mul (h _) (h _)) i

theorem thom_poly : (thom : FormOperator n) = thomPoly fun a => ddc (mul (smoothSlotCoef a)) := by rw [thom, gammaF_eq]; rfl

def polyAt (n M : ℕ) : FormOperator n := thomPoly fun a => hat (mul (shrink M (smoothSlotCoef a)))

def polyForm : Point n → ExteriorFockSpace (Idx n) := stable 1 (polyAt n · oneForm)

theorem hat_slot (hx : x ∈ dom n) {M} (l : scale M < rho x) (a) : hat (mul (shrink M (smoothSlotCoef a))) oneForm x = hessian (slotFunction a) x := by
  suffices ∃ c : ℂ, ∀ x ∈ dom n, scale M < rho x → slotFunction a x = shrink M (smoothSlotCoef a) x + c from this.elim fun c e => by
    rw [← hat_oneForm (h := shrink M (smoothSlotCoef a) + algebraMap ℂ _ c) hx (eventually_of_mem ((isOpen_far _).mem_nhds ⟨hx, l⟩) fun y m => e y m.1 m.2)]
    simp [hat, d_oneForm]
  have q := scale_pos M
  have f (k x) : shrink M (smoothLogCoef k) (x : Point n) = smoothLogDeriv k (((scale M)⁻¹ * rho x) ^ 2) := rho_zoom (inv_pos.2 q).le x ▸ rfl
  have g {x : Point n} (l : scale M < rho x) := one_lt_pow₀ ((one_lt_inv_mul₀ q).2 l) two_ne_zero
  rcases a with (_ | _) | ⟨_ | _, a⟩
  · refine ⟨-Real.log ((scale M)⁻¹ ^ 2), fun x _ l => ?_⟩
    have := q.trans l
    change _ = shrink M (smoothLogCoef 0) x + _
    rw [f, smoothLogDeriv_eq.1 _ (g l), mul_pow, Real.log_mul (by positivity) (by positivity)]; simp [slotFunction]
  · exact ⟨0, fun _ _ _ => (add_zero _).symm⟩
  · refine ⟨0, fun x hx l => ?_⟩
    have := f 1 x
    rw [smoothLogDeriv_eq.2.1 _ (g l), mul_pow, Complex.ofReal_inv, Complex.ofReal_mul, ← rho_sq, shrink_apply] at this
    have p : sqC pC x ≠ 0 := by simp [sqC_apply, (len_pos hx.1).ne']
    have r : (scale M : ℂ) ≠ 0 := by simp
    simp [slotFunction, smoothSlotCoef, entryS, shrink_apply, this, entry, sC, show sqC pC (zoom _ x) = sqC pC x by simp [sqC]]; field_simp
  · exact ⟨0, fun _ _ _ => by simp [slotFunction, smoothSlotCoef, shrink_apply, entryP, entry]⟩

theorem polyAt_stable : Stable 1 (polyAt n · oneForm) := fun M N g x hx l => by
  rw [one_mul] at l
  refine Graded.thomPoly (G := fun _ (A B : FormOperator n) => ∀ V W : Forms n, V x = W x → A V x = B W x)
    ⟨by simp, by simp, fun a b V W e => by simp [a V W e, b V W e], fun a b V W e => a _ _ (b V W e)⟩ (fun a V W e => ?_) _ _ rfl
  obtain ⟨L, p, q⟩ := (isForm_hat (shrink M (smoothSlotCoef a))).exists_at x
  rw [p, ← e, (isForm_hat _).apply hx L (by simpa [-Sum.forall] using q)]
  rw [hat_slot hx ((scale_le g).2.trans_lt l), ← hat_slot hx l, p, oneForm_apply hx]

theorem slot_good (M a) : hat (mul (shrink M (smoothSlotCoef a))) ∈ good n (1, 1) := by
  have k {h : Coef n} (g : mul h ∈ good n 0) : hat (mul (shrink M h)) ∈ good n (1, 1) := by
    rw [hat, ← zero_add ((1, 1) : ℤ × ℤ)]
    refine hat_good d₁_good d₂_good ?_
    convert good_mul (l := 0) (good_mul (l := 0) (dil_good (inv_ne_zero (scale_ne M))) g) (dil_good (scale_ne M)) using 1
    exact FormOperator.ext fun W x _ => by
      simp only [Module.End.mul_apply]; rw [dil_apply, mul_apply h, map_smul, ← dil_apply, dil_cancel (scale_ne M)]; rfl
  have e {u : Fin n → Coef n} {x y} {c : ℂ} (h : ∀ i, u i y = c * u i x) (i j) : entry u i j y = ‖c‖ ^ 2 * entry u i j x := by
    simp [entry, h, ← Complex.mul_conj']; ring
  rcases a with (_ | _) | ⟨_ | _, a⟩
  · exact k (smoothLogDeriv_good 0)
  · have t (e) (W : Forms n) : theta e (mul logNormSqCoef W) = mul logNormSqCoef (theta e W) := Forms.ext fun x hx => by
      have z (a) := wirtinger_of_affine_on_line (v := slide x a) (u := 0) (logNormSqCoef.smooth.diff hx) (fun _ => by
        simp only [show ∀ x : Point n, logNormSqCoef x = Real.log (len x.2.1 ^ 2) from fun _ => rfl]; cases a <;> simp [slide]) e
      have w (v) : wirtingerDeriv e (mul logNormSqCoef W) x v = _ := wirtingerDeriv_smul (logNormSqCoef.smooth.diff hx) (W.smooth.diff hx) e v
      simp [theta_eq, differential_apply₂ _ _ _ hx, w, z, smul_sum, -Fintype.sum_sum_type]
    convert eta_good (n := n) using 1
    change hat (mul logNormSqCoef) = _
    exact LinearMap.ext fun W => by
      simp [hat, fubiniStudyForm, ddc, ac, d₁, d₂, t, ac_apply ((ac_comm _ _).trans (ac_del_theta _ _)), ac_apply (ac_del_del true false),
        ac_apply (ac_theta_theta true false)]; abel
  · refine k (h := entryS a) ?_
    rw [entryS, ← mul_assoc, map_mul]
    refine good_mul (mul_good (k := 0) (fun h d x hx => ?_) fun σ x => ?_) (smoothLogDeriv_good 1)
    · simp [entry, sC, sqC, dualP_apply, Capelli.rightInvariant_β _ h d x hx, Capelli.rightInvariant_y h d x hx]; rfl
    have := σ.c_ne
    rw [Coef.mul_apply, e (x := x) (c := σ.d) fun i => by simp [sC, σ.beta, σ.dualP, yAt_rescale]; field_simp]
    have : (‖σ.c‖ * ‖σ.d‖ : ℂ) ^ 2 = 1 := by norm_cast; simp [σ.norm]
    simp [sqC_apply, rescale, ← smul_eq_mul σ.c, ← Pi.smul_def, len_smul, -smul_eq_mul]
    linear_combination entry sC a.1 a.2 x * len x.2.1 ^ 2 * this
  · refine k (h := entryP a) (mul_good (fun _ _ _ _ => by simp [entryP, entry, Capelli.rightBy]) fun σ x => ?_)
    have : (‖σ.c‖ : ℂ) ≠ 0 := by simp [σ.c_ne]
    rw [entryP, Coef.mul_apply, e (x := x) (c := σ.c) (by simp [rescale])]
    simp [rescale, len_smul]; field_simp

theorem polyAt_good (M) : polyAt n M ∈ good n ((n - 1 : ℕ), (n - 1 : ℕ)) := graded_good.thomPoly (v := 0) (slot_good M)

theorem polyAt_sub : Bdd (dom n) scale fun M => dil (scale M) (polyAt n M oneForm - thomAt M oneForm) := by
  let R (U : ℕ → Forms n) (V : Forms n) := Bdd (dom n) scale fun M => ⇑(dil (scale M) (U M) - V)
  let G (_ : ℤ) (A : ℕ → FormOperator n) (B : FormOperator n) := ∀ U V, R U V → R (fun M => A M (U M)) (B V)
  have r : Graded G := ⟨fun _ _ _ _ => (Bdd.zero isOpen_dom).congr (by simp), fun _ _ => id,
    fun a b U V h => ((a U V h).sub (b U V h)).congr fun _ _ _ => by simp; abel, fun a b U V h => a _ _ (b U V h)⟩
  have d (e) : G 0 (fun _ => del e) (del e) := fun U V h => (Bdd.op h (ops_le (del_mem e))).congr (by simp [dil_level (del_level e)])
  have t (e) : G 0 (fun _ => theta e) 0 := fun U V h => by
    have : Bdd (dom n) 1 fun M => dil (scale M) (U M) := ((Bdd.const isOpen_dom V.smooth).add (Bdd.index h id 1
      fun M => by simpa [abs_of_pos (scale_pos M)] using (scale_mem M).2)).congr (by simp)
    exact (((this.op (ops_le (theta_mem e))).scale scale).index id 1 (by simp)).congr fun M x _ => by
      simp only [theta_homog e _ (scale_ne M) _, Forms.sub_apply, Forms.smul_apply]; simp
  have m {A B A' B'} (a : G 0 A A') (b : G 0 B B') : G 0 (A * B) (A' * B') := r.mul (j := 0) (k := 0) a b
  have := r.thomPoly (u := fun a M => hat (mul (shrink M (smoothSlotCoef a)))) (v := fun a => ddc (mul (smoothSlotCoef a))) fun a => by
    have k : G 0 (fun M => mul (shrink M (smoothSlotCoef a))) (mul (smoothSlotCoef a)) := fun U V h => (Bdd.op h (mul_mem_diffOps (smoothSlotCoef a))).congr fun M x _ => by
      simp [dil_apply, shrink_apply, show zoom (scale M)⁻¹ (zoom (scale M) x) = x by ext <;> simp]
    have p := r.add (k := 0) (d false) (t true); have q := r.sub (k := 0) (d true) (t false)
    have := r.sub (k := 0) (r.add (k := 0) (r.sub (k := 0) (m (m p q) k) (m (m p k) q)) (m (m q k) p)) (m (m k q) p)
    have e (B : FormOperator n) : del false * del true * B - del false * B * del true + del true * B * del false - B * del true * del false = ddc B := by
      simp only [ddc, ac]; noncomm_ring
    simpa only [Pi.mul_def, Pi.sub_def, Pi.add_def, hat, d₁, d₂, add_zero, sub_zero, e, G] using this
  refine (this (fun _ => oneForm) oneForm ((Bdd.zero isOpen_dom).congr (by simp [oneForm, (isFlat_toForm _).dil]))).congr fun M x _ => ?_
  have e := (graded_hom (Pi.evalRingHom (fun _ : ℕ => FormOperator n) M)).thomPoly (u := fun a M => hat (mul (shrink M (smoothSlotCoef a)))) fun _ => rfl
  simp only [Pi.evalRingHom_apply] at e
  simp only [e, map_sub, ← thom_poly, thomAt, Module.End.mul_apply, dil_dil, mul_inv_cancel₀ (scale_ne M), dil_one, polyAt]

end FormsAsCovers.Infinity.Thom

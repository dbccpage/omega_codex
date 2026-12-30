import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

open Filter Topology

structure Pl where
  p : ℕ
  [hp : Fact p.Prime]
  ι : Qb →+* PadicAlgCl p

attribute [instance] Pl.hp

def PlaceFilter : Filter Pl := comap Pl.p atTop

def AbsAtPlaceLe (π : Pl) (r : ℝ) (x : ℂ) : Prop := ∃ y : Qb, (y : ℂ) = x ∧ ‖π.ι y‖ ≤ r

section
variable {π : Pl} {r s : ℝ} {x y : ℂ}
theorem AbsAtPlaceLe.mono (h : AbsAtPlaceLe π r x) (k : r ≤ s) : AbsAtPlaceLe π s x := h.imp fun _ h => ⟨h.1, h.2.trans k⟩
theorem AbsAtPlaceLe.nonneg (h : AbsAtPlaceLe π r x) : 0 ≤ r := let ⟨_, h⟩ := h; (norm_nonneg _).trans h.2
theorem AbsAtPlaceLe.zero (h : 0 ≤ r) : AbsAtPlaceLe π r 0 := ⟨0, rfl, by simpa using h⟩
theorem AbsAtPlaceLe.one : AbsAtPlaceLe π 1 1 := ⟨1, rfl, by simp⟩
theorem AbsAtPlaceLe.add (h : AbsAtPlaceLe π r x) (k : AbsAtPlaceLe π r y) : AbsAtPlaceLe π r (x + y) := by
  obtain ⟨a, rfl, h⟩ := h
  obtain ⟨b, rfl, k⟩ := k
  exact ⟨a + b, rfl, by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)⟩
theorem AbsAtPlaceLe.neg (h : AbsAtPlaceLe π r x) : AbsAtPlaceLe π r (-x) := by
  obtain ⟨a, rfl, h⟩ := h
  exact ⟨-a, rfl, by simpa using h⟩
theorem AbsAtPlaceLe.sub (h : AbsAtPlaceLe π r x) (k : AbsAtPlaceLe π r y) : AbsAtPlaceLe π r (x - y) := sub_eq_add_neg x y ▸ h.add k.neg
theorem AbsAtPlaceLe.mul (h : AbsAtPlaceLe π r x) (k : AbsAtPlaceLe π s y) : AbsAtPlaceLe π (r * s) (x * y) := by
  have := h.nonneg
  obtain ⟨a, rfl, h⟩ := h
  obtain ⟨b, rfl, k⟩ := k
  exact ⟨a * b, rfl, by rw [map_mul, norm_mul]; exact mul_le_mul h k (norm_nonneg _) this⟩
theorem AbsAtPlaceLe.mul1 (h : AbsAtPlaceLe π 1 x) (k : AbsAtPlaceLe π s y) : AbsAtPlaceLe π s (x * y) := one_mul s ▸ h.mul k
theorem AbsAtPlaceLe.mul2 (h : AbsAtPlaceLe π s x) (k : AbsAtPlaceLe π 1 y) : AbsAtPlaceLe π s (x * y) := mul_one s ▸ h.mul k
theorem AbsAtPlaceLe.congr (h : AbsAtPlaceLe π r x) (e : x = y) : AbsAtPlaceLe π r y := e ▸ h
theorem AbsAtPlaceLe.sum {κ : Type} (t : Finset κ) {f : κ → ℂ} (hr : 0 ≤ r) (h : ∀ k ∈ t, AbsAtPlaceLe π r (f k)) :
    AbsAtPlaceLe π r (∑ k ∈ t, f k) :=
  Finset.sum_induction _ _ (fun _ _ => AbsAtPlaceLe.add) (AbsAtPlaceLe.zero hr) h
theorem AbsAtPlaceLe.nat (m : ℕ) : AbsAtPlaceLe π 1 m := by
  induction m with
  | zero => simpa using AbsAtPlaceLe.zero zero_le_one
  | succ m ih => simpa using ih.add AbsAtPlaceLe.one
theorem AbsAtPlaceLe.inv (h0 : x ≠ 0) (h : AbsAtPlaceLe π 1 x⁻¹) (k : AbsAtPlaceLe π r (y - x)) (hr : r < 1) :
    y ≠ 0 ∧ AbsAtPlaceLe π 1 y⁻¹ := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨u, hu, k⟩ := k.mul2 ⟨a, ha, h⟩
  have e : y = x * (1 + u) := by rw [hu]; field_simp; ring
  have n1 : ‖π.ι (1 + u)‖ = 1 := by
    rw [map_add, map_one, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_one]; exact (k.trans_lt hr).ne'), norm_one, max_eq_left (k.trans hr.le)]
  have n2 : (1 + u : Qb) ≠ 0 := fun z => by simp [z] at n1
  have n3 : (1 + u : ℂ) ≠ 0 := fun z => n2 (Subtype.ext z)
  refine ⟨e ▸ mul_ne_zero h0 n3, a * (1 + u)⁻¹, ?_, ?_⟩
  · rw [e, mul_inv, ← ha]; rfl
  · rw [map_mul, map_inv₀, norm_mul, norm_inv, n1]; simpa using h
end

theorem le_one_of_mem {x : ℂ} (h : x ∈ Qb) : ∀ᶠ π in PlaceFilter, AbsAtPlaceLe π 1 x := by
  have a1 : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)
  obtain ⟨d, d0, hd⟩ := a1.exists_integral_multiple
  refine Filter.eventually_comap.2 ((eventually_gt_atTop d.natAbs).mono ?_)
  rintro _ hp π rfl
  refine ⟨⟨x, h⟩, rfl, ?_⟩
  have i1 : IsIntegral ℤ (d • (⟨x, h⟩ : Qb)) :=
    (isIntegral_algHom_iff (Qb.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 hd
  have i2 : IsIntegral ℤ (π.ι (d • (⟨x, h⟩ : Qb))) := i1.map π.ι.toIntAlgHom
  have n1 : ‖π.ι (d • (⟨x, h⟩ : Qb))‖ ≤ 1 := by
    let v := (NormedField.valuation (K := PadicAlgCl π.p))
    have : IsIntegral v.integer (π.ι (d • (⟨x, h⟩ : Qb))) := i2.tower_top
    exact (Valuation.integer.integers v).mem_of_integral this
  have n2 : ‖(d : PadicAlgCl π.p)‖ = 1 := by
    rw [← map_intCast (algebraMap ℚ_[π.p] (PadicAlgCl π.p)), norm_algebraMap']
    refine le_antisymm (Padic.norm_int_le_one d) (not_lt.1 fun k => ?_)
    have := Nat.le_of_dvd (Int.natAbs_pos.2 d0)
      (Int.natCast_dvd.1 ((Padic.norm_intCast_lt_one_iff).1 k))
    omega
  rwa [zsmul_eq_mul, map_mul, map_intCast, norm_mul, n2, one_mul] at n1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Pl → E → ℝ → Prop}

def EventuallyAtPlaces (A P : Pl → E → ℝ → Prop) : Prop := ∀ᶠ π in PlaceFilter, ∀ Q r, 0 ≤ r → r < 1 → A π Q r → P π Q r

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem ev_all {κ : Type} [Finite κ] {P : κ → Pl → E → ℝ → Prop} (h : ∀ k, EventuallyAtPlaces A (P k)) :
    EventuallyAtPlaces A fun π Q r => ∀ k, P k π Q r :=
  (eventually_all.2 h).mono fun _ h Q r a b c k => h k Q r a b c

structure Lip (A : Pl → E → ℝ → Prop) (f : E → ℂ) : Prop where
  alg : f 0 ∈ Qb
  dif : DifferentiableAt ℂ f 0
  ev : EventuallyAtPlaces A fun π Q r => AbsAtPlaceLe π r (f Q - f 0)

variable {κ : Type} [Fintype κ] {τ : κ → E → ℂ} {f h : E → ℂ} {M N : κ → ℂ}

structure JetM (A : Pl → E → ℝ → Prop) (τ : κ → E → ℂ) (f : E → ℂ) (M : κ → ℂ) : Prop where
  alg : f 0 ∈ Qb
  co : ∀ k, M k ∈ Qb
  der : HasFDerivAt f (∑ k, M k • fderiv ℂ (τ k) 0) 0
  ev : EventuallyAtPlaces A fun π Q r => AbsAtPlaceLe π (r * r) (f Q - f 0 - ∑ k, M k * (τ k Q - τ k 0))

theorem JetM.lip (hτ : ∀ k, Lip A (τ k)) (j : JetM A τ f M) : Lip A f := by
  refine ⟨j.alg, j.der.differentiableAt, ?_⟩
  filter_upwards [j.ev, ev_all fun k => (hτ k).ev,
    eventually_all.2 fun k => le_one_of_mem (j.co k)] with π a b c Q r r0 r1 q
  exact (((a Q r r0 r1 q).mono (by nlinarith)).add
    (AbsAtPlaceLe.sum Finset.univ r0 fun k _ => (c k).mul1 (b Q r r0 r1 q k))).congr (by ring)

theorem JetM.const {c : ℂ} (hc : c ∈ Qb) : JetM A τ (fun _ => c) 0 :=
  ⟨hc, fun _ => zero_mem _, by simpa using hasFDerivAt_const c (0 : E),
    .of_forall fun π Q r r0 _ _ => by simpa using AbsAtPlaceLe.zero (mul_nonneg r0 r0)⟩

theorem JetM.var [DecidableEq κ] (hτ : ∀ k, Lip A (τ k)) (k) : JetM A τ (τ k) (Pi.single k 1) :=
  ⟨(hτ k).alg, fun l => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _],
    by simpa [Pi.single_apply, ite_smul] using (hτ k).dif.hasFDerivAt,
    .of_forall fun π Q r r0 _ _ => by simpa [Pi.single_apply] using AbsAtPlaceLe.zero (mul_nonneg r0 r0)⟩

theorem JetM.add (j : JetM A τ f M) (i : JetM A τ h N) : JetM A τ (fun z => f z + h z) (M + N) := by
  refine ⟨add_mem j.alg i.alg, fun k => add_mem (j.co k) (i.co k), ?_, ?_⟩
  · simpa [add_smul, Finset.sum_add_distrib] using j.der.fun_add i.der
  · filter_upwards [j.ev, i.ev] with π a b Q r r0 r1 q
    refine ((a Q r r0 r1 q).add (b Q r r0 r1 q)).congr ?_
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem JetM.mul (hτ : ∀ k, Lip A (τ k)) (j : JetM A τ f M) (i : JetM A τ h N) :
    JetM A τ (fun z => f z * h z) (f 0 • N + h 0 • M) := by
  refine ⟨mul_mem j.alg i.alg, fun k => add_mem (mul_mem j.alg (i.co k)) (mul_mem i.alg (j.co k)),
    ?_, ?_⟩
  · simpa [add_smul, Finset.sum_add_distrib, mul_smul, Finset.smul_sum] using j.der.fun_mul i.der
  · filter_upwards [j.ev, i.ev, (j.lip hτ).ev, (i.lip hτ).ev, le_one_of_mem j.alg,
      le_one_of_mem i.alg] with π a b c d e e' Q r r0 r1 q
    refine (((e'.mul1 (a Q r r0 r1 q)).add (e.mul1 (b Q r r0 r1 q))).add
      ((c Q r r0 r1 q).mul (d Q r r0 r1 q))).congr ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    ring

theorem Lip.ne (j : Lip A f) (h0 : f 0 ≠ 0) : EventuallyAtPlaces A fun π Q _ => f Q ≠ 0 ∧ AbsAtPlaceLe π 1 (f Q)⁻¹ := by
  filter_upwards [j.ev, le_one_of_mem (inv_mem j.alg)] with π a b Q r r0 r1 q
  exact AbsAtPlaceLe.inv h0 b (a Q r r0 r1 q) r1

theorem JetM.inv (hτ : ∀ k, Lip A (τ k)) (j : JetM A τ f M) (h0 : f 0 ≠ 0) :
    JetM A τ (fun z => (f z)⁻¹) (-(f 0 ^ 2)⁻¹ • M) := by
  have c : -(f 0 ^ 2)⁻¹ ∈ Qb := neg_mem (inv_mem (pow_mem j.alg 2))
  refine ⟨inv_mem j.alg, fun k => mul_mem c (j.co k), ?_, ?_⟩
  · have := (hasDerivAt_inv h0).comp_hasFDerivAt (0 : E) j.der
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    exact this
  · filter_upwards [j.ev, (j.lip hτ).ev, (j.lip hτ).ne h0, le_one_of_mem c]
      with π a b d e Q r r0 r1 q
    have := (d Q r r0 r1 q).1
    refine (e.mul1 ((a Q r r0 r1 q).sub
      (((b Q r r0 r1 q).mul (b Q r r0 r1 q)).mul2 (d Q r r0 r1 q).2))).congr ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    field_simp
    ring

theorem JetM.congr (j : JetM A τ f M) (e : h =ᶠ[𝓝 0] f) (e' : EventuallyAtPlaces A fun _ Q _ => h Q = f Q) :
    JetM A τ h M := by
  have e0 : h 0 = f 0 := e.eq_of_nhds
  refine ⟨e0 ▸ j.alg, j.co, j.der.congr_of_eventuallyEq e, ?_⟩
  filter_upwards [j.ev, e'] with π a b Q r r0 r1 q
  rw [e0, b Q r r0 r1 q]
  exact a Q r r0 r1 q

open MvPolynomial in
theorem JetM.poly [DecidableEq κ] (hτ : ∀ k, Lip A (τ k)) (P : MvPolynomial κ Qb) :
    JetM A τ (fun z => aeval (fun s => τ s z) P) fun k => aeval (fun s => τ s 0) (pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, pderiv_C, map_zero]; exact JetM.const c.2
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have := hp.mul hτ (JetM.var hτ i)
    simp only [map_mul, aeval_X]
    convert this using 1
    ext k
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, Pi.add_apply,
      Pi.smul_apply, Pi.single_apply]
    by_cases e : i = k
    · simp [e]
    · simp [e, Ne.symm e]

theorem JetM.solve {x : Option κ → E → ℂ} (hx : ∀ k, Lip A (x k)) {M : Option κ → ℂ}
    (j : JetM A x (fun _ => 0) M) (h0 : M none ≠ 0) :
    JetM A (fun k => x (some k)) (x none) fun k => -(M none)⁻¹ * M (some k) := by
  have c : -(M none)⁻¹ ∈ Qb := neg_mem (inv_mem (j.co _))
  refine ⟨(hx _).alg, fun k => mul_mem c (j.co _), ?_, ?_⟩
  · have := j.der.unique (hasFDerivAt_const (0 : ℂ) (0 : E))
    rw [Fintype.sum_option, add_eq_zero_iff_neg_eq] at this
    have e : ∑ k, (-(M none)⁻¹ * M (some k)) • fderiv ℂ (x (some k)) 0 = fderiv ℂ (x none) 0 :=
      calc _ = -(M none)⁻¹ • ∑ k, M (some k) • fderiv ℂ (x (some k)) 0 := by
            simp only [mul_smul, Finset.smul_sum]
        _ = _ := by rw [← this, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h0, one_smul]
    exact e ▸ (hx none).dif.hasFDerivAt
  · filter_upwards [j.ev, le_one_of_mem c] with π a e Q r r0 r1 q
    refine (e.mul1 (a Q r r0 r1 q)).congr ?_
    simp only [Fintype.sum_option, mul_assoc, ← Finset.mul_sum]
    field_simp
    ring

def Jet (A : Pl → E → ℝ → Prop) (τ : κ → E → ℂ) (f : E → ℂ) : Prop := ∃ M, JetM A τ f M

theorem Jet.lip (hτ : ∀ k, Lip A (τ k)) (j : Jet A τ f) : Lip A f := j.choose_spec.lip hτ
theorem Jet.const {c : ℂ} (hc : c ∈ Qb) : Jet A τ fun _ => c := ⟨_, .const hc⟩
theorem Jet.var (hτ : ∀ k, Lip A (τ k)) (k) : Jet A τ (τ k) := by
  classical exact ⟨_, .var hτ k⟩
theorem Jet.mul (hτ : ∀ k, Lip A (τ k)) (j : Jet A τ f) (i : Jet A τ h) :
    Jet A τ fun z => f z * h z := ⟨_, j.choose_spec.mul hτ i.choose_spec⟩
theorem Jet.inv (hτ : ∀ k, Lip A (τ k)) (j : Jet A τ f) (h0 : f 0 ≠ 0) :
    Jet A τ fun z => (f z)⁻¹ := ⟨_, j.choose_spec.inv hτ h0⟩
theorem Jet.congr (j : Jet A τ f) (e : h =ᶠ[𝓝 0] f) (e' : EventuallyAtPlaces A fun _ Q _ => h Q = f Q) :
    Jet A τ h := j.imp fun _ j => j.congr e e'
theorem Jet.sum {I : Type} (t : Finset I) {f : I → E → ℂ} (j : ∀ i, Jet A τ (f i)) :
    Jet A τ fun z => ∑ i ∈ t, f i z := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Jet.const (A := A) (τ := τ) (zero_mem _)
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨_, (j a).choose_spec.add ih.choose_spec⟩

theorem Jet.flat (j : Jet A τ f) (hi : LinearIndependent ℂ fun k => fderiv ℂ (τ k) 0)
    (h0 : HasFDerivAt f (0 : E →L[ℂ] ℂ) 0) : EventuallyAtPlaces A fun π Q r => AbsAtPlaceLe π (r * r) (f Q - f 0) := by
  obtain ⟨M, j⟩ := j
  have := Fintype.linearIndependent_iff.1 hi M (j.der.unique h0)
  simpa [this] using j.ev

end MumfordTateTateForms

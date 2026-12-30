import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open IntermediateField ProPGrothendieck.CurveTowers.F Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {y : F}

def abvValuationSubring {F : Type} [Field F] (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) : ValuationSubring F where
  carrier := {a | v a ≤ 1}
  mul_mem' := fun {a b} ha hb => by show v (a * b) ≤ 1; rw [map_mul]; exact mul_le_one₀ ha (v.nonneg _) hb
  one_mem' := by simp
  add_mem' := fun ha hb => (hv _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun ha => by simpa using ha
  mem_or_inv_mem' := fun a => (le_total (v a) 1).imp id fun h => by show v a⁻¹ ≤ 1; rw [map_inv₀]; exact inv_le_one_of_one_le₀ h

variable (p) in
def unitBallValuationSubring₂ : ValuationSubring (Qb p) := abvValuationSubring (NormedField.toAbsoluteValue (Qb p)) (PadicAlgCl.isNonarchimedean p)

theorem mem_unitBallValuationSubring_iff {c : Qb p} : c ∈ unitBallValuationSubring₂ p ↔ ‖c‖ ≤ 1 := Iff.rfl
theorem norm_coe_unitBall_le_one (c : unitBallValuationSubring₂ p) : ‖c.1‖ ≤ 1 := c.2

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem {F : Type} [Field F] (U : ValuationSubring F) (a : F) : U.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ U := by
  rw [← U.valuation_le_one_iff, map_inv₀]
  by_cases h : a = 0
  · simp [h]
  have : 0 < U.valuation a := by simpa [pos_iff_ne_zero] using h
  simp [h, inv_le_one₀ this]

theorem abvValuationSubring_valuation_lt_one_iff {F : Type} [Field F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) (a : F) : (abvValuationSubring v hv).valuation a < 1 ↔ v a < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem]
  by_cases h : a = 0
  · simp [h]
  show _ ∨ ¬ v a⁻¹ ≤ 1 ↔ _
  simp [h, inv_le_one₀ (v.pos h)]

variable (p) in
abbrev integralPolynomialRing (y : F) : Subring F := Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}))

theorem algebraMap_mem_integralPolynomialRing (c : unitBallValuationSubring₂ p) : algebraMap (unitBallValuationSubring₂ p) F c ∈ integralPolynomialRing p y := Subring.subset_closure (.inr ⟨c, c.2, rfl⟩)
theorem self_mem_integralPolynomialRing : y ∈ integralPolynomialRing p y := Subring.subset_closure (.inl rfl)

theorem mem_integralPolynomialRing_iff {a : F} : a ∈ integralPolynomialRing p y ↔ ∃ P : (unitBallValuationSubring₂ p)[X], aeval y P = a := by
  constructor
  · intro h
    have : integralPolynomialRing p y ≤ (aeval (R := unitBallValuationSubring₂ p) y).range.toSubring := Subring.closure_le.2 (by
      rintro _ (rfl | ⟨c, hc, rfl⟩)
      exacts [⟨X, aeval_X _⟩, ⟨C ⟨c, hc⟩, aeval_C _ _⟩])
    exact this h
  · rintro ⟨P, rfl⟩
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (algebraMap_mem_integralPolynomialRing _) (pow_mem self_mem_integralPolynomialRing _)

theorem mem_of_mem_integralPolynomialRing {S : Type} [SetLike S F] [SubringClass S F] (U : S) (hO : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ U) (hy : y ∈ U) {a : F} (ha : a ∈ integralPolynomialRing p y) : a ∈ U := by
  obtain ⟨P, rfl⟩ := mem_integralPolynomialRing_iff.1 ha
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hO _ (P.coeff i).2) (pow_mem hy _)

theorem isIntegral_of_subring_le {R S : Subring F} (h : R ≤ S) {a : F} (ha : IsIntegral R a) : IsIntegral S a :=
  ha.map_of_comp_eq (Subring.inclusion h) (RingHom.id F) rfl

theorem mem_valuationSubring_of_isIntegral_integralPolynomialRing (U : ValuationSubring F) (hO : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ U) (hy : y ∈ U) {a : F} (ha : IsIntegral (integralPolynomialRing p y) a) : a ∈ U := by
  have : IsIntegral U a := isIntegral_of_subring_le (S := U.toSubring) (fun _ => mem_of_mem_integralPolynomialRing U hO hy) ha
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact b.2

variable (L y) in
def dsB : Subalgebra (unitBallValuationSubring₂ p) F where
  carrier := ModelChart L y
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, ha.2.mul hb.2⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, ha.2.add hb.2⟩
  algebraMap_mem' := fun c => ⟨L.algebraMap_mem c.1, isIntegral_algebraMap (x := (⟨_, algebraMap_mem_integralPolynomialRing c⟩ : integralPolynomialRing p y))⟩

theorem mem_dsB_iff_mem_Ch {a : F} : a ∈ dsB L y ↔ a ∈ ModelChart L y := Iff.rfl

theorem mem_dsB_of_mem_integralPolynomialRing (hy : y ∈ L) {a : F} (ha : a ∈ integralPolynomialRing p y) : a ∈ dsB L y :=
  ⟨mem_of_mem_integralPolynomialRing L (fun c _ => L.algebraMap_mem c) hy ha, isIntegral_algebraMap (x := (⟨_, ha⟩ : integralPolynomialRing p y))⟩

theorem exists_monic_eq_prod_X_sub_C_unitBall (Q : (unitBallValuationSubring₂ p)[X]) (hQ : Q.Monic) : ∃ l : List (unitBallValuationSubring₂ p), Q = (l.map fun c => X - C c).prod := by
  induction hn : Q.natDegree generalizing Q with
  | zero => exact ⟨[], by simpa using hQ.natDegree_eq_zero.1 hn⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_aeval_eq_zero (Qb p) Q (by rw [degree_eq_natDegree hQ.ne_zero, hn]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨c, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral (unitBallValuationSubring₂ p) c from ⟨Q, hQ, hc⟩)
    rw [aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective (unitBallValuationSubring₂ p) (Qb p)), coe_aeval_eq_eval] at hc
    obtain ⟨R, rfl⟩ := dvd_iff_isRoot.2 hc
    have hR := (monic_X_sub_C c).of_mul_monic_left hQ
    rw [(monic_X_sub_C c).natDegree_mul hR, natDegree_X_sub_C] at hn
    obtain ⟨l, hl⟩ := ih R hR (by omega)
    exact ⟨c :: l, by rw [List.map_cons, List.prod_cons, ← hl]⟩

theorem aeval_list_prod_X_sub_C (l : List (unitBallValuationSubring₂ p)) (b : F) : aeval b (l.map fun c => X - C c).prod = (l.map fun c => b - algebraMap _ F c).prod := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih]

theorem exists_mem_ideal_eq_prod_sub_algebraMap (S : Subalgebra (unitBallValuationSubring₂ p) F) (I : Ideal S) (hy : y ∈ S) (g : (unitBallValuationSubring₂ p)[X]) (hg : g.Monic) (hI : aeval (⟨y, hy⟩ : S) g ∈ I) (b : S) (hb : IsIntegral (integralPolynomialRing p y) b.1) :
    ∃ (l : List (unitBallValuationSubring₂ p)) (z : S), z ∈ I ∧ z.1 = (l.map fun c => b.1 - algebraMap _ F c).prod := by
  let π := Ideal.Quotient.mkₐ (unitBallValuationSubring₂ p) I
  have hle : integralPolynomialRing p y ≤ S.toSubring := fun _ => mem_of_mem_integralPolynomialRing S (fun c hc => S.algebraMap_mem ⟨c, hc⟩) hy
  let ι : integralPolynomialRing p y →+* S := Subring.inclusion hle
  have h1 : IsIntegral (unitBallValuationSubring₂ p) (π ⟨y, hy⟩) := ⟨g, hg, by
    rw [← aeval_def, aeval_algHom_apply]; exact Ideal.Quotient.eq_zero_iff_mem.2 hI⟩
  let ρ : integralPolynomialRing p y →+* integralClosure (unitBallValuationSubring₂ p) (S ⧸ I) := (π.toRingHom.comp ι).codRestrict _ fun a => by
    obtain ⟨P, hP⟩ := mem_integralPolynomialRing_iff.1 a.2
    have : ι a = aeval (⟨y, hy⟩ : S) P := Subtype.ext (hP.symm.trans (aeval_algHom_apply S.val (⟨y, hy⟩ : S) P :))
    show π (ι a) ∈ _
    rw [this, ← aeval_algHom_apply]
    exact adjoin_le_integralClosure h1 (aeval_mem_adjoin_singleton _ _)
  obtain ⟨P, hP, e⟩ := hb
  have e1 : P.eval₂ ι b = 0 := Subtype.ext (by
    have := hom_eval₂ P ι S.val.toRingHom b
    exact this.trans e)
  have h2 : IsIntegral (integralClosure (unitBallValuationSubring₂ p) (S ⧸ I)) (π b) := ⟨P.map ρ, hP.map _, by
    rw [eval₂_map]
    have := hom_eval₂ P ι π.toRingHom b
    rw [e1, map_zero] at this
    exact this.symm⟩
  obtain ⟨Q, hQ, e2⟩ : IsIntegral (unitBallValuationSubring₂ p) (π b) := isIntegral_trans _ h2
  obtain ⟨l, rfl⟩ := exists_monic_eq_prod_X_sub_C_unitBall Q hQ
  rw [← aeval_def, aeval_algHom_apply] at e2
  exact ⟨l, _, Ideal.Quotient.eq_zero_iff_mem.1 e2, (aeval_algHom_apply S.val b _).symm.trans (aeval_list_prod_X_sub_C l _)⟩

theorem exists_valuation_sub_lt_one_of_isIntegral (U : ValuationSubring F) (hO : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ U) (γ : unitBallValuationSubring₂ p) (hγ : U.valuation (y - algebraMap _ F γ) < 1) {b : F} (hb : IsIntegral (integralPolynomialRing p y) b) :
    ∃ c : unitBallValuationSubring₂ p, U.valuation (b - algebraMap _ F c) < 1 := by
  have hy : y ∈ U := sub_add_cancel y (algebraMap _ F γ) ▸ add_mem ((U.valuation_le_one_iff _).1 hγ.le) (hO _ γ.2)
  have hb' := mem_valuationSubring_of_isIntegral_integralPolynomialRing U hO hy hb
  let S : Subalgebra (unitBallValuationSubring₂ p) F := { U.toSubring with algebraMap_mem' := fun c => hO _ c.2 }
  let I : Ideal S :=
    { carrier := {a | U.valuation a.1 < 1}
      add_mem' := fun ha hb => U.valuation.map_add_lt ha hb
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        show U.valuation (c.1 * x.1) < 1
        rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((U.valuation_le_one_iff _).2 c.2) zero_le hx }
  obtain ⟨l, z, hz, e⟩ := exists_mem_ideal_eq_prod_sub_algebraMap S I hy (X - C γ) (monic_X_sub_C γ) (by rw [map_sub, aeval_X, aeval_C]; exact hγ) ⟨b, hb'⟩ hb
  by_contra! h
  have : ∀ l : List (unitBallValuationSubring₂ p), 1 ≤ U.valuation (l.map fun c => b - algebraMap _ F c).prod := fun l => by
    induction l with
    | nil => simp
    | cons c l ih => rw [List.map_cons, List.prod_cons, map_mul]; exact one_le_mul (h c) ih
  exact (this l).not_gt (e ▸ hz)

theorem valuationSubring_le_of_le_of_isAlgebraic {K : Type} [Field K] [Algebra K F] [Algebra.IsAlgebraic K F] {U U' : ValuationSubring F} (h : U ≤ U') (h' : ∀ r : K, algebraMap K F r ∈ U' → algebraMap K F r ∈ U) : U' ≤ U := by
  intro a ha
  by_contra n
  have a0 : a ≠ 0 := fun e => n (e ▸ zero_mem U)
  have t1 : U.valuation a⁻¹ < 1 := (valuation_lt_one_iff_eq_zero_or_inv_notMem U _).2 (.inr (by rwa [inv_inv]))
  have tU := (U.valuation_le_one_iff _).1 t1.le
  have le : ∀ z, U'.valuation z < 1 → U.valuation z < 1 := fun z hz => (valuation_lt_one_iff_eq_zero_or_inv_notMem U z).2 (((valuation_lt_one_iff_eq_zero_or_inv_notMem U' z).1 hz).imp id (mt (h ·)))
  have key : ∀ (m : ℕ) (r : ℕ → K), (∀ j, algebraMap K F (r j) ∈ U') → U'.valuation (∑ j ∈ Finset.range m, algebraMap K F (r j) * a⁻¹ ^ j) < 1 →
      ∀ j < m, U'.valuation (algebraMap K F (r j)) < 1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro r hr hs
      have e : ∑ j ∈ Finset.range (m + 1), algebraMap K F (r j) * a⁻¹ ^ j = (∑ j ∈ Finset.range m, algebraMap K F (r (j + 1)) * a⁻¹ ^ j) * a⁻¹ + algebraMap K F (r 0) := by
        rw [Finset.sum_range_succ', Finset.sum_mul]; simp [pow_succ, mul_assoc]
      rw [e] at hs
      generalize hz : ∑ j ∈ Finset.range m, algebraMap K F (r (j + 1)) * a⁻¹ ^ j = z at hs
      have zU : z ∈ U := hz ▸ sum_mem fun j _ => mul_mem (h' _ (hr _)) (pow_mem tU _)
      have h0 : U.valuation (algebraMap K F (r 0)) < 1 := by
        have := U.valuation.map_sub_lt (le _ hs) (show U.valuation (z * a⁻¹) < 1 by
          rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((U.valuation_le_one_iff _).2 zU) zero_le t1)
        rwa [add_sub_cancel_left] at this
      have h1 : U'.valuation (algebraMap K F (r 0)) < 1 := (valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).2 (((valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).1 h0).imp id (mt fun o => by
        rw [← map_inv₀] at o ⊢; exact h' _ o))
      have h2 : U'.valuation z < 1 := by
        have := U'.valuation.map_sub_lt hs h1
        rw [add_sub_cancel_right] at this
        rw [← inv_mul_cancel_right₀ a0 z, map_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_left zero_le this ((U'.valuation_le_one_iff _).2 ha)
      rintro (_ | j) hj
      exacts [h1, ih (fun j => r (j + 1)) (fun j => hr _) (hz ▸ h2) j (by omega)]
  obtain ⟨P, P0, hP⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) a⁻¹
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image P.support (fun j => U'.valuation (algebraMap K F (P.coeff j))) (support_nonempty.2 P0)
  have c0 := mem_support_iff.1 hi
  have := key (P.natDegree + 1) (fun j => P.coeff j / P.coeff i) (fun j => by
    rw [← U'.valuation_le_one_iff, map_div₀, map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le
    by_cases hj : j ∈ P.support
    · exact hm j hj
    · simp [notMem_support_iff.1 hj]) (by
    rw [aeval_eq_sum_range] at hP
    simp only [map_div₀, div_mul_eq_mul_div, ← Finset.sum_div, ← Algebra.smul_def, hP]; simp) i (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi))
  simp [div_self c0] at this

variable (v D L y) in
structure dsC : Prop where
  hv : IsNonarchimedean v
  hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖
  sm : IsSmoothWithCoordinate v D L y
  sat : ∀ a ∈ ModelChart L y, ∀ c : Qb p, v (c • a) ≤ 1 → c • a ∈ ModelChart L y
  fin : ∀ h : (Qb p)⟮y⟯ ≤ L, FiniteDimensional (Qb p)⟮y⟯ (extendScalars h)
  alg : Algebra.IsAlgebraic (Qb p)⟮y⟯ F

theorem abv_eq_one_of_abv_sub_one_lt_one (hv : IsNonarchimedean v) {u : F} (h : v (u - 1) < 1) : v u = 1 := by
  refine le_antisymm (by simpa using (hv (u - 1) 1).trans (max_le h.le (by simp))) (not_lt.1 fun o => ?_)
  simpa using (s0_sub hv u (u - 1)).trans_lt (max_lt o h)

section
variable (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (hr : ResidueNotPthPower v L y)
include hv hc hr
theorem abv_sub_algebraMap_eq_one (c : Qb p) (h : ‖c‖ ≤ 1) : v (y - algebraMap _ F c) = 1 := by
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  refine le_antisymm ((s0_sub hv _ _).trans (max_le hr.2.1 (by rwa [hc]))) ?_
  rw [map_pow]; exact hr.2.2 _ (L.algebraMap_mem d)

theorem abv_aeval_eq_one_of_monic (g : (unitBallValuationSubring₂ p)[X]) (hg : g.Monic) : v (aeval y g) = 1 := by
  obtain ⟨l, rfl⟩ := exists_monic_eq_prod_X_sub_C_unitBall g hg
  rw [aeval_list_prod_X_sub_C]
  clear hg
  induction l with
  | nil => simp
  | cons c l ih => rw [List.map_cons, List.prod_cons, map_mul, ih, mul_one]; exact abv_sub_algebraMap_eq_one hv hc hr c.1 c.2

theorem exists_aeval_eq_smul_monic_mul_principalUnit (P : (Qb p)[X]) (h : P ≠ 0) : ∃ c : Qb p, c ≠ 0 ∧ ∃ g : (unitBallValuationSubring₂ p)[X], g.Monic ∧ ∃ u ∈ integralPolynomialRing p y, v (u - 1) < 1 ∧ aeval y P = c • (aeval y g * u) := by
  induction hn : P.natDegree generalizing P with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero hn] at h ⊢
    exact ⟨P.coeff 0, fun e => h (by rw [e, map_zero]), 1, monic_one, 1, one_mem _, by simp, by simp [Algebra.smul_def]⟩
  | succ n ih =>
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_root P (by rw [degree_eq_natDegree h, hn]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨R, rfl⟩ := dvd_iff_isRoot.2 hγ
    have hR := right_ne_zero_of_mul h
    rw [natDegree_mul (X_sub_C_ne_zero γ) hR, natDegree_X_sub_C] at hn
    obtain ⟨c, c0, g, hg, u, hu, u1, e⟩ := ih R hR (by omega)
    rw [map_mul, e, map_sub, aeval_X, aeval_C]
    rcases le_or_gt ‖γ‖ 1 with h1 | h1
    · refine ⟨c, c0, (X - C ⟨γ, h1⟩) * g, (monic_X_sub_C _).mul hg, u, hu, u1, ?_⟩
      rw [map_mul, map_sub, aeval_X, aeval_C, mul_smul_comm, mul_assoc]; rfl
    · have γ0 : γ ≠ 0 := fun e => by rw [e, norm_zero] at h1; linarith
      have h2 : ‖γ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1
      refine ⟨-γ * c, by simp [γ0, c0], g, hg, u * (1 - algebraMap _ F γ⁻¹ * y), mul_mem hu (sub_mem (one_mem _) (mul_mem (algebraMap_mem_integralPolynomialRing ⟨_, h2.le⟩) self_mem_integralPolynomialRing)), ?_, ?_⟩
      · rw [show u * (1 - algebraMap _ F γ⁻¹ * y) - 1 = (u - 1) - algebraMap _ F γ⁻¹ * y * u by ring]
        refine (s0_sub hv _ _).trans_lt (max_lt u1 ?_)
        rw [map_mul, map_mul, abv_eq_one_of_abv_sub_one_lt_one hv u1, mul_one, hc]
        exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h2 hr.2.1
      · have : algebraMap _ F γ ≠ 0 := by simpa using γ0
        simp only [Algebra.smul_def, map_mul, map_neg, map_inv₀]
        field_simp
        ring

theorem transcendental_chart_coordinate : Transcendental (Qb p) y := by
  rintro ⟨P, h, e⟩
  obtain ⟨c, c0, g, hg, u, -, u1, e'⟩ := exists_aeval_eq_smul_monic_mul_principalUnit hv hc hr P h
  have := congrArg v (e.symm.trans e')
  rw [Algebra.smul_def, map_mul, map_mul, hc, abv_aeval_eq_one_of_monic hv hc hr g hg, abv_eq_one_of_abv_sub_one_lt_one hv u1] at this
  simp [c0, eq_comm] at this

theorem aeval_mem_integralPolynomialRing_of_abv_le_one (P : (Qb p)[X]) (h : v (aeval y P) ≤ 1) : aeval y P ∈ integralPolynomialRing p y := by
  by_cases P0 : P = 0
  · rw [P0, map_zero]; exact zero_mem _
  obtain ⟨c, c0, g, hg, u, hu, u1, e⟩ := exists_aeval_eq_smul_monic_mul_principalUnit hv hc hr P P0
  rw [e, Algebra.smul_def] at h ⊢
  rw [map_mul, map_mul, hc, abv_aeval_eq_one_of_monic hv hc hr g hg, abv_eq_one_of_abv_sub_one_lt_one hv u1, mul_one, mul_one] at h
  exact mul_mem (algebraMap_mem_integralPolynomialRing ⟨c, h⟩) (mul_mem (mem_integralPolynomialRing_iff.2 ⟨g, rfl⟩) hu)

theorem norm_coeff_le_one_of_abv_aeval_le_one (P : (Qb p)[X]) (h : v (aeval y P) ≤ 1) (i : ℕ) : ‖P.coeff i‖ ≤ 1 := by
  obtain ⟨Q, hQ⟩ := mem_integralPolynomialRing_iff.1 (aeval_mem_integralPolynomialRing_of_abv_le_one hv hc hr P h)
  rw [← aeval_map_algebraMap (Qb p)] at hQ
  rw [← transcendental_iff_injective.1 (transcendental_chart_coordinate hv hc hr) hQ, coeff_map]
  exact (Q.coeff i).2
end
end ProPGrothendieck.CurveTowers.G

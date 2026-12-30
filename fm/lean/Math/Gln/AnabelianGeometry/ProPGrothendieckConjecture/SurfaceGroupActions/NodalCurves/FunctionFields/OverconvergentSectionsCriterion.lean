import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem functionField_nonempty_place {k : Type} [Field k] (M : CoordinatisedFunctionField k) : Nonempty M.FunctionFieldPlace := by
  let φ : Polynomial k →+* M.F := (algebraMap (RatFunc k) M.F).comp (algebraMap _ _)
  have hφ : Function.Injective φ :=
    (algebraMap (RatFunc k) M.F).injective.comp (IsFractionRing.injective (Polynomial k) (RatFunc k))
  let t : φ.range := ⟨φ Polynomial.X, _, rfl⟩
  have ht : Ideal.span {t} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
    rintro ⟨⟨_, p, rfl⟩, h⟩
    have h1 : φ (Polynomial.X * p) = φ 1 := by
      rw [map_mul, map_one]; exact congrArg Subtype.val h
    exact Polynomial.not_isUnit_X (isUnit_iff_exists_inv.2 ⟨p, hφ h1⟩)
  obtain ⟨V, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring _ ht
  refine ⟨⟨V, fun c => h1 ⟨Polynomial.C c, ?_⟩, ?_⟩⟩
  · show algebraMap (RatFunc k) M.F (algebraMap _ _ (Polynomial.C c)) = _
    rw [RatFunc.algebraMap_C, algebraMap_ratFunc_C_eq_const₂]
  · rintro rfl
    have h3 : (φ Polynomial.X)⁻¹⁻¹ ∈ (⊤ : ValuationSubring M.F).nonunits := by
      rw [inv_inv]; exact h2 ⟨t, Ideal.subset_span rfl, rfl⟩
    rcases (ValuationSubring.inv_mem_nonunits_iff _).1 h3 with h | h
    · exact Polynomial.X_ne_zero (hφ (by rw [map_zero]; exact inv_eq_zero.1 h))
    · exact h (ValuationSubring.mem_top _)

theorem ultrafilter_exists_eventually_of_forall_tendsto {I : Type} (𝒰 : Ultrafilter I) (ν : I → ℕ) (hν : Tendsto ν 𝒰 atTop) (P : ℕ → I → Prop)
    (h : ∀ m : I → ℕ, Tendsto m 𝒰 atTop → ∀ᶠ i in 𝒰, P (m i) i) : ∃ n, ∀ᶠ i in 𝒰, P n i := by
  by_contra hn
  have hn' : ∀ n, ∀ᶠ i in 𝒰, ¬ P n i := fun n => Ultrafilter.eventually_not.2 fun hh => hn ⟨n, hh⟩
  have key : ∀ N, ∀ᶠ i in 𝒰, N ≤ Nat.findGreatest (fun n => ¬ P n i) (ν i) ∧ ¬ P (Nat.findGreatest (fun n => ¬ P n i) (ν i)) i := fun N => by
    filter_upwards [hn' N, hν.eventually (eventually_ge_atTop N)] with i h1 h2
    exact ⟨Nat.le_findGreatest h2 h1, Nat.findGreatest_spec (P := fun n => ¬ P n i) h2 h1⟩
  obtain ⟨i, h1, h2⟩ := ((h _ (tendsto_atTop.2 fun N => (key N).mono fun _ h => h.1)).and (key 0)).exists
  exact h2.2 h1

theorem ultrafilter_eventually_forall_of_forall_section {I : Type} (𝒰 : Ultrafilter I) {A : I → Type} (hA : ∀ i, Nonempty (A i)) (p : ∀ i, A i → Prop)
    (h : ∀ a : ∀ i, A i, ∀ᶠ i in 𝒰, p i (a i)) : ∀ᶠ i in 𝒰, ∀ a, p i a := by
  have : ∀ i, ∃ a : A i, p i a → ∀ b, p i b := fun i => by
    by_cases hh : ∀ b, p i b
    · exact ⟨(hA i).some, fun _ => hh⟩
    · obtain ⟨b, hb⟩ := not_forall.1 hh
      exact ⟨b, fun h => (hb h).elim⟩
  choose a ha using this
  exact (h a).mono ha

section
variable {I C K : Type} [NormedField C] [Field K] {𝒰 : Ultrafilter I} {κ : (I → C) →+* K} {O : ValuationSubring K}

theorem uk_map_eq_iff_eventually_eq (hk : UltraproductFieldCondition 𝒰 κ) (a b : I → C) : κ a = κ b ↔ ∀ᶠ i in 𝒰, a i = b i := by
  rw [← sub_eq_zero, ← map_sub, hk.2]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem uk_map_inv (hk : UltraproductFieldCondition 𝒰 κ) (a : I → C) : κ a⁻¹ = (κ a)⁻¹ := by
  by_cases h : κ a = 0
  · rw [h, inv_zero, hk.2]
    exact ((hk.2 a).1 h).mono fun i hi => by simp [hi]
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← map_one κ, uk_map_eq_iff_eventually_eq hk]
    exact (Ultrafilter.eventually_not.2 fun hh => h ((hk.2 a).2 hh)).mono fun i hi => by simp [hi]

theorem uk_map_div (hk : UltraproductFieldCondition 𝒰 κ) (a b : I → C) : κ (a / b) = κ a / κ b := by
  rw [div_eq_mul_inv, map_mul, uk_map_inv hk, div_eq_mul_inv]

theorem sm_map_iff_eventually_norm_lt (hk : UltraproductFieldCondition 𝒰 κ) (hO : ∀ a, κ a ∈ O ↔ Fn 𝒰 a) (a : I → C) :
    sm O (κ a) ↔ ∀ δ > (0 : ℝ), ∀ᶠ i in 𝒰, ‖a i‖ < δ := by
  have e : sm O (κ a) ↔ κ a = 0 ∨ κ a⁻¹ ∉ O := by
    rw [uk_map_inv hk, ← inv_eq_zero, ← ValuationSubring.inv_mem_nonunits_iff, inv_inv]; rfl
  rw [e, hO, hk.2]
  constructor
  · rintro (h | h) δ hδ
    · exact h.mono fun i hi => by simpa [hi] using hδ
    · by_contra hh
      refine h ⟨δ⁻¹, (Ultrafilter.eventually_not.2 hh).mono fun i hi => ?_⟩
      rw [Pi.inv_apply, norm_inv]
      exact inv_anti₀ hδ (not_lt.1 hi)
  · intro h
    by_contra hh
    obtain ⟨h1, h2⟩ := not_or.1 hh
    obtain ⟨M, hM⟩ := not_not.1 h2
    obtain ⟨i, ⟨a1, a2⟩, a3⟩ := (((Ultrafilter.eventually_not.2 h1).and hM).and (h (|M| + 1)⁻¹ (by positivity))).exists
    rw [Pi.inv_apply, norm_inv] at a2
    have := (lt_inv_comm₀ (norm_pos_iff.2 a1) (by positivity)).1 a3
    linarith [le_abs_self M]

variable {X : I → NodalCurve C} {B : I → Finset C} {Y : NodalCurve K} {B' : Finset K} {f : Y.Fn → ∀ i, (X i).Fn} {q : Y.Pt → ∀ i, (X i).Pt}

theorem ul_eventually_forall_point (hu : IsUltraproductCurve 𝒰 κ X B Y B' f q) (p : ∀ i, (X i).Pt → Prop) (h : ∀ Q, ∀ᶠ i in 𝒰, p i (q Q i)) :
    ∀ᶠ i in 𝒰, ∀ z, p i z := by
  rcases isEmpty_or_nonempty Y.V with hY | ⟨⟨v⟩⟩
  · filter_upwards [hu.hom Y.x Y.x 0] with i hi z
    have e : Y.x + Y.x = Y.x := funext fun v => isEmptyElim v
    have h1 := hi.1
    rw [e, hi.2.2.2] at h1
    have h2 : (X i).x z.1 = 0 := by
      have := congrFun h1 z.1
      simpa using this
    exact (coordinate_x_ne_zero h2).elim
  · refine ultrafilter_eventually_forall_of_forall_section 𝒰 (fun i => ⟨q ⟨v, (functionField_nonempty_place _).some⟩ i⟩) p fun a => ?_
    obtain ⟨Q, hQ, -⟩ := hu.sq a
    filter_upwards [h Q, hQ] with i h1 h2
    exact h2 ▸ h1

theorem ul_eventually_forall_point_pair (hu : IsUltraproductCurve 𝒰 κ X B Y B' f q) (p : ∀ i, (X i).Pt → (X i).Pt → Prop) (h : ∀ Q R, ∀ᶠ i in 𝒰, p i (q Q i) (q R i)) :
    ∀ᶠ i in 𝒰, ∀ z w, p i z w :=
  ul_eventually_forall_point hu _ fun Q => ul_eventually_forall_point hu _ fun R => h Q R

theorem ul_eventually_point_eq_iff (hu : IsUltraproductCurve 𝒰 κ X B Y B' f q) (P Q : Y.Pt) : (∀ᶠ i in 𝒰, q P i = q Q i) ↔ P = Q :=
  ⟨fun h => (hu.sq (q Q)).unique h (Eventually.of_forall fun _ => rfl), fun h => Eventually.of_forall fun _ => by rw [h]⟩

theorem ultralimit_eval_coord (hk : UltraproductFieldCondition 𝒰 κ) (hu : IsUltraproductCurve 𝒰 κ X B Y B' f q) (P : Y.Pt) :
    κ (fun i => NodalCurve.ev (X i).x (q P i)) = NodalCurve.ev Y.x P := by
  rw [← (hu.od Y.x P).1, uk_map_eq_iff_eventually_eq hk]
  exact (hu.hom 0 0 0).mono fun i hi => by rw [hi.2.2.2]

theorem ul_eventually_x_mem_iff (hu : IsUltraproductCurve 𝒰 κ X B Y B' f q) (P : Y.Pt) :
    ∀ᶠ i in 𝒰, ((X i).x (q P i).1 ∈ (q P i).2.1 ↔ Y.x P.1 ∈ P.2.1) := by
  filter_upwards [(hu.od Y.x P).2, hu.hom 0 0 0] with i h1 h2
  rw [← h1.1, h2.2.2.2]

theorem ul_exists_eventually_nt_norm_le (hk : UltraproductFieldCondition 𝒰 κ) (hO : ∀ a, κ a ∈ O ↔ Fn 𝒰 a) {ν : I → ℕ} (hν : Tendsto ν 𝒰 atTop) (hu : IsUltraproductCurve 𝒰 κ X B Y B' f q)
    (g : Y.Fn) (hg : NodalCurve.NodalFunctionCondition B' (· ∈ O) g) : ∃ η : ℝ, ∀ᶠ i in 𝒰, NodalCurve.NodalFunctionCondition (B i) (‖·‖ ≤ η) (f g i) := by
  obtain ⟨n, hn⟩ := ultrafilter_exists_eventually_of_forall_tendsto 𝒰 ν hν (fun n i => NodalCurve.NodalFunctionCondition (B i) (‖·‖ ≤ (n : ℝ)) (f g i)) fun m hm => by
    refine ul_eventually_forall_point hu _ fun Q => Ultrafilter.eventually_imp.2 fun h => ?_
    have h1 : CoordinatisedFunctionField.LiesOutside Q.2 B' := by
      constructor
      · obtain ⟨i, a1, a2⟩ := (h.and (ul_eventually_x_mem_iff hu Q)).exists
        exact a2.1 a1.1
      · intro hh
        have hh' : NodalCurve.ev Y.x Q ∈ B' := hh
        rw [← ultralimit_eval_coord hk hu, hu.bb] at hh'
        obtain ⟨i, a1, a2⟩ := (h.and hh').exists
        exact a1.2 a2
    obtain ⟨b, hb, hb'⟩ := hg Q h1
    obtain ⟨b, rfl⟩ := hk.1 b
    rw [← ultralimit_eval_coord hk hu, ← (hu.od g Q).1, ← map_sub, ← map_mul] at hb'
    obtain ⟨M, hM⟩ := (hO _).1 hb'
    filter_upwards [hM, (hu.bb b).1 hb, (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hm).eventually (eventually_ge_atTop M)] with i a1 a2 a3
    exact ⟨b i, a2, le_trans a1 a3⟩
  exact ⟨n, hn⟩
end

section
variable {k : Type} [Field k] {X : NodalCurve k} (D m : k → Prop) (B : Finset k) (P : X.Pt) (ρ : k) (u : X.Fn)

def memDiscSheet (z : X.Pt) : Prop := z.1 = P.1 ∧ X.x z.1 ∈ z.2.1 ∧ D ((NodalCurve.ev X.x z - NodalCurve.ev X.x P) / ρ) ∧ m (NodalCurve.ev u z - 1)

theorem mem_image_u_iff_memDiscSheet (z : X.Pt) : z ∈ Sigma.mk P.1 '' CoordinatisedFunctionField.U P.2 D m ρ (u P.1) ↔ memDiscSheet D m P ρ u z := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨rfl, hQ⟩
  · obtain ⟨v, P⟩ := P
    obtain ⟨w, Q⟩ := z
    rintro ⟨rfl : w = v, h⟩
    exact ⟨Q, h, rfl⟩

def isDiscSheet : Prop := ρ ≠ 0 ∧ memDiscSheet D m P ρ u P ∧ (∀ a, D ((a - NodalCurve.ev X.x P) / ρ) → a ∉ B ∧ ∃ z, memDiscSheet D m P ρ u z ∧ NodalCurve.ev X.x z = a) ∧
  (∀ z w, memDiscSheet D m P ρ u z → memDiscSheet D m P ρ u w → NodalCurve.ev X.x z = NodalCurve.ev X.x w → z = w) ∧
  ∀ z : X.Pt, z.1 = P.1 → X.x z.1 ∈ z.2.1 → D ((NodalCurve.ev X.x z - NodalCurve.ev X.x P) / ρ) → u z.1 ∈ z.2.1 ∧ (m (NodalCurve.ev u z) ∨ m (NodalCurve.ev u z - 1))

theorem sh_iff_isDiscSheet : CoordinatisedFunctionField.IsSheetFunction P.2 D m B ρ (u P.1) ↔ isDiscSheet D m B P ρ u := by
  obtain ⟨v, P⟩ := P
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ⟨rfl, h2⟩, fun a ha => ?_, ?_, ?_⟩
    · obtain ⟨a1, ⟨Q, a2, -⟩, -⟩ := h3 a ha
      exact ⟨a1, ⟨v, Q⟩, ⟨rfl, a2.1⟩, a2.2⟩
    · rintro ⟨w, Q⟩ ⟨w', Q'⟩ ⟨rfl : w = v, a1⟩ ⟨rfl : w' = w, a2⟩ a3
      exact congrArg (Sigma.mk _) ((h3 _ a2.2.1).2.1.unique ⟨a1, a3⟩ ⟨a2, rfl⟩)
    · rintro ⟨w, Q⟩ (rfl : w = v) a1 a2
      exact (h3 _ a2).2.2 Q ((xp_eq_some_iff_mem_and_ev_eq _ _).2 ⟨a1, rfl⟩)
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2.2, fun a ha => ?_⟩
    obtain ⟨a1, ⟨w, Q⟩, ⟨rfl : w = v, a2⟩, a3⟩ := h3 a ha
    refine ⟨a1, ⟨Q, ⟨a2, a3⟩, fun R hR => ?_⟩, fun R hR => ?_⟩
    · exact sigma_mk_injective (β := fun v => (X.C v).FunctionFieldPlace) (h4 ⟨w, R⟩ ⟨w, Q⟩ ⟨rfl, hR.1⟩ ⟨rfl, a2⟩ (hR.2.trans a3.symm))
    · obtain ⟨b1, b2⟩ := (xp_eq_some_iff_mem_and_ev_eq _ _).1 hR
      refine h5 ⟨w, R⟩ rfl b1 ?_
      rw [← b2] at ha
      exact ha
end
end ProPGrothendieck.NodalCurveReduction

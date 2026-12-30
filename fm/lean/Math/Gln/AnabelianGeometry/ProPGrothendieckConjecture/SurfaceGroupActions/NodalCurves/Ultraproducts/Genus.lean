import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Ultraproducts.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem finsum_ordw_one_eq_two_mul_genus_sub_two {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (M : CoordinatisedFunctionField k) :
    ∑ᶠ P : M.FunctionFieldPlace, formOrder₂ P (1 : M.F) = 2 * (gen k M.F : ℤ) - 2 :=
  ((rr (k := k) (F := M.F) 0).2.2.2 1 one_ne_zero).2

section
variable {I C K : Type} [Field C] [CharZero C] [IsAlgClosed C] [Field K] [CharZero K] [IsAlgClosed K]
  {𝒰 : Ultrafilter I} {κ : (I → C) →+* K} {M : I → CoordinatisedFunctionField C} {L : CoordinatisedFunctionField K} {f : L.F → ∀ i, (M i).F}
  {q : L.FunctionFieldPlace → ∀ i, (M i).FunctionFieldPlace}

omit [CharZero C] [IsAlgClosed C] [CharZero K] [IsAlgClosed K] in
theorem ultraproductField_eq_of_eventually_eq (hk : UltraproductFieldCondition 𝒰 κ) {a b : I → C} (h : ∀ᶠ i in 𝒰, a i = b i) : κ a = κ b := by
  rw [← sub_eq_zero, ← map_sub, hk.2]
  filter_upwards [h] with i hi
  simp [hi]

omit [CharZero C] [IsAlgClosed C] [CharZero K] [IsAlgClosed K] in
theorem eventually_ultralimit_map_one (hU : IsBoundedDegreeUltraproduct 𝒰 κ M L f) : ∀ᶠ i in 𝒰, f 1 i = 1 := by
  filter_upwards [hU.cs 1] with i hi
  have e := hi.1
  simp only [map_one, Pi.one_apply] at e
  exact e

omit [CharZero C] [IsAlgClosed C] [CharZero K] [IsAlgClosed K] in
theorem boundedDegreeUltraproduct_eventually_zero (hU : IsBoundedDegreeUltraproduct 𝒰 κ M L f) : ∀ᶠ i in 𝒰, f 0 i = 0 := by
  filter_upwards [hU.hom 0 0] with i hi using hi.2.2.2 rfl

omit [CharZero C] [IsAlgClosed C] [CharZero K] [IsAlgClosed K] in
theorem boundedDegreeUltraproduct_eventually_neg (hU : IsBoundedDegreeUltraproduct 𝒰 κ M L f) (a : L.F) : ∀ᶠ i in 𝒰, f (-a) i = -f a i := by
  filter_upwards [hU.hom (-a) a, boundedDegreeUltraproduct_eventually_zero hU] with i h1 h2
  have e := h1.1
  rw [neg_add_cancel, h2] at e
  exact eq_neg_of_add_eq_zero_left e.symm

omit [CharZero C] [IsAlgClosed C] [CharZero K] [IsAlgClosed K] in
theorem ultraproduct_eventually_map_sub (hU : IsBoundedDegreeUltraproduct 𝒰 κ M L f) (a b : L.F) : ∀ᶠ i in 𝒰, f (a - b) i = f a i - f b i := by
  filter_upwards [hU.hom a (-b), boundedDegreeUltraproduct_eventually_neg hU b] with i h1 h2
  rw [sub_eq_add_neg, h1.1, h2, ← sub_eq_add_neg]

omit [CharZero C] [IsAlgClosed C] [CharZero K] [IsAlgClosed K] in
theorem ultraproduct_eventually_map_inv (hU : IsBoundedDegreeUltraproduct 𝒰 κ M L f) (a : L.F) : ∀ᶠ i in 𝒰, f a⁻¹ i = (f a i)⁻¹ := by
  by_cases ha : a = 0
  · subst ha
    filter_upwards [boundedDegreeUltraproduct_eventually_zero hU] with i hi
    simp [hi]
  · filter_upwards [hU.hom a⁻¹ a, hU.hom a a, eventually_ultralimit_map_one hU] with i h1 h2 h3
    have e : f a⁻¹ i * f a i = 1 := by rw [← h1.2.1, inv_mul_cancel₀ ha, h3]
    exact eq_inv_of_mul_eq_one_left e

omit [CharZero C] [IsAlgClosed C] [CharZero K] [IsAlgClosed K] in
theorem ultraproduct_eventually_map_div (hU : IsBoundedDegreeUltraproduct 𝒰 κ M L f) (a b : L.F) : ∀ᶠ i in 𝒰, f (a / b) i = f a i / f b i := by
  filter_upwards [hU.hom a b⁻¹, ultraproduct_eventually_map_inv hU b] with i h1 h2
  rw [div_eq_mul_inv, h1.2.1, h2, ← div_eq_mul_inv]

theorem ultraproduct_place_ev_eq (hk : UltraproductFieldCondition 𝒰 κ) (hU : IsBoundedDegreeUltraproduct 𝒰 κ M L f) (hb : IsUltraproductPlaces 𝒰 M L f q) (a : L.F) (P : L.FunctionFieldPlace) :
    κ (fun i => CoordinatisedFunctionField.ev (q P i) (f a i)) = CoordinatisedFunctionField.ev P a := by
  by_cases ha : a ∈ P.1
  · obtain ⟨c, hc⟩ := hk.1 (CoordinatisedFunctionField.ev P a)
    have hs := valuation_sub_ev_lt_one P ha
    rw [← hc] at hs ⊢
    apply ultraproductField_eq_of_eventually_eq hk
    filter_upwards [hb.od (a - L.κ (κ c)) P, ultraproduct_eventually_map_sub hU a (L.κ (κ c)), hU.cs c,
      hU.hom (a - L.κ (κ c)) 0] with i h1 h2 h3 h4
    apply ev_eq_of_valuation_sub_lt_one
    rw [val_lt_one_iff] at hs ⊢
    rw [← h3.1, ← h2]
    rcases hs with hs | hs
    · exact Or.inl (h4.2.2.2 hs)
    · exact Or.inr (h1 ▸ hs)
  · have hord : ord P a < 0 := by rw [mem_iff_ord] at ha; omega
    rw [place_ev_of_not_mem P ha, ← map_zero κ]
    apply ultraproductField_eq_of_eventually_eq hk
    filter_upwards [hb.od a P] with i hi
    exact place_ev_of_not_mem _ (by rw [mem_iff_ord, hi]; omega)

theorem eventually_ordw_eq_ordw_limit (hU : IsBoundedDegreeUltraproduct 𝒰 κ M L f) (hb : IsUltraproductPlaces 𝒰 M L f q)
    (hdx : ∀ a, ∀ᶠ i in 𝒰, f (dx K _ a) i = dx C _ (f a i)) (a : L.F) (P : L.FunctionFieldPlace) :
    ∀ᶠ i in 𝒰, formOrder₂ (q P i) (f a i) = formOrder₂ P a := by
  obtain ⟨t, -, ht⟩ := exists_ord_eq P 1
  have hu := isUnif_of_ord P ht
  filter_upwards [hb.od t P, hb.od (a / dx K L.F t) P, ultraproduct_eventually_map_div hU a (dx K L.F t), hdx t]
    with i h1 h2 h3 h4
  rw [ordw_eq_ord_div_dx_uniformizer (q P i) (isUnif_of_ord _ (h1.trans ht)), ordw_eq_ord_div_dx_uniformizer P hu, ← h2, h3, h4]

theorem ultraproduct_residue_eq (hk : UltraproductFieldCondition 𝒰 κ) (hU : IsBoundedDegreeUltraproduct 𝒰 κ M L f) (hb : IsUltraproductPlaces 𝒰 M L f q)
    (hdx : ∀ a, ∀ᶠ i in 𝒰, f (dx K _ a) i = dx C _ (f a i)) (a : L.F) (P : L.FunctionFieldPlace) (h : -1 ≤ formOrder₂ P a) :
    κ (fun i => placeResidue (q P i) (f a i)) = placeResidue P a := by
  obtain ⟨t, ht0, ht⟩ := exists_ord_eq P 1
  have hu := isUnif_of_ord P ht
  have hdt : dx K L.F t ≠ 0 := (ordw_dx_eq_ord_sub_one P (by rw [ht]; norm_num)).1
  obtain ⟨g, hgm, rfl⟩ : ∃ g ∈ P.1, a = g * (dx K L.F t / t) := by
    refine ⟨a * t / dx K L.F t, ?_, by field_simp⟩
    rw [mem_iff_ord]
    by_cases ha : a = 0
    · simp [ha, ord_zero]
    · have e := ordw_eq_ord_div_dx_uniformizer P hu a
      rw [ord_div P ha hdt] at e
      rw [ord_div P (mul_ne_zero ha ht0) hdt, ord_mul P ha ht0, ht]
      omega
  rw [res_mul_dlog_eq_ev_mul_ord P hgm ht0, ht, Int.cast_one, mul_one, ← ultraproduct_place_ev_eq hk hU hb g P]
  apply ultraproductField_eq_of_eventually_eq hk
  filter_upwards [hU.hom g (dx K L.F t / t), ultraproduct_eventually_map_div hU (dx K L.F t) t, hdx t, hb.od t P, hb.od g P,
    hU.hom t t] with i h1 h2 h3 h4 h5 h6
  have hti : f t i ≠ 0 := fun e => ht0 (h6.2.2.1 e)
  have hgi : f g i ∈ (q P i).1 := by rw [mem_iff_ord, h5]; exact (mem_iff_ord P g).1 hgm
  show placeResidue (q P i) (f (g * (dx K L.F t / t)) i) = CoordinatisedFunctionField.ev (q P i) (f g i)
  rw [h1.2.1, h2, h3, res_mul_dlog_eq_ev_mul_ord _ hgi hti, h4, ht, Int.cast_one, mul_one]

omit [CharZero C] [IsAlgClosed C] [CharZero K] [IsAlgClosed K] in
theorem ultraproduct_places_eventually_ne (hb : IsUltraproductPlaces 𝒰 M L f q) {P P' : L.FunctionFieldPlace} (h : P ≠ P') : ∀ᶠ i in 𝒰, q P i ≠ q P' i := by
  by_contra hn
  have e : ∀ᶠ i in 𝒰, q P i = q P' i := by
    filter_upwards [Ultrafilter.eventually_not.2 hn] with i hi using not_not.1 hi
  exact h ((hb.sq fun i => q P' i).unique e (Eventually.of_forall fun _ => rfl))

theorem ultraproduct_eventually_genus_eq (hU : IsBoundedDegreeUltraproduct 𝒰 κ M L f) (hb : IsUltraproductPlaces 𝒰 M L f q)
    (hdx : ∀ a, ∀ᶠ i in 𝒰, f (dx K _ a) i = dx C _ (f a i)) :
    ∀ᶠ i in 𝒰, gen C (M i).F = gen K L.F := by
  have hw : ∀ P : L.FunctionFieldPlace, ∀ᶠ i in 𝒰, formOrder₂ (q P i) (1 : (M i).F) = formOrder₂ P (1 : L.F) := fun P => by
    filter_upwards [eventually_ordw_eq_ordw_limit hU hb hdx 1 P, eventually_ultralimit_map_one hU] with i h1 h2
    rw [← h2]; exact h1
  set S := (finite_support_ordw (k := K) (1 : L.F)).toFinset with hS
  have hmem : ∀ P, P ∈ S ↔ formOrder₂ P (1 : L.F) ≠ 0 := fun P => by simp [hS]
  have hA : ∀ᶠ i in 𝒰, ∀ P ∈ S, formOrder₂ (q P i) (1 : (M i).F) = formOrder₂ P (1 : L.F) :=
    (eventually_all_finset S).2 fun P _ => hw P
  have hB : ∀ᶠ i in 𝒰, ∀ P ∈ S, ∀ P' ∈ S, q P i = q P' i → P = P' := by
    refine (eventually_all_finset S).2 fun P _ => (eventually_all_finset S).2 fun P' _ => ?_
    by_cases hPP : P = P'
    · exact Eventually.of_forall fun _ _ => hPP
    · filter_upwards [ultraproduct_places_eventually_ne hb hPP] with i hi e using absurd e hi
  have hC : ∀ᶠ i in 𝒰, ¬ ∃ Q : (M i).FunctionFieldPlace, formOrder₂ Q (1 : (M i).F) ≠ 0 ∧ ∀ P ∈ S, q P i ≠ Q := by
    by_contra hn
    have h' : ∀ᶠ i in 𝒰, ∃ Q : (M i).FunctionFieldPlace, formOrder₂ Q (1 : (M i).F) ≠ 0 ∧ ∀ P ∈ S, q P i ≠ Q := by
      filter_upwards [Ultrafilter.eventually_not.2 hn] with i hi using not_not.1 hi
    obtain ⟨P0⟩ := exists_place (k := K) (F := L.F)
    let Ps : ∀ i, (M i).FunctionFieldPlace := fun i =>
      if hh : ∃ Q : (M i).FunctionFieldPlace, formOrder₂ Q (1 : (M i).F) ≠ 0 ∧ ∀ P ∈ S, q P i ≠ Q then hh.choose else q P0 i
    obtain ⟨Q', hQ', -⟩ := hb.sq Ps
    have hF : ∀ᶠ _i : I in (𝒰 : Filter I), False := by
      filter_upwards [h', hQ', hw Q'] with i h1 h2 h3
      have e : Ps i = h1.choose := dif_pos h1
      have s := h1.choose_spec
      rw [← e, ← h2, h3] at s
      exact s.2 Q' ((hmem Q').2 s.1) rfl
    obtain ⟨_, hf⟩ := hF.exists
    exact hf
  filter_upwards [hA, hB, hC] with i hA hB hC
  have e1 : ∑ᶠ Q : (M i).FunctionFieldPlace, formOrder₂ Q (1 : (M i).F) = ∑ P ∈ S, formOrder₂ P (1 : L.F) := by
    rw [finsum_eq_sum_of_support_subset (s := S.image fun P => q P i)]
    · rw [Finset.sum_image (fun P hP P' hP' e => hB P hP P' hP' e)]
      exact Finset.sum_congr rfl hA
    · intro Q hQ
      by_contra hn
      exact hC ⟨Q, Function.mem_support.1 hQ, fun P hP e =>
        hn (Finset.mem_coe.2 (Finset.mem_image.2 ⟨P, hP, e⟩))⟩
  have e2 : ∑ᶠ P : L.FunctionFieldPlace, formOrder₂ P (1 : L.F) = ∑ P ∈ S, formOrder₂ P (1 : L.F) :=
    finsum_eq_sum_of_support_subset _ (by rw [hS, Set.Finite.coe_toFinset])
  have r1 := finsum_ordw_one_eq_two_mul_genus_sub_two (M i)
  have r2 := finsum_ordw_one_eq_two_mul_genus_sub_two L
  rw [e1] at r1
  rw [e2] at r2
  omega

end

theorem uld_of_nrm : FunctionAndNormValues₂ → ULd := by
  intro _ C _ _ _ K _ _ _ I 𝒰 κ hk M n L f hn hU q hb hdx
  refine ⟨fun a b => ?_, fun a => ?_, fun a m h => hU.sf a m h, hb.sq,
    fun a P => ⟨?_, ultraproduct_place_ev_eq hk hU hb a P, ultraproduct_residue_eq hk hU hb hdx a P⟩⟩
  · filter_upwards [hU.hom a b, hdx a] with i h1 h2
    exact ⟨h1.1, h1.2.1, h2, h1.2.2⟩
  · filter_upwards [hU.cs a, hb.dg, ultraproduct_eventually_genus_eq hU hb hdx] with i h1 h2 h3
    exact ⟨h1.1, h1.2.1, h2, h3⟩
  · filter_upwards [hb.od a P, eventually_ordw_eq_ordw_limit hU hb hdx a P] with i h1 h2
    exact ⟨h1, h2⟩

end ProPGrothendieck.NodalCurveReduction

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PlacesComparisonStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.RelativeAlgebraicClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.LinearIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem valuationSubring_valuation_lt_one_iff_inv_notMem {F : Type*} [Field F] (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ x ∈ A ∧ (x ≠ 0 → x⁻¹ ∉ A) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
    have h0 : 0 < A.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
    rw [inv_le_one₀ h0]
    simp only [ne_eq, hx, not_false_eq_true, forall_const, not_le]
    exact ⟨fun h => ⟨h.le, h⟩, fun h => h.2⟩

theorem eq_zero_of_valuation_algebraMap_lt_one {k F : Type*} [Field k] [Field F] [Algebra k F] (A : ValuationSubring F)
    (hA : ∀ c : k, algebraMap k F c ∈ A) {c : k} (h : A.valuation (algebraMap k F c) < 1) :
    c = 0 := by
  by_contra hc
  refine ((valuationSubring_valuation_lt_one_iff_inv_notMem A _).1 h).2 ((map_ne_zero _).2 hc) ?_
  rw [← map_inv₀]
  exact hA _

theorem valuation_lt_one_iff_of_mem_iff {F₁ F₂ Ω : Type*} [Field F₁] [Field F₂] [Field Ω] (f₁ : F₁ →+* Ω)
    (f₂ : F₂ →+* Ω) (A₁ : ValuationSubring F₁) (A₂ : ValuationSubring F₂)
    (h : ∀ x₂ x₁, f₁ x₁ = f₂ x₂ → (x₁ ∈ A₁ ↔ x₂ ∈ A₂)) {x₁ : F₁} {x₂ : F₂}
    (hx : f₁ x₁ = f₂ x₂) : A₁.valuation x₁ < 1 ↔ A₂.valuation x₂ < 1 := by
  rw [valuationSubring_valuation_lt_one_iff_inv_notMem, valuationSubring_valuation_lt_one_iff_inv_notMem, h x₂ x₁ hx, h x₂⁻¹ x₁⁻¹ (by rw [map_inv₀, map_inv₀, hx])]
  have : x₁ ≠ 0 ↔ x₂ ≠ 0 := by rw [← map_ne_zero f₁, hx, map_ne_zero]
  rw [this]

theorem valuation_mul_lt_one_of_mem₆ {F : Type*} [Field F] (A : ValuationSubring F) {x y : F} (hx : x ∈ A)
    (hy : A.valuation y < 1) : A.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((A.valuation_le_one_iff x).2 hx)) hy

theorem valuationSubring_adjoin_place_aux {k Ω G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω]
    [Algebra k Ω] (ka : IntermediateField k Ω) {n : ℕ} (w θ : Fin n → Ω) (a : Fin n)
    (hw : ∀ j, w j ≠ 0) (hrel : ∑ j, θ j * w j = 0) (th : Fin n → ka)
    (hth : ∀ l, l ≠ a → (th l : Ω) = θ l)
    (hind : ∀ cc : Fin n → k, ∑ l, algebraMap k Ω (cc l) * θ l = 0 → cc = 0)
    [Field G] [Algebra k G] [Algebra (RatFunc k) G] [FiniteDimensional (RatFunc k) G]
    [IsScalarTower k (RatFunc k) G] (ι : G →ₐ[k] Ω)
    (hι : Set.range ι = (IntermediateField.adjoin k (Set.range w) : Set Ω))
    (V' : ValuationSubring (IntermediateField.adjoin ka (Set.range w)))
    (hV'k : ∀ c : ka, algebraMap ka (IntermediateField.adjoin ka (Set.range w)) c ∈ V')
    (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G)
    (hVV' : ∀ (g : G) (z : IntermediateField.adjoin ka (Set.range w)), (z : Ω) = ι g →
      (z ∈ V' ↔ g ∈ V.1))
    (xE : IntermediateField.adjoin ka (Set.range w)) (hxE : (xE : Ω) = θ a)
    (q : Fin n → k) (hqa : q a ≠ 0) :
    V'.valuation (xE - algebraMap ka _ (-(∑ l ∈ Finset.univ.erase a, th l * algebraMap k ka (q l)) /
        algebraMap k ka (q a))) < 1 ↔ placeLiesOver w G ι q a V := by
  classical
  have hwE : ∀ j, w j ∈ IntermediateField.adjoin ka (Set.range w) :=
    fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  obtain ⟨ve, hve⟩ : ∃ f : Fin n → IntermediateField.adjoin ka (Set.range w),
      ∀ j, (f j : Ω) = w j := ⟨fun j => ⟨w j, hwE j⟩, fun j => rfl⟩
  have hve0 : ∀ j, ve j ≠ 0 := fun j h => hw j (by rw [← hve j, h]; rfl)
  obtain ⟨cE, hcE⟩ : ∃ f : k →+* IntermediateField.adjoin ka (Set.range w),
      f = (algebraMap ka _).comp (algebraMap k ka) := ⟨_, rfl⟩
  have hcEv : ∀ c, (cE c : Ω) = algebraMap k Ω c := fun c => by rw [hcE]; rfl
  have hcEm : ∀ c, cE c ∈ V' := fun c => by rw [hcE]; exact hV'k _
  have hcE0 : ∀ c, V'.valuation (cE c) < 1 → c = 0 := fun c h => by
    rw [hcE, RingHom.comp_apply] at h
    exact (algebraMap k ka).injective ((eq_zero_of_valuation_algebraMap_lt_one V' hV'k h).trans (map_zero _).symm)
  have hcE1 : ∀ c, c ≠ 0 → V'.valuation (cE c) = 1 := fun c hc =>
    le_antisymm ((V'.valuation_le_one_iff _).2 (hcEm c)) (not_lt.1 fun h => hc (hcE0 c h))
  have hpre : ∀ i j, ∃ g : G, ι g = w i / w j := fun i j => by
    have : w i / w j ∈ (IntermediateField.adjoin k (Set.range w) : Set Ω) :=
      div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
        (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
    rw [← hι] at this
    exact this
  have htr : ∀ (g : G) (z : IntermediateField.adjoin ka (Set.range w)), (z : Ω) = ι g →
      (V'.valuation z < 1 ↔ V.1.valuation g < 1) := fun g z hz =>
    valuation_lt_one_iff_of_mem_iff (IntermediateField.val _).toRingHom ι.toRingHom V' V.1
      (fun x₂ x₁ h => hVV' x₂ x₁ h) hz
  obtain ⟨thE, hthE⟩ : ∃ f : Fin n → IntermediateField.adjoin ka (Set.range w),
      f = fun l => algebraMap ka _ (th l) := ⟨_, rfl⟩
  have hthEm : ∀ l, thE l ∈ V' := fun l => by rw [hthE]; exact hV'k _
  have hthEv : ∀ l, l ≠ a → (thE l : Ω) = θ l := fun l hl => by rw [hthE]; exact hth l hl
  have hrelE : xE * ve a + ∑ l ∈ Finset.univ.erase a, thE l * ve l = 0 := by
    apply Subtype.ext
    have e : ∑ l ∈ Finset.univ.erase a, (thE l : Ω) * (ve l : Ω) =
        ∑ l ∈ Finset.univ.erase a, θ l * w l :=
      Finset.sum_congr rfl fun l hl => by rw [hthEv l (Finset.ne_of_mem_erase hl), hve l]
    push_cast
    rw [e, hxE, hve, Finset.add_sum_erase _ (fun j => θ j * w j) (Finset.mem_univ a)]
    exact hrel
  set tq : ka := -(∑ l ∈ Finset.univ.erase a, th l * algebraMap k ka (q l)) /
    algebraMap k ka (q a) with htq
  have hT : algebraMap ka _ tq * cE (q a) + ∑ l ∈ Finset.univ.erase a, thE l * cE (q l) = 0 := by
    have h1 : tq * algebraMap k ka (q a) =
        -(∑ l ∈ Finset.univ.erase a, th l * algebraMap k ka (q l)) := by
      rw [htq]; exact div_mul_cancel₀ _ ((map_ne_zero _).2 hqa)
    have h2 : tq * algebraMap k ka (q a) +
        ∑ l ∈ Finset.univ.erase a, th l * algebraMap k ka (q l) = 0 := by
      rw [h1, neg_add_cancel]
    have h3 := congrArg (algebraMap ka (IntermediateField.adjoin ka (Set.range w))) h2
    rw [map_add, map_mul, map_sum, map_zero] at h3
    simp only [map_mul] at h3
    rw [hcE, hthE]
    simp only [RingHom.comp_apply]
    exact h3
  have hindE : ∀ cc : Fin n → k, cc a = 0 →
      ∑ l ∈ Finset.univ.erase a, thE l * cE (cc l) = 0 → cc = 0 := by
    intro cc hca h
    apply hind
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hca, map_zero, zero_mul, zero_add]
    have h' := congrArg Subtype.val h
    push_cast at h'
    refine (Finset.sum_congr rfl fun l hl => ?_).trans h'
    rw [hthEv l (Finset.ne_of_mem_erase hl), hcEv, mul_comm]
  constructor
  · intro hlo
    obtain ⟨a', -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun j => V'.valuation (ve j)) ⟨a, Finset.mem_univ a⟩
    have hva' : V'.valuation (ve a') ≠ 0 := (Valuation.ne_zero_iff _).2 (hve0 a')
    have hr : ∀ j, ve j / ve a' ∈ V' := fun j => by
      rw [← V'.valuation_le_one_iff, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 hva')).2 (hmax j (Finset.mem_univ j))
    have hq' : ∀ j, ∃ c : k, V'.valuation (ve j / ve a' - cE c) < 1 := by
      intro j
      obtain ⟨g, hg⟩ := hpre j a'
      have hgz : ((ve j / ve a' : IntermediateField.adjoin ka (Set.range w)) : Ω) = ι g := by
        push_cast; rw [hve, hve, hg]
      have hgV : g ∈ V.1 := (hVV' g _ hgz).1 (hr j)
      obtain ⟨c, hc⟩ := AbsoluteGrothendieck.ResiduesAndForms.C.Res.exists_value_thm V hgV
      refine ⟨c, (htr (g - algebraMap k G c) (ve j / ve a' - cE c) ?_).2 hc⟩
      rw [map_sub, AlgHom.commutes, hg]
      push_cast [hve, hcEv]
      rfl
    choose q' hq' using hq'
    have hrelE' : xE * (ve a / ve a') + ∑ l ∈ Finset.univ.erase a, thE l * (ve l / ve a') = 0 := by
      have : (xE * ve a + ∑ l ∈ Finset.univ.erase a, thE l * ve l) / ve a' = 0 := by
        rw [hrelE, zero_div]
      rw [add_div, Finset.sum_div] at this
      rw [← this]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun l _ => by ring
    have hC0 : ∑ l ∈ Finset.univ.erase a, thE l * cE (q' l) + algebraMap ka _ tq * cE (q' a) = 0 := by
      have hCid : ∑ l ∈ Finset.univ.erase a, thE l * cE (q' l) + algebraMap ka _ tq * cE (q' a) =
          -(∑ l ∈ Finset.univ.erase a, thE l * (ve l / ve a' - cE (q' l)) +
            algebraMap ka _ tq * (ve a / ve a' - cE (q' a)) +
            (xE - algebraMap ka _ tq) * (ve a / ve a')) := by
        have e : ∑ l ∈ Finset.univ.erase a, thE l * (ve l / ve a' - cE (q' l)) =
            ∑ l ∈ Finset.univ.erase a, thE l * (ve l / ve a') -
              ∑ l ∈ Finset.univ.erase a, thE l * cE (q' l) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [e]
        linear_combination hrelE'
      have hCv : V'.valuation (∑ l ∈ Finset.univ.erase a, thE l * cE (q' l) +
          algebraMap ka _ tq * cE (q' a)) < 1 := by
        rw [hCid, Valuation.map_neg]
        refine V'.valuation.map_add_lt (V'.valuation.map_add_lt ?_ ?_) ?_
        · exact V'.valuation.map_sum_lt one_ne_zero fun l _ => valuation_mul_lt_one_of_mem₆ V' (hthEm l) (hq' l)
        · exact valuation_mul_lt_one_of_mem₆ V' (hV'k _) (hq' a)
        · rw [mul_comm]; exact valuation_mul_lt_one_of_mem₆ V' (hr a) hlo
      have hCk : ∑ l ∈ Finset.univ.erase a, thE l * cE (q' l) + algebraMap ka _ tq * cE (q' a) =
          algebraMap ka _ (∑ l ∈ Finset.univ.erase a, th l * algebraMap k ka (q' l) +
            tq * algebraMap k ka (q' a)) := by
        rw [hcE, hthE]
        simp only [RingHom.comp_apply, map_add, map_sum, map_mul]
      rw [hCk] at hCv ⊢
      rw [eq_zero_of_valuation_algebraMap_lt_one V' hV'k hCv, map_zero]
    have hqa' : cE (q a) ≠ 0 := (map_ne_zero _).2 hqa
    have hprop : ∀ l, q' l = q' a * q l / q a := by
      have hcc := hindE (fun l => q' l - q' a * q l / q a)
        (by show q' a - q' a * q a / q a = 0; rw [mul_div_assoc, div_self hqa, mul_one, sub_self]) (by
          have e1 : ∑ l ∈ Finset.univ.erase a, thE l * cE (q' l - q' a * q l / q a) =
              ∑ l ∈ Finset.univ.erase a, thE l * cE (q' l) -
                cE (q' a) / cE (q a) * ∑ l ∈ Finset.univ.erase a, thE l * cE (q l) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun l _ => by rw [map_sub, map_div₀, map_mul]; ring
          rw [e1]
          have r2 : ∑ l ∈ Finset.univ.erase a, thE l * cE (q l) = -(algebraMap ka _ tq * cE (q a)) := by
            linear_combination hT
          rw [r2]
          have h4 : cE (q' a) / cE (q a) * cE (q a) = cE (q' a) := div_mul_cancel₀ _ hqa'
          linear_combination hC0 + algebraMap ka _ tq * h4)
      intro l
      have := congrFun hcc l
      simp only [Pi.zero_apply] at this
      exact sub_eq_zero.1 this
    have hqa'1 : q' a' = 1 := by
      have h := hq' a'
      rw [div_self (hve0 a'), ← map_one cE, ← map_sub] at h
      exact (sub_eq_zero.1 (hcE0 _ h)).symm
    have hq'a : q' a ≠ 0 := fun h0 => by
      have := hprop a'
      rw [hqa'1, h0, zero_mul, zero_div] at this
      exact one_ne_zero this
    intro j g hg
    have hgz : ((ve j / ve a : IntermediateField.adjoin ka (Set.range w)) : Ω) = ι g := by
      push_cast; rw [hve, hve, hg]
    have ha0 := hve0 a
    have ha'0 := hve0 a'
    have hs1 : V'.valuation (ve a / ve a') = 1 := by
      have : ve a / ve a' = cE (q' a) + (ve a / ve a' - cE (q' a)) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hcE1 _ hq'a]; exact hq' a),
        hcE1 _ hq'a]
    have hz : ve j / ve a = (ve j / ve a') / (ve a / ve a') := by field_simp
    have hid : ve j / ve a - cE (q j / q a) = ((ve j / ve a' - cE (q' j)) -
        cE (q j / q a) * (ve a / ve a' - cE (q' a))) / (ve a / ve a') := by
      have h5 : cE (q' j) = cE (q j / q a) * cE (q' a) := by
        rw [← map_mul, hprop j]; congr 1; ring
      rw [h5, hz]
      field_simp
      ring
    refine ⟨(hVV' g _ hgz).1 ?_, (htr _ (ve j / ve a - cE (q j / q a)) ?_).1 ?_⟩
    · rw [hz, ← V'.valuation_le_one_iff, map_div₀, hs1, div_one, V'.valuation_le_one_iff]
      exact hr j
    · rw [map_sub, AlgHom.commutes, hg]
      push_cast [hve, hcEv]
      rfl
    · rw [hid, map_div₀, hs1, div_one]
      exact V'.valuation.map_sub_lt (hq' j) (valuation_mul_lt_one_of_mem₆ V' (hcEm _) (hq' a))
  · intro hov
    have hm : ∀ l, V'.valuation (ve l / ve a - cE (q l / q a)) < 1 := by
      intro l
      obtain ⟨g, hg⟩ := hpre l a
      refine (htr _ _ ?_).2 (hov l g hg).2
      rw [map_sub, AlgHom.commutes, hg]
      push_cast [hve, hcEv]
      rfl
    have hid : xE - algebraMap ka _ tq = -∑ l ∈ Finset.univ.erase a,
        thE l * (ve l / ve a - cE (q l / q a)) := by
      have ha0 := hve0 a
      have e1 : ∑ l ∈ Finset.univ.erase a, thE l * (ve l / ve a - cE (q l / q a)) =
          (∑ l ∈ Finset.univ.erase a, thE l * ve l) / ve a -
            (∑ l ∈ Finset.univ.erase a, thE l * cE (q l)) / cE (q a) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by rw [map_div₀]; ring
      have r1 : ∑ l ∈ Finset.univ.erase a, thE l * ve l = -(xE * ve a) := by
        linear_combination hrelE
      have r2 : ∑ l ∈ Finset.univ.erase a, thE l * cE (q l) = -(algebraMap ka _ tq * cE (q a)) := by
        linear_combination hT
      have hqa' : cE (q a) ≠ 0 := (map_ne_zero _).2 hqa
      rw [e1, r1, r2]
      field_simp
      ring
    rw [hid, Valuation.map_neg]
    exact V'.valuation.map_sum_lt one_ne_zero fun l _ => valuation_mul_lt_one_of_mem₆ V' (hthEm l) (hm l)

theorem placeLiesOverIncidenceIff_holds : placeLiesOverIncidenceIff := by
  intro K _ _ _ _ d HH _ _ Ω _ _ _ k _ _ _ _ hk hkΩ a v hv hrel b G _ _ _ _ _ ι hι _ _ _ hX q hqa
    V' V hVV'
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hθ : ∑ j, algebraMap HH Ω (extensionVar K d HH j) * algebraMap HH Ω (v j) = 0 := by
    have := congrArg (algebraMap HH Ω) hrel
    simpa only [map_sum, map_mul, map_zero] using this
  have hcore := valuationSubring_adjoin_place_aux (omitVarAlgClosure K d HH Ω k a) (fun j => algebraMap HH Ω (v j))
    (fun j => algebraMap HH Ω (extensionVar K d HH j)) a (fun j => (map_ne_zero _).2 (hv j)) hθ
    (varInOmitVarAlgClosure K d HH Ω k a)
    (fun l hl => by show _ = algebraMap HH Ω (extensionVar K d HH l); rw [varInOmitVarAlgClosure, dif_pos (var_mem_omitVarAlgClosure K d HH Ω k a l hl)])
    (fun cc hcc => t5_lin Ω k hk hkΩ cc hcc) ι hι.1 V'.1 V'.2.1 V hVV'
    (algebraMap (RatFunc (omitVarAlgClosure K d HH Ω k a)) _ RatFunc.X) hX q hqa
  refine Iff.trans ?_ hcore
  unfold AbsoluteGrothendieck.ResiduesAndForms.C.Res.LiesOver
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_sub, ← RatFunc.algebraMap_eq_C,
    ← IsScalarTower.algebraMap_apply]
  rfl

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

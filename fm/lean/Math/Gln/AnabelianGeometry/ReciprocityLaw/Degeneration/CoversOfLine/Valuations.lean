import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Pointwise Polynomial

variable {Γ Ω : Type} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]

section
variable {V R : ValuationSubring Ω} {a b : Ω} (g : Γ)

theorem valuation_le_iff_div_mem (hb : b ≠ 0) : V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using hb)]

theorem smul_valuation_le :
    (g • V).valuation (g • a) ≤ (g • V).valuation (g • b) ↔ V.valuation a ≤ V.valuation b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [smul_eq_zero_iff_eq]
  · rw [valuation_le_iff_div_mem hb, valuation_le_iff_div_mem ((smul_ne_zero_iff_ne g).2 hb),
      ← smul_div₀', ValuationSubring.smul_mem_pointwise_smul_iff]

theorem smul_valuation_lt :
    (g • V).valuation (g • a) < (g • V).valuation (g • b) ↔ V.valuation a < V.valuation b := by
  simp only [← not_le, smul_valuation_le]

theorem smul_valuation_lt_one : (g • V).valuation (g • a) < 1 ↔ V.valuation a < 1 := by
  simpa using smul_valuation_lt g (V := V) (a := a) (b := 1)

theorem smul_valuation_eq_one : (g • V).valuation (g • a) = 1 ↔ V.valuation a = 1 := by
  simp only [eq_iff_le_not_lt, smul_valuation_lt_one, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.smul_mem_pointwise_smul_iff]

theorem valuation_le_of_le (h : V ≤ R) (hab : V.valuation a ≤ V.valuation b) :
    R.valuation a ≤ R.valuation b := V.monotone_mapOfLE R h hab

theorem valuation_lt_of_le (h : V ≤ R) (hab : R.valuation a < R.valuation b) :
    V.valuation a < V.valuation b := lt_of_not_ge fun k => hab.not_ge (valuation_le_of_le h k)

theorem valuation_lt_one_of_le (h : V ≤ R) (ha : R.valuation a < 1) : V.valuation a < 1 := by
  simpa using valuation_lt_of_le h (a := a) (b := 1) (by simpa using ha)

theorem valuation_eq_one_of_sub_one (h : V.valuation (a - 1) < 1) : V.valuation a = 1 := by
  simpa using V.valuation.map_one_add_of_lt h

theorem exists_valuationSubring {A : Type} [CommRing A] (f : A →+* Ω) (𝔭 : Ideal A) [𝔭.IsPrime]
    (hf : ∀ a, f a = 0 → a ∈ 𝔭) :
    ∃ V : ValuationSubring Ω, ∀ a, f a ∈ V ∧ (V.valuation (f a) < 1 ↔ a ∈ 𝔭) := by
  have hu (y : 𝔭.primeCompl) : IsUnit (f y) := Ne.isUnit fun h => y.2 (hf _ h)
  obtain ⟨V, hV, hl⟩ :=
    IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime 𝔭) hu)
  refine ⟨V, fun a => ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime 𝔭) hu a]
  refine ⟨hV _, (V.valuation_lt_one_iff ⟨_, hV _⟩).symm.trans ?_⟩
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔭) 𝔭 a]
  exact not_congr ⟨hl.1 _, fun h => h.map (RingHom.codRestrict _ V.toSubring hV)⟩

def composite (R : ValuationSubring Ω) (W : ValuationSubring (IsLocalRing.ResidueField R)) :
    ValuationSubring Ω where
  toSubring := (W.toSubring.comap (IsLocalRing.residue R)).map R.subtype
  mem_or_inv_mem' a := by
    have small {a : Ω} (h : R.valuation a < 1) :
        a ∈ (W.toSubring.comap (IsLocalRing.residue R)).map R.subtype :=
      ⟨⟨a, R.mem_of_valuation_le_one a h.le⟩, by
        simp [(IsLocalRing.residue_eq_zero_iff _).2 ((R.valuation_lt_one_iff ⟨a, _⟩).2 h)], rfl⟩
    rcases lt_trichotomy (R.valuation a) 1 with h | h | h
    · exact .inl (small h)
    · obtain ⟨u, hu⟩ := (R.valuation_eq_one_iff ⟨a, R.mem_of_valuation_le_one a h.le⟩).2 h
      refine (W.mem_or_inv_mem (IsLocalRing.residue R u)).imp (fun h => ⟨u, h, by simp [hu]⟩)
        fun h => ⟨↑u⁻¹, by simpa using h, ?_⟩
      rw [map_units_inv, hu]
      rfl
    · exact .inr (small (by simpa using inv_lt_one_of_one_lt₀ h))

theorem composite_le (W) : composite R W ≤ R := by
  rintro _ ⟨a, -, rfl⟩
  exact a.2

theorem coe_mem_composite {W} (a : R) : (a : Ω) ∈ composite R W ↔ IsLocalRing.residue R a ∈ W :=
  ⟨fun ⟨_, h, e⟩ => Subtype.ext e ▸ h, fun h => ⟨a, h, rfl⟩⟩

theorem residue_eq_zero (a : R) : IsLocalRing.residue R a = 0 ↔ R.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans (R.valuation_lt_one_iff a)

theorem composite_valuation_lt_one {W} (a : R) :
    (composite R W).valuation a < 1 ↔ W.valuation (IsLocalRing.residue R a) < 1 := by
  rcases R.valuation_lt_one_or_eq_one a with h | h
  · exact iff_of_true (valuation_lt_one_of_le (composite_le W) h) (by simp [(residue_eq_zero a).2 h])
  obtain ⟨u, rfl⟩ := (R.valuation_eq_one_iff a).2 h
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  refine or_congr (iff_of_false (by simp) (by simp [residue_eq_zero, h])) (not_congr ?_)
  rw [← map_units_inv, ← coe_mem_composite]
  exact iff_of_eq (congrArg _ (map_units_inv R.subtype u).symm)

theorem exists_valuationSubring_le {A : Type} [CommRing A] (f : A →+* Ω) (𝔭 : Ideal A) [𝔭.IsPrime]
    (hR : ∀ a, f a ∈ R) (hf : ∀ a, R.valuation (f a) < 1 → a ∈ 𝔭) :
    ∃ V ≤ R, ∀ a, f a ∈ V ∧ (V.valuation (f a) < 1 ↔ a ∈ 𝔭) := by
  obtain ⟨W, hW⟩ := exists_valuationSubring ((IsLocalRing.residue R).comp (f.codRestrict R hR)) 𝔭
    fun a h => hf a ((residue_eq_zero _).1 h)
  exact ⟨composite R W, composite_le W, fun a => ⟨(coe_mem_composite ⟨_, hR a⟩).2 (hW a).1,
    (composite_valuation_lt_one ⟨_, hR a⟩).trans (hW a).2⟩⟩

theorem exists_valuation_pow_eq {F : Type} [Field F] [Algebra F Ω] (V : ValuationSubring Ω)
    (ha : IsAlgebraic F a) : ∃ n ≠ 0, ∃ c : F, V.valuation a ^ n = V.valuation (algebraMap F Ω c) := by
  classical
  rcases eq_or_ne a 0 with rfl | h0
  · exact ⟨1, one_ne_zero, 0, by simp⟩
  obtain ⟨p, hp, hpa⟩ := ha
  set w : ℕ → Ω := fun i => algebraMap F Ω (p.coeff i) * a ^ i
  have hs : ∑ i ∈ p.support, w i = 0 := by rwa [aeval_def, eval₂_eq_sum] at hpa
  by_contra! H
  have key : ∀ i j, j ∈ p.support → i < j → V.valuation (w i) ≠ V.valuation (w j) := by
    intro i j hj hij h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    refine H d (by omega) (p.coeff i / p.coeff (i + d)) ?_
    simp only [w, map_mul, map_pow, map_div₀] at h ⊢
    rw [eq_div_iff (by simpa using hj)]
    refine mul_right_cancel₀ (b := V.valuation a ^ i) (by simp [h0]) ?_
    rw [h, pow_add]
    ac_rfl
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (V.valuation <| w ·) (by simpa using hp)
  have := V.valuation.map_sum_eq_of_lt (f := w) hj fun i hi => by
    obtain ⟨hi, hij⟩ : i ∈ p.support ∧ i ≠ j := by simpa using hi
    exact (hm i hi).lt_of_ne (hij.lt_or_gt.elim (key i j hj) fun h => (key j i hi h).symm)
  rw [hs, map_zero, eq_comm] at this
  simp [w, h0, mem_support_iff.1 hj] at this

end

theorem smul_prod_X_sub_C {A : Type} [CommRing A] [MulSemiringAction Γ A] {z : A}
    (h : (MulAction.orbit Γ z).Finite) (g : Γ) :
    g • ∏ w ∈ h.toFinset, (X - C w) = ∏ w ∈ h.toFinset, (X - C w) := by
  rw [Finset.smul_prod']
  refine Finset.prod_equiv (MulAction.toPerm g) (fun w => ?_) fun w _ => by simp [smul_sub]
  simp [← MulAction.orbit_eq_iff]

theorem smul_sum_orbit {z : Ω} (h : (MulAction.orbit Γ z).Finite) (g : Γ) :
    g • ∑ w ∈ h.toFinset, w = ∑ w ∈ h.toFinset, w := by
  rw [Finset.smul_sum]
  refine Finset.sum_equiv (MulAction.toPerm g) (fun w => ?_) fun w _ => rfl
  simp [← MulAction.orbit_eq_iff]

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] (hs : ∀ z : Ω, IsOpen {g : Γ | g • z = z})
include hs

theorem isLocallyConstant_smul (z : Ω) : IsLocallyConstant fun g : Γ => g • z :=
  IsLocallyConstant.iff_isOpen_fiber_apply.2 fun g => by
    convert (hs z).preimage (continuous_const_mul g⁻¹) using 1
    ext h
    simp [mul_smul, inv_smul_eq_iff]

theorem isClosed_smul (p : Ω → Prop) (z : Ω) : IsClosed {g : Γ | p (g • z)} :=
  ⟨isLocallyConstant_smul hs z {w | p w}ᶜ⟩

theorem isClosed_stabilizer (V : ValuationSubring Ω) :
    IsClosed (MulAction.stabilizer Γ V : Set Γ) := by
  convert isClosed_iInter fun z => isClosed_smul hs (fun w => z ∈ V ↔ w ∈ V) z
  ext g
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, smul_eq_iff_eq_inv_smul]
  simp [SetLike.ext_iff, ValuationSubring.mem_inv_pointwise_smul_iff]

variable [CompactSpace Γ]

theorem finite_orbit (z : Ω) : (MulAction.orbit Γ z).Finite :=
  (isLocallyConstant_smul hs z).range_finite

theorem exists_pow_smul_eq (g : Γ) (z : Ω) : ∃ n ≠ 0, g ^ n • z = z := by
  have := (MulAction.stabilizer Γ z).quotient_finite_of_isOpen (hs z)
  obtain ⟨n, hn, -, h⟩ :=
    (MulAction.stabilizer Γ z).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite g
  exact ⟨n, hn.ne', h⟩

theorem exists_forall_smul (p : Ω → Ω → Prop) (h : ∀ Z : Finset Ω, ∃ g : Γ, ∀ z ∈ Z, p z (g • z)) :
    ∃ g : Γ, ∀ z, p z (g • z) := by
  simpa [Set.Nonempty] using CompactSpace.iInter_nonempty (fun z => isClosed_smul hs (p z) z)
    fun Z => by simpa [Set.Nonempty] using h Z

theorem smul_eq_of_mapsTo {g : Γ} {V : ValuationSubring Ω} (h : ∀ z ∈ V, g • z ∈ V) : g • V = V := by
  rw [smul_eq_iff_eq_inv_smul]
  refine SetLike.ext fun z => Iff.trans ⟨h z, fun hz => ?_⟩ ValuationSubring.mem_inv_pointwise_smul_iff.symm
  obtain ⟨n, hn, e⟩ := exists_pow_smul_eq hs g z
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [← e, pow_succ, mul_smul, ← smul_iterate_apply]
  exact Set.MapsTo.iterate (s := (V : Set Ω)) h n hz

theorem isAlgebraic_of_fixed {F : Type} [Field F] [Algebra F Ω]
    (h : ∀ z : Ω, (∀ g : Γ, g • z = z) → z ∈ Set.range (algebraMap F Ω)) :
    Algebra.IsAlgebraic F Ω := by
  refine ⟨fun z => ?_⟩
  obtain ⟨p, hp⟩ := (mem_lifts _).1 <| (lifts_iff_coeff_lifts (f := algebraMap F Ω)
    (∏ w ∈ (finite_orbit hs z).toFinset, (X - C w))).2
    fun n => h _ fun g => by rw [← coeff_smul, smul_prod_X_sub_C]
  refine ⟨p, ?_, ?_⟩
  · rintro rfl
    exact (monic_prod_X_sub_C _ _).ne_zero (hp.symm.trans (by simp))
  · rw [← eval_map_algebraMap, hp, eval_prod]
    exact Finset.prod_eq_zero (i := z) (by simp) (by simp)

theorem exists_smul_eq_apply (φ : Ω →+* Ω) (h : ∀ z : Ω, (∀ g : Γ, g • z = z) → φ z = z) :
    ∃ g : Γ, ∀ z, φ z = g • z := by
  classical
  refine exists_forall_smul hs (fun z w => φ z = w) fun Z => ?_
  have fin (p : Polynomial Ω) : IsLocallyConstant fun g : Γ => g • p := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => simp only [smul_add]; exact hp.add hr
    | monomial n a => simp only [smul_monomial]; exact (isLocallyConstant_smul hs a).comp _
  let p : Polynomial Ω := ofFn _ fun i => (Z.equivFin.symm i).1
  have hp : (MulAction.orbit Γ p).Finite := (fin p).range_finite
  have hF : (∏ w ∈ hp.toFinset, (X - C w)).map (mapRingHom φ) = ∏ w ∈ hp.toFinset, (X - C w) := by
    ext i j
    rw [coeff_map, coe_mapRingHom, coeff_map]
    exact h _ fun g => by rw [← coeff_smul, ← coeff_smul, smul_prod_X_sub_C]
  have : ∏ w ∈ hp.toFinset, (p.map φ - w) = 0 := by
    have := congrArg (eval (p.map φ)) hF
    simp only [Polynomial.map_prod, eval_prod, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X,
      eval_C] at this
    exact this ▸ Finset.prod_eq_zero (i := p) (by simp) (by simp)
  obtain ⟨_, hw, e⟩ := Finset.prod_eq_zero_iff.1 this
  obtain ⟨g, rfl⟩ := hp.mem_toFinset.1 hw
  refine ⟨g, fun z hz => ?_⟩
  simpa [p] using congrArg (coeff · (Z.equivFin ⟨z, hz⟩)) (sub_eq_zero.1 e)

theorem valuation_sum_orbit_sub {V : ValuationSubring Ω} {z : Ω} {γ : V.ValueGroup} (hγ : γ ≠ 0)
    (h : ∀ g : Γ, g • z = z ∨ V.valuation (g • z) < γ) :
    V.valuation (∑ w ∈ (finite_orbit hs z).toFinset, w - z) < γ := by
  classical
  rw [← Finset.sum_erase_eq_sub (f := fun w => w) (by simp)]
  refine V.valuation.map_sum_lt hγ fun w hw => ?_
  obtain ⟨hw, g, rfl⟩ : w ≠ z ∧ w ∈ MulAction.orbit Γ z := by simpa using hw
  exact (h g).resolve_left hw

theorem exists_separating (V : ValuationSubring Ω) (Z : Finset Ω) :
    ∃ u, V.valuation (u - 1) < 1 ∧ ∀ g : Γ, (g • u = u ∨ V.valuation (g • u) < 1) ∧
      ∀ a ∈ Z, a ∈ V → g • (u * a) ∈ V := by
  classical
  set A := Z.biUnion fun z => (finite_orbit hs z).toFinset
  have hA (g : Γ) {S : Finset Ω} (hS : S ⊆ A) : S.image (g • ·) ⊆ A :=
    Finset.image_subset_iff.2 fun w hw => by simpa [A, ← MulAction.orbit_eq_iff] using hS hw
  set B := A.filter fun a => 1 < V.valuation a
  set b := ∏ a ∈ B, a
  have hB : B ⊆ A := Finset.filter_subset _ _
  have image (g : Γ) (S : Finset Ω) : g • ∏ a ∈ S, a = ∏ a ∈ S.image (g • ·), a := by
    rw [Finset.smul_prod', Finset.prod_image (MulAction.injective g).injOn]
  have le {S : Finset Ω} (hS : S ⊆ A) : V.valuation (∏ a ∈ S, a) ≤ V.valuation b := by
    simp only [b, map_prod]
    rw [← Finset.inter_eq_right.2 hS, ← Finset.prod_ite_mem, Finset.prod_filter]
    refine Finset.prod_hom_rel (r := (· ≤ ·)) le_rfl fun a _ _ h => mul_le_mul' ?_ h
    split_ifs <;> order
  have hb : 0 < V.valuation b := zero_lt_one.trans_le (by simpa using le A.empty_subset)
  have top (g : Γ) : g • b = b ∨ V.valuation (g • b) < V.valuation b := by
    rw [image]
    by_cases h : B ⊆ B.image (g • ·)
    · exact .inl (by rw [← Finset.eq_of_subset_of_card_le h Finset.card_image_le])
    obtain ⟨a, ha, ha'⟩ := Finset.not_subset.1 h
    have := le (Finset.insert_subset (hB ha) (hA g hB))
    rw [Finset.prod_insert ha', map_mul] at this
    exact .inr (lt_of_mul_lt_mul_left'
      (this.trans_lt (lt_mul_of_one_lt_left hb (Finset.mem_filter.1 ha).2)))
  have near := valuation_sum_orbit_sub hs hb.ne' top
  have fixed := smul_sum_orbit (finite_orbit hs b)
  generalize ∑ w ∈ (finite_orbit hs b).toFinset, w = s at near fixed
  have hsb := V.valuation.map_eq_of_sub_lt near
  have hs0 : s ≠ 0 := V.valuation.ne_zero_iff.1 (hsb ▸ hb.ne')
  refine ⟨b / s, ?_, fun g => ⟨?_, fun a ha haV => ?_⟩⟩
  · rwa [div_sub_one hs0, map_div₀, hsb, div_lt_one₀ hb, Valuation.map_sub_swap]
  · rw [smul_div₀', fixed, map_div₀, hsb, div_lt_one₀ hb]
    exact (top g).imp_left (congrArg (· / s))
  · have haB : a ∉ B := fun h => (Finset.mem_filter.1 h).2.not_ge ((V.valuation_le_one_iff a).2 haV)
    have := le (hA g (Finset.insert_subset (a := a) (Finset.mem_biUnion.2 ⟨a, ha, by simp⟩) hB))
    rw [← image, Finset.prod_insert haB] at this
    rwa [div_mul_eq_mul_div, smul_div₀', fixed, ← valuation_le_iff_div_mem hs0, hsb, mul_comm]

theorem mem_of_forall_smul_mem {V V' : ValuationSubring Ω}
    (h : ∀ c : Ω, (∀ g : Γ, g • c = c) → c ∈ V → c ∈ V') {z : Ω} (hz : ∀ g : Γ, g • z ∈ V) :
    z ∈ V' := by
  set F := ∏ w ∈ (finite_orbit hs z).toFinset, (X - C w)
  have hV : F ∈ lifts (algebraMap V Ω) := prod_mem fun w hw => by
    obtain ⟨g, rfl⟩ := (Set.Finite.mem_toFinset _).1 hw
    exact ⟨X - C ⟨_, hz g⟩, by simp⟩
  have hV' : F ∈ lifts (algebraMap V' Ω) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).1 hV n
    exact ⟨⟨F.coeff n, h _ (fun g => by rw [← coeff_smul, smul_prod_X_sub_C]) (hc ▸ c.2)⟩, rfl⟩
  obtain ⟨p, hp, -, hm⟩ := lifts_and_natDegree_eq_and_monic hV' (monic_prod_X_sub_C _ _)
  have : IsIntegral V' z := ⟨p, hm, by
    rw [← eval_map, hp, eval_prod]
    exact Finset.prod_eq_zero (i := z) (by simp) (by simp)⟩
  obtain ⟨c, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact c.2

theorem exists_mapsTo {V V' : ValuationSubring Ω}
    (h : ∀ c : Ω, (∀ g : Γ, g • c = c) → c ∈ V → c ∈ V') : ∃ g : Γ, ∀ z ∈ V, g • z ∈ V' := by
  refine exists_forall_smul hs (fun z w => z ∈ V → w ∈ V') fun Z => ?_
  obtain ⟨u, hu, H⟩ := exists_separating hs V Z
  have hu1 := valuation_eq_one_of_sub_one hu
  obtain ⟨g, hg⟩ : ∃ g : Γ, 1 ≤ V'.valuation (g • u) := by
    by_contra! small
    have one := (V.valuation.map_eq_of_sub_lt
      ((valuation_sum_orbit_sub hs one_ne_zero fun g => (H g).1).trans_eq hu1.symm)).trans hu1
    have := V'.valuation.map_sum_lt (s := (finite_orbit hs u).toFinset) (f := fun w => w)
      one_ne_zero (by simpa [MulAction.mem_orbit_iff] using small)
    rcases V'.mem_nonunits_iff_or.1 this with e | e
    · simp [e] at one
    · exact e (h _ (fun g => by rw [smul_inv'', smul_sum_orbit])
        (V.mem_of_valuation_le_one _ (by simp [one])))
  refine ⟨g, fun a ha haV => ?_⟩
  have := mem_of_forall_smul_mem hs h (z := g • (u * a)) fun k => by
    rw [← mul_smul]
    exact (H _).2 a ha haV
  rw [← V'.valuation_le_one_iff] at this ⊢
  rw [smul_mul', map_mul] at this
  exact (le_mul_of_one_le_left' hg).trans this

theorem exists_smul_eq {V V' : ValuationSubring Ω}
    (h : ∀ c : Ω, (∀ g : Γ, g • c = c) → (c ∈ V ↔ c ∈ V')) : ∃ g : Γ, g • V = V' := by
  obtain ⟨g, hg⟩ := exists_mapsTo hs fun c hc => (h c hc).1
  obtain ⟨k, hk⟩ := exists_mapsTo hs fun c hc => (h c hc).2
  have e := smul_eq_of_mapsTo hs (g := k * g) (V := V) fun z hz => mul_smul k g z ▸ hk _ (hg z hz)
  refine ⟨g, le_antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hg z hz) fun z hz => ?_⟩
  have := hk z hz
  rwa [← e, mul_smul, ValuationSubring.smul_mem_pointwise_smul_iff] at this

theorem exists_fixed_congr {V : ValuationSubring Ω} {z : Ω} (hz : z ∈ V)
    (tame : ∀ H : Subgroup Γ, V.valuation ((MulAction.orbit H z).ncard : Ω) = 1)
    (h : ∀ g : Γ, g • V = V → V.valuation (g • z - z) < 1) :
    ∃ c : Ω, (∀ g : Γ, g • c = c) ∧ V.valuation (c - z) < 1 := by
  classical
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset Ω, ∀ g : Γ, (∀ a ∈ Z, a ∈ V → g • a ∈ V) →
      V.valuation (g • z - z) < 1 := by
    by_contra! H
    obtain ⟨g, hg⟩ := exists_forall_smul hs
      (fun a w => (a ∈ V → w ∈ V) ∧ (a = z → 1 ≤ V.valuation (w - z)))
      fun Z => (H Z).imp fun g hg a ha => ⟨hg.1 a ha, fun e => by rw [e]; exact hg.2⟩
    exact (h g (smul_eq_of_mapsTo hs fun a => (hg a).1)).not_ge ((hg z).2 rfl)
  obtain ⟨u, hu, H⟩ := exists_separating hs V (insert z Z)
  have hu1 := valuation_eq_one_of_sub_one hu
  have fin : (MulAction.orbit (MulAction.stabilizer Γ u) z).Finite :=
    (finite_orbit hs z).subset (MulAction.orbit_subgroup_subset _ _)
  have hn := tame (MulAction.stabilizer Γ u)
  rw [Set.ncard_eq_toFinset_card _ fin] at hn
  have hn0 : (fin.toFinset.card : Ω) ≠ 0 := V.valuation.ne_zero_iff.1 (by simp [hn])
  have nat (g : Γ) (n : ℕ) : g • (n : Ω) = n := map_natCast (MulSemiringAction.toRingHom Γ Ω g) n
  set y := (∑ w ∈ fin.toFinset, w) / fin.toFinset.card with hy
  have hyz : V.valuation (y - z) < 1 := by
    rw [show y - z = (∑ w ∈ fin.toFinset, (w - z)) / fin.toFinset.card by
      rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hn0],
      map_div₀, hn, div_one]
    refine V.valuation.map_sum_lt one_ne_zero fun w hw => ?_
    obtain ⟨⟨g, hg⟩, rfl⟩ := fin.mem_toFinset.1 hw
    refine hZ g fun a ha haV => ?_
    have := (V.valuation_le_one_iff _).2 ((H g).2 a (Finset.mem_insert_of_mem ha) haV)
    rwa [smul_mul', show g • u = u from hg, map_mul, hu1, one_mul, V.valuation_le_one_iff] at this
  have huy (g : Γ) : V.valuation (g • (u * y)) ≤ 1 := by
    rw [hy, ← mul_div_assoc, smul_div₀', nat, map_div₀, hn, div_one, Finset.mul_sum, Finset.smul_sum]
    refine V.valuation.map_sum_le fun w hw => ?_
    obtain ⟨⟨k, hk⟩, rfl⟩ := fin.mem_toFinset.1 hw
    rw [V.valuation_le_one_iff]
    simpa [mul_smul, show k • u = u from hk] using (H (g * k)).2 z (by simp) hz
  have near := valuation_sum_orbit_sub hs (V := V) (z := u * (u * y)) one_ne_zero fun g =>
    (H g).1.imp (fun e => by
      have : g • ∑ w ∈ fin.toFinset, w = _ := smul_sum_orbit fin ⟨g, e⟩
      simp only [smul_mul', e, hy, smul_div₀', nat, this]) fun e => by
      rw [smul_mul', map_mul]
      exact (mul_le_of_le_one_right' (huy g)).trans_lt e
  refine ⟨_, smul_sum_orbit (finite_orbit hs (u * (u * y))), ?_⟩
  have hz1 := (mul_le_of_le_one_right' ((V.valuation_le_one_iff z).2 hz)).trans_lt hu
  rw [← sub_add_sub_cancel _ (u * (u * y)) z,
    show u * (u * y) - z = u * u * (y - z) + (u * ((u - 1) * z) + (u - 1) * z) by ring]
  exact V.valuation.map_add_lt near (V.valuation.map_add_lt (by simpa [hu1] using hyz)
    (V.valuation.map_add_lt (by simpa [hu1] using hz1) (by simpa using hz1)))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line

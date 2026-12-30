import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.PolynomialCoordinates
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.IdeleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {T : Finset (P ka K)}

theorem mem_ar_iff_not_ov {a : X.L} : a ∈ RegularFunctionsOff X T ↔ ∀ V : P X.kb X.L, (∀ x ∈ T, ¬ liesOverPlace₄ X x V) → a ∈ V.1 := by
  simp only [RegularFunctionsOff, Subring.mem_iInf]; rfl

theorem mem_standardModule_iff {v : Fin k → X.L} : v ∈ M0 X T k ↔ ∀ i, v i ∈ RegularFunctionsOff X T := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; intro i; simp only [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    | zero => exact fun _ => zero_mem _
    | add _ _ _ _ h h' => exact fun i => add_mem (h i) (h' i)
    | smul c _ _ h => exact fun i => mul_mem c.2 (h i)
  · rw [← Finset.univ_sum_single v]
    refine sum_mem fun i _ => ?_
    have : Pi.single i (v i) = (⟨v i, h i⟩ : RegularFunctionsOff X T) • (Pi.single i 1 : Fin k → X.L) := by
      rw [← Pi.single_smul]; simp [Subring.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem valuation_algebraMap_le_of_over {x : P ka K} {V} (h : liesOverPlace₄ X x V) {a b : K} (e : x.1.valuation a ≤ x.1.valuation b) :
    V.1.valuation (algebraMap K X.L a) ≤ V.1.valuation (algebraMap K X.L b) := by
  obtain ⟨c, hc⟩ := (x.1.valuation_le_iff _ _).1 e
  refine (V.1.valuation_le_iff _ _).2 ⟨⟨algebraMap K X.L c, ?_⟩, by rw [← hc, map_mul]⟩
  rw [← ValuationSubring.mem_comap, h]; exact c.2

theorem algebraMap_const_mem_ar (c : X.kb) : algebraMap _ X.L c ∈ RegularFunctionsOff X T := mem_ar_iff_not_ov.2 fun V _ => V.2.1 c

theorem frobenius_mem_affineRing_iff (h : E0) (hX : X.IsValidConstantExtension) (a : X.L) : X.θ a ∈ RegularFunctionsOff X T ↔ a ∈ RegularFunctionsOff X T := by
  obtain ⟨-, h1, h2, -, -, h3, -⟩ := h ka K X ℚ 1 hX le_rfl
  have k1 : ∀ a ∈ RegularFunctionsOff X T, X.θ a ∈ RegularFunctionsOff X T := fun a ha => mem_ar_iff_not_ov.2 fun V hV => by
    have := mem_ar_iff_not_ov.1 ha (pl X V) fun x hx ho => hV x hx (by
      rw [liesOverPlace₄, (h3 V).2] at ho; rw [liesOverPlace₄, ← ho]; ext y; simp [ValuationSubring.mem_comap])
    rwa [(h3 V).2] at this
  have k2 : ∀ n : ℕ, ∀ a ∈ RegularFunctionsOff X T, (X.θ ^ n) a ∈ RegularFunctionsOff X T := fun n => by
    induction n with
    | zero => exact fun a ha => ha
    | succ n ih => exact fun a ha => by rw [pow_succ]; exact ih _ (k1 a ha)
  refine ⟨fun ha => ?_, k1 a⟩
  have := k2 (X.n - 1) _ ha
  rwa [← AlgEquiv.mul_apply, ← pow_succ, Nat.sub_add_cancel h1, ← h2, pow_orderOf_eq_one] at this

def HasCodimension (X : Ce ka K) (T : Finset (P ka K)) (c : ℕ) (M : AffineRingSubmodule X T k) : Prop := M ≤ M0 X T k ∧ ix X T M (M0 X T k) = Nat.card X.kb ^ c

theorem hasCodimension_succ_iff (hX : X.IsValidConstantExtension) {c : ℕ} {M N : AffineRingSubmodule X T k} (hM : HasCodimension X T c M) (h : N ≤ M) : HasCodimension X T (c + 1) N ↔ ix X T N M = Nat.card X.kb := by
  have := hX.1
  have e : ix X T N M * ix X T M (M0 X T k) = ix X T N (M0 X T k) := AddSubgroup.relIndex_mul_relIndex _ _ _ h hM.1
  rw [HasCodimension, and_iff_right (h.trans hM.1), ← e, hM.2, pow_succ', mul_left_inj' (pow_ne_zero _ Nat.card_pos.ne')]

theorem twist_eq_iff_hasCodimension (h : E0) (hX : X.IsValidConstantExtension) {c : ℕ} {L L' : AffineRingSubmodule X T k} (hL : HasCodimension X T c L) :
    (∀ v : Fin k → X.L, X.θ ∘ v ∈ L' ↔ v ∈ L) ↔ HasCodimension X T c L' ∧ ∀ v ∈ L, X.θ ∘ v ∈ L' := by
  have := hX.1
  let Θ : (Fin k → X.L) →+ (Fin k → X.L) := (X.θ : X.L →+ X.L).compLeft _
  have h0 : ∀ v : Fin k → X.L, X.θ ∘ v ∈ M0 X T k ↔ v ∈ M0 X T k := fun v => by
    simp only [mem_standardModule_iff, Function.comp, frobenius_mem_affineRing_iff h hX]
  have hs : ∀ w : Fin k → X.L, ∃ v, X.θ ∘ v = w := fun w => ⟨X.θ.symm ∘ w, by ext; simp⟩
  have h1 : (M0 X T k).toAddSubgroup.map Θ = (M0 X T k).toAddSubgroup := by
    ext w
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨fun ⟨u, hu, e⟩ => e ▸ (h0 u).2 hu, fun hv => ⟨v, (h0 v).1 hv, rfl⟩⟩
  have h2 : (L'.toAddSubgroup.comap Θ).relIndex (M0 X T k).toAddSubgroup = ix X T L' (M0 X T k) := by
    rw [AddSubgroup.relIndex_comap, h1]; rfl
  refine ⟨fun e => ⟨⟨fun w hw => ?_, ?_⟩, fun v => (e v).2⟩, fun ⟨e, e'⟩ v => ⟨fun hv => ?_, e' v⟩⟩
  · obtain ⟨v, rfl⟩ := hs w
    exact (h0 v).2 (hL.1 ((e v).1 hw))
  · rw [← h2, show L'.toAddSubgroup.comap Θ = L.toAddSubgroup from AddSubgroup.ext e]; exact hL.2
  · have h3 := AddSubgroup.relIndex_mul_relIndex L.toAddSubgroup (L'.toAddSubgroup.comap Θ) (M0 X T k).toAddSubgroup e' fun w hw => (h0 w).1 (e.1 hw)
    rw [h2, e.2] at h3
    exact AddSubgroup.relIndex_eq_one.1 ((mul_eq_right₀ (pow_ne_zero _ Nat.card_pos.ne')).1 (h3.trans hL.2)) hv

theorem theta_comp_mem_of_mem_span (h : E0) (hX : X.IsValidConstantExtension) {I : Type} {g : I → Fin k → X.L} {L' : AffineRingSubmodule X T k} (hg : ∀ i, X.θ ∘ g i ∈ L') :
    ∀ v ∈ (Submodule.span _ (Set.range g) : AffineRingSubmodule X T k), X.θ ∘ v ∈ L' := fun v hv => by
  induction hv using Submodule.span_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact hg j
  | zero => convert L'.zero_mem; ext; simp
  | add _ _ _ _ h h' => convert L'.add_mem h h'; ext; simp
  | smul c _ _ h' => convert L'.smul_mem ⟨_, (frobenius_mem_affineRing_iff h hX _).2 c.2⟩ h'; ext; simp [Subring.smul_def]

variable {C : CoordinateChart K} {S : ValuationSubringSet K}
theorem algebraMap_coord_mem_affineRing (H : DefinabilityHypotheses ka C S T) (hX : X.IsValidConstantExtension) (i) : algebraMap K X.L (C.t i) ∈ RegularFunctionsOff X T := mem_ar_iff_not_ov.2 fun V hV => by
  obtain ⟨x, hx, -⟩ := ((H.e0 ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).1
  rw [← ValuationSubring.mem_comap, hx]
  exact (H.ok.2.2.2.2.2.1 x.1 fun hs => hV x ((H.hT x).2 hs) hx).1 i

theorem valuation_coordinate_sub_lt_one {ι} {V : P X.kb X.L} {a : Fin C.m → X.kb} (h : IsPlaceOfPoint C X ι V (cv X ι ∘ a)) (i) :
    V.1.valuation (algebraMap K X.L (C.t i) - algebraMap _ X.L (a i)) < 1 := by
  obtain ⟨s, hs, e⟩ := h
  have := (hs.2 i).2
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
  rw [← ι.commutes, Function.comp, cv, ← map_sub, map_eq_zero, ← map_inv₀] at this
  rwa [← e]

theorem mem_ideal_of_coordinates_mem (H : DefinabilityHypotheses ka C S T) (hX : X.IsValidConstantExtension) {V : P X.kb X.L} (hV : ∀ x ∈ T, ¬ liesOverPlace₄ X x V) {a : Fin C.m → X.kb}
    (ha : ∀ i, V.1.valuation (algebraMap K X.L (C.t i) - algebraMap _ X.L (a i)) < 1) (N : Ideal (RegularFunctionsOff X T))
    (hN : ∀ i, ⟨_, sub_mem (algebraMap_coord_mem_affineRing H hX i) (algebraMap_const_mem_ar (a i))⟩ ∈ N) (y : RegularFunctionsOff X T) (hy : V.1.valuation y.1 < 1) : y ∈ N := by
  obtain ⟨-, -, -, -, -, h3, h4⟩ := H.e0 ka K X ℚ 1 hX le_rfl
  obtain ⟨x, hx, hu⟩ := (h3 V).1
  have hxT : x ∉ T := fun h => hV x h hx
  have hA : ∀ j : RegularFunctionsOff X T, V.1.valuation j.1 ≤ 1 := fun j => (V.1.valuation_le_one_iff _).2 (mem_ar_iff_not_ov.1 j.2 V hV)
  let κ : X.kb →+* RegularFunctionsOff X T := (algebraMap _ X.L).codRestrict _ algebraMap_const_mem_ar
  let J : Ideal (RegularFunctionsOff X T) :=
    { carrier := {j | j ∈ N ∧ V.1.valuation j.1 < 1}
      add_mem' := fun h h' => ⟨add_mem h.1 h'.1, Valuation.map_add_lt _ h.2 h'.2⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      smul_mem' := fun c j h => ⟨N.smul_mem c h.1, by
        rw [smul_eq_mul, Subring.coe_mul, map_mul]; exact (mul_le_of_le_one_left' (hA c)).trans_lt h.2⟩ }
  let E : Subring X.L := ((((Ideal.Quotient.mk J).comp κ).range).comap (Ideal.Quotient.mk J)).map (RegularFunctionsOff X T).subtype
  have hE : ∀ w, w ∈ E ↔ ∃ (u : RegularFunctionsOff X T) (c : X.kb), κ c - u ∈ J ∧ u.1 = w := fun w => by
    simp only [E, Subring.mem_map, Subring.mem_comap, RingHom.mem_range, RingHom.comp_apply, Ideal.Quotient.eq, exists_and_right]; rfl
  have e1 : ∀ c, algebraMap X.kb X.L c ∈ E := fun c => (hE _).2 ⟨κ c, c, by simp, rfl⟩
  have e2 : ∀ b ∈ Algebra.adjoin ka (Set.range C.t), algebraMap K X.L b ∈ E := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact (hE _).2 ⟨⟨_, algebraMap_coord_mem_affineRing H hX i⟩, a i, by rw [← neg_mem_iff, neg_sub]; exact ⟨hN i, ha i⟩, rfl⟩
    | algebraMap c => rw [← hX.2.2.2.2.1]; exact e1 _
    | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul _ _ _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have e3 : ∀ w ∈ Submodule.span X.kb (algebraMap K X.L '' (x.1 : Set K)), ∃ c ∈ E, V.1.valuation c = 1 ∧ w * c ∈ E := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨o, ho, rfl⟩ := h
      obtain ⟨b, hb, c, hc, h1, h2⟩ := (H.ok.2.2.2.2.2.1 x.1 fun hs => hxT ((H.hT x).2 hs)).2 o ho
      refine ⟨_, e2 c hc, le_antisymm ?_ ?_, by rw [← map_mul, h2]; exact e2 b hb⟩
      · simpa using valuation_algebraMap_le_of_over hx (a := c) (b := 1) (by simp [h1])
      · simpa using valuation_algebraMap_le_of_over hx (a := 1) (b := c) (by simp [h1])
    | zero => exact ⟨1, one_mem _, by simp, by simp⟩
    | add u v _ _ h h' =>
      obtain ⟨c, h1, h2, h3⟩ := h
      obtain ⟨d, h4, h5, h6⟩ := h'
      exact ⟨c * d, mul_mem h1 h4, by simp [h2, h5], by convert add_mem (mul_mem h3 h4) (mul_mem h6 h1) using 1; ring⟩
    | smul r u _ h =>
      obtain ⟨c, h1, h2, h3⟩ := h
      exact ⟨c, h1, h2, by rw [Algebra.smul_def, mul_assoc]; exact mul_mem (e1 r) h3⟩
  obtain ⟨c, h1, h2, h5⟩ := e3 y.1 (((h4 x).2.2 _).1 fun W hW => mem_ar_iff_not_ov.1 y.2 W fun x' hx' ho => hxT (((h3 W).1.unique ho hW) ▸ hx'))
  obtain ⟨c, r, h6, rfl⟩ := (hE _).1 h1
  obtain ⟨u, r', h7, h8⟩ := (hE _).1 h5
  obtain rfl : u = y * c := Subtype.ext h8
  have hr : r ≠ 0 := by
    rintro rfl
    have := h6.2
    simp [h2] at this
  have hr' : r' = 0 := by
    by_contra h0
    have a1 : V.1.valuation ((κ r').1 - y.1 * c.1 + y.1 * c.1) < 1 := Valuation.map_add_lt _ h7.2 (by simpa [h2] using hy)
    have a2 := hA (κ r'⁻¹)
    rw [sub_add_cancel] at a1
    have a3 := (mul_le_of_le_one_left' (a := V.1.valuation (κ r').1) a2).trans_lt a1
    rw [← map_mul, ← Subring.coe_mul, ← map_mul, inv_mul_cancel₀ h0] at a3
    simp at a3
  subst hr'
  have : y = κ r⁻¹ * (y * (κ r - c) - (κ 0 - y * c)) := by
    rw [map_zero]
    calc y = y * (κ r⁻¹ * κ r) := by rw [← map_mul, inv_mul_cancel₀ hr, map_one, mul_one]
      _ = _ := by ring
  rw [this]
  exact N.mul_mem_left _ (sub_mem (N.mul_mem_left _ h6.1) h7.1)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Order

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv)
noncomputable section
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] {τ : k ≃+* k} {σ : F ≃+* F}

theorem semilinear_symm_algebraMap (h : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (τ c)) (c : k) :
    σ.symm (algebraMap k F c) = algebraMap k F (τ.symm c) := by
  apply σ.injective
  rw [h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

def semilinearPlaceComap (h : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (τ c)) (V : Place k F) : Place k F :=
  ⟨V.1.comap (σ : F →+* F), fun c => by
    rw [ValuationSubring.mem_comap]
    exact h c ▸ V.2.1 (τ c), fun e => V.2.2 (by
    rw [eq_top_iff]
    intro a _
    have : σ.symm a ∈ V.1.comap (σ : F →+* F) := by rw [e]; exact ValuationSubring.mem_top _
    simpa using this)⟩

def semilinearPlacePerm (h : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (τ c)) : Equiv.Perm (Place k F) where
  toFun := semilinearPlaceComap (τ := τ.symm) (σ := σ.symm) (semilinear_symm_algebraMap h)
  invFun := semilinearPlaceComap h
  left_inv V := Subtype.ext (by ext a; simp [semilinearPlaceComap])
  right_inv V := Subtype.ext (by ext a; simp [semilinearPlaceComap])

theorem map_mem_semilinearPlacePerm_iff (h : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (τ c)) (V : Place k F) (a : F) :
    σ a ∈ (semilinearPlacePerm h V).1 ↔ a ∈ V.1 := by
  show σ.symm (σ a) ∈ V.1 ↔ _
  rw [RingEquiv.symm_apply_apply]

theorem place_transport_iff_map_mem {V V' : Place k F} : Tr σ V V' ↔ ∀ a : F, σ a ∈ V'.1 ↔ a ∈ V.1 := by
  unfold Tr
  rw [SetLike.ext_iff]
  rfl

theorem valuation_map_le_iff_of_place_transport {V V' : Place k F} (h : ∀ a : F, σ a ∈ V'.1 ↔ a ∈ V.1) (a b : F) :
    V'.1.valuation (σ a) ≤ V'.1.valuation (σ b) ↔ V.1.valuation a ≤ V.1.valuation b := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨σ.symm c, (h _).mp (by simp)⟩, σ.injective ?_⟩
    simpa using hc
  · rintro ⟨c, hc⟩
    exact ⟨⟨σ c, (h _).mpr c.2⟩, by rw [← hc, map_mul]⟩

theorem valuation_map_lt_one_iff_of_place_transport {V V' : Place k F} (h : ∀ a : F, σ a ∈ V'.1 ↔ a ∈ V.1) (a : F) :
    V'.1.valuation (σ a) < 1 ↔ V.1.valuation a < 1 := by
  have := valuation_map_le_iff_of_place_transport h 1 a
  rw [map_one, map_one, map_one] at this
  rw [← not_le, ← not_le, this]

theorem isUnif_map_iff_of_place_transport {V V' : Place k F} (h : ∀ a : F, σ a ∈ V'.1 ↔ a ∈ V.1) (t : F) :
    IsUnif V' (σ t) ↔ IsUnif V t := by
  constructor
  · intro ht
    exact ⟨fun e => ht.1 (by rw [e, map_zero]), (valuation_map_lt_one_iff_of_place_transport h t).mp ht.2.1,
      fun a ha => (valuation_map_le_iff_of_place_transport h _ _).mp (ht.2.2 _ ((valuation_map_lt_one_iff_of_place_transport h a).mpr ha))⟩
  · intro ht
    refine ⟨(map_ne_zero _).mpr ht.1, (valuation_map_lt_one_iff_of_place_transport h t).mpr ht.2.1, fun a ha => ?_⟩
    obtain ⟨b, rfl⟩ := σ.surjective a
    exact (valuation_map_le_iff_of_place_transport h _ _).mpr (ht.2.2 b ((valuation_map_lt_one_iff_of_place_transport h b).mp ha))

theorem val_map_iff_of_place_transport (hs : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (τ c)) {V V' : Place k F}
    (h : ∀ a : F, σ a ∈ V'.1 ↔ a ∈ V.1) (f : F) (c : k) : Val V' (σ f) (τ c) ↔ Val V f c := by
  unfold Val
  rw [← hs, ← map_sub, valuation_map_lt_one_iff_of_place_transport h]

theorem aeval_map_semilinear (hs : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (τ c)) (u : F) (p : Polynomial k) :
    Polynomial.aeval (σ u) (p.map (τ : k →+* k)) = σ (Polynomial.aeval u p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, hs]

theorem taylorExpansion_map_of_place_transport (hs : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (τ c)) {V V' : Place k F}
    (h : ∀ a : F, σ a ∈ V'.1 ↔ a ∈ V.1) (u f : F) (A : PowerSeries k) (hA : Tay V u f A) :
    Tay V' (σ u) (σ f) (PowerSeries.map (τ : k →+* k) A) := by
  intro N
  have e : PowerSeries.trunc N (PowerSeries.map (τ : k →+* k) A) = (PowerSeries.trunc N A).map (τ : k →+* k) := by
    ext i
    rw [Polynomial.coeff_map, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, PowerSeries.coeff_map]
    split_ifs <;> simp
  rw [e, aeval_map_semilinear hs, ← map_sub, ← map_pow, ← map_pow, valuation_map_le_iff_of_place_transport h, map_pow]
  exact hA N

variable [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F]

theorem ord_map_eq_of_place_transport {V V' : Place k F} (h : ∀ a : F, σ a ∈ V'.1 ↔ a ∈ V.1) (a : F) : ord V' (σ a) = ord V a := by
  by_cases ha : a = 0
  · rw [ha, map_zero, ClassGroupPTorsion.C.ord_zero, ClassGroupPTorsion.C.ord_zero]
  obtain ⟨t, ht⟩ := ClassGroupPTorsion.C.exists_isUnif_thm V
  have h1 := ClassGroupPTorsion.C.ord_spec V ht ha
  rw [← map_zpow₀] at h1
  refine ClassGroupPTorsion.C.ord_eq_of_val V' ((isUnif_map_iff_of_place_transport h t).mpr ht) ?_
  rw [← map_zpow₀, ← map_zpow₀]
  exact le_antisymm ((valuation_map_le_iff_of_place_transport h _ _).mpr h1.le) ((valuation_map_le_iff_of_place_transport h _ _).mpr h1.ge)

end
end AbsoluteGrothendieck.GoodReductionLogForms

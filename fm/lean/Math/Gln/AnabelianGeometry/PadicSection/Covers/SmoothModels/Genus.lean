import Gln.AnabelianGeometry.PadicSection.Covers.Canonical
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Differentials
import Gln.AnabelianGeometry.PadicSection.Basic.Genus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Differentials.ScaledDerivative

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ Forms ProPGrothendieck.MotivicMarkedExtensions.T1 AbsoluteGrothendieck.ClassGroupPTorsion.C KaehlerDifferential
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv LL IsRiemannGenus)
open scoped IntermediateField

namespace GenusBound

section Separable
variable {κ₀ R₀ κ R : Type} [Field κ₀] [Field R₀] [Field κ] [Field R] [PerfectField κ₀]
  [Algebra κ₀ R₀] [Algebra κ₀ κ] [Algebra κ R] [Algebra R₀ R] [Algebra κ₀ R] [IsScalarTower κ₀ R₀ R]
  [IsScalarTower κ₀ κ R] [Algebra.IsAlgebraic κ₀ κ]

theorem linearIndependent_algebraMap
    (hconst : ∀ a : R₀, IsAlgebraic κ₀ a → a ∈ (algebraMap κ₀ R₀).range) {ι : Type} {a : ι → R₀}
    (ha : LinearIndependent κ₀ a) : LinearIndependent κ fun i => algebraMap R₀ R (a i) := by
  refine linearIndependent_iff_finset_linearIndependent.2 fun s =>
    Fintype.linearIndependent_iff.2 fun c hc i => ?_
  let L := IntermediateField.adjoin κ₀ (Set.range fun i => algebraMap κ R (c i))
  have : FiniteDimensional κ₀ L := IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 fun i => (Algebra.IsIntegral.isIntegral (c i)).algebraMap)
  let b := Field.powerBasisOfFiniteOfSeparable κ₀ L
  have hb : IsIntegral κ₀ (b.gen : R) := b.isIntegral_gen.map L.val
  have hmin : (minpoly κ₀ (b.gen : R)).map (algebraMap κ₀ R₀) = minpoly R₀ (b.gen : R) :=
    minpoly.map_algebraMap hb ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => hconst _
      (Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hb) (minpoly.monic hb.tower_top)
        (minpoly.dvd_map_of_isScalarTower κ₀ R₀ _) n).isAlgebraic)
  have h := linearIndependent_pow (K := R₀) (b.gen : R)
  rw [← hmin, Polynomial.natDegree_map, ← IntermediateField.minpoly_eq, b.natDegree_minpoly] at h
  have hL : L.LinearDisjoint R₀ := .of_basis_left b.basis (by simpa [Function.comp_def] using h)
  have := Fintype.linearIndependent_iff.1
    (hL.linearIndependent_right' (ha.comp (Subtype.val : s → ι) Subtype.val_injective))
    (fun i => ⟨_, IntermediateField.subset_adjoin κ₀ _ ⟨i, rfl⟩⟩)
    (by simpa [Algebra.smul_def] using hc) i
  simpa using congrArg Subtype.val this

variable [Algebra.EssFiniteType κ R] {x : R₀}
  (hx : ∀ f : R, ∃ a : R, D κ R f = a • D κ R (algebraMap R₀ R x))
include hx

theorem isSeparable_adjoin : Algebra.IsSeparable κ₀⟮x⟯ R := by
  let S := separableClosure κ₀⟮x⟯ R
  have hS (c : κ) : algebraMap κ R c ∈ S :=
    IsSeparable.tower_top κ₀⟮x⟯ ((Algebra.IsSeparable.isSeparable κ₀ c).map
      (IsScalarTower.toAlgHom κ₀ κ R) (algebraMap κ R).injective)
  let : Algebra κ S := ((algebraMap κ R).codRestrict S hS).toAlgebra
  have : IsScalarTower κ S R := .of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType S R := .of_comp κ S R
  have h₀ : D S R (algebraMap R₀ R x) = 0 :=
    (D S R).map_algebraMap (algebraMap κ₀⟮x⟯ S (IntermediateField.AdjoinSimple.gen κ₀ x))
  have h (f : R) : D S R f = 0 := by
    obtain ⟨a, ha⟩ := hx f
    simpa [h₀] using congrArg (KaehlerDifferential.map κ S R R) ha
  have hspan := span_range_derivation S R
  rw [Submodule.span_eq_bot.2 (Set.forall_mem_range.2 h)] at hspan
  have : Algebra.FormallyUnramified S R :=
    ⟨(Submodule.subsingleton_iff R).1 (subsingleton_of_bot_eq_top hspan)⟩
  have := Algebra.FormallyUnramified.isSeparable S R
  exact .trans κ₀⟮x⟯ S R

theorem genus_le_of_separating (hconst : ∀ a : R₀, IsAlgebraic κ₀ a → a ∈ (algebraMap κ₀ R₀).range)
    (hx₀ : D κ R (algebraMap R₀ R x) ≠ 0) : genus κ₀ R₀ ≤ genus κ R := by
  have := isSeparable_adjoin (κ₀ := κ₀) hx
  have := Algebra.isSeparable_tower_bot_of_isSeparable κ₀⟮x⟯ R₀ R
  have := Algebra.isSeparable_tower_top_of_isSeparable κ₀⟮x⟯ R₀ R
  have hspan : ⊤ ≤ R₀ ∙ D κ₀ R₀ x := by
    rw [← span_range_derivation, Submodule.span_le, Set.range_subset_iff]
    exact fun f => (Submodule.Quotient.mk_eq_zero _).1 (derivation_eq_zero_of_isSeparable (s := {x})
      ((R₀ ∙ D κ₀ R₀ x).mkQ.compDer (D κ₀ R₀)) (by simp) f)
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := κ₀) (M := regular κ₀ R₀)
  choose a ha using fun i => Submodule.mem_span_singleton.1 (hspan (Submodule.mem_top (x := (b i).1)))
  have h₁ : LinearIndependent κ₀ a :=
    .of_comp ((LinearMap.toSpanSingleton R₀ _ (D κ₀ R₀ x)).restrictScalars κ₀) (by
      simpa [Function.comp_def, ha] using b.linearIndependent.map' _ (regular κ₀ R₀).ker_subtype)
  have h₂ := (linearIndependent_algebraMap (κ := κ) (R := R) hconst h₁).map'
    ((LinearMap.toSpanSingleton R _ (D κ R (algebraMap R₀ R x))).restrictScalars κ)
    (LinearMap.ker_eq_bot.2 (smul_left_injective R hx₀))
  have h₃ : LinearIndependent κ fun i => (⟨_, Basic.map_mem_regular κ R (b i).2⟩ : regular κ R) :=
    .of_comp (regular κ R).subtype (by simpa [Function.comp_def, ← ha] using h₂)
  rw [genus, genus, ← b.mk_eq_rank'']
  exact h₃.cardinal_le_rank

end Separable

variable {κ : Type} [Field κ] [IsAlgClosed κ] {C : CurvesPositiveChar.Fn κ}

variable (p : ℕ) [hp : Fact p.Prime] [CharP κ p] {d : Derivation κ C.F C.F} {x : C.F} (hx : d x = 1)
include hp hx

theorem exists_pow_eq {a : C.F} (ha : d a = 0) : ∃ b, b ^ p = a := by
  obtain ⟨⟨t, ht⟩, ⟨K, hK⟩, -⟩ := CurvesPositiveChar.hs_holds p κ C d x hx
  obtain ⟨g, -, hg⟩ := (canonicalStep p κ C).2.1
  obtain ⟨c, hc, -⟩ := CurvesPositiveChar.operatorOnForms_of_connectionPower CurvesPositiveChar.hs_holds CurvesPositiveChar.scaledDerivative_holds p κ C d x hx g t K hg ht hK
  have hx₀ : x ≠ 0 := by rintro rfl; simp at hx
  have hmul : Function.Commute d (a * ·) := fun f => by simp [ha]
  refine ⟨c (a * x⁻¹) * x, ?_⟩
  rw [mul_pow, (hc _).1, hmul.iterate_left (p - 1) x⁻¹, ← mul_neg, ← (hc _).1,
    (hc x⁻¹).2.2.2.1.2 ⟨x, by simp [hx]⟩]
  simp [hx₀]

theorem exists_separable_ringHom {R₀ : Type} [Field R₀] (φ : R₀ →+* C.F) {t : R₀}
    {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ C.F} (ht : ord V (φ t) ≠ 0) : ∃ (ψ : R₀ →+* C.F) (y : R₀), d (ψ y) ≠ 0 := by
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap κ C.F).injective p
  by_contra! h
  have hdvd (n : ℕ) : ∀ ψ : R₀ →+* C.F, (p : ℤ) ^ n ∣ ord V (ψ t) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro ψ
      choose r hr using fun y => exists_pow_eq p hx (h ψ y)
      have hr' (y) : frobenius C.F p (r y) = ψ y := hr y
      have inj := frobenius_inj C.F p
      rw [← hr, ord_pow, pow_succ']
      exact mul_dvd_mul_left _ (ih
        { toFun := r
          map_one' := inj (by simp only [hr', map_one])
          map_zero' := inj (by simp only [hr', map_zero])
          map_mul' _ _ := inj (by simp only [hr', map_mul])
          map_add' _ _ := inj (by simp only [hr', map_add]) })
  exact ht (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdvd (ord V (φ t)).natAbs φ)
    (by simpa using Nat.lt_pow_self hp.out.one_lt))

theorem genus_le {κ₀ R₀ : Type} [Field κ₀] [Field R₀] [Algebra κ₀ R₀] [PerfectField κ₀]
    (hκ₀ : ∀ a : κ₀, IsIntegral ℤ a) (hκ : ∀ a : κ, IsIntegral ℤ a)
    (hconst : ∀ a : R₀, IsAlgebraic κ₀ a → a ∈ (algebraMap κ₀ R₀).range) (φ : R₀ →+* C.F) :
    genus κ₀ R₀ ≤ genus κ C.F := by
  by_cases! h : ∀ (t : R₀) (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ C.F), ord V (φ t) = 0
  · have hsurj : Function.Surjective (algebraMap κ₀ R₀) := fun t => by
      obtain ⟨c, hc⟩ := const_of_regular fun V => (h t V).ge
      have : IsIntegral ℤ (φ t) := hc ▸ (hκ c).algebraMap
      exact hconst t ((isIntegral_algHom_iff φ.toIntAlgHom φ.injective).1 this).tower_top.isAlgebraic
    have := subsingleton_of_surjective κ₀ R₀ hsurj
    simp [genus]
  obtain ⟨t, V, ht⟩ := h
  obtain ⟨ψ, y, hy⟩ := exists_separable_ringHom p hx φ ht
  let := ψ.toAlgebra
  let := (ψ.comp (algebraMap κ₀ R₀)).toAlgebra
  have : IsScalarTower κ₀ R₀ C.F := .of_algebraMap_eq fun _ => rfl
  have hmem (c : κ₀) : algebraMap κ₀ C.F c ∈ (algebraMap κ C.F).fieldRange :=
    (Canonical.isCurve C).const _ (IsIntegral.algebraMap (B := C.F) (hκ₀ c)).tower_top.isAlgebraic
  let e := (algebraMap κ C.F).rangeRestrictFieldEquiv
  let := (e.symm.toRingHom.comp ((algebraMap κ₀ C.F).codRestrict _ hmem)).toAlgebra
  have : IsScalarTower κ₀ κ C.F :=
    .of_algebraMap_eq fun c => congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem c⟩).symm
  have : Algebra.IsIntegral κ₀ κ := ⟨fun c => (hκ c).tower_top⟩
  have := (CurvesPositiveChar.essFiniteType_and_trdeg_eq_one₂ (k := κ) (F := C.F)).1
  have hψ : algebraMap R₀ C.F y = ψ y := rfl
  refine genus_le_of_separating (x := y) (fun f => ⟨d f / d (ψ y), ?_⟩) hconst fun h => hy ?_
  · exact (Canonical.coeff p hx).injective (by simp [hψ, hy])
  · simpa [hψ] using congrArg (Canonical.coeff p hx) h

end GenusBound

end MainClauses.AnabelianReciprocity.PadicSection.Covers

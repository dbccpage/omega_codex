import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.BiquadraticBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.ConjugateSelfTwists
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
namespace NonUnitaryCyclicLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open Polynomial in
theorem eulerPoly_add₆ (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by simp [eulerPolynomial₂]
open Polynomial in
theorem eulerPoly_cons₄ (a : ℂ) (s : Multiset ℂ) : eulerPolynomial₂ (a ::ₘ s) = (1 - C a * X) * eulerPolynomial₂ s := by simp [eulerPolynomial₂]
theorem eulerPoly_bind {ι : Type} (s : Multiset ι) (f : ι → Multiset ℂ) : eulerPolynomial₂ (s.bind f) = (s.map fun i => eulerPolynomial₂ (f i)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a s ih => simp [Multiset.cons_bind, eulerPoly_add₆, ih]
open Polynomial in
theorem expand_scale (f : ℕ) (c : ℂ) (s : Multiset ℂ) :
    expand ℂ f (eulerPolynomial₂ (s.map (c ^ f * ·))) = (expand ℂ f (eulerPolynomial₂ s)).comp (C c * X) := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a s ih =>
    rw [Multiset.map_cons, eulerPoly_cons₄, eulerPoly_cons₄, map_mul (expand ℂ f), map_mul (expand ℂ f), ih, mul_comp]
    congr 1
    simp only [map_sub, map_one, map_mul (expand ℂ f), expand_C, expand_X, sub_comp, one_comp, mul_comp, C_comp, X_comp, pow_comp]
    simp only [mul_pow, C_mul, C_pow]
    ring
theorem satake_isobaric_add₃ {k : Fld} [NumberField k] (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) : satI (A + B) v = satI A v + satI B v := by simp [satI]
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem inducedEulerFactor_add (h : k ≤ k') (A B : Isob k') (v : AutomorphicTensorProduct.Pl k) : CMBaseChange.inducedEulerFactor h (A + B) v = CMBaseChange.inducedEulerFactor h A v * CMBaseChange.inducedEulerFactor h B v := by
  simp only [CMBaseChange.inducedEulerFactor, ← Finset.prod_mul_distrib, satake_isobaric_add₃, eulerPoly_add₆, map_mul]
theorem inducedEulerFactor_zero (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : CMBaseChange.inducedEulerFactor h (0 : Isob k') v = 1 := by
  simp [CMBaseChange.inducedEulerFactor, satI, eulerPolynomial₂]
theorem inducedEulerFactor_eq_prod (h : k ≤ k') (B : Isob k') (v : AutomorphicTensorProduct.Pl k) : CMBaseChange.inducedEulerFactor h B v = (B.map fun ξ => CMBaseChange.inducedEulerFactor h {ξ} v).prod := by
  induction B using Multiset.induction_on with
  | empty => simp [inducedEulerFactor_zero]
  | cons a s ih => rw [← Multiset.singleton_add, inducedEulerFactor_add, ih, Multiset.singleton_add, Multiset.map_cons, Multiset.prod_cons]
theorem spherical_absTwist {B : Isob k} {v} (y : ℝ) (s : SphI B v) : SphI (twA y B) v := fun π m => by
  obtain ⟨ξ, mξ, rfl⟩ := Multiset.mem_map.1 m
  exact AutomorphicTensorProduct.Sl.sph_abs _ (s ξ mξ)
theorem spherical_unitaryNormalization {ρ : CF k} {v} (h : (ρ.f.loc v).Sph) : SphI {U ρ} v := isobaric_spherical_singleton_iff.2 (AutomorphicTensorProduct.Sl.sph_abs _ h)
theorem twU (I : AutomorphicTensorProduct.In) {ρ₀ : CF k} (y : ℝ) {v} (s : SphI {ρ₀} v) :
    SphI {twF y ρ₀} v := isobaric_spherical_singleton_iff.2 (AutomorphicTensorProduct.Sl.sph_abs _ (isobaric_spherical_singleton_iff.1 s))
theorem bc1 (I : AutomorphicTensorProduct.In) (h : k ≤ k') (ρ₀ : CF k) {B : Isob k'} (y : ℝ) (w : AutomorphicTensorProduct.Pl k') (b : SphI B w) (d : SphI {ρ₀} (und h w))
    (a : satI B w = (satI {ρ₀} (und h w)).map (· ^ fd h w)) :
    satI (twA y B) w = (satI {twF y ρ₀} (und h w)).map (· ^ fd h w) := by
  rw [isobaricSatake_absTwist I y b (spherical_absTwist y b), a, AutomorphicTensorProduct.isobaric_satake_singleton, AutomorphicTensorProduct.isobaric_satake_singleton]
  have q := sat_twAbs I ρ₀.2 (v := und h w) y (isobaric_spherical_singleton_iff.1 d) (isobaric_spherical_singleton_iff.1 (twU I y d))
  have e' : sat ((twF y ρ₀).f.loc (und h w)) = _ := q
  rw [e', Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun α _ => ?_
  simp only [Function.comp, mul_pow]
  rw [qv_eq_qv_placeUnder_pow_residueDegree h w, cpow_pow (SymplecticTransfer.residueCard_pos₃ _)]
open Polynomial in
theorem eulerPoly_map_mul₄ (c : ℂ) (s : Multiset ℂ) : eulerPolynomial₂ (s.map (c * ·)) = (eulerPolynomial₂ s).comp (C c * X) := by
  simpa using expand_scale 1 c s
theorem unitary_unitaryNormalization (ρ : CF k) : AutomorphicTensorProduct.Unit ({U ρ} : Isob k) := fun π m => by
  rw [Multiset.mem_singleton.1 m]; exact unitaryNormalisation_unitary ρ
theorem ai1 (I : AutomorphicTensorProduct.In) (h : k ≤ k') (ξ₀ : CF k') {A₀ : Isob k} (y : ℝ) (v : AutomorphicTensorProduct.Pl k) (sA : SphI A₀ v)
    (hs : ∀ w, und h w = v → SphI {ξ₀} w) (e : eulerPolynomial₂ (satI A₀ v) = CMBaseChange.inducedEulerFactor h {ξ₀} v) :
    eulerPolynomial₂ (satI (twA y A₀) v) = CMBaseChange.inducedEulerFactor h {twF y ξ₀} v := by
  rw [isobaricSatake_absTwist I y sA (spherical_absTwist y sA), eulerPoly_map_mul₄, e, CMBaseChange.inducedEulerFactor, CMBaseChange.inducedEulerFactor, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun w m => ?_
  have uw : und h w = v := BaseChangeAndInduction.mem_placesOver₆.1 m
  have d := hs w uw
  have q := sat_twAbs I ξ₀.2 (v := w) y (isobaric_spherical_singleton_iff.1 d) (isobaric_spherical_singleton_iff.1 (twU I y d))
  have e' : sat ((twF y ξ₀).f.loc w) = _ := q
  have st : satI {twF y ξ₀} w = (satI {ξ₀} w).map (((SymplecticTransfer.qv v : ℂ) ^ (-(y : ℂ))) ^ fd h w * ·) := by
    rw [AutomorphicTensorProduct.isobaric_satake_singleton, AutomorphicTensorProduct.isobaric_satake_singleton, e']
    refine Multiset.map_congr rfl fun α _ => ?_
    rw [qv_eq_qv_placeUnder_pow_residueDegree h w, cpow_pow (SymplecticTransfer.residueCard_pos₃ _), uw]
  rw [st, expand_scale]
end
theorem nonunitary_cyclic_lifts (I : AutomorphicTensorProduct.In) (ha : WXa) (hb : WXb) : NonUnitaryIsobaricCyclicTransfer := by
  intro k k' _ _ d s σ η C hd
  refine ⟨fun hAll A => ?_, fun hAll B => ?_⟩
  · have H : ∀ ρ : CF k, ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC C.le {U ρ} A' := fun ρ =>
      let ⟨A', u, w, _⟩ := hAll (U ρ) (unitaryNormalisation_unitary ρ); ⟨A', u, w⟩
    choose Bρ uB wB using H
    have W := TotallyRealFunctoriality.T3.weakBaseChange_sumTwistedBaseChange I C.le (Bρ := Bρ) (A := A) fun ρ _ => wB ρ
    refine ⟨sumTwistedBaseChange Bρ A, BaseChangeAndInduction.rank_eq_of_weakBaseChange I.glob W, fun uA π m => ?_, fun w hw => ?_⟩
    · obtain ⟨ρ, mρ, ξ, mξ, rfl⟩ := exists_of_mem_sumTwistedBaseChange m
      rw [TotallyRealFunctoriality.T3.realExponent_eq_zero_of_unitary (uA ρ mρ), AutomorphicTensorProduct.absTwist_cuspForm_zero]; exact uB ρ ξ mξ
    · have X : ∀ ρ ∈ A, SphI (Bρ ρ) w ∧ satI (Bρ ρ) w = (satI {U ρ} (und C.le w)).map (· ^ fd C.le w) := fun ρ m =>
        (hb k k' d s σ η C hd {U ρ} (Bρ ρ) w (unitary_unitaryNormalization ρ) (uB ρ) (wB ρ)).1 (spherical_unitaryNormalization (hw ρ m))
      refine ⟨fun π m => ?_, ?_⟩
      · obtain ⟨ρ, mρ, ξ, mξ, rfl⟩ := exists_of_mem_sumTwistedBaseChange m
        exact AutomorphicTensorProduct.Sl.sph_abs _ ((X ρ mρ).1 ξ mξ)
      · rw [sumTwistedBaseChange, isobaricSatake_bind, satI, Multiset.map_bind]
        refine Multiset.bind_congr fun ρ m => ?_
        have := bc1 I C.le (U ρ) (yy ρ) w (X ρ m).1 (spherical_unitaryNormalization (hw ρ m)) (X ρ m).2
        rwa [absTwist_unitaryPart, AutomorphicTensorProduct.isobaric_satake_singleton] at this
  · have H : ∀ ξ : CF k', ∃ A, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction C.le {U ξ} A := fun ξ =>
      let ⟨A, u, w, _⟩ := hAll (U ξ) (unitaryNormalisation_unitary ξ); ⟨A, u, w⟩
    choose Aξ uA wA using H
    refine ⟨B.bind fun ξ => twA (yy ξ) (Aξ ξ), fun uB π m => ?_, fun v hU hS => ?_⟩
    · obtain ⟨ξ, mξ, m'⟩ := Multiset.mem_bind.1 m
      obtain ⟨x, mx, rfl⟩ := Multiset.mem_map.1 m'
      rw [TotallyRealFunctoriality.T3.realExponent_eq_zero_of_unitary (uB ξ mξ), AutomorphicTensorProduct.absTwist_cuspForm_zero]; exact uA ξ x mx
    · have X : ∀ ξ ∈ B, SphI (Aξ ξ) v ∧ eulerPolynomial₂ (satI (Aξ ξ) v) = CMBaseChange.inducedEulerFactor C.le {U ξ} v := fun ξ m =>
        ha k k' C.le {U ξ} (Aξ ξ) v (unitary_unitaryNormalization ξ) (uA ξ) (wA ξ) hU fun w e => spherical_unitaryNormalization (hS w e ξ m)
      refine ⟨fun π m => ?_, ?_⟩
      · obtain ⟨ξ, mξ, m'⟩ := Multiset.mem_bind.1 m
        obtain ⟨x, mx, rfl⟩ := Multiset.mem_map.1 m'
        exact AutomorphicTensorProduct.Sl.sph_abs _ ((X ξ mξ).1 x mx)
      · rw [isobaricSatake_bind, eulerPoly_bind, inducedEulerFactor_eq_prod]
        congr 1
        refine Multiset.map_congr rfl fun ξ m => ?_
        have := ai1 I C.le (U ξ) (yy ξ) v (X ξ m).1 (fun w e => spherical_unitaryNormalization (hS w e ξ m)) (X ξ m).2
        rwa [absTwist_unitaryPart] at this
end NonUnitaryCyclicLifts
end SolubleTowers

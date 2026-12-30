import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.LocalFields.Completions.LocalDegreeAndNorms
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.CuspFormsFromIsobaric
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.LocalDegreesAndTwists
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem prod_one_sub {ζ : ℂ} {d : ℕ} (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) (t : ℂ) :
    ∏ j ∈ Finset.range d, (1 - ζ ^ j * t) = 1 - t ^ d := by
  have := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hζ hd (a := t ^ d) (α := t) rfl)
  simpa [Polynomial.eval_prod] using this.symm
theorem inner {ζ : ℂ} {d : ℕ} (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) (a x : ℂ) (B : Multiset ℂ) :
    ∏ j ∈ Finset.range d, (B.map fun b => 1 - a * ζ ^ j * b * x).prod = (B.map fun b => 1 - a ^ d * (b * x) ^ d).prod := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Finset.prod_mul_distrib, ih]
    congr 1
    rw [← mul_pow, ← mul_assoc, ← prod_one_sub hd hζ (a * b * x)]
    exact Finset.prod_congr rfl fun j _ => by ring_nf
theorem orbit {ζ : ℂ} {d : ℕ} (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) (x : ℂ) (S B : Multiset ℂ) :
    ∏ j ∈ Finset.range d, (eulerPolynomial₂ (tens (S.map (· * ζ ^ j)) B)).eval x =
      ((S.map (· ^ d)).map fun t => (B.map fun b => 1 - t * (b * x) ^ d).prod).prod := by
  induction S using Multiset.induction_on with
  | empty => simp [tens, UnitarityOfLifts.eval_eulerPoly]
  | cons a S ih =>
    simp only [UnitarityOfLifts.eval_eulerPoly] at ih ⊢
    simp only [tens, Multiset.map_cons, Multiset.cons_bind, Multiset.map_add, Multiset.prod_add, Finset.prod_mul_distrib,
      Multiset.prod_cons, Multiset.map_map, Function.comp]
    simp only [tens, Multiset.map_map, Function.comp] at ih
    rw [ih, ← inner hd hζ]
theorem fam_eq {ζ : ℂ} {d : ℕ} (hd : 0 < d) (S S' B : Multiset ℂ)
    (h : S = S' ∨ (IsPrimitiveRoot ζ d ∧ S.map (· ^ d) = S'.map (· ^ d))) :
    ∏ j ∈ Finset.range d, eulerPolynomial₂ (tens (S.map (· * ζ ^ j)) B) = ∏ j ∈ Finset.range d, eulerPolynomial₂ (tens (S'.map (· * ζ ^ j)) B) := by
  rcases h with rfl | ⟨p, e⟩
  · rfl
  · refine Polynomial.funext fun x => ?_
    rw [Polynomial.eval_prod, Polynomial.eval_prod, orbit hd p, orbit hd p, e]
variable {k : Fld} [NumberField k]
theorem placeUnder_refl₇ (w : AutomorphicTensorProduct.Pl k) : und (le_refl k) w = w := by
  refine placeUnder_eq_iff_comap₂.2 (Ideal.ext fun x => ?_)
  rw [Ideal.mem_comap]
  exact iff_of_eq (congrArg (· ∈ w.asIdeal) (RingOfIntegers.ext rfl))
theorem placesOver_refl₆ (v : AutomorphicTensorProduct.Pl k) : ov (le_refl k) v = {v} := by
  ext w; rw [mem_placesOver₆, placeUnder_refl₇, Finset.mem_singleton]
theorem fd_rfl (w : AutomorphicTensorProduct.Pl k) : fd (le_refl k) w = 1 := by
  rw [fd, placeUnder_refl₇]; simpa using Nat.log_pow (one_lt_absNorm w) 1
def pr (a b : CF k) (ua : a.f.Unitary) (ub : b.f.Unitary) : UnitaryCuspFormPair k :=
  { K := k, le := le_refl k, a := a, b := b, ua := ua, ub := ub }
theorem eulerFactor_pair_eq_tensor_satake (a b : CF k) (ua ub) (v : AutomorphicTensorProduct.Pl k) :
    (pr a b ua ub).eul v = eulerPolynomial₂ (tens (sat (a.f.loc v)) (sat (b.f.loc v))) := by
  show ∏ w ∈ ov (le_refl k) v, _ = _
  rw [placesOver_refl₆, Finset.prod_singleton]
  show expand ℂ (fd (le_refl k) v) _ = _
  rw [fd_rfl, expand_one]; rfl
end SimpleTraceFormula.LocalDegreesAndTwists
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.LocalDegreesAndTwists
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k} {n : ℕ}
theorem unitary_heckeCharacter_pow (C : CycExt k k' d s σ η) (hd : d.Prime) (j : ℕ) : BaseChangeAndInduction.UH (η.pow j) := fun a => by
  have h : ‖(η.χ a : ℂ)‖ = 1 := by
    have := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (eta_pow C hd a)
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne_zero).1 this
  simp [Hecke.pow, h]
def heckePowerTwistForm (π : Cusp k (Fin n)) (hn : 0 < n) (η : Hecke k) (j : ℕ) : CF k := cf (π.tw (η.pow j)) hn
theorem sat_pow (hG : BaseChangeAndInduction.Glob) (π : Cusp k (Fin n)) (hn : 0 < n) (η : Hecke k) (v : AutomorphicTensorProduct.Pl k) (j : ℕ) (s : (π.loc v).Sph)
    (s' : ((π.tw (η.pow j)).loc v).Sph) :
    sat ((π.tw (η.pow j)).loc v) = (sat (π.loc v)).map (· * ((η.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) ^ j) := by
  rw [BaseChangeAndInduction.SupportCharacterSeparation.sat_tw hG π hn _ s s']
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [Hecke.loc_apply, Hecke.loc_apply]
  simp [Hecke.pow]
theorem fam_good (hG : BaseChangeAndInduction.Glob) (C : CycExt k k' d s σ η) (hd : d.Prime) (τ τ' : Cusp k (Fin n)) (hn : 0 < n) (b : CF k) (ub)
    (u : ∀ j : ℕ, (heckePowerTwistForm τ hn η j).f.Unitary) (u' : ∀ j : ℕ, (heckePowerTwistForm τ' hn η j).f.Unitary)
    (H : ∀ᶠ w : AutomorphicTensorProduct.Pl k' in cofinite, (sat (τ.loc (und C.le w))).map (· ^ fd C.le w) = (sat (τ'.loc (und C.le w))).map (· ^ fd C.le w)) :
    ∀ᶠ v in cofinite, ∏ i : Fin d, (pr (heckePowerTwistForm τ' hn η i) b (u' i) ub).eul v = ∏ i : Fin d, (pr (heckePowerTwistForm τ hn η i) b (u i) ub).eul v := by
  have sj : ∀ π : Cusp k (Fin n), ∀ᶠ v in cofinite, ∀ j : Fin d, ((π.tw (η.pow (j : ℕ))).loc v).Sph := fun π =>
    eventually_all.2 fun j => BaseChangeAndInduction.SupportCharacterSeparation.sph_ae hG _ hn
  filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae η, sj τ, sj τ', BaseChangeAndInduction.SupportCharacterSeparation.sph_ae hG τ hn, BaseChangeAndInduction.SupportCharacterSeparation.sph_ae hG τ' hn, BaseChangeAndInduction.ev_ov'.1 H] with v hU a a' s s' hv
  simp only [eulerFactor_pair_eq_tensor_satake]
  rw [Fin.prod_univ_eq_prod_range (fun j => eulerPolynomial₂ (tens (sat ((heckePowerTwistForm τ' hn η j).f.loc v)) (sat (b.f.loc v)))) d,
    Fin.prod_univ_eq_prod_range (fun j => eulerPolynomial₂ (tens (sat ((heckePowerTwistForm τ hn η j).f.loc v)) (sat (b.f.loc v)))) d]
  have e1 : ∀ j ∈ Finset.range d, eulerPolynomial₂ (tens (sat ((heckePowerTwistForm τ hn η j).f.loc v)) (sat (b.f.loc v))) =
      eulerPolynomial₂ (tens ((sat (τ.loc v)).map (· * ((η.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) ^ j)) (sat (b.f.loc v))) := fun j hj => by
    rw [← sat_pow hG τ hn η v j s (a ⟨j, Finset.mem_range.1 hj⟩)]; rfl
  have e2 : ∀ j ∈ Finset.range d, eulerPolynomial₂ (tens (sat ((heckePowerTwistForm τ' hn η j).f.loc v)) (sat (b.f.loc v))) =
      eulerPolynomial₂ (tens ((sat (τ'.loc v)).map (· * ((η.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) ^ j)) (sat (b.f.loc v))) := fun j hj => by
    rw [← sat_pow hG τ' hn η v j s' (a' ⟨j, Finset.mem_range.1 hj⟩)]; rfl
  rw [Finset.prod_congr rfl e1, Finset.prod_congr rfl e2]
  obtain ⟨w, hw⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ C.le v
  have e := hv w hw
  rw [hw] at e
  refine fam_eq hd.pos _ _ _ ?_
  rcases loc_case C hd hw hU with f | ⟨f, p⟩
  · rw [f] at e
    left; simpa using e.symm
  · rw [f] at e
    exact .inr ⟨p, e.symm⟩
end SimpleTraceFormula.LocalDegreesAndTwists
namespace SimpleTraceFormula
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct SimpleTraceFormula.LocalDegreesAndTwists
theorem fib (hP : BaseChangeAndInduction.PoleOrderAtOneComparison) (_hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (hG : BaseChangeAndInduction.Glob) : WeakBaseChangeFibres := fun k k' _ _ d s σ η C hd n τ τ' hn u u' H => by
  have ut : ∀ (π : Cusp k (Fin n)), π.Unitary → ∀ j : ℕ, (heckePowerTwistForm π hn η j).f.Unitary := fun π hπ j =>
    BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary π _ (unitary_heckeCharacter_pow C hd j) hπ
  have ub : (cf τ.dual hn).f.Unitary := u.dual
  have E := fam_good hG C hd τ τ' hn (cf τ.dual hn) ub (ut τ u) (ut τ' u') H
  have cnt := hP k (Fin d) (Fin d) _ _ E
  have p0 : (pr (heckePowerTwistForm τ hn η (⟨0, hd.pos⟩ : Fin d)) (cf τ.dual hn) (ut τ u _) ub).Pole := by
    have e : τ.tw (η.pow ((0 : ℕ) : ℤ)) = τ := PotentialAutomorphyCyclicTowers.tw_one τ fun x => by simp [Hecke.pow]
    show dualI {cf (τ.tw (η.pow ((0 : ℕ) : ℤ))) hn} = {cf τ.dual hn}
    rw [e]; rfl
  have pos : 0 < (Finset.univ.filter fun i : Fin d => (pr (heckePowerTwistForm τ hn η i) (cf τ.dual hn) (ut τ u i) ub).Pole).card :=
    Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, p0⟩⟩
  rw [← cnt] at pos
  obtain ⟨j, hj⟩ := Finset.card_pos.1 pos
  have hp : dualI {cf (τ'.tw (η.pow ((j : ℕ) : ℤ))) hn} = {cf τ.dual hn} := (Finset.mem_filter.1 hj).2
  have e' : (τ'.tw (η.pow ((j : ℕ) : ℤ))).dual = τ.dual := cuspForm_isobaric_injective (h := hn) (h' := hn) (Multiset.singleton_inj.1 hp)
  have e2 : τ'.tw (η.pow ((j : ℕ) : ℤ)) = τ := by
    rw [← Cusp.dual_dual (τ'.tw _), e', Cusp.dual_dual]
  have e3 := congrArg Subtype.val e2
  rw [Cusp.tw_val] at e3
  refine ⟨(d - 1) * j, ?_⟩
  rw [← e3, ← Submodule.map_comp]
  conv_lhs => rw [← Submodule.map_id τ'.1]
  congr 1
  refine LinearMap.ext fun f => funext fun g => ?_
  have c1 : ((η.χ (adelicDet g) : ℂˣ) : ℂ) ^ d = 1 := by
    have := congrArg (fun z : ℂˣ => (z : ℂ)) (eta_pow C hd (adelicDet g))
    simpa using this
  have c2 : ((η.χ (adelicDet g) : ℂˣ) : ℂ) ^ ((d - 1) * (j : ℕ)) * ((η.χ (adelicDet g) : ℂˣ) : ℂ) ^ (j : ℕ) = 1 := by
    rw [← pow_add, show (d - 1) * (j : ℕ) + j = d * j by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := hd.pos; omega⟩
      simp; ring, pow_mul, c1, one_pow]
  simp only [LinearMap.comp_apply, mulFn, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Hecke.pow]
  have c3 : (η.χ ^ (((j : ℕ) : ℤ))) (adelicDet g) = η.χ (adelicDet g) ^ (j : ℕ) := by
    simp
  rw [c3, Units.val_pow_eq_pow_val, ← mul_assoc, c2, one_mul]
end SimpleTraceFormula
end
end

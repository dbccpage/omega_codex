import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.GammaRelationTransitivity
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.EulerFactors
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.PartialLFunctions
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open Polynomial
variable {k : Fld} [NumberField k]
structure Tr (k : Fld) where
  K : Fld
  [nf : NumberField K]
  le : k ≤ K
  A : Isob K
  B : Isob K
  uA : AutomorphicTensorProduct.Unit A
  uB : AutomorphicTensorProduct.Unit B
attribute [instance] Tr.nf
def Tr.eul (t : Tr k) (v : AutomorphicTensorProduct.Pl k) : ℂ[X] := ∏ w ∈ ov t.le v, expand ℂ (fd t.le w) (eulerPolynomial₂ (tens (satI t.A w) (satI t.B w)))
def Tr.gam (t : Tr k) (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)) (s : ℂ) : ℂ := ∏ w ∈ ov t.le v, isobaricTwistedLocalGamma t.A t.B w (cN t.le w χ) s
theorem Tr.uD (t : Tr k) : AutomorphicTensorProduct.Unit (dualI (dualI t.B)) := by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual]; exact t.uB
abbrev Tr.ix (t : Tr k) : Type := Fin (BaseChangeAndInduction.LocalBaseChange₃.IsobaricDualPairList t.A (dualI t.B)).length
def Tr.fam (t : Tr k) : t.ix → UnitaryCuspFormPair k := BaseChangeAndInduction.LocalBaseChange₃.fam t.le t.A (dualI t.B) t.uA t.uD
theorem Tr.fam_eul (t : Tr k) (v : AutomorphicTensorProduct.Pl k) : ∏ i, (t.fam i).eul v = t.eul v := by
  have := BaseChangeAndInduction.LocalBaseChange₃.fam_eul t.le t.A (dualI t.B) t.uA t.uD v
  rwa [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual] at this
theorem Tr.fam_gam (I : In) (t : Tr k) (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)) (c : Continuous χ) :
    MeromorphicEq (fun s => ∏ i, (t.fam i).gam v χ s) (t.gam v χ) := by
  have := BaseChangeAndInduction.LocalBaseChange₃.fam_gam I.glob t.le t.A (dualI t.B) t.uA t.uD v χ c
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual] at this
  refine this.trans (MeromorphicEq.of_eq fun s => Finset.prod_congr rfl fun w hw => ?_)
  rw [isobaricTwistedLocalGamma, multisetGamma_map_twist_comm (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w) (BaseChangeAndInduction.continuous_compNorm (BaseChangeAndInduction.mem_placesOver₆.1 hw) c) (BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport _ w) (BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport _ w)]
theorem prod_list {α M : Type*} [CommMonoid M] (S : Multiset α) (f : α → M) :
    ∏ i : Fin S.toList.length, f (S.toList.get i) = (S.map f).prod := by
  simp only [List.get_eq_getElem]
  rw [Fin.prod_univ_fun_getElem S.toList f, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
theorem gammaFactor_prod_family_eq_const_mul (I : In) (M N : Multiset (Tr k))
    (e : ∀ᶠ v in cofinite, (M.map fun t => t.eul v).prod = (N.map fun t => t.eul v).prod) (v : AutomorphicTensorProduct.Pl k) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ χ : Chr (ptV k v), Continuous χ →
      MeromorphicEq (fun s => (M.map fun t => t.gam v χ s).prod) fun s => c * (N.map fun t => t.gam v χ s).prod := by
  have E : ∀ (S : Multiset (Tr k)) v, ∏ i : (Σ i : Fin S.toList.length, (S.toList.get i).ix), ((S.toList.get i.1).fam i.2).eul v =
      (S.map fun t => t.eul v).prod := fun S v => by
    rw [Fintype.prod_sigma, ← prod_list]; exact Finset.prod_congr rfl fun i _ => Tr.fam_eul _ v
  have Gm : ∀ (S : Multiset (Tr k)) (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq
      (fun s => ∏ i : (Σ i : Fin S.toList.length, (S.toList.get i).ix), ((S.toList.get i.1).fam i.2).gam v χ s)
      fun s => (S.map fun t => t.gam v χ s).prod := fun S χ c => by
    refine (MeromorphicEq.of_eq fun s => Fintype.prod_sigma _).trans (MeromorphicEq.trans ?_ (MeromorphicEq.of_eq fun s => prod_list S fun t => t.gam v χ s))
    exact MeromorphicEq.prod _ fun i _ => Tr.fam_gam I _ v χ c
  obtain ⟨c, c0, -, hc, -⟩ := I.gammaComparisonOverExtensions₂ k _ _ (fun i : (Σ i : Fin M.toList.length, (M.toList.get i).ix) => (M.toList.get i.1).fam i.2)
    (fun i : (Σ i : Fin N.toList.length, (N.toList.get i).ix) => (N.toList.get i.1).fam i.2) (e.mono fun v ev => by rw [E, E, ev])
  exact ⟨c v, c0 v, fun χ hχ => (Gm M χ hχ).symm.trans ((hc v χ hχ).trans (MeromorphicEq.rfl.mul (Gm N χ hχ)))⟩
theorem shift_congr {g : ℂ → ℂ} {φ : ℂ → ℂ} (per : ∀ z z', φ z = φ z' → MeromorphicEq (fun s => g (s + z)) fun s => g (s + z'))
    (Z Z' : Multiset ℂ) (e : Z.map φ = Z'.map φ) :
    MeromorphicEq (fun s => (Z.map fun z => g (s + z)).prod) fun s => (Z'.map fun z => g (s + z)).prod := by
  induction Z using Multiset.induction_on generalizing Z' with
  | empty => rw [Multiset.map_zero, eq_comm, Multiset.map_eq_zero] at e; subst e; exact MeromorphicEq.rfl
  | cons a Z ih =>
    obtain ⟨a', m, ea⟩ := Multiset.mem_map.1 (e ▸ Multiset.mem_map_of_mem φ (Multiset.mem_cons_self a Z))
    obtain ⟨Z'', rfl⟩ := Multiset.exists_cons_of_mem m
    rw [Multiset.map_cons, Multiset.map_cons, ea, Multiset.cons_inj_right] at e
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (per _ _ ea.symm).mul (ih _ e)
theorem eul_roots {K : Fld} [NumberField K] (h : k ≤ K) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl K} (hw : und h w = v) (z : ℂ) :
    eulerPolynomial₂ (((Finset.range (fd h w)).val.map fun j => z + sh v (fd h w) j).map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) =
      expand ℂ (fd h w) (eulerPolynomial₂ {(SymplecticTransfer.qv w : ℂ) ^ (-z)}) := by
  have f0 := BaseChangeAndInduction.fd_pos h w
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  have := BaseChangeAndInduction.Ai.prod_root (isPrimitiveRoot_unramifiedShift_of_ne_zero v f0.ne') f0 ((SymplecticTransfer.qv v : ℂ) ^ (-z))
  have e : (SymplecticTransfer.qv w : ℂ) ^ (-z) = ((SymplecticTransfer.qv v : ℂ) ^ (-z)) ^ fd h w := by
    rw [BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, hw, BaseChangeAndInduction.Ai.cpow_pow_real _ (SymplecticTransfer.residueCard_pos₃ v), Complex.cpow_nat_mul]
  simp only [eulerPolynomial₂, Multiset.map_map, Function.comp_def, Multiset.map_singleton, Multiset.prod_singleton, map_sub, map_one,
    map_mul, expand_C, expand_X, e]
  rw [← this]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [neg_add, Complex.cpow_add _ _ q0, neg_sh, Complex.cpow_nat_mul]
end CMBaseChange

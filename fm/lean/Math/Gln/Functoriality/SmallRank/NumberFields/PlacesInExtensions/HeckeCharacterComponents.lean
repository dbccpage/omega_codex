import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.GammaDivisor
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']
theorem localCharacter_apply (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) (b) : lch χ v b = χ.χ (localIdeleEmbedding₂ v b) := AutomorphicRepresentationsGL.Hecke.loc_apply χ v b
theorem continuous_heckeChar_localChar (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : Continuous (lch χ v) := AutomorphicRepresentationsGL.Hecke.loc_cont χ v
theorem localCharacter_mul (χ χ' : Hecke k) (v : AutomorphicTensorProduct.Pl k) : lch (χ.mul χ') v = lch χ v * lch χ' v :=
  MonoidHom.ext fun b => LocalCoefficients.Lift.mul_loc χ χ' v b
theorem localCharacter_zpow (χ : Hecke k) (n : ℤ) (v : AutomorphicTensorProduct.Pl k) : lch (χ.pow n) v = lch χ v ^ n :=
  MonoidHom.ext fun b => (LocalCoefficients.Lift.pow_loc χ n v b).trans rfl
theorem localCharacter_npow (χ : Hecke k) (n : ℕ) (v : AutomorphicTensorProduct.Pl k) : lch (χ.pow n) v = lch χ v ^ n := by
  exact (localCharacter_zpow χ n v).trans (zpow_natCast (lch χ v) n)
theorem norm_localCharacter_eq_one {χ : Hecke k} (u : UH χ) (v : AutomorphicTensorProduct.Pl k) (b) : ‖((lch χ v b : ℂˣ) : ℂ)‖ = 1 := by
  rw [localCharacter_apply]; exact u _
theorem localCharacter_nmH_eq_characterCompNorm {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und h w = v) (χ : Hecke k) :
    lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) w = cN h w (lch χ v) := by
  subst hw
  ext b
  let _ := (incl h).toAlgebra
  have hm : w ∈ AutomorphicRepresentationsGL.placesOver₃ k' (und h w) := mem_placesOver₆.2 rfl
  exact congrArg Units.val (AutomorphicRepresentationsGL.Hecke.hecke_norm_local (L := k') χ hm b)
def ptT (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') (v : AutomorphicTensorProduct.Pl k) (hv : und h w = v) : Pt :=
  ⟨k, inferInstance, v, (ptV k' w).P, (ptV k' w).max, by subst hv; exact (ptU h w).ov⟩
theorem characterCompNorm_trans (h : k ≤ k') (h' : k' ≤ k'') (w : AutomorphicTensorProduct.Pl k'') {v : AutomorphicTensorProduct.Pl k} (hv : und h (und h' w) = v)
    (χ : Chr (ptV k v)) : cN (h.trans h') w χ = cN h' w (cN h (und h' w) χ) := by
  have hv' : und (h.trans h') w = v := by rw [placeUnder_trans₂ h h' w]; exact hv
  have hx : (ptT (h.trans h') w v hv').IsLocalExtension (ptU h' w) := ⟨h, rfl⟩
  have hy : (ptU h' w).IsLocalExtension (ptV k'' w) := pointUnder_le h' w
  have hxz : (ptT (h.trans h') w v hv').IsLocalExtension (ptV k'' w) := ⟨h.trans h', rfl⟩
  ext b
  simp only [characterCompNorm_apply]
  congr 2
  apply Units.ext
  have e := WeilDeligneTheory.L.localNorm_trans₂ hx hy (b : (ptV k'' w).K)
  rw [← LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm hy, ← LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm hx, ← LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm hxz] at e
  exact e.symm
end BaseChangeAndInduction
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
abbrev IsobaricDualPairList (A B : Isob k') : List (CF k' × CF k') := (A ×ˢ B).toList
theorem pairList_get_mem {A B : Isob k'} (i : Fin (IsobaricDualPairList A B).length) : ((IsobaricDualPairList A B).get i).1 ∈ A ∧ ((IsobaricDualPairList A B).get i).2 ∈ B :=
  Multiset.mem_product.1 (Multiset.mem_toList.1 (List.get_mem _ _))
def dualCuspForm (b : CF k') : CF k' := cf b.f.dual b.2
theorem dualCuspForm_mem_isobaricDual {B : Isob k'} {b : CF k'} (hb : b ∈ B) : dualCuspForm b ∈ dualI B := Multiset.mem_map_of_mem _ hb
def fam (h : k ≤ k') (A B : Isob k') (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit (dualI B)) (i : Fin (IsobaricDualPairList A B).length) : UnitaryCuspFormPair k where
  K := k'
  le := h
  a := ((IsobaricDualPairList A B).get i).1
  b := dualCuspForm ((IsobaricDualPairList A B).get i).2
  ua := uA _ (pairList_get_mem i).1
  ub := uB _ (dualCuspForm_mem_isobaricDual (pairList_get_mem i).2)
theorem prod_pairList {M : Type*} [CommMonoid M] (A B : Isob k') (g : CF k' × CF k' → M) :
    ∏ i : Fin (IsobaricDualPairList A B).length, g ((IsobaricDualPairList A B).get i) = (A.map fun a => (B.map fun b => g (a, b)).prod).prod := by
  simp only [List.get_eq_getElem]
  rw [Fin.prod_univ_fun_getElem (IsobaricDualPairList A B) g, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  simp [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp_def]
theorem isobaricSatake_isobaricDual (B : Isob k') (w : AutomorphicTensorProduct.Pl k') : satI (dualI B) w = B.bind fun b => sat (b.f.dual.loc w) := by
  simp [satI, dualI, Multiset.bind_map]
theorem tens_bind_left {ι : Type*} (A : Multiset ι) (F : ι → Multiset ℂ) (T : Multiset ℂ) :
    tens (A.bind F) T = A.bind fun a => tens (F a) T := by
  simp [tens, Multiset.bind_assoc]
theorem tens_bind_right {ι : Type*} (S : Multiset ℂ) (B : Multiset ι) (G : ι → Multiset ℂ) :
    tens S (B.bind G) = B.bind fun b => tens S (G b) := by
  simp only [tens, Multiset.map_bind]
  exact Multiset.bind_bind _ _
theorem eulerPolynomial_tensor_bind {ι ι' : Type*} (A : Multiset ι) (F : ι → Multiset ℂ) (B : Multiset ι') (G : ι' → Multiset ℂ) :
    eulerPolynomial₂ (tens (A.bind F) (B.bind G)) = (A.map fun a => (B.map fun b => eulerPolynomial₂ (tens (F a) (G b))).prod).prod := by
  rw [tens_bind_left, eulerPoly_bind₃]; simp_rw [tens_bind_right, eulerPoly_bind₃]
theorem family_euler_eq_prod_placesOver (h : k ≤ k') (A B : Isob k') uA uB (v : AutomorphicTensorProduct.Pl k) i : (fam h A B uA uB i).eul v =
    ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (tens (sat (((IsobaricDualPairList A B).get i).1.f.loc w)) (sat (((IsobaricDualPairList A B).get i).2.f.dual.loc w)))) := rfl
theorem fam_eul (h : k ≤ k') (A B : Isob k') uA uB (v : AutomorphicTensorProduct.Pl k) :
    ∏ i, (fam h A B uA uB i).eul v = ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (tens (satI A w) (satI (dualI B) w))) := by
  simp_rw [family_euler_eq_prod_placesOver]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← map_prod, prod_pairList A B (fun p => eulerPolynomial₂ (tens (sat (p.1.f.loc w)) (sat (p.2.f.dual.loc w)))), isobaricSatake_isobaricDual, satI,
    eulerPolynomial_tensor_bind]
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem gl_pos (hgl : Glob) {K : Fld} [NumberField K] (π : CF K) (v : AutomorphicTensorProduct.Pl K) :
    0 < dm (localComponentClass π.f v) ∧ IsGenericClass (ψv v) (localComponentClass π.f v) ∧ GoodPsi (ptV K v) (ψv v) := by
  obtain ⟨-, -, g, d, p, -⟩ := hgl K π.rk π.f v π.2
  exact ⟨by rw [d]; exact π.2, p, g⟩
theorem allCuspidal_isobaricSupport_of_global (hgl : Glob) {K : Fld} [NumberField K] (A : Isob K) (v : AutomorphicTensorProduct.Pl K) : AllCuspidal (isobaricSupport A v) := by
  intro a ha
  obtain ⟨π, -, ha⟩ := Multiset.mem_bind.1 ha
  exact allCuspidal_support (gl_pos hgl π v).1 a ha
theorem isobaricSupport_eq_sum_map {K : Fld} [NumberField K] (A : Isob K) (v : AutomorphicTensorProduct.Pl K) :
    isobaricSupport A v = (A.map fun π => supp (localComponentClass π.f v)).sum := rfl
theorem family_gamma_eq_prod_placesOver (h : k ≤ k') (A B : Isob k') uA uB (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)) i s : (fam h A B uA uB i).gam v χ s =
    ∏ w ∈ ov h v, gam (localComponentClass ((IsobaricDualPairList A B).get i).1.f w) (tw (cN h w χ) (localComponentClass ((IsobaricDualPairList A B).get i).2.f.dual w)) (ψv w) s := rfl
theorem pair_gam (hgl : Glob) {x : Pt} (a b : Cl x) (ψ) (G : GoodPsi x ψ) (ha : 0 < dm a ∧ IsGenericClass ψ a) (hb : 0 < dm b ∧ IsGenericClass ψ b)
    {μ : Chr x} (hμ : Continuous μ) : MeromorphicEq (gam a (tw μ b) ψ) (multisetGammaFactor (supp a) ((supp b).map (tw μ)) ψ) := by
  rw [← supp_tw hμ hb.1]
  exact BaseChangeAndInduction.gam_supp G ha.1 (by rw [rank_class_twist hμ]; exact hb.1) ha.2 (hb.2.tw hμ)
theorem fam_gam (hgl : Glob) (h : k ≤ k') (A B : Isob k') uA uB (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)) (hχ : Continuous χ) :
    MeromorphicEq (fun s => ∏ i, (fam h A B uA uB i).gam v χ s)
      fun s => ∏ w ∈ ov h v, multisetGammaFactor (isobaricSupport A w) ((isobaricSupport (dualI B) w).map (tw (cN h w χ))) (ψv w) s := by
  simp_rw [family_gamma_eq_prod_placesOver]
  refine (MeromorphicEq.of_eq fun s => Finset.prod_comm).trans (MeromorphicEq.prod _ fun w hw => ?_)
  have hc : Continuous (cN h w χ) := BaseChangeAndInduction.continuous_compNorm (BaseChangeAndInduction.mem_placesOver₆.1 hw) hχ
  refine (MeromorphicEq.of_eq fun s => prod_pairList A B (fun p => gam (localComponentClass p.1.f w) (tw (cN h w χ) (localComponentClass p.2.f.dual w)) (ψv w) s)).trans ?_
  have e1 : (isobaricSupport (dualI B) w).map (tw (cN h w χ)) = (B.map fun b => (supp (localComponentClass (dualCuspForm b).f w)).map (tw (cN h w χ))).sum := by
    simp only [isobaricSupport, dualI, dualCuspForm, Multiset.bind, Multiset.join, Multiset.map_map, Function.comp_def]
    clear uB
    induction B using Multiset.induction_on <;> simp_all [Multiset.map_add]
  rw [isobaricSupport_eq_sum_map, e1, multisetGamma_sum_left]
  simp_rw [multisetGamma_sum_right]
  refine MeromorphicEq.mprod _ fun a ha => MeromorphicEq.mprod _ fun b hb => ?_
  exact pair_gam hgl _ _ _ (gl_pos hgl a w).2.2 ⟨(gl_pos hgl a w).1, (gl_pos hgl a w).2.1⟩
    ⟨(gl_pos hgl (dualCuspForm b) w).1, (gl_pos hgl (dualCuspForm b) w).2.1⟩ hc
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem pairs (LG : GammaComparisonOverExtensions) (hgl : Glob) {h : k ≤ k'} {A' B' : Isob k'} {X Y : Isob k}
    (uA' : AutomorphicTensorProduct.Unit A') (uB' : AutomorphicTensorProduct.Unit (dualI B')) (uX : AutomorphicTensorProduct.Unit X) (uY : AutomorphicTensorProduct.Unit (dualI Y))
    (e : ∀ᶠ v in cofinite, ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (tens (satI A' w) (satI (dualI B') w))) =
      eulerPolynomial₂ (tens (satI X v) (satI (dualI Y) v))) :
    ∃ c : AutomorphicTensorProduct.Pl k → ℂ, (∀ v, c v ≠ 0) ∧ ∀ v (χ : Chr (ptV k v)), Continuous χ →
      MeromorphicEq (fun s => ∏ w ∈ ov h v, multisetGammaFactor (isobaricSupport A' w) ((isobaricSupport (dualI B') w).map (tw (cN h w χ))) (ψv w) s)
        fun s => c v * multisetGammaFactor (isobaricSupport X v) ((isobaricSupport (dualI Y) v).map (tw χ)) (ψv v) s := by
  obtain ⟨c, c0, -, hc, -⟩ := LG k _ _ (fam h A' B' uA' uB') (fam (le_refl k) X Y uX uY)
    (e.mono fun v ev => by rw [fam_eul, fam_eul, ev, placesOver_refl₄, Finset.prod_singleton, fd_refl, expand_one])
  refine ⟨c, c0, fun v χ hχ => ?_⟩
  have h2 := fam_gam hgl (le_refl k) X Y uX uY v χ hχ
  rw [placesOver_refl₄] at h2
  simp only [Finset.prod_singleton, characterCompNorm_refl] at h2
  exact (fam_gam hgl h A' B' uA' uB' v χ hχ).symm.trans ((hc v χ hχ).trans (MeromorphicEq.rfl.mul h2))
theorem isobaricSupport_isobaricDual_eq_map (hgl : Glob) {K : Fld} [NumberField K] (B : Isob K) (v : AutomorphicTensorProduct.Pl K) : isobaricSupport (dualI B) v = (isobaricSupport B v).map mirrorClass := by
  simp only [isobaricSupport, dualI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π _ => ?_
  obtain ⟨-, -, -, -, -, hd, -⟩ := hgl K π.rk π.f v π.2
  rw [hd, support_classDual (gl_pos hgl π v).1]
theorem map_classDual_twist_inv_classDual {x : Pt} (μ : Chr x) (S : Multiset (Cl x)) : ((S.map mirrorClass).map (tw μ⁻¹)).map mirrorClass = S.map (tw μ) := by
  simp only [Multiset.map_map, Function.comp_def, classDual_twist, mirrorClass_mirrorClass]
  refine Multiset.map_congr rfl fun b _ => ?_
  calc tw μ⁻¹⁻¹ b = tw μ⁻¹⁻¹ (tw μ⁻¹ (tw μ b)) := by rw [tw_inv μ b]
    _ = tw μ b := tw_inv _ _
theorem ipX (LG : GammaComparisonOverExtensions) (hgl : Glob) {h : k ≤ k'} {A' B' : Isob k'} {X Y : Isob k}
    (uA' : AutomorphicTensorProduct.Unit A') (uB' : AutomorphicTensorProduct.Unit (dualI B')) (uX : AutomorphicTensorProduct.Unit X) (uY : AutomorphicTensorProduct.Unit (dualI Y))
    (e : ∀ᶠ v in cofinite, ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (tens (satI A' w) (satI (dualI B') w))) =
      eulerPolynomial₂ (tens (satI X v) (satI (dualI Y) v))) (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k') (hw : ov h v = {w})
    (χ : Chr (ptV k v)) (hχ : Continuous χ) :
    ip (isobaricSupport A' w) ((isobaricSupport B' w).map (tw (cN h w χ))) = ip (isobaricSupport X v) ((isobaricSupport Y v).map (tw χ)) := by
  obtain ⟨c, c0, hc⟩ := pairs LG hgl uA' uB' uX uY e
  have H := hc v χ⁻¹ (hχ.inv)
  rw [hw] at H
  simp only [Finset.prod_singleton] at H
  have hwv : und h w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  have := classScalarProduct_eq_of_multisetGamma_eq (WeilDeligneTheory.F.psi_good _) (WeilDeligneTheory.F.psi_good _) (allCuspidal_isobaricSupport_of_global hgl _ _) ((allCuspidal_isobaricSupport_of_global hgl _ _).tw hχ.inv)
    (allCuspidal_isobaricSupport_of_global hgl _ _) ((allCuspidal_isobaricSupport_of_global hgl _ _).tw (BaseChangeAndInduction.continuous_compNorm hwv hχ.inv)) (c0 v) H
  rw [isobaricSupport_isobaricDual_eq_map hgl, isobaricSupport_isobaricDual_eq_map hgl, BaseChangeAndInduction.characterCompNorm_inv, map_classDual_twist_inv_classDual, map_classDual_twist_inv_classDual] at this
  exact this
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem setOf_placeUnder_eq_placesOver (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : {w | und h w = v} = ((ov h v : Finset (AutomorphicTensorProduct.Pl k')) : Set (AutomorphicTensorProduct.Pl k')) := by
  ext w; simp [BaseChangeAndInduction.mem_placesOver₆]
theorem eu1 {h : k ≤ k'} {A' Y' : Isob k'} {X Y : Isob k} (hA : IsWeakAutomorphicInduction h A' X) (hY : WBC h Y Y') :
    ∀ᶠ v in cofinite, ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (tens (satI A' w) (satI Y' w))) =
      eulerPolynomial₂ (tens (satI X v) (satI Y v)) := by
  filter_upwards [hA, (BaseChangeAndInduction.ev_ov' (h := h)).1 hY] with v e1 e2
  rw [show (∏ᶠ (w : AutomorphicTensorProduct.Pl k') (_ : und h w = v), expand ℂ (fd h w) (eulerPolynomial₂ (satI A' w))) =
      ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (satI A' w)) from by
    rw [← finprod_mem_coe_finset]; simp only [Finset.mem_coe, BaseChangeAndInduction.mem_placesOver₆]] at e1
  rw [eulerPoly_tensor_eq_prod_expand _ _ _ _ _ e1]
  exact Finset.prod_congr rfl fun w hw => by rw [e2 w (BaseChangeAndInduction.mem_placesOver₆.1 hw), BaseChangeAndInduction.mem_placesOver₆.1 hw]
theorem unit_dual {K : Fld} [NumberField K] {B : Isob K} (u : AutomorphicTensorProduct.Unit B) : AutomorphicTensorProduct.Unit (dualI B) := by
  intro π hπ
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hπ
  exact (u b hb).dual
theorem unitary_isobaricTwist_of_unitary (hgl : Glob) {K : Fld} [NumberField K] {B : Isob K} (u : AutomorphicTensorProduct.Unit B) {η : Hecke K} (hη : UH η) : AutomorphicTensorProduct.Unit (twI η B) := by
  intro π hπ
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hπ
  exact ((hgl K b.rk b.f (Classical.arbitrary _) b.2).2.2.2.2.2.2.2.1 η).2 hη (u b hb)
theorem isUnitaryHeckeCharacter_pow {K : Fld} [NumberField K] {η : Hecke K} (hη : UH η) (j : ℤ) : UH (η.pow j) := by
  intro a
  show ‖(((η.χ ^ j) a : ℂˣ) : ℂ)‖ = 1
  simp [Units.val_zpow_eq_zpow_val, norm_zpow, hη a]
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem isobaricSupport_add_distrib {K : Fld} [NumberField K] (A B : Isob K) (v : AutomorphicTensorProduct.Pl K) : isobaricSupport (A + B) v = isobaricSupport A v + isobaricSupport B v :=
  Multiset.add_bind _ _ _
theorem isobaricSupport_zero_eq {K : Fld} [NumberField K] (v : AutomorphicTensorProduct.Pl K) : isobaricSupport (0 : Isob K) v = 0 := Multiset.zero_bind _
theorem isobaricSupport_sum_range {K : Fld} [NumberField K] (F : ℕ → Isob K) (n : ℕ) (v : AutomorphicTensorProduct.Pl K) :
    isobaricSupport (∑ j ∈ Finset.range n, F j) v = ∑ j ∈ Finset.range n, isobaricSupport (F j) v := by
  induction n with
  | zero => simp [isobaricSupport_zero_eq]
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, isobaricSupport_add_distrib, ih]
theorem isobaricSupport_isobaricTwist_eq_map (hgl : Glob) {K : Fld} [NumberField K] (η : Hecke K) (B : Isob K) (v : AutomorphicTensorProduct.Pl K) :
    isobaricSupport (twI η B) v = (isobaricSupport B v).map (tw (lch η v)) := by
  simp only [isobaricSupport, twI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π _ => ?_
  obtain ⟨-, -, -, -, -, -, -, ht, -⟩ := hgl K π.rk π.f v π.2
  rw [(ht η).1, supp_tw (BaseChangeAndInduction.continuous_heckeChar_localChar η v) (gl_pos hgl π v).1]
theorem isobaricSupport_twistOrbit_eq_sum (hgl : Glob) {K : Fld} [NumberField K] (η : Hecke K) (d : ℕ) (B : Isob K) (v : AutomorphicTensorProduct.Pl K) :
    isobaricSupport (twistOrbitSum η d B) v = ∑ j ∈ Finset.range d, (isobaricSupport B v).map (tw (lch η v ^ j)) := by
  rw [twistOrbitSum, isobaricSupport_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [isobaricSupport_isobaricTwist_eq_map hgl, BaseChangeAndInduction.localCharacter_npow]
theorem unit_sum {K : Fld} [NumberField K] (F : ℕ → Isob K) (n : ℕ) (u : ∀ j < n, AutomorphicTensorProduct.Unit (F j)) :
    AutomorphicTensorProduct.Unit (∑ j ∈ Finset.range n, F j) := by
  intro π hπ
  obtain ⟨j, hj, h⟩ := Multiset.mem_sum.1 hπ
  exact u j (Finset.mem_range.1 hj) π h
theorem unitary_twistOrbit₂ (hgl : Glob) {K : Fld} [NumberField K] {η : Hecke K} (hη : UH η) (d : ℕ) {B : Isob K}
    (u : AutomorphicTensorProduct.Unit B) : AutomorphicTensorProduct.Unit (twistOrbitSum η d B) :=
  unit_sum _ _ fun j _ => unitary_isobaricTwist_of_unitary hgl u (isUnitaryHeckeCharacter_pow hη j)
theorem classScalarProduct_sum_left {x : Pt} {ι : Type*} (t : Finset ι) (F : ι → Multiset (Cl x)) (T : Multiset (Cl x)) :
    ip (∑ j ∈ t, F j) T = ∑ j ∈ t, ip (F j) T := by
  simp only [ip]
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]
theorem scalarProduct_twist_inv_right {x : Pt} (S T : Multiset (Cl x)) (μ : Chr x) : ip S (T.map (tw μ⁻¹)) = ip T (S.map (tw μ)) := by
  rw [← classScalarProduct_map_twist μ, Multiset.map_map]
  have : (tw μ ∘ tw μ⁻¹) = id := funext fun a => tw_inv' μ a
  rw [this, Multiset.map_id, classScalarProduct_comm]
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem unitary_isobaricConj₂ {K : Fld} [NumberField K] {B : Isob K} (u : AutomorphicTensorProduct.Unit B) (σ : K ≃+* K) : AutomorphicTensorProduct.Unit (cjI σ B) := by
  intro π hπ
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hπ
  exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary (u b hb) σ
theorem unit_orb {K : Fld} [NumberField K] {B : Isob K} (u : AutomorphicTensorProduct.Unit B) (σ : K ≃+* K) (d : ℕ) : AutomorphicTensorProduct.Unit (orb σ d B) :=
  unit_sum _ _ fun j _ => unitary_isobaricConj₂ u _
theorem inner_support_baseChange (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {A B : Isob k} {A' B' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA' : AutomorphicTensorProduct.Unit A') (uB' : AutomorphicTensorProduct.Unit B')
    (hA : WBC C.le A A') (hB : WBC C.le B B') {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w})
    (χ : Chr (ptV k v)) (hχ : Continuous χ) :
    ip (isobaricSupport A' w) ((isobaricSupport B' w).map (tw (cN C.le w χ))) =
      ∑ j ∈ Finset.range d, ip (isobaricSupport A v) ((isobaricSupport B v).map (tw (χ * lch η v ^ j))) := by
  have hI : IsWeakAutomorphicInduction C.le B' (twistOrbitSum η d B) := ((hP k k' d s σ η C dp B B B' B' uB uB uB' uB').1 hB).2.2.2.2
  have hD : WBC C.le (dualI A) (dualI A') := ((WO k k' C.le A A A' A').2 hA).2.2.1
  have key := ipX LG hgl uB' (unit_dual uA') (unitary_twistOrbit₂ hgl (isUnitaryHeckeCharacter_of_cyclic C dp.ne_zero) d uB) (unit_dual uA)
    (eu1 hI hD) v w hw χ⁻¹ hχ.inv
  rw [BaseChangeAndInduction.characterCompNorm_inv, scalarProduct_twist_inv_right, isobaricSupport_twistOrbit_eq_sum hgl, classScalarProduct_sum_left] at key
  rw [key]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [scalarProduct_twist_inv_right, Multiset.map_map]
  congr 2
  funext a; simp [Function.comp_def, tw_tw]
theorem inner_support_automorphicInduction (LG : GammaComparisonOverExtensions) (hgl : Glob) (WO : WeakLiftFormalProperties) {h : k ≤ k'} {B T' : Isob k'} {A T : Isob k}
    (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A) (uT : AutomorphicTensorProduct.Unit T) (uT' : AutomorphicTensorProduct.Unit T') (hB : IsWeakAutomorphicInduction h B A) (hT : WBC h T T')
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov h v = {w}) (χ : Chr (ptV k v)) (hχ : Continuous χ) :
    ip (isobaricSupport A v) ((isobaricSupport T v).map (tw χ)) = ip (isobaricSupport B w) ((isobaricSupport T' w).map (tw (cN h w χ))) :=
  (ipX LG hgl uB (unit_dual uT') uA (unit_dual uT) (eu1 hB ((WO k k' h T T T' T').2 hT).2.2.1) v w hw χ hχ).symm
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem map_twist_map_twist {x : Pt} (U : Multiset (Cl x)) (a b : Chr x) : (U.map (tw a)).map (tw b) = U.map (tw (b * a)) := by
  simp [Multiset.map_map, Function.comp_def, tw_tw]
theorem scalarProduct_twist_left {x : Pt} (S U : Multiset (Cl x)) (a : Chr x) : ip (S.map (tw a)) U = ip S (U.map (tw a⁻¹)) := by
  rw [scalarProduct_twist_inv_right, classScalarProduct_comm]
theorem map_tw_one {x : Pt} (U : Multiset (Cl x)) : U.map (tw 1) = U := by
  simp [tw_one]
theorem partner (hP : P1) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime) {B : Isob k'} {A : Isob k}
    (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A) (h : IsWeakAutomorphicInduction C.le B A) : WBC C.le A (orb σ d B) ∧ twI η A = A :=
  ((hP k k' d s σ η C dp A A B B uA uA uB uB).2.1).1 h
theorem support_automorphicInduction_twist (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {B B₁ : Isob k'} {A A₁ : Isob k} (uB : AutomorphicTensorProduct.Unit B) (uB₁ : AutomorphicTensorProduct.Unit B₁) (uA : AutomorphicTensorProduct.Unit A) (uA₁ : AutomorphicTensorProduct.Unit A₁)
    (hB : IsWeakAutomorphicInduction C.le B A) (hB₁ : IsWeakAutomorphicInduction C.le B₁ A₁) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w})
    (χ : Chr (ptV k v)) (hχ : Continuous χ) (e : isobaricSupport B₁ w = (isobaricSupport B w).map (tw (cN C.le w χ))) :
    isobaricSupport A₁ v = (isobaricSupport A v).map (tw χ) := by
  have hwv : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  have key : ∀ (T : Isob k) (T' : Isob k'), AutomorphicTensorProduct.Unit T → AutomorphicTensorProduct.Unit T' → WBC C.le T T' → ∀ μ : Chr (ptV k v), Continuous μ →
      ip (isobaricSupport A₁ v) ((isobaricSupport T v).map (tw μ)) = ip ((isobaricSupport A v).map (tw χ)) ((isobaricSupport T v).map (tw μ)) := by
    intro T T' uT uT' hT μ hμ
    rw [inner_support_automorphicInduction LG hgl WO uB₁ uA₁ uT uT' hB₁ hT hw μ hμ, e, scalarProduct_twist_left, map_twist_map_twist, scalarProduct_twist_left, map_twist_map_twist,
      ← BaseChangeAndInduction.characterCompNorm_inv, ← BaseChangeAndInduction.compNorm_mul₂, ← inner_support_automorphicInduction LG hgl WO uB uA uT uT' hB hT hw _ (hχ.inv.mul hμ)]
  have p₁ := partner hP C dp uB₁ uA₁ hB₁
  have p := partner hP C dp uB uA hB
  have h1 := key A₁ _ uA₁ (unit_orb uB₁ σ d) p₁.1 1 continuous_const
  have h2 := key A _ uA (unit_orb uB σ d) p.1 χ hχ
  rw [map_tw_one] at h1
  exact eq_of_classScalarProduct_eq (h1.trans classScalarProduct_comm) h2
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem one_mul' {x : Pt} (a : Chr x) : (1 : Chr x) * a = a := one_mul a
theorem char_inv_mul_cancel_left {x : Pt} (a b : Chr x) : a⁻¹ * (a * b) = b := inv_mul_cancel_left a b
theorem inv_mul_mul_cancel_char {x : Pt} (a b : Chr x) : a⁻¹ * (b * a) = b := by rw [mul_comm b a, char_inv_mul_cancel_left]
theorem localBaseChange_support_twist (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {A B : Isob k} {A' B' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA' : AutomorphicTensorProduct.Unit A') (uB' : AutomorphicTensorProduct.Unit B')
    (hA : WBC C.le A A') (hB : WBC C.le B B') {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w})
    (χ : Chr (ptV k v)) (hχ : Continuous χ) (e : isobaricSupport B v = (isobaricSupport A v).map (tw χ)) :
    isobaricSupport B' w = (isobaricSupport A' w).map (tw (cN C.le w χ)) := by
  have h1 := inner_support_baseChange LG hgl hP WO C dp uB uB uB' uB' hB hB hw (1 : Chr (ptV k v)) continuous_const
  have h2 := inner_support_baseChange LG hgl hP WO C dp uB uA uB' uA' hB hA hw χ hχ
  have h3 := inner_support_baseChange LG hgl hP WO C dp uA uA uA' uA' hA hA hw (1 : Chr (ptV k v)) continuous_const
  rw [BaseChangeAndInduction.characterCompNorm_one, map_tw_one] at h1 h3
  rw [e] at h1 h2
  have h1' : _ = ∑ j ∈ Finset.range d, ip (isobaricSupport A v) ((isobaricSupport A v).map (tw (lch η v ^ j))) :=
    h1.trans (Finset.sum_congr rfl fun j _ => by rw [one_mul', map_twist_map_twist, scalarProduct_twist_left, map_twist_map_twist, inv_mul_mul_cancel_char])
  have h2' : _ = ∑ j ∈ Finset.range d, ip (isobaricSupport A v) ((isobaricSupport A v).map (tw (lch η v ^ j))) :=
    h2.trans (Finset.sum_congr rfl fun j _ => by rw [scalarProduct_twist_left, map_twist_map_twist, char_inv_mul_cancel_left])
  have h3' : _ = ∑ j ∈ Finset.range d, ip (isobaricSupport A v) ((isobaricSupport A v).map (tw (lch η v ^ j))) :=
    h3.trans (Finset.sum_congr rfl fun j _ => by rw [one_mul'])
  exact eq_of_classScalarProduct_eq (h1'.trans h2'.symm) (h2'.trans (h3'.symm.trans (classScalarProduct_map_twist _).symm))
theorem orbUniq (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {A B : Isob k} {A' B' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA' : AutomorphicTensorProduct.Unit A') (uB' : AutomorphicTensorProduct.Unit B')
    (hA : WBC C.le A A') (hB : WBC C.le B B') {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w})
    (χ : Chr (ptV k v)) (hχ : Continuous χ) (e : isobaricSupport B' w = (isobaricSupport A' w).map (tw (cN C.le w χ))) :
    isobaricSupport (twistOrbitSum η d B) v = (isobaricSupport (twistOrbitSum η d A) v).map (tw χ) := by
  have uη := isUnitaryHeckeCharacter_of_cyclic C dp.ne_zero
  exact support_automorphicInduction_twist LG hgl hP WO C dp uA' uB' (unitary_twistOrbit₂ hgl uη d uA) (unitary_twistOrbit₂ hgl uη d uB)
    ((hP k k' d s σ η C dp A A A' A' uA uA uA' uA').1 hA).2.2.2.2
    ((hP k k' d s σ η C dp B B B' B' uB uB uB' uB').1 hB).2.2.2.2 hw χ hχ e
end BaseChangeAndInduction.LocalBaseChange₃
end
end

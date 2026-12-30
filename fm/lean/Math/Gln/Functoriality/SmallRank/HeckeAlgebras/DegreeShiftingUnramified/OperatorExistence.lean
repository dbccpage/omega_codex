import Gln.Functoriality.SmallRank.LinearAlgebra.CommutingMatrices.CommonEigenvectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.SubquotientExistence
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.ClassFieldTheory.AdmissibleCharacters.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.RayClassProductFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.IwahoriCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.SmallLevelSystem
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.OperatorExistence
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F]
def rF (l : ℕ) [Fact l.Prime] (w : Pl F) (y : Fv w) : ℤ_[l] :=
  if h : Valued.v y ≤ 1 then localNormPadicInt l w ⟨y, h⟩ else 1
theorem extended_norm_eq_localNormPadicInt {w : Pl F} {y : Fv w} (hy : Valued.v y ≤ 1) : rF l w y = localNormPadicInt l w ⟨y, hy⟩ := dif_pos hy
theorem extended_norm_mul {w : Pl F} (_ : DegOne l w) {x y : Fv w} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    rF l w (x * y) = rF l w x * rF l w y := by
  have hxy : Valued.v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  rw [extended_norm_eq_localNormPadicInt hxy, extended_norm_eq_localNormPadicInt hx, extended_norm_eq_localNormPadicInt hy, ← map_mul]
  rfl
theorem extended_norm_one {w : Pl F} (_ : DegOne l w) : rF l w 1 = 1 := by
  rw [extended_norm_eq_localNormPadicInt (by simp)]
  exact map_one (localNormPadicInt l w)
theorem pow_dvd_extended_norm_sub {w : Pl F} (_ : DegOne l w) {x : Fv w} (hx : Valued.v x ≤ 1) {m : ℕ} {n : ℤ} (hc : IsNormCongruent l w m x n) :
    (l : ℤ_[l]) ^ m ∣ rF l w x - n := by
  obtain ⟨_, y₀, e, hn⟩ := hc
  subst e
  rw [extended_norm_eq_localNormPadicInt hx, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_intCast]
  exact sub_eq_zero.2 hn
variable {A : Type} [CommRing A]
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco GLa Level localComponentGL prodGL)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (cc localComponentDet localComponentDet_mul ldet_ne_zero localComponentDet_one loc_mul loc_one ofA zE)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
theorem conj_place_of_mem_Y (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Y) : cP (E := F) w ∈ U.Y ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l :=
  hU.cj U.Y (by simp) w hw
theorem conj_place_of_mem_Xs (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Xs) : cP (E := F) w ∈ U.Xs ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l :=
  hU.cj U.Xs (by simp) w hw
theorem conj_place_of_mem_Rs (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Rs) : cP (E := F) w ∈ U.Rs ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l :=
  hU.cj U.Rs (by simp) w hw
theorem y_b (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Y) : w ∈ U.B := hU.sub.2.1 hw
theorem mem_B_of_mem_places_over (hU : U.Ok) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) : w ∈ U.B := hU.sub.2.2.1 hw
theorem notMem_B_of_mem_Xs (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Xs) : w ∉ U.B := Finset.disjoint_left.1 hU.sub.2.2.2.1 hw
theorem x_nr (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Xs) : w ∉ U.Rs := Finset.disjoint_left.1 hU.sub.2.2.2.2 hw
theorem y_ne0 (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Y) : w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ := by
  refine ⟨fun e => (conj_place_of_mem_Y hU hw).2.2 (e ▸ hU.w0.1), fun e => ?_⟩
  have h := (conj_place_of_mem_Y hU hw).1
  rw [e, cc] at h
  exact (conj_place_of_mem_Y hU h).2.2 hU.w0.1
theorem J_y (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Y) : U.J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := by
  rw [hU.lev.2.2 w (fun h => notMem_B_of_mem_Xs hU h (y_b hU hw)) (y_ne0 hU hw).1 (y_ne0 hU hw).2]
  exact if_pos hw
theorem J_k (hU : U.Ok) {w : Pl F} (hw : w ∉ U.Y) (hx : w ∉ U.Xs) (h0 : w ≠ U.w₀) (hc : w ≠ cP (E := F) U.w₀) :
    U.J w = TameTaylorWilesSystems.Kx w 2 := by
  rw [hU.lev.2.2 w hx h0 hc]
  exact if_neg hw
theorem notMem_and_ne_of_mem_Js (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Js) : w ∉ U.Y ∧ w ∉ U.Xs ∧ w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ := by
  have h := hU.js w hw
  refine ⟨fun e => (conj_place_of_mem_Y hU e).2.2 h.1, fun e => notMem_B_of_mem_Xs hU e (mem_B_of_mem_places_over hU h.1), h.2.2, fun e => ?_⟩
  have h2 := (hU.js _ h.2.1).2.2
  rw [e, cc] at h2
  exact h2 rfl
theorem degOne_of_mem_Js (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Js) : DegOne l w := (hU.spl w (hU.js w hw).1).1
theorem mem_J {g : GLa F 2} (hg : g ∈ prodGL U.J) (w : Pl F) : localComponentGL w g ∈ U.J w :=
  Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hg w)
theorem det_v (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) (w : Pl F) : Valued.v (localComponentDet w g) = 1 :=
  (UnitaryTraceFormula.UnramifiedReciprocity.norm_one_iff (ldet_ne_zero w g)).1 (SymplecticTransfer.norm_det_integralGLSubgroup ((hU.lev.1.1 w).2 (mem_J hg w)))
def auxPlaceCharProduct (U : PGLTwoLevelData F E q N m Λ) (g : GLa F 2) : PolarisedDeformation.DiamondGroupRing E q N := ∏ w ∈ U.Y, DerivedPatching.psi w (U.c w) (localComponentGL w g)
def detCharacterProduct (U : PGLTwoLevelData F E q N m Λ) (g : GLa F 2) : (OE E)ˣ := ∏ w ∈ U.Y ∪ U.Rs, U.θ.loc w (localComponentDet w g)
def jsG (U : PGLTwoLevelData F E q N m Λ) (g : GLa F 2) : OE E := ∏ w ∈ U.Js, zE E (rF l w (localComponentDet w g)) ^ 2
theorem auxPlaceCharProduct_one (hU : U.Ok) : auxPlaceCharProduct U 1 = 1 := by
  unfold auxPlaceCharProduct
  refine Finset.prod_eq_one fun w hw => ?_
  rw [map_one]
  exact (DerivedPatching.IwahoriCharacterSystem.psi_props (hU.tm.1 w hw)).1
theorem auxPlaceCharProduct_mul (hU : U.Ok) {g h : GLa F 2} (hg : g ∈ prodGL U.J) (hh : h ∈ prodGL U.J) :
    auxPlaceCharProduct U (g * h) = auxPlaceCharProduct U g * auxPlaceCharProduct U h := by
  unfold auxPlaceCharProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [map_mul]
  have a := mem_J hg w
  have b := mem_J hh w
  rw [J_y hU hw] at a b
  exact (DerivedPatching.IwahoriCharacterSystem.psi_props (hU.tm.1 w hw)).2.1 _ a _ b
theorem detCharacterProduct_one : detCharacterProduct U 1 = 1 := by
  unfold detCharacterProduct
  exact Finset.prod_eq_one fun w _ => by rw [localComponentDet_one, loc_one]
theorem detCharacterProduct_mul (g h : GLa F 2) : detCharacterProduct U (g * h) = detCharacterProduct U g * detCharacterProduct U h := by
  unfold detCharacterProduct
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => by rw [localComponentDet_mul, loc_mul _ _ (ldet_ne_zero w g) (ldet_ne_zero w h)]
theorem norm_det_sq_product_one (hU : U.Ok) : jsG U 1 = 1 := by
  unfold jsG
  refine Finset.prod_eq_one fun w hw => ?_
  rw [localComponentDet_one, extended_norm_one (degOne_of_mem_Js hU hw), map_one, one_pow]
theorem norm_det_sq_product_mul (hU : U.Ok) {g h : GLa F 2} (hg : g ∈ prodGL U.J) (hh : h ∈ prodGL U.J) :
    jsG U (g * h) = jsG U g * jsG U h := by
  unfold jsG
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [localComponentDet_mul, extended_norm_mul (degOne_of_mem_Js hU hw) (det_v hU hg w).le (det_v hU hh w).le, map_mul, mul_pow]
def c0 (hU : U.Ok) : prodGL U.J →* PolarisedDeformation.DiamondGroupRing E q N where
  toFun g := auxPlaceCharProduct U g.1 * algebraMap (OE E) _ ((detCharacterProduct U g.1 : (OE E)ˣ) : OE E)
  map_one' := by
    show auxPlaceCharProduct U 1 * algebraMap (OE E) _ ((detCharacterProduct U 1 : (OE E)ˣ) : OE E) = 1
    rw [auxPlaceCharProduct_one hU, detCharacterProduct_one, Units.val_one, map_one, one_mul]
  map_mul' g h := by
    rw [Subgroup.coe_mul, auxPlaceCharProduct_mul hU g.2 h.2, detCharacterProduct_mul, Units.val_mul, map_mul]
    ring
def c1 (hU : U.Ok) : prodGL U.J →* PolarisedDeformation.DiamondGroupRing E q N where
  toFun g := algebraMap (OE E) _ (jsG U g.1)
  map_one' := by
    show algebraMap (OE E) _ (jsG U 1) = 1
    rw [norm_det_sq_product_one hU, map_one]
  map_mul' g h := by rw [Subgroup.coe_mul, norm_det_sq_product_mul hU g.2 h.2, map_mul]
def productLevelCharacter (hU : U.Ok) : prodGL U.J →* (PolarisedDeformation.DiamondGroupRing E q N)ˣ := (c0 hU).toHomUnits
def GLTwoProductLevel (hU : U.Ok) : Level (Aco E q N m) (GLa F 2) :=
  ⟨prodGL U.J, MonoidHom.toHomUnits ((ofA (E := E) (q := q) (N := N) (m := m)).toMonoidHom.comp (c0 hU * c1 hU))⟩
theorem LM_chi (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) :
    (GLTwoProductLevel hU).chi g = ofA (auxPlaceCharProduct U g * algebraMap (OE E) _ ((detCharacterProduct U g : (OE E)ˣ) : OE E) * algebraMap (OE E) _ (jsG U g)) := by
  unfold Level.chi
  rw [dif_pos (show g ∈ (GLTwoProductLevel hU).K from hg)]
  rfl
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco GLa localComponentGL prodGL groupRingToCoefficients)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (ev_det localComponentDet ofA rc_prod zE)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
theorem lm_zero (hU : U.Ok) : (l : Λ) ^ m = 0 := by
  have h := AdjoinRoot.eval₂_root (∑ i ∈ Finset.range (l ^ m), Polynomial.X ^ i : Polynomial (PolarisedDeformation.DiamondGroupRing E q N))
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_X] at h
  have h2 := congrArg (algebraMap (Aco E q N m) Λ) h
  simp only [map_sum, map_pow, map_zero] at h2
  rw [hU.root] at h2
  simpa using h2
theorem red_r (hU : U.Ok) {w : Pl F} (hd : DegOne l w) {x : Fv w} (hx : Valued.v x ≤ 1) {n : ℤ} (hc : IsNormCongruent l w m x n) :
    groupRingToCoefficients E q N m Λ (algebraMap (OE E) _ (zE E (rF l w x))) = (n : Λ) := by
  obtain ⟨y, hy⟩ := pow_dvd_extended_norm_sub hd hx hc
  let f : ℤ_[l] →+* Λ := ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).comp (zE E)
  have e : rF l w x = n + (l : ℤ_[l]) ^ m * y := by rw [← hy]; ring
  show f (rF l w x) = _
  rw [e, map_add, map_mul, map_pow, map_intCast, map_natCast, lm_zero hU, zero_mul, add_zero]
theorem reduction_norm_det_product_eq_prod_sq (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) (n : Pl F → ℤ)
    (h : ∀ w ∈ U.Js, IsNormCongruent l w m (localComponentDet w g) (n w)) :
    groupRingToCoefficients E q N m Λ (algebraMap (OE E) _ (jsG U g)) = ∏ w ∈ U.Js, (n w : Λ) ^ 2 := by
  unfold jsG
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [map_pow, map_pow, red_r hU (degOne_of_mem_Js hU hw) (det_v hU hg w).le (h w hw)]
theorem chr (hU : U.Ok) (g : (GLTwoProductLevel (m := m) hU).K) (n : Pl F → ℤ) (h : ∀ w ∈ U.Js, IsNormCongruent l w m (localComponentGL w g.1).val.det (n w)) :
    algebraMap _ Λ ((GLTwoProductLevel hU).χ g : Aco E q N m) =
      algebraMap (Aco E q N m) Λ (AdjoinRoot.of _ (productLevelCharacter hU g : PolarisedDeformation.DiamondGroupRing E q N)) * ∏ w ∈ U.Js, (n w : Λ) ^ 2 := by
  rw [← reduction_norm_det_product_eq_prod_sq hU g.2 n h]
  exact (congrArg (algebraMap (Aco E q N m) Λ) (map_mul ofA _ _)).trans (map_mul _ _ _)
abbrev twistedIdeleChar (U : PGLTwoLevelData F E q N m Λ) : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* Λˣ :=
  U.ψ.η * ((Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom).comp U.θ.η)
theorem twistedIdeleChar_val (x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) :
    (twistedIdeleChar U x : Λ) = (U.ψ.η x : Λ) * groupRingToCoefficients E q N m Λ (algebraMap (OE E) _ ((U.θ.η x : (OE E)ˣ) : OE E)) := rfl
theorem theta_det_eq_detCharacterProduct (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) : U.θ.η (GeneralLinearGroup.det g) = detCharacterProduct U g := by
  have := rc_prod U.θ (GeneralLinearGroup.det g) (fun w => by rw [ev_det]; exact det_v hU hg w) (U.Y ∪ U.Rs) (fun w hw => by
    rw [ev_det]
    exact hU.the.2 w (fun h => hw (Finset.mem_union_right _ h)) _ (det_v hU hg w))
  simpa only [ev_det, detCharacterProduct] using this
theorem psi_eta (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) (n : Pl F → ℤ) (h : ∀ w ∈ U.Js, IsNormCongruent l w m (localComponentDet w g) (n w)) :
    (U.ψ.η (GeneralLinearGroup.det g) : Λ) = ∏ w ∈ U.Js, (n w : Λ) ^ 2 := by
  have := rc_prod U.ψ (GeneralLinearGroup.det g) (fun w => by rw [ev_det]; exact det_v hU hg w) (U.Js ∪ U.Xs) (fun w hw => by
    rw [ev_det]
    exact hU.psi.1 w (fun h => hw (Finset.mem_union_right _ h)) (fun h => hw (Finset.mem_union_left _ h)) _ (det_v hU hg w))
  simp only [ev_det] at this
  rw [this, Finset.prod_union (Finset.disjoint_left.2 fun w hw hx => (notMem_and_ne_of_mem_Js hU hw).2.1 hx)]
  have hX : ∏ w ∈ U.Xs, U.ψ.loc w (localComponentDet w g) = 1 := Finset.prod_eq_one fun w hw =>
    hU.psi.2.1 w hw _ (((hU.lev.2.1 w hw _).1 (mem_J hg w)).2)
  rw [hX, mul_one, Units.coe_prod]
  exact Finset.prod_congr rfl fun w hw => hU.psi.2.2 w hw _ _ (det_v hU hg w) (h w hw)
theorem z_chi (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) :
    U.Z.L.chi (ProjGenLinGroup.mk g) = groupRingToCoefficients E q N m Λ (auxPlaceCharProduct U g) := by
  rw [U.Z.hχ g hg, auxPlaceCharProduct, map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [DerivedPatching.IwahoriCharacterSystem.psi_eq, DerivedPatching.IwahoriCharacterSystem.psi_eq, map_mul]
theorem twistAux₂ (hU : U.Ok) {g : GLa F 2} (hg : g ∈ (GLTwoProductLevel (m := m) hU).K) :
    algebraMap (Aco E q N m) Λ ((GLTwoProductLevel hU).chi g) =
      U.Z.L.chi (ProjGenLinGroup.mk g) * (twistedIdeleChar U (GeneralLinearGroup.det g) : Λ) := by
  have hg' : g ∈ prodGL U.J := hg
  have hl : l.Prime := Fact.out
  have hn : ∀ w, ∃ n : ℤ, w ∈ U.Js → IsNormCongruent l w m (localComponentDet w g) n := fun w => by
    by_cases h : w ∈ U.Js
    · obtain ⟨n, hn⟩ := (resMap F w l m hl (degOne_of_mem_Js hU h)).2.2.2.1 _ (det_v hU hg' w).le
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun e => absurd e h⟩
  choose n hn using hn
  rw [LM_chi hU hg', z_chi hU hg', twistedIdeleChar_val, theta_det_eq_detCharacterProduct hU hg', psi_eta hU hg' n hn, ← reduction_norm_det_product_eq_prod_sq hU hg' n hn]
  show groupRingToCoefficients E q N m Λ _ = _
  rw [map_mul, map_mul]
  ring
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco GLa prodGL)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
namespace ComponentScalarLevels
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters.ComponentScalarLevels
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters.ComponentScalarLevels (cmp_val scalar_det_mem_of_isDet1 diagonal_det_mem_iwahoriCongruence sc_par)
end ComponentScalarLevels
open ComponentScalarLevels in
theorem scal_mem (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) :
    GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g) ∈ prodGL U.J := by
  refine Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 ?_
  have hx := cmp_val w g
  have hv := det_v hU hg w
  by_cases h0 : w = U.w₀
  · subst h0
    exact diagonal_det_mem_iwahoriCongruence hU.w0.2.1 (mem_J hg _) hx
  by_cases hc : w = cP (E := F) U.w₀
  · subst hc
    exact diagonal_det_mem_iwahoriCongruence hU.w0.2.2 (mem_J hg _) hx
  by_cases hX : w ∈ U.Xs
  · exact scalar_det_mem_of_isDet1 (hU.lev.2.1 w hX) (mem_J hg w) hv hx
  by_cases hY : w ∈ U.Y
  · rw [J_y hU hY]
    exact sc_par _ _ hv hx
  · rw [J_k hU hY hX h0 hc]
    exact sc_par _ _ hv hx
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelBlockRelations (ent index_inl index_inr rev_c rev_n cmp_conj one_cc one_apply_natAdd_castAdd)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco GLa InP IsIwahoriCongruenceSubgroup LocStr Shape SiegelLeviProjection₃ UnitaryHeckeSystem localComponentGL unitaryComponent fsPos lowerRightBlock₂ prodGL siegel ulB)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (b_c b_n cc four valued_entry_le_of_inP valued_entry_le_succ_of_inP valued_sub_one_le_of_mem_iwahoriCongruence mem_D castAdd_ne_natAdd_fin_two one_rev par_iff pos_c pos_n siegelProj_component_apply proj_mem₂ siegelSection_lowerLeft_eq_zero sec_lr sec_mem siegelSection_upperLeft siegelSection_upperRight_eq_zero)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
variable {D : Shape F} {κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m} (Y : UnitaryHeckeSystem D (Aco E q N m) κ) (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
  {lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))}
theorem lk (hLS : LocStr) (hU : U.Ok) (hD : D.Ok) (hY : D.Y = U.Y) (hL : U.Lev D.J) (hf : FintzenShinPairUnramified U.w₀ l m (D.J U.w₀) lam)
    (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hk : k.1 ∈ Y.L.K) : Sa.pr k ∈ prodGL U.J := by
  refine Subgroup.mem_iInf.2 fun w => ?_
  show localComponentGL w (Sa.pr k) ∈ U.J w
  have hw := mem_D Y hk w
  have hKx : localComponentGL w (Sa.pr k) ∈ TameTaylorWilesSystems.Kx w 2 :=
    proj_mem₂ Sa w k (b := fun _ => 0) (b' := fun _ => 0) (fun _ _ h => h) ((hD.op w).2 hw)
  by_cases hX : w ∈ U.Xs
  · refine (hU.lev.2.1 w hX _).2 ⟨hKx, ?_⟩
    have h1 := ((hL.x w hX _).1 hw).2.1
    have e : (localComponentGL w (Sa.pr k)).val = ulB (unitaryComponent w k.1).val := Matrix.ext fun i j => siegelProj_component_apply Sa w k i j
    rwa [e]
  by_cases h0 : w = U.w₀
  · subst h0
    have hP := (hf.mem _).1 hw
    refine (hU.w0.2.1 _).2 ⟨fun i j => ?_, ?_⟩
    · rw [Matrix.sub_apply, siegelProj_component_apply, ← one_cc]
      exact valued_entry_le_of_inP hP _ _
    · rw [siegelProj_component_apply]
      have := valued_entry_le_succ_of_inP hP (a := Fin.castAdd 2 1) (b := Fin.castAdd 2 0) (by simp [fsPos])
      simpa [Matrix.one_apply] using this
  by_cases h1 : w = cP (E := F) U.w₀
  · subst h1
    have hP := (hf.mem _).1 (inv_mem (mem_D Y hk U.w₀))
    have hV := (hLS F U.w₀).2.1
    have ent' : ∀ i j, (localComponentGL (cP (E := F) U.w₀) (Sa.pr k)).val i j =
        UnitaryLift.cL rfl (((unitaryComponent U.w₀ k.1)⁻¹).val (Fin.natAdd 2 j.rev) (Fin.natAdd 2 i.rev)) := fun i j => by
      rw [siegelProj_component_apply, cmp_conj, rev_c, rev_c]
    refine (hU.w0.2.2 _).2 ⟨fun i j => ?_, ?_⟩
    · have e : (UnitaryLift.cL (E := F) (w := U.w₀) rfl) ((1 : Matrix (Fin 2) (Fin 2) (Fv U.w₀)) i j) = (1 : Matrix (Fin 2) (Fin 2) (Fv (cP (E := F) U.w₀))) i j := by
        fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
      rw [Matrix.sub_apply, ent', ← e, ← map_sub, hV, ← one_rev i j]
      exact valued_entry_le_of_inP hP _ _
    · rw [ent', hV]
      have := valued_entry_le_succ_of_inP hP (a := Fin.natAdd 2 (1 : Fin 2)) (b := Fin.natAdd 2 (0 : Fin 2)) (by simp [fsPos])
      simpa [Matrix.one_apply, Fin.rev] using this
  by_cases hYw : w ∈ U.Y
  · rw [J_y hU hYw]
    refine proj_mem₂ Sa w k (b := fun i => i.val) (fun i j h => h) ?_
    have h2 := hw
    rw [hD.iw w (hY ▸ hYw)] at h2
    exact h2
  · rw [J_k hU hYw hX h0 h1]
    exact hKx
theorem ls (hLS : LocStr) (hU : U.Ok) (hL : U.Lev D.J) (hf : FintzenShinPairUnramified U.w₀ l m (D.J U.w₀) lam)
    (g : GLa F 2) (hg : g ∈ prodGL U.J) : (Sa.sec g).1 ∈ Y.L.K := by
  rw [Y.hK]
  refine Subgroup.mem_iInf.2 fun w => ?_
  show unitaryComponent w (Sa.sec g).1 ∈ D.J w
  obtain ⟨v, rfl⟩ : ∃ v, w = cP (E := F) v := ⟨cP (E := F) w, (cc w).symm⟩
  have hv := (hLS F v).2.1
  have hK : ∀ u, localComponentGL u g ∈ TameTaylorWilesSystems.Kx u 2 := fun u => (TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃ (v := u) (a := 2)).ge ((hU.lev.1.1 u).2 (mem_J hg u))
  by_cases hYw : cP (E := F) v ∈ U.Y
  · have hv' : v ∈ U.Y := by have := (conj_place_of_mem_Y hU hYw).1; rwa [cc] at this
    rw [hL.y _ hYw]
    refine sec_mem Sa hv g _ (hK _) (hK _) (fun i j h => ?_) fun i j h => ?_
    · have h1 := mem_J hg (cP (E := F) v)
      rw [J_y hU hYw] at h1
      exact ((par_iff _ _).1 h1).2 i j h
    · have h1 := inv_mem (mem_J hg v)
      rw [J_y hU hv'] at h1
      refine ((par_iff _ _).1 h1).2 j.rev i.rev ?_
      revert h
      fin_cases i <;> fin_cases j <;> simp [Fin.rev]
  by_cases hR : cP (E := F) v ∈ U.Rs
  · rw [hL.r _ (Finset.mem_sdiff.2 ⟨hR, hYw⟩)]
    exact sec_mem Sa hv g _ (hK _) (hK _) (fun i j h => absurd h (b_c i j)) fun i j h => absurd h (b_n i j)
  by_cases hX : cP (E := F) v ∈ U.Xs
  · have hvX : v ∈ U.Xs := by have := (conj_place_of_mem_Xs hU hX).1; rwa [cc] at this
    refine (hL.x _ hX _).2 ⟨sec_mem Sa hv g _ (hK _) (hK _) (fun i j h => absurd h (b_c i j)) fun i j h => absurd h (b_n i j), ?_, ?_⟩
    · have e : ulB (unitaryComponent (cP (E := F) v) (Sa.sec g).1).val = (localComponentGL (cP (E := F) v) g).val :=
        Matrix.ext fun i j => siegelSection_upperLeft Sa _ g i j
      rw [e]
      exact ((hU.lev.2.1 _ hX _).1 (mem_J hg _)).2
    · have hN := ((hU.lev.2.1 _ hvX _).1 (inv_mem (mem_J hg v))).2
      have e : (lowerRightBlock₂ (unitaryComponent (cP (E := F) v) (Sa.sec g).1).val).det = UnitaryLift.cL rfl ((localComponentGL v g)⁻¹.val.det) := by
        rw [Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]
        simp only [lowerRightBlock₂, Matrix.submatrix_apply, sec_lr]
        simp [Fin.rev]
        ring
      have e2 : UnitaryLift.cL (E := F) (w := v) rfl ((localComponentGL v g)⁻¹.val.det) - 1 = UnitaryLift.cL rfl ((localComponentGL v g)⁻¹.val.det - 1) := by
        rw [map_sub, map_one]
      rw [e, e2, hv]
      exact hN
  by_cases h0 : cP (E := F) v = U.w₀
  · have hvc : v = cP (E := F) U.w₀ := by rw [← h0, cc]
    have hJ0 : IsIwahoriCongruenceSubgroup (cP (E := F) v) m (U.J (cP (E := F) v)) := by rw [h0]; exact hU.w0.2.1
    have hJ1 : IsIwahoriCongruenceSubgroup v m (U.J v) := by rw [hvc]; exact hU.w0.2.2
    have hm : ∀ k, k ∈ D.J (cP (E := F) v) ↔ InP (cP (E := F) v) (4 * m) (k.val - 1) := by rw [h0]; exact hf.mem
    refine (hm _).2 ?_
    have hN := inv_mem (mem_J hg v)
    have hu := mem_J hg (cP (E := F) v)
    intro a b n hn
    refine four (P := fun a => ∀ b n, 4 * (n - 1) < 4 * (m : ℤ) + fsPos a - fsPos b →
      Valued.v (((unitaryComponent (cP (E := F) v) (Sa.sec g).1).val - 1) a b) ≤ WithZero.exp (-n)) ?_ ?_ a b n hn
    · intro i
      refine four (P := fun b => ∀ n, 4 * (n - 1) < 4 * (m : ℤ) + fsPos (Fin.castAdd 2 i) - fsPos b →
        Valued.v (((unitaryComponent (cP (E := F) v) (Sa.sec g).1).val - 1) (Fin.castAdd 2 i) b) ≤ WithZero.exp (-n)) ?_ ?_
      · intro j n h
        rw [Matrix.sub_apply, siegelSection_upperLeft, one_cc]
        exact valued_sub_one_le_of_mem_iwahoriCongruence hJ0 hu i j n (pos_c i j n h)
      · intro j n h
        have e : (1 : Matrix (Fin 4) (Fin 4) (Fv (cP (E := F) v))) (Fin.castAdd 2 i) (Fin.natAdd 2 j) = 0 :=
          Matrix.one_apply_ne (castAdd_ne_natAdd_fin_two i j)
        rw [Matrix.sub_apply, siegelSection_upperRight_eq_zero, e]
        simp
    · intro i
      refine four (P := fun b => ∀ n, 4 * (n - 1) < 4 * (m : ℤ) + fsPos (Fin.natAdd 2 i) - fsPos b →
        Valued.v (((unitaryComponent (cP (E := F) v) (Sa.sec g).1).val - 1) (Fin.natAdd 2 i) b) ≤ WithZero.exp (-n)) ?_ ?_
      · intro j n h
        rw [Matrix.sub_apply, siegelSection_lowerLeft_eq_zero, one_apply_natAdd_castAdd]
        simp
      · intro j n h
        have e : (1 : Matrix (Fin 4) (Fin 4) (Fv (cP (E := F) v))) (Fin.natAdd 2 i) (Fin.natAdd 2 j) =
            UnitaryLift.cL (E := F) (w := v) rfl ((1 : Matrix (Fin 2) (Fin 2) (Fv v)) j.rev i.rev) := by
          fin_cases i <;> fin_cases j <;> simp [Fin.rev, Fin.natAdd]
        rw [Matrix.sub_apply, sec_lr, e, ← map_sub, hv, ← Matrix.sub_apply]
        exact valued_sub_one_le_of_mem_iwahoriCongruence hJ1 hN j.rev i.rev n (pos_n i j n h)
  by_cases h1 : cP (E := F) v = cP (E := F) U.w₀
  · have hc : D.J (cP (E := F) v) = TameTaylorWilesSystems.Kx (cP (E := F) v) 4 := by rw [h1]; exact hL.c0
    rw [hc]
    exact sec_mem Sa hv g _ (hK _) (hK _) (fun i j h => absurd h (lt_irrefl _)) fun i j h => absurd h (lt_irrefl _)
  · have ho : cP (E := F) v ∉ U.Y ∪ U.ShapePlacesUnramified := by
      simp [PGLTwoLevelData.ShapePlacesUnramified, Finset.mem_union, hYw, hR, hX, h0, h1]
    rw [hL.o _ ho]
    exact sec_mem Sa hv g _ (hK _) (hK _) (fun i j h => absurd h (lt_irrefl _)) fun i j h => absurd h (lt_irrefl _)
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (valued_diag_of_mem_iwahori loc_mul ofA)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
theorem place_y (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Y) {a : TameTaylorWilesSystems.Gv w 2} (ha : a ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) :
    U.ch w 0 (a.val 0 0) * U.ch w 1 (a.val 1 1) =
      ofA (DerivedPatching.psi w (U.c w) a) * ofA (algebraMap (OE E) _ ((U.θ.loc w a.val.det : (OE E)ˣ) : OE E)) := by
  obtain ⟨h0, h1, h2, h3⟩ := valued_diag_of_mem_iwahori ha
  have n0 : a.val 0 0 ≠ 0 := fun e => by rw [e, map_zero] at h0; exact zero_ne_one h0
  have n1 : a.val 1 1 ≠ 0 := fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
  have nd : a.val.det ≠ 0 := fun e => by rw [e, map_zero] at h3; exact zero_ne_one h3
  have n2 : a.val.det / (a.val 0 0 * a.val 1 1) ≠ 0 := div_ne_zero nd (mul_ne_zero n0 n1)
  have e : U.θ.loc w a.val.det = U.θ.loc w (a.val 0 0) * U.θ.loc w (a.val 1 1) := by
    have e1 : a.val.det = a.val 0 0 * a.val 1 1 * (a.val.det / (a.val 0 0 * a.val 1 1)) := by field_simp
    conv_lhs => rw [e1]
    rw [loc_mul _ _ (mul_ne_zero n0 n1) n2, loc_mul _ _ n0 n1, hU.the.1 w _ h2, mul_one]
  rw [e, DerivedPatching.IwahoriCharacterSystem.psi_eq, Units.val_mul]
  show ofA _ * ofA _ = _
  simp only [map_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco Level Shape SiegelLeviProjection₃ UnitaryHeckeSystem localComponentGL unitaryComponent fsPos prodGL siegel ulB)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (cc valued_entry_le_of_inP valued_entry_le_succ_of_inP localComponentDet ofA siegelProj_component_apply siegelProj_component_eq_upperLeftBlock)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
variable {D : Shape F} {κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m} (Y : UnitaryHeckeSystem D (Aco E q N m) κ) (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
  {lam lam' : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))}
theorem union_Zs_eq (U : PGLTwoLevelData F E q N m Λ) : U.Y ∪ U.ShapePlacesUnramified = (U.Y ∪ (U.Rs \ U.Y)) ∪ (U.Xs ∪ {U.w₀, cP (E := F) U.w₀}) := by
  ext x
  simp only [PGLTwoLevelData.ShapePlacesUnramified, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  tauto
theorem disjoint_union_place_sets (hU : U.Ok) : Disjoint (U.Y ∪ (U.Rs \ U.Y)) (U.Xs ∪ {U.w₀, cP (E := F) U.w₀}) := by
  rw [Finset.disjoint_left]
  intro w hw hx
  have hov : w ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∉ UnitaryTraceFormula.ovP F l ∧ w ∉ U.Xs := by
    rcases Finset.mem_union.1 hw with h | h
    · exact ⟨(conj_place_of_mem_Y hU h).2.2, (conj_place_of_mem_Y hU (conj_place_of_mem_Y hU h).1).2.2, fun e => notMem_B_of_mem_Xs hU e (y_b hU h)⟩
    · have h' := (Finset.mem_sdiff.1 h).1
      exact ⟨(conj_place_of_mem_Rs hU h').2.2, (conj_place_of_mem_Rs hU (conj_place_of_mem_Rs hU h').1).2.2, fun e => x_nr hU e h'⟩
  rcases Finset.mem_union.1 hx with h | h
  · exact hov.2.2 h
  · rcases Finset.mem_insert.1 h with e | e
    · exact hov.1 (e ▸ hU.w0.1)
    · have e' := Finset.mem_singleton.1 e
      apply hov.2.1
      rw [e', cc]
      exact hU.w0.1
theorem chi_core (hU : U.Ok) (hY : D.Y = U.Y) (hZ : D.Z = U.ShapePlacesUnramified) (hL : U.Lev D.J) (hK : U.Kap D.J lam κ)
    (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hk : k.1 ∈ Y.L.K) (h0 : unitaryComponent U.w₀ k.1 ∈ D.J U.w₀) (h' : Sa.pr k ∈ prodGL U.J) :
    Y.L.chi k.1 = ofA (c0 hU ⟨_, h'⟩) * AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨_, h0⟩)).val := by
  have e0 : Y.L.chi k.1 = ∏ w ∈ D.Y ∪ D.Z, κ w (unitaryComponent w k.1) := by
    unfold Level.chi
    rw [dif_pos hk]
    exact Y.hχ ⟨_, hk⟩
  rw [e0, hY, hZ, union_Zs_eq, Finset.prod_union (disjoint_union_place_sets hU)]
  congr 1
  · let f : Pl F → Aco E q N m := fun w =>
      ofA (algebraMap (OE E) _ ((U.θ.loc w (localComponentDet w (Sa.pr k)) : (OE E)ˣ) : OE E))
    have hR : ∏ w ∈ U.Y ∪ (U.Rs \ U.Y), f w = ofA (algebraMap (OE E) _ ((detCharacterProduct U (Sa.pr k) : (OE E)ˣ) : OE E)) := by
      rw [Finset.union_sdiff_self_eq_union, detCharacterProduct, Units.coe_prod, map_prod, map_prod]
    show _ = ofA (auxPlaceCharProduct U (Sa.pr k) * algebraMap (OE E) _ ((detCharacterProduct U (Sa.pr k) : (OE E)ˣ) : OE E))
    rw [map_mul, ← hR, Finset.prod_union Finset.disjoint_sdiff, Finset.prod_union Finset.disjoint_sdiff, auxPlaceCharProduct, map_prod]
    have e1 : ∏ w ∈ U.Y, κ w (unitaryComponent w k.1) = (∏ w ∈ U.Y, ofA (DerivedPatching.psi w (U.c w) (localComponentGL w (Sa.pr k)))) * ∏ w ∈ U.Y, f w := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w hw => ?_
      have ha := mem_J h' w
      rw [J_y hU hw] at ha
      have d0 : (unitaryComponent w k.1).val 0 0 = (localComponentGL w (Sa.pr k)).val 0 0 := (siegelProj_component_apply Sa w k 0 0).symm
      have d1 : (unitaryComponent w k.1).val 1 1 = (localComponentGL w (Sa.pr k)).val 1 1 := (siegelProj_component_apply Sa w k 1 1).symm
      rw [hK.y w hw, d0, d1]
      exact place_y hU hw ha
    have e2 : ∏ w ∈ U.Rs \ U.Y, κ w (unitaryComponent w k.1) = ∏ w ∈ U.Rs \ U.Y, f w := by
      refine Finset.prod_congr rfl fun w hw => ?_
      have d : (ulB (unitaryComponent w k.1).val).det = localComponentDet w (Sa.pr k) := by rw [localComponentDet, siegelProj_component_eq_upperLeftBlock]
      rw [hK.r w hw, d]
      rfl
    rw [e1, e2, mul_assoc]
  · rw [Finset.prod_union (Finset.disjoint_left.2 fun w hx hp => ?_),
      Finset.prod_eq_one fun w hw => by rw [hK.x w hw]; rfl, one_mul,
      Finset.prod_pair (hU.spl _ hU.w0.1).2.symm, hK.c0]
    · exact (mul_one _).trans (hK.w0 ⟨_, h0⟩)
    · have hx' := (conj_place_of_mem_Xs hU hx).2.2
      rcases Finset.mem_insert.1 hp with e | e
      · exact hx' (e ▸ hU.w0.1)
      · have e' := Finset.mem_singleton.1 e
        have h3 : cP (E := F) w = U.w₀ := by rw [e', cc]
        exact (conj_place_of_mem_Xs hU (conj_place_of_mem_Xs hU hx).1).2.2 (h3 ▸ hU.w0.1)
theorem lam_eq (hU : U.Ok) (hf : FintzenShinPairUnramified U.w₀ l m (D.J U.w₀) lam) (hf' : FintzenShinPairUnramified U.w₀ l m (D.J U.w₀) lam') (k : D.J U.w₀) :
    lam k = lam' k := by
  have hl : l.Prime := Fact.out
  have hd := (hU.spl _ hU.w0.1).1
  have hP := (hf.mem _).1 k.2
  have one0 : ∀ a b : Fin 4, a ≠ b → k.1.val a b = (k.1.val - 1) a b := fun a b h => by
    rw [Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]
  have hlv : Valued.v (l : Fv U.w₀) = WithZero.exp (-1 : ℤ) := hd.2.2
  have hl0 : (l : Fv U.w₀) ≠ 0 := fun e => by rw [e, map_zero] at hlv; exact WithZero.exp_ne_zero hlv.symm
  have hpow : Valued.v ((l : Fv U.w₀) ^ m) = WithZero.exp (-(m : ℤ)) := by
    rw [map_pow, hlv, ← WithZero.exp_nsmul]
    simp
  have h3 : Valued.v (k.1.val 3 0 / l) ≤ WithZero.exp (-(m : ℤ)) := by
    rw [map_div₀, hlv, one0 3 0 (by decide)]
    have := valued_entry_le_succ_of_inP hP (a := 3) (b := 0) (by simp [fsPos])
    refine div_le_of_le_mul₀ (by simp) (by simp) ?_
    rw [← WithZero.exp_add]
    convert this using 2
    ring
  have hs : Valued.v (k.1.val 0 2 + k.1.val 2 1 + k.1.val 1 3 + k.1.val 3 0 / l) ≤ WithZero.exp (-(m : ℤ)) := by
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
      (max_le ?_ ?_)) ?_)) h3)
    · rw [one0 0 2 (by decide)]; exact valued_entry_le_of_inP hP _ _
    · rw [one0 2 1 (by decide)]; exact valued_entry_le_of_inP hP _ _
    · rw [one0 1 3 (by decide)]; exact valued_entry_le_of_inP hP _ _
  have hx : Valued.v ((k.1.val 0 2 + k.1.val 2 1 + k.1.val 1 3 + k.1.val 3 0 / l) / (l : Fv U.w₀) ^ m) ≤ 1 := by
    rw [map_div₀, hpow]
    exact div_le_one_of_le₀ hs (by simp)
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (localZModSurjection l U.w₀ m ⟨_, hx⟩)
  have e1 := hf.val k n ⟨⟨_, hx⟩, rfl, hn.symm⟩
  have e2 := hf'.val k n ⟨⟨_, hx⟩, rfl, hn.symm⟩
  exact Multiplicative.toAdd.injective (e1.trans e2.symm)
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco IsLocLev Level localComponentGL localToAdelicGL prodGL)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (cc comm_of ldet_locGL_self ldet_locGL_of_ne loc_mul loc_one ofA)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
abbrev RestrictedLocalLevel (hU : U.Ok) (w : Pl F) : Level (Aco E q N m) (TameTaylorWilesSystems.Gv w 2) := (GLTwoProductLevel hU).res (localToAdelicGL w)
theorem Rw_K (hU : U.Ok) (w : Pl F) : (RestrictedLocalLevel (m := m) hU w).K = U.J w := by
  ext x
  constructor
  · intro h
    have := mem_J (show localToAdelicGL w x ∈ prodGL U.J from h) w
    rwa [cmp_loc] at this
  · exact fun h => loc_mem U.J w h
theorem fac (hU : U.Ok) (w : Pl F) : ∀ x ∈ (GLTwoProductLevel (m := m) hU).K, ∃ k, localToAdelicGL w k ∈ (GLTwoProductLevel (m := m) hU).K ∧
    ∀ h, Commute (x * (localToAdelicGL w k)⁻¹) (localToAdelicGL w h) := fun x hx =>
  ⟨localComponentGL w x, loc_mem U.J w (mem_J hx w), fun h => comm_of (by rw [map_mul, map_inv, cmp_loc, mul_inv_cancel]) h⟩
def HasLocalOperator (U : PGLTwoLevelData F E q N m Λ) (w : Pl F) : Prop := w ∈ U.Y ∨ (w ∉ U.B4 ∧ cP (E := F) w ≠ w)
theorem notMem_of_spherical (hU : U.Ok) {w : Pl F} (h : w ∉ U.B4) : w ∉ U.B ∧ w ∉ U.Xs ∧ w ∉ U.Rs ∧ cP (E := F) w ∉ U.B4 := by
  simp only [PGLTwoLevelData.B4, Finset.mem_union, not_or] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, h3, ⟨fun e => h1 ?_, fun e => h2 ?_⟩, fun e => h3 ?_⟩
  · have := hU.cjB _ e; rwa [cc] at this
  · have := (conj_place_of_mem_Xs hU e).1; rwa [cc] at this
  · have := (conj_place_of_mem_Rs hU e).1; rwa [cc] at this
theorem hasLocalOperator_conj (hU : U.Ok) {w : Pl F} (h : HasLocalOperator U w) : HasLocalOperator U (cP (E := F) w) := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (conj_place_of_mem_Y hU h).1
  · exact Or.inr ⟨(notMem_of_spherical hU h).2.2.2, by rw [cc]; exact h'.symm⟩
theorem conj_ne_of_hasLocalOperator (hU : U.Ok) {w : Pl F} (h : HasLocalOperator U w) : cP (E := F) w ≠ w ∧ w ∉ U.Xs ∧ w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ ∧ w ∉ U.Js ∧
    w ∉ UnitaryTraceFormula.ovP F l := by
  rcases h with h | ⟨h, h'⟩
  · exact ⟨(conj_place_of_mem_Y hU h).2.1, fun e => notMem_B_of_mem_Xs hU e (y_b hU h), (y_ne0 hU h).1, (y_ne0 hU h).2, fun e => (notMem_and_ne_of_mem_Js hU e).1 h, (conj_place_of_mem_Y hU h).2.2⟩
  · obtain ⟨h1, h2, h3, -⟩ := notMem_of_spherical hU h
    refine ⟨h', h2, fun e => h1 (e ▸ mem_B_of_mem_places_over hU hU.w0.1), fun e => h1 (e ▸ hU.cjB _ (mem_B_of_mem_places_over hU hU.w0.1)), fun e => h1 (mem_B_of_mem_places_over hU (hU.js w e).1),
      fun e => h1 (mem_B_of_mem_places_over hU e)⟩
theorem level_eq_ite_of_hasLocalOperator (hU : U.Ok) {w : Pl F} (h : HasLocalOperator U w) : U.J w = if w ∈ U.Y then TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 else TameTaylorWilesSystems.Kx w 2 := by
  obtain ⟨-, h1, h2, h3, -, -⟩ := conj_ne_of_hasLocalOperator hU h
  exact hU.lev.2.2 w h1 h2 h3
theorem auxiliary_psi_one (hU : U.Ok) {u : Pl F} (h : u ∈ U.Y) : DerivedPatching.psi u (U.c u) 1 = 1 := (DerivedPatching.IwahoriCharacterSystem.psi_props (hU.tm.1 u h)).1
theorem auxPlaceCharProduct_locGL_of_mem (hU : U.Ok) {w : Pl F} (h : w ∈ U.Y) (k : TameTaylorWilesSystems.Gv w 2) : auxPlaceCharProduct U (localToAdelicGL w k) = DerivedPatching.psi w (U.c w) k := by
  unfold auxPlaceCharProduct
  rw [Finset.prod_eq_single w (fun u hu e => by rw [cmp_loc_ne e]; exact auxiliary_psi_one hU hu) (fun e => absurd h e), cmp_loc]
theorem auxPlaceCharProduct_locGL_of_notMem (hU : U.Ok) {w : Pl F} (h : w ∉ U.Y) (k : TameTaylorWilesSystems.Gv w 2) : auxPlaceCharProduct U (localToAdelicGL w k) = 1 := by
  unfold auxPlaceCharProduct
  refine Finset.prod_eq_one fun u hu => ?_
  rw [cmp_loc_ne (fun e : u = w => h (e ▸ hu))]
  exact auxiliary_psi_one hU hu
theorem detCharacterProduct_y {w : Pl F} (h : w ∈ U.Y ∪ U.Rs) (k : TameTaylorWilesSystems.Gv w 2) : detCharacterProduct U (localToAdelicGL w k) = U.θ.loc w k.val.det := by
  unfold detCharacterProduct
  rw [Finset.prod_eq_single w (fun u hu e => by rw [ldet_locGL_of_ne e, loc_one]) (fun e => absurd h e), ldet_locGL_self]
theorem detCharacterProduct_n {w : Pl F} (h : w ∉ U.Y ∪ U.Rs) (k : TameTaylorWilesSystems.Gv w 2) : detCharacterProduct U (localToAdelicGL w k) = 1 := by
  unfold detCharacterProduct
  exact Finset.prod_eq_one fun u hu => by rw [ldet_locGL_of_ne (fun e : u = w => h (e ▸ hu)), loc_one]
theorem norm_det_sq_product_locGL_of_notMem (hU : U.Ok) {w : Pl F} (h : w ∉ U.Js) (k : TameTaylorWilesSystems.Gv w 2) : jsG U (localToAdelicGL w k) = 1 := by
  unfold jsG
  refine Finset.prod_eq_one fun u hu => ?_
  rw [ldet_locGL_of_ne (fun e : u = w => h (e ▸ hu)), extended_norm_one (degOne_of_mem_Js hU hu), map_one, one_pow]
theorem LM_y (hU : U.Ok) {w : Pl F} (h : w ∈ U.Y) {k : TameTaylorWilesSystems.Gv w 2} (hk : k ∈ U.J w) :
    (GLTwoProductLevel hU).chi (localToAdelicGL w k) = ofA (DerivedPatching.psi w (U.c w) k) * ofA (algebraMap (OE E) _ ((U.θ.loc w k.val.det : (OE E)ˣ) : OE E)) := by
  rw [LM_chi hU (loc_mem U.J w hk), auxPlaceCharProduct_locGL_of_mem hU h, detCharacterProduct_y (Finset.mem_union_left _ h), norm_det_sq_product_locGL_of_notMem hU (conj_ne_of_hasLocalOperator hU (Or.inl h)).2.2.2.2.1,
    map_one, mul_one, map_mul]
theorem LM_s (hU : U.Ok) {w : Pl F} (h : w ∉ U.B4) (h' : cP (E := F) w ≠ w) {k : TameTaylorWilesSystems.Gv w 2} (hk : k ∈ U.J w) :
    (GLTwoProductLevel hU).chi (localToAdelicGL w k) = 1 := by
  obtain ⟨h1, h2, h3, -⟩ := notMem_of_spherical hU h
  have hY : w ∉ U.Y := fun e => h1 (y_b hU e)
  rw [LM_chi hU (loc_mem U.J w hk), auxPlaceCharProduct_locGL_of_notMem hU hY, detCharacterProduct_n (by simp [hY, h3]), norm_det_sq_product_locGL_of_notMem hU (conj_ne_of_hasLocalOperator hU (Or.inr ⟨h, h'⟩)).2.2.2.2.1]
  simp only [Units.val_one, map_one, mul_one]
theorem tame_of (hU : U.Ok) {w : Pl F} {c : Fv w → PolarisedDeformation.DiamondGroupRing E q N} (ct : TameTaylorWilesSystems.IsTameChar w c) :
    TameTaylorWilesSystems.IsTameChar w (fun y => ofA (E := E) (q := q) (N := N) (m := m) (algebraMap (OE E) _ ((U.θ.loc w y : (OE E)ˣ) : OE E) * c y)) := by
  refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
  · show ofA _ = 1
    rw [loc_one, ct.1]
    simp only [Units.val_one, map_one, mul_one]
  · have n0 : x ≠ 0 := fun e => by rw [e, map_zero] at hx; exact zero_ne_one hx
    have n1 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
    simp only [loc_mul _ _ n0 n1, ct.2.1 x y hx hy, Units.val_mul, map_mul]
    ring
  · show ofA _ = 1
    rw [hU.the.1 w x hx, ct.2.2 x hx]
    simp only [Units.val_one, map_one, mul_one]
theorem isTameChar_ch (hU : U.Ok) {w : Pl F} (h : w ∈ U.Y) (i : Fin 2) : TameTaylorWilesSystems.IsTameChar w (U.ch w i) := by
  fin_cases i
  · exact tame_of hU (hU.tm.1 w h)
  · exact tame_of hU (DerivedPatching.IwahoriCharacterSystem.tame_inv (hU.tm.1 w h))
theorem lev_loc (hU : U.Ok) {w : Pl F} (h : HasLocalOperator U w) : IsLocLev (RestrictedLocalLevel (m := m) hU w) (U.ch w) := by
  by_cases hY : w ∈ U.Y
  · refine Or.inr ⟨by rw [Rw_K, J_y hU hY], isTameChar_ch hU hY, fun k => ?_⟩
    have hk : k.1 ∈ U.J w := (Rw_K hU w) ▸ k.2
    have hI : k.1 ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := (J_y hU hY) ▸ hk
    have e := PolynomialOperatorMap₂.chi_res (GLTwoProductLevel (m := m) hU) (localToAdelicGL w) k
    rw [ArithmeticGroupCohomology.SiegelCocycleIndex.chi_mem] at e
    rw [← e, LM_y hU hY hk, Fin.prod_univ_two, ← place_y hU hY hI]
  · rcases h with h | ⟨h, h'⟩
    · exact absurd h hY
    refine Or.inl ⟨by rw [Rw_K, level_eq_ite_of_hasLocalOperator hU (Or.inr ⟨h, h'⟩), if_neg hY], ?_⟩
    ext k
    have hk : k.1 ∈ U.J w := (Rw_K hU w) ▸ k.2
    have e := PolynomialOperatorMap₂.chi_res (GLTwoProductLevel (m := m) hU) (localToAdelicGL w) k
    rw [ArithmeticGroupCohomology.SiegelCocycleIndex.chi_mem] at e
    rw [← e, LM_s hU h h' hk]
    rfl
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
open DerivedPatching.IwahoriCharacterSystem
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco GLa IsDom LocComm LocGlob localToAdelicGL)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (CommuteModIdeal loc_comm mapDomain_mul_mapDomain_comm₃)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
abbrev LocalHeckeElement (hU : U.Ok) (w : Pl F) (δ : TameTaylorWilesSystems.Gv w 2) : MonoidAlgebra (Aco E q N m) (GLa F 2) :=
  (GLTwoProductLevel (m := m) hU).hk (localToAdelicGL w) (U.J w) δ
theorem Tw_eq (hU : U.Ok) (w : Pl F) (δ : TameTaylorWilesSystems.Gv w 2) : LocalHeckeElement (m := m) hU w δ =
    MonoidAlgebra.mapDomainRingHom _ (localToAdelicGL w) ((RestrictedLocalLevel (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ) := by
  have e := PolynomialOperatorMap₂.hecke_eq_mapDomain_hecke_res (GLTwoProductLevel (m := m) hU) (localToAdelicGL w) δ
  rw [Rw_K] at e
  exact e
variable (hC : LocComm) (hG : LocGlob) (hU : U.Ok)
include hC in
theorem locC {w : Pl F} (h : HasLocalOperator U w) {δ δ' : TameTaylorWilesSystems.Gv w 2} (hd : IsDom (RestrictedLocalLevel (m := m) hU w) δ) (hd' : IsDom (RestrictedLocalLevel (m := m) hU w) δ') :
    Finite (U.J w ⧸ TameTaylorWilesSystems.cap (U.J w) (U.J w) δ) ∧
    (RestrictedLocalLevel (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ ∈ (RestrictedLocalLevel (m := m) hU w).hecke ∧
    (RestrictedLocalLevel (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ * (RestrictedLocalLevel (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ' -
      (RestrictedLocalLevel (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ' * (RestrictedLocalLevel (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ ∈ (RestrictedLocalLevel (m := m) hU w).ideal ∧
    (δ' ∈ U.J w → (RestrictedLocalLevel (m := m) hU w).hk (MonoidHom.id _) (U.J w) (δ * δ') -
      (RestrictedLocalLevel (m := m) hU w).chi δ' • (RestrictedLocalLevel (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ ∈ (RestrictedLocalLevel (m := m) hU w).ideal) ∧
    (δ' ∈ Subgroup.center _ → (RestrictedLocalLevel (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ' - MonoidAlgebra.single δ' 1 ∈ (RestrictedLocalLevel (m := m) hU w).ideal ∧
      (RestrictedLocalLevel (m := m) hU w).hk (MonoidHom.id _) (U.J w) (δ * δ') -
        (RestrictedLocalLevel (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ * MonoidAlgebra.single δ' 1 ∈ (RestrictedLocalLevel (m := m) hU w).ideal) := by
  have H := hC F w 2 _ (RestrictedLocalLevel (m := m) hU w) (U.ch w) (lev_loc hU h) δ δ' hd hd'
  obtain ⟨H1, H2, H3, H4, H5, -⟩ := H
  rw [Rw_K] at H1 H2 H3 H4 H5
  exact ⟨H1, H2, H3, H4, H5⟩
include hG in
theorem glob_i (w : Pl F) {t} (ht : t ∈ (RestrictedLocalLevel (m := m) hU w).ideal) :
    MonoidAlgebra.mapDomainRingHom _ (localToAdelicGL w) t ∈ (GLTwoProductLevel (m := m) hU).ideal :=
  (hG _ _ _ (GLTwoProductLevel (m := m) hU) (localToAdelicGL w) (fac hU w)).1 t ht
include hC hG
theorem T_mem {w : Pl F} (h : HasLocalOperator U w) {δ : TameTaylorWilesSystems.Gv w 2} (hd : IsDom (RestrictedLocalLevel (m := m) hU w) δ) : LocalHeckeElement (m := m) hU w δ ∈ (GLTwoProductLevel (m := m) hU).hecke := by
  rw [Tw_eq]
  exact (hG _ _ _ (GLTwoProductLevel (m := m) hU) (localToAdelicGL w) (fac hU w)).2.1 _ (locC hC hU h hd hd).2.1
theorem T_cm {w : Pl F} (h : HasLocalOperator U w) {δ δ' : TameTaylorWilesSystems.Gv w 2} (hd : IsDom (RestrictedLocalLevel (m := m) hU w) δ) (hd' : IsDom (RestrictedLocalLevel (m := m) hU w) δ') :
    CommuteModIdeal (GLTwoProductLevel (m := m) hU) (LocalHeckeElement (m := m) hU w δ) (LocalHeckeElement (m := m) hU w δ') := by
  unfold CommuteModIdeal
  rw [Tw_eq, Tw_eq, ← map_mul, ← map_mul, ← map_sub]
  exact glob_i hG hU w (locC hC hU h hd hd').2.2.1
omit hC hG in
theorem T_ne {w u : Pl F} (hne : u ≠ w) (δ : TameTaylorWilesSystems.Gv w 2) (δ' : TameTaylorWilesSystems.Gv u 2) :
    CommuteModIdeal (GLTwoProductLevel (m := m) hU) (LocalHeckeElement (m := m) hU w δ) (LocalHeckeElement (m := m) hU u δ') := by
  unfold CommuteModIdeal
  rw [Tw_eq, Tw_eq]
  have := mapDomain_mul_mapDomain_comm₃ (S := Aco E q N m) (localToAdelicGL w) (localToAdelicGL u) (fun a b => loc_comm hne a b)
    ((RestrictedLocalLevel (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ) ((RestrictedLocalLevel (m := m) hU u).hk (MonoidHom.id _) (U.J u) δ')
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomainRingHom_apply, this, sub_self]
  exact zero_mem _
theorem T_k {w : Pl F} (h : HasLocalOperator U w) {δ δ' : TameTaylorWilesSystems.Gv w 2} (hd : IsDom (RestrictedLocalLevel (m := m) hU w) δ) (hd' : IsDom (RestrictedLocalLevel (m := m) hU w) δ')
    (hk : δ' ∈ U.J w) : LocalHeckeElement (m := m) hU w (δ * δ') - (GLTwoProductLevel (m := m) hU).chi (localToAdelicGL w δ') • LocalHeckeElement (m := m) hU w δ ∈ (GLTwoProductLevel (m := m) hU).ideal := by
  have e : (GLTwoProductLevel (m := m) hU).chi (localToAdelicGL w δ') = (RestrictedLocalLevel (m := m) hU w).chi δ' :=
    PolynomialOperatorMap₂.chi_res (GLTwoProductLevel (m := m) hU) (localToAdelicGL w) ⟨δ', (Rw_K hU w).symm ▸ hk⟩
  rw [e, Tw_eq, Tw_eq]
  have := glob_i hG hU w ((locC hC hU h hd hd').2.2.2.1 hk)
  have e2 : ∀ (c : Aco E q N m) (t : MonoidAlgebra (Aco E q N m) (TameTaylorWilesSystems.Gv w 2)), MonoidAlgebra.mapDomainRingHom _ (localToAdelicGL w) (c • t) =
      c • MonoidAlgebra.mapDomainRingHom _ (localToAdelicGL w) t := fun c t => MonoidAlgebra.mapDomain_smul _ _ _
  rwa [map_sub, e2] at this
theorem T_z {w : Pl F} (h : HasLocalOperator U w) {δ δ' : TameTaylorWilesSystems.Gv w 2} (hd : IsDom (RestrictedLocalLevel (m := m) hU w) δ) (hd' : IsDom (RestrictedLocalLevel (m := m) hU w) δ')
    (hz : δ' ∈ Subgroup.center _) : LocalHeckeElement (m := m) hU w δ' - MonoidAlgebra.single (localToAdelicGL w δ') 1 ∈ (GLTwoProductLevel (m := m) hU).ideal ∧
      LocalHeckeElement (m := m) hU w (δ * δ') - LocalHeckeElement (m := m) hU w δ * MonoidAlgebra.single (localToAdelicGL w δ') 1 ∈ (GLTwoProductLevel (m := m) hU).ideal := by
  obtain ⟨a, b⟩ := (locC hC hU h hd hd').2.2.2.2 hz
  have a' := glob_i hG hU w a
  have b' := glob_i hG hU w b
  rw [map_sub] at a' b'
  rw [map_mul] at b'
  rw [Tw_eq, Tw_eq]
  simpa [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, Tw_eq] using And.intro a' b'
theorem heckeTransport_hypotheses {w : Pl F} (h : HasLocalOperator U w) {δ : TameTaylorWilesSystems.Gv w 2} (hd : IsDom (RestrictedLocalLevel (m := m) hU w) δ) :
    IsDoubleCosetAdmissible (GLTwoProductLevel (m := m) hU) (localToAdelicGL w) (U.J w) (fun x => (GLTwoProductLevel (m := m) hU).chi (localToAdelicGL w x)) δ := by
  have hres : ∀ x ∈ U.J w, (GLTwoProductLevel (m := m) hU).chi (localToAdelicGL w x) = (RestrictedLocalLevel (m := m) hU w).chi x := fun x hx =>
    PolynomialOperatorMap₂.chi_res (GLTwoProductLevel (m := m) hU) (localToAdelicGL w) ⟨x, (Rw_K hU w).symm ▸ hx⟩
  refine ⟨(locC hC hU h hd hd).1, ?_, fun x hx y hy => ?_, fun u hu hv => ?_, fun y hy => loc_mem U.J w hy, fun y hy => ?_⟩
  · show (GLTwoProductLevel (m := m) hU).chi (localToAdelicGL w 1) = 1
    rw [map_one]
    exact LevelIdealQuotient.chi_one _
  · show (GLTwoProductLevel (m := m) hU).chi (localToAdelicGL w (x * y)) = _
    rw [map_mul]
    exact LevelIdealQuotient.chi_mul _ (loc_mem U.J w hx) (loc_mem U.J w hy)
  · show (GLTwoProductLevel (m := m) hU).chi (localToAdelicGL w _) = (GLTwoProductLevel (m := m) hU).chi (localToAdelicGL w _)
    rw [hres _ hv, hres _ hu]
    exact LevelIdealQuotient.chT_of_isLocLev (RestrictedLocalLevel (m := m) hU w) (lev_loc hU h) hd.1 u ((Rw_K hU w).symm ▸ hu) ((Rw_K hU w).symm ▸ hv)
  · exact (ArithmeticGroupCohomology.SiegelCocycleIndex.chi_mem (GLTwoProductLevel (m := m) hU) ⟨_, loc_mem U.J w hy⟩).symm
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco IsDom LocStr localToAdelicGL prodGL)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (Phi cc diagonalPowerOnSet_apply_self diagonalPowerOnSet_apply_ne₂ first_mono localDualHom localDualHom_spec unif_le)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
theorem tauM_mem_level_conj (hLS : LocStr) (hU : U.Ok) {w : Pl F} (h : HasLocalOperator U w) (g : TameTaylorWilesSystems.Gv w 2) : localDualHom hLS w g ∈ U.J (cP (E := F) w) ↔ g ∈ U.J w := by
  rw [level_eq_ite_of_hasLocalOperator hU (hasLocalOperator_conj hU h), level_eq_ite_of_hasLocalOperator hU h]
  by_cases hY : w ∈ U.Y
  · rw [if_pos (conj_place_of_mem_Y hU hY).1, if_pos hY]
    exact (localDualHom_spec hLS w).2.2.2 g
  · have : cP (E := F) w ∉ U.Y := fun e => hY (by have := (conj_place_of_mem_Y hU e).1; rwa [cc] at this)
    rw [if_neg this, if_neg hY]
    exact (localDualHom_spec hLS w).2.2.1 g
theorem Phi_K (hU : U.Ok) {w : Pl F} (hne : cP (E := F) w ≠ w) {τ : TameTaylorWilesSystems.Gv w 2 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 2}
    (hτ : ∀ g, τ g ∈ U.J (cP (E := F) w) ↔ g ∈ U.J w) : ((GLTwoProductLevel (m := m) hU).res (Phi hne τ)).K = (U.J w).prod (U.J w) := by
  ext ⟨a, d⟩
  rw [Subgroup.mem_prod]
  constructor
  · intro h
    have h' : localToAdelicGL w a * localToAdelicGL (cP (E := F) w) (τ d) ∈ prodGL U.J := h
    have h1 := mem_J h' w
    have h2 := mem_J h' (cP (E := F) w)
    rw [map_mul, cmp_loc, cmp_loc_ne hne.symm, mul_one] at h1
    rw [map_mul, cmp_loc_ne hne, cmp_loc, one_mul] at h2
    exact ⟨h1, (hτ d).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact mul_mem (loc_mem U.J w h1) (loc_mem U.J _ ((hτ d).2 h2))
theorem dom_a (hU : U.Ok) {w : Pl F} (a : ℕ) : IsDom (RestrictedLocalLevel (m := m) hU w) (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 a)) := by
  refine ⟨diagonalPowerOnSet_apply_ne₂ _ _, Or.inr fun i j hij => ?_⟩
  have hu := unif_le (hU.tm.2 w)
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · show Valued.v ((TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 a)).val 0 0) ≤ Valued.v ((TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 a)).val 1 1)
    rw [diagonalPowerOnSet_apply_self, diagonalPowerOnSet_apply_self]
    by_cases h1 : (1 : Fin 2) ∈ TameTaylorWilesSystems.firstS 2 a
    · rw [if_pos h1, if_pos (first_mono a h1)]
    · rw [if_neg h1, map_one]
      split_ifs
      · exact hu
      · simp
  · exact absurd hij (by decide)
  · exact le_rfl
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco BlockParabolicLeviData GLa IsDom LocComm LocGlob LocStr Shape SiegelLeviProjection₃ UnitaryHeckeSystem unitaryComponent localToAdelicGL prodGL siegel)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (Phi Phi_inl Phi_inr Phi_val cc diagonalPowerOnSet_inv_apply_self diagonalPowerOnSet_inv_apply_ne first_mono mapDomain_res_hk doubleCosetOperator_comp_sub_mem_ideal localComponentDet ldet_locGL_of_ne localComponentDet_mul localDualHom localDualHom_spec unif_le)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
theorem dom_b (hLS : LocStr) (hU : U.Ok) {w : Pl F} (b : ℕ) :
    IsDom (RestrictedLocalLevel (m := m) hU (cP (E := F) w)) (localDualHom hLS w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b))) := by
  have hd := (localDualHom_spec hLS w).1
  have hv := (hLS F w).2.1
  have hu := unif_le (hU.tm.2 w)
  refine ⟨fun i j h => ?_, Or.inr fun i j hij => ?_⟩
  · rw [hd, diagonalPowerOnSet_inv_apply_ne _ _ _ _ (fun e => h (Fin.rev_injective e).symm), map_zero]
  · fin_cases i <;> fin_cases j
    · exact le_rfl
    · show Valued.v ((localDualHom hLS w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b))).val 0 0) ≤
        Valued.v ((localDualHom hLS w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b))).val 1 1)
      have e0 := hd (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b)) 0 0
      have e1 := hd (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b)) 1 1
      have r0 : (0 : Fin 2).rev = 1 := rfl
      have r1 : (1 : Fin 2).rev = 0 := rfl
      have hne : Valued.v (U.ϖ w : Fv w) ≠ 0 := (Valuation.ne_zero_iff _).2 (U.ϖ w).ne_zero
      have hi : 1 ≤ Valued.v (((U.ϖ w)⁻¹ : (Fv w)ˣ) : Fv w) := by
        rw [Units.val_inv_eq_inv_val, map_inv₀]
        exact (one_le_inv₀ (zero_lt_iff.2 hne)).2 hu
      rw [r0] at e0
      rw [r1] at e1
      rw [e0, e1, hv, hv, diagonalPowerOnSet_inv_apply_self, diagonalPowerOnSet_inv_apply_self]
      by_cases h1 : (1 : Fin 2) ∈ TameTaylorWilesSystems.firstS 2 b
      · rw [if_pos h1, if_pos (first_mono b h1)]
      · rw [if_neg h1, map_one]
        split_ifs
        · exact hi
        · simp
    · exact absurd hij (by decide)
    · exact le_rfl
variable (hLS : LocStr) (hC : LocComm) (hG : LocGlob) (hU : U.Ok)
def ConjugatePairOperator (w : Pl F) (i : ℕ) : MonoidAlgebra (Aco E q N m) (GLa F 2) :=
  ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, (if a + b = i ∧ (w ∉ U.Y ∨ a = min i 2) then
    ((Ideal.absNorm w.asIdeal : Aco E q N m)) ^ (a * (2 - b)) else 0) •
      (LocalHeckeElement (m := m) hU w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 a)) *
        LocalHeckeElement (m := m) hU (cP (E := F) w) (localDualHom hLS w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b))))
omit hC hG in
theorem mapDomain_local_operator_inl {w : Pl F} (h : HasLocalOperator U w) (δ : TameTaylorWilesSystems.Gv w 2) :
    MonoidAlgebra.mapDomainRingHom _ (Phi (conj_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))
      (((GLTwoProductLevel (m := m) hU).res (Phi (conj_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))).hk (MonoidHom.inl _ _) (U.J w) δ) = LocalHeckeElement (m := m) hU w δ := by
  have e := mapDomain_res_hk (GLTwoProductLevel (m := m) hU) (Phi (conj_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w)) (MonoidHom.inl _ _) (U.J w) δ (fun x hx => by
    rw [Phi_K hU _ (tauM_mem_level_conj hLS hU h)]
    exact Subgroup.mem_prod.2 ⟨hx, one_mem _⟩)
  rw [Phi_inl] at e
  exact e
include hC hG in
theorem mapDomain_local_operator_inr {w : Pl F} (h : HasLocalOperator U w) (b : ℕ) :
    MonoidAlgebra.mapDomainRingHom _ (Phi (conj_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))
      (((GLTwoProductLevel (m := m) hU).res (Phi (conj_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))).hk (MonoidHom.inr _ _) (U.J w) (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b))) -
      LocalHeckeElement (m := m) hU (cP (E := F) w) (localDualHom hLS w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b))) ∈ (GLTwoProductLevel (m := m) hU).ideal := by
  have e := mapDomain_res_hk (GLTwoProductLevel (m := m) hU) (Phi (conj_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w)) (MonoidHom.inr _ _) (U.J w) (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b)) (fun x hx => by
    rw [Phi_K hU _ (tauM_mem_level_conj hLS hU h)]
    exact Subgroup.mem_prod.2 ⟨one_mem _, hx⟩)
  rw [Phi_inr] at e
  have e' : MonoidAlgebra.mapDomainRingHom (Aco E q N m) (Phi (conj_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w)) _ = _ := e
  rw [e']
  exact doubleCosetOperator_comp_sub_mem_ideal (L := GLTwoProductLevel (m := m) hU) (j := localToAdelicGL (cP (E := F) w)) (localDualHom hLS w) (localDualHom_spec hLS w).2.1 (tauM_mem_level_conj hLS hU h)
    (ψ := fun x => (GLTwoProductLevel (m := m) hU).chi (localToAdelicGL (cP (E := F) w) x)) (heckeTransport_hypotheses hC hG hU (hasLocalOperator_conj hU h) (dom_b hLS hU b))
variable {D : Shape F} {κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m} (Y : UnitaryHeckeSystem D (Aco E q N m) κ) (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
  {lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))}
omit hC hG in
include Sa in
theorem chi_lev (hD : D.Ok) (hY : D.Y = U.Y) (hZ : D.Z = U.ShapePlacesUnramified) (hL : U.Lev D.J) (hK : U.Kap D.J lam κ)
    (hf : FintzenShinPairUnramified U.w₀ l m (D.J U.w₀) lam) {w : Pl F} (h : HasLocalOperator U w) (Bk : BlockParabolicLeviData (Fv w)) (k : Bk.P) (hk : D.j w k.1 ∈ Y.L.K) :
    ((GLTwoProductLevel (m := m) hU).res (Phi (conj_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))).chi (Bk.pr k) = Y.L.chi (D.j w k.1) := by
  obtain ⟨hne, hX, h0, h1, hJs, hov⟩ := conj_ne_of_hasLocalOperator hU h
  obtain ⟨hs, he⟩ := (hLS F w).2.2.2.2.2.2 (D.j w) (hD.loc w hne) hne Bk Sa (localDualHom hLS w) (localDualHom_spec hLS w).1 k
  let k' : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ⟨D.j w k.1, hs⟩
  have hp : Sa.pr k' ∈ prodGL U.J := lk Y Sa hLS hU hD hY hL hf k' hk
  have hw0 : unitaryComponent U.w₀ k'.1 = 1 := (hD.loc w hne).other _ _ (Ne.symm h0) (fun e => h1 (by rw [← cc w, ← e]))
  have hm0 : unitaryComponent U.w₀ k'.1 ∈ D.J U.w₀ := by rw [hw0]; exact one_mem _
  have hc := chi_core Y Sa hU hY hZ hL hK k' hk hm0 hp
  have hl1 : (⟨_, hm0⟩ : D.J U.w₀) = 1 := Subtype.ext hw0
  rw [hl1, map_one] at hc
  have hPhi : Phi hne (localDualHom hLS w) (Bk.pr k) = Sa.pr k' := he.symm
  have hMK : Bk.pr k ∈ ((GLTwoProductLevel (m := m) hU).res (Phi hne (localDualHom hLS w))).K := by
    show Phi hne (localDualHom hLS w) (Bk.pr k) ∈ prodGL U.J
    rw [hPhi]; exact hp
  rw [← PolynomialOperatorMap₂.chi_res (GLTwoProductLevel (m := m) hU) (Phi hne (localDualHom hLS w)) ⟨_, hMK⟩]
  show (GLTwoProductLevel (m := m) hU).chi (Phi hne (localDualHom hLS w) (Bk.pr k)) = Y.L.chi k'.1
  rw [hc, hPhi, LM_chi hU hp]
  have hjs : jsG U (Sa.pr k') = 1 := by
    unfold jsG
    refine Finset.prod_eq_one fun u hu => ?_
    have e1 : u ≠ w := fun e => hJs (e ▸ hu)
    have e2 : u ≠ cP (E := F) w := fun e => (conj_ne_of_hasLocalOperator hU (hasLocalOperator_conj hU h)).2.2.2.2.1 (e ▸ hu)
    have e3 : localComponentDet u (Sa.pr k') = 1 := by
      rw [← hPhi, Phi_val, localComponentDet_mul, ldet_locGL_of_ne e1, ldet_locGL_of_ne e2, one_mul]
    rw [e3, extended_norm_one (degOne_of_mem_Js hU hu), map_one, one_pow]
  rw [hjs, map_one, mul_one]
  have e0 : (Multiplicative.toAdd (1 : Multiplicative (ZMod (l ^ m)))).val = 0 := ZMod.val_zero
  rw [e0, pow_zero, mul_one]
  rfl
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco GLa IsLocLev LocComm LocGlob LocSat LocStr Shape SiegelLeviProjection₃ UnitaryHeckeSystem unitaryComponent iwahoriFourCharacter siegel)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (Phi localDualHom localDualHom_spec)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
variable (hLS : LocStr) (hC : LocComm) (hG : LocGlob) (hS : LocSat) (hU : U.Ok)
variable {D : Shape F} {κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m} (Y : UnitaryHeckeSystem D (Aco E q N m) κ) (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
  {lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))}
include hC hG hS in
theorem loc_op (hD : D.Ok) (hY : D.Y = U.Y) (hZ : D.Z = U.ShapePlacesUnramified) (hL : U.Lev D.J) (hK : U.Kap D.J lam κ)
    (hf : FintzenShinPairUnramified U.w₀ l m (D.J U.w₀) lam)
    (hloc : ∀ w, w ∉ D.Z → cP (E := F) w ≠ w → (Y.L.res (D.j w)).K = D.J w ∧ IsLocLev (Y.L.res (D.j w)) (iwahoriFourCharacter U.ch w) ∧
      ∀ x ∈ Y.L.K, ∃ k, D.j w k ∈ Y.L.K ∧ ∀ h, Commute (x * (D.j w k)⁻¹) (D.j w h))
    {w : Pl F} (h : HasLocalOperator U w) (hz : w ∉ D.Z) (i : ℕ) (hi : i ≤ 4) : ∃ o : MonoidAlgebra (Aco E q N m) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
      Y.L.hk (D.j w) (D.J w) (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 4 i)) - MonoidAlgebra.mapDomain (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype o ∈ Y.L.ideal ∧
      (∀ g ∈ o.coeff.support, ∀ u, u ≠ w → u ≠ cP (E := F) w → unitaryComponent u g.1 = 1) ∧
      MonoidAlgebra.mapDomain Sa.pr o - ConjugatePairOperator hLS hU w i ∈ (GLTwoProductLevel (m := m) hU).ideal := by
  have hne := (conj_ne_of_hasLocalOperator hU h).1
  obtain ⟨K1, lev, fc⟩ := hloc w hz hne
  obtain ⟨Bk⟩ := (hLS F w).2.2.2.2.1
  have c7 := fun g => (hLS F w).2.2.2.2.2.2 (D.j w) (hD.loc w hne) hne Bk Sa (localDualHom hLS w) (localDualHom_spec hLS w).1 g
  have hKx : (Y.L.res (D.j w)).K = TameTaylorWilesSystems.Kx w 4 ↔ w ∉ U.Y := by
    rw [K1]
    constructor
    · intro e hw
      exact LevelIdealQuotient.iwahori_ne_Kx (by norm_num) ((hD.iw w (hY ▸ hw)).symm.trans e)
    · intro hw
      refine hD.mx w fun e => ?_
      rcases Finset.mem_union.1 e with e | e
      · exact hw (hY ▸ e)
      · exact hz e
  have hJ : U.J w = if (Y.L.res (D.j w)).K = TameTaylorWilesSystems.Kx w 4 then TameTaylorWilesSystems.Kx w 2 else TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := by
    rw [level_eq_ite_of_hasLocalOperator hU h]
    by_cases hw : w ∈ U.Y
    · rw [if_pos hw, if_neg (fun e => hKx.1 e hw)]
    · rw [if_neg hw, if_pos (hKx.2 hw)]
  have hchi : ∀ k : Bk.P, k.1 ∈ (Y.L.res (D.j w)).K →
      ((GLTwoProductLevel (m := m) hU).res (Phi (conj_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))).chi (Bk.pr k) = (Y.L.res (D.j w)).chi k.1 := fun k hk =>
    (chi_lev hLS hU Y Sa hD hY hZ hL hK hf h Bk k hk).trans (PolynomialOperatorMap₂.chi_res Y.L (D.j w) ⟨k.1, hk⟩)
  obtain ⟨o, R1, R2⟩ := hS F w _ Bk (Y.L.res (D.j w)) ((GLTwoProductLevel (m := m) hU).res (Phi (conj_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))) (iwahoriFourCharacter U.ch w) (U.ϖ w)
    (U.J w) i lev (hU.tm.2 w) hi hJ (Phi_K hU _ (tauM_mem_level_conj hLS hU h)) hchi
  simp only [hKx] at R2
  let jP : Bk.P →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ((D.j w).comp Bk.P.subtype).codRestrict _ fun g => (c7 g).choose
  refine ⟨MonoidAlgebra.mapDomain jP o, ?_, fun g hg u h1 h2 => ?_, ?_⟩
  · have G := hG _ _ _ Y.L (D.j w) fc
    have e1 : Y.L.hk (D.j w) (Y.L.res (D.j w)).K (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 4 i)) = MonoidAlgebra.mapDomainRingHom _ (D.j w)
        ((Y.L.res (D.j w)).hk (MonoidHom.id _) (Y.L.res (D.j w)).K (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 4 i))) := G.2.2 _
    have e2 : MonoidAlgebra.mapDomainRingHom (Aco E q N m) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (MonoidAlgebra.mapDomainRingHom _ jP o) =
        MonoidAlgebra.mapDomainRingHom _ (D.j w) (MonoidAlgebra.mapDomainRingHom _ Bk.P.subtype o) := by
      have hc : (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype.comp jP = (D.j w).comp Bk.P.subtype := rfl
      have := congrArg (fun f => MonoidAlgebra.mapDomainRingHom (Aco E q N m) f o) hc
      simpa only [MonoidAlgebra.mapDomainRingHom_comp, RingHom.comp_apply] using this
    have e3 := G.1 _ R1
    have e4 : MonoidAlgebra.mapDomain (D.j w) ((Y.L.res (D.j w)).hk (MonoidHom.id _) (Y.L.res (D.j w)).K (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 4 i)) -
        MonoidAlgebra.mapDomain Bk.P.subtype o) = _ := map_sub (MonoidAlgebra.mapDomainRingHom _ (D.j w)) _ _
    rw [e4, ← e1, K1] at e3
    have e2' : MonoidAlgebra.mapDomain (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (MonoidAlgebra.mapDomain jP o) = _ := e2
    rw [e2']
    exact e3
  · have h3 := Finsupp.mapDomain_support (show g ∈ (Finsupp.mapDomain jP o.coeff).support from hg)
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h3
    exact (hD.loc w hne).other _ _ h1 h2
  · let Φ := Phi (conj_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w)
    have hcomp : Sa.pr.comp jP = Φ.comp Bk.pr := MonoidHom.ext fun g => (c7 g).choose_spec
    have e3 : MonoidAlgebra.mapDomainRingHom (Aco E q N m) Sa.pr (MonoidAlgebra.mapDomainRingHom _ jP o) =
        MonoidAlgebra.mapDomainRingHom _ Φ (MonoidAlgebra.mapDomainRingHom _ Bk.pr o) := by
      have := congrArg (fun f => MonoidAlgebra.mapDomainRingHom (Aco E q N m) f o) hcomp
      simpa only [MonoidAlgebra.mapDomainRingHom_comp, RingHom.comp_apply] using this
    have R3 := PolynomialOperatorMap₂.ideal_map (GLTwoProductLevel (m := m) hU) Φ R2
    have e6 : ∀ x y : MonoidAlgebra (Aco E q N m) (TameTaylorWilesSystems.Gv w 2 × TameTaylorWilesSystems.Gv w 2), MonoidAlgebra.mapDomain Φ (x - y) =
        MonoidAlgebra.mapDomainRingHom (Aco E q N m) Φ x - MonoidAlgebra.mapDomainRingHom (Aco E q N m) Φ y :=
      fun x y => map_sub (MonoidAlgebra.mapDomainRingHom (Aco E q N m) Φ) x y
    rw [e6] at R3
    have key : ∀ a b c : MonoidAlgebra (Aco E q N m) (GLa F 2), a - b ∈ (GLTwoProductLevel (m := m) hU).ideal → b - c ∈ (GLTwoProductLevel (m := m) hU).ideal →
        a - c ∈ (GLTwoProductLevel (m := m) hU).ideal := fun a b c h1 h2 => (sub_add_sub_cancel a b c) ▸ add_mem h1 h2
    have e3' : MonoidAlgebra.mapDomain Sa.pr (MonoidAlgebra.mapDomain jP o) = _ := e3
    rw [e3']
    refine key _ _ _ R3 ?_
    rw [map_sum, ConjugatePairOperator, ← Finset.sum_sub_distrib]
    refine sum_mem fun a _ => ?_
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun b _ => ?_
    have e5 : ∀ (c : Aco E q N m) (t : MonoidAlgebra (Aco E q N m) (TameTaylorWilesSystems.Gv w 2 × TameTaylorWilesSystems.Gv w 2)), MonoidAlgebra.mapDomainRingHom _ Φ (c • t) =
        c • MonoidAlgebra.mapDomainRingHom _ Φ t := fun c t => MonoidAlgebra.mapDomain_smul _ _ _
    rw [e5, map_mul, mapDomain_local_operator_inl hLS hU h, ← smul_sub, ← mul_sub, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (mapDomain_local_operator_inr hLS hC hG hU h b))
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco Beta GLa Level LocComm localToAdelicGL localToAdelicPGL transl detTwistFunction)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (Rel det_diagonalPowerOnSet_first det_loc localIdele_mul_snd)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
abbrev OperatorPolynomialRing (U : PGLTwoLevelData F E q N m Λ) : Type := MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ
def zt (U : PGLTwoLevelData F E q N m Λ) (w : Pl F) (z : (Fv w)ˣ) : Λˣ := twistedIdeleChar U (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2
theorem localTwistChar_mul (w : Pl F) (a b : (Fv w)ˣ) : zt U w (a * b) = zt U w a * zt U w b := by
  rw [zt, localIdele_mul_snd, map_mul]; rfl
theorem zt_eq_eta (w : Pl F) (z : (Fv w)ˣ) : zt U w z = U.eta w z := by
  have e : ∀ {A : Type} [CommRing A] (η : LocalGlobalTorsion.RC F A), η.loc w (z : Fv w) = η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 := fun η => by
    unfold LocalGlobalTorsion.RC.loc
    rw [dif_neg z.ne_zero, Units.mk0_val]
  rw [PGLTwoLevelData.eta, e U.ψ, e U.θ]
  rfl
theorem hEta (U : PGLTwoLevelData F E q N m Λ) : ∀ x : (F : Type)ˣ, twistedIdeleChar U (AutomorphicRepresentationsGL.principalIdele₂ F x).2 = 1 := fun x => by
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, U.ψ.triv, U.θ.triv, map_one, one_mul]
variable (hB : Beta) (hU : U.Ok)
include hB in
theorem twS : ∀ f ∈ U.Z.L.sub Λ, detTwistFunction (twistedIdeleChar U) f ∈ (GLTwoProductLevel (m := m) hU).sub Λ ∧ ∀ (w : Pl F) δ, Finite (U.J w ⧸ TameTaylorWilesSystems.cap (U.J w) (U.J w) δ) →
    transl Λ ((GLTwoProductLevel (m := m) hU).hk (localToAdelicGL w) (U.J w) δ) (detTwistFunction (twistedIdeleChar U) f) =
      (twistedIdeleChar U (GeneralLinearGroup.det (localToAdelicGL w δ)) : Λ) • detTwistFunction (twistedIdeleChar U) (transl Λ (U.Z.L.hk (localToAdelicPGL w) (U.J w) δ) f) := by
  have hl : l.Prime := Fact.out
  have hu : IsUnit (2 : Λ) := by
    have := PrimaryPartSmallLevel.unit_of (R := Λ) hl (lm_zero hU) (n := 2) (fun h => by
      have := Nat.le_of_dvd (by norm_num) h
      have := hU.pos.2
      omega)
    exact_mod_cast this
  exact (hB F (Aco E q N m) Λ (Aco E q N m) (OperatorPolynomialRing U) U.J U.Z.L U.Z.a (GLTwoProductLevel hU) (GLTwoProductLevel hU).scalarHeckeAction (twistedIdeleChar U) 0 hU.lev.1 U.Z.hK rfl hu (hEta U)
    (fun g hg => scal_mem hU hg) (fun g hg => twistAux₂ hU hg)).2
theorem Rel.twisted_rel_C_mul {t : MonoidAlgebra (Aco E q N m) (GLa F 2)} {p : OperatorPolynomialRing U} (c : Λ)
    (h : ∀ f ∈ U.Z.L.sub Λ, transl Λ t (detTwistFunction (twistedIdeleChar U) f) = c • detTwistFunction (twistedIdeleChar U) (transl Λ (U.Z.a.op p) f)) :
    Rel U.Z.a (twistedIdeleChar U) t (C c * p) := by
  intro f hf
  have e : (C c : OperatorPolynomialRing U) = algebraMap Λ (OperatorPolynomialRing U) c := rfl
  rw [Level.Act.congr Λ (U.Z.a.mul _ p) hf, map_mul, Module.End.mul_apply, e,
    TwistedHeckeOperators.op_alg _ (U.Z.L.transl_mem (U.Z.a.mem p) hf), TwistedHeckeOperators.twf_map_smul]
  exact h f hf
include hB in
theorem rel_var {w : Pl F} (h : HasLocalOperator U w) (hw : w ∈ LocalGlobalTorsion.opI U.Yu U.B) (hC : LocComm) :
    Rel U.Z.a (twistedIdeleChar U) (LocalHeckeElement (m := m) hU w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 1))) (C (zt U w (U.ϖ w) : Λ) * U.var w) := by
  refine Rel.twisted_rel_C_mul _ fun f hf => ?_
  have hfin := (locC hC hU h (dom_a hU 1) (dom_a hU 1)).1
  rw [(twS hB hU f hf).2 w _ hfin, det_loc, det_diagonalPowerOnSet_first]
  have e : U.var w = X ⟨w, hw⟩ := dif_pos hw
  rw [e, Level.Act.congr Λ (U.Z.hop ⟨w, hw⟩) hf]
  rfl
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco Beta GLa IsDom LocComm LocGlob LocStr localToAdelicGL detTwistFunction)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (Rel det_loc det_sc dg1 dg1_mem_parahoric di0 di2 diagonalPowerOnSet_apply dual_0 dual_1 dual_2 loc_scalar scal_val scalar_center localDualHom localDualHom_spec unif_le)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
def zc (U : PGLTwoLevelData F E q N m Λ) (w : Pl F) : (Fv (cP (E := F) w))ˣ := Units.map (UnitaryLift.cL (E := F) (w := w) rfl).toMonoidHom (U.ϖ w)
def uc (U : PGLTwoLevelData F E q N m Λ) (w : Pl F) : (Fv (cP (E := F) w))ˣ := (U.ϖ (cP (E := F) w))⁻¹ * zc U w
theorem conjUniformizer_val (w : Pl F) : (zc U w : Fv (cP (E := F) w)) = UnitaryLift.cL rfl (U.ϖ w : Fv w) := rfl
theorem conjUniformizer_eq (w : Pl F) : zc U w = U.ϖ (cP (E := F) w) * uc U w := by simp [uc]
theorem valuation_uc (hLS : LocStr) (hU : U.Ok) (w : Pl F) : Valued.v (uc U w : Fv (cP (E := F) w)) = 1 := by
  have h1 : Valued.v (zc U w : Fv (cP (E := F) w)) = WithZero.exp (-1 : ℤ) := by
    rw [conjUniformizer_val, (hLS F w).2.1]; exact hU.tm.2 w
  have h2 : Valued.v (U.ϖ (cP (E := F) w) : Fv (cP (E := F) w)) = WithZero.exp (-1 : ℤ) := hU.tm.2 _
  rw [uc, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, h1, h2]
  exact inv_mul_cancel₀ (WithZero.exp_ne_zero)
theorem isDom_diagonal_of_unit (hU : U.Ok) {w : Pl F} {u : (Fv w)ˣ} (hu : Valued.v (u : Fv w) = 1) : IsDom (RestrictedLocalLevel (m := m) hU w) (dg1 u) := by
  refine ⟨fun i j h => Matrix.diagonal_apply_ne _ h, Or.inr fun i j hij => ?_⟩
  have h0 : Valued.v ((dg1 u).val 0 0) = 1 := by simp [dg1, hu]
  have h1 : Valued.v ((dg1 u).val 1 1) = 1 := by simp [dg1]
  fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact absurd hij (by decide) | exact h0.trans_le h1.ge
theorem sc_dom (hU : U.Ok) {w : Pl F} (z : (Fv w)ˣ) : IsDom (RestrictedLocalLevel (m := m) hU w) (GeneralLinearGroup.scalar (Fin 2) z) := by
  refine ⟨fun i j h => ?_, Or.inr fun i j hij => ?_⟩
  · rw [scal_val]; exact Matrix.diagonal_apply_ne _ h
  · rw [scal_val, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
theorem mul_dom (hU : U.Ok) {w : Pl F} (ϖ : (Fv w)ˣ) (hϖ : TameTaylorWilesSystems.Unif ϖ) {u : (Fv w)ˣ} (hu : Valued.v (u : Fv w) = 1) :
    IsDom (RestrictedLocalLevel (m := m) hU w) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1) * dg1 u) := by
  have e : (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1) * dg1 u).val = Matrix.diagonal ![(ϖ : Fv w) * u, 1] := by
    have e1 : (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)).val = Matrix.diagonal ![(ϖ : Fv w), 1] := by
      refine Matrix.ext fun i j => ?_
      rw [diagonalPowerOnSet_apply]
      fin_cases i <;> fin_cases j <;> simp [TameTaylorWilesSystems.firstS]
    rw [Units.val_mul, e1]
    show _ * Matrix.diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp
  refine ⟨fun i j h => by rw [e]; exact Matrix.diagonal_apply_ne _ h, Or.inr fun i j hij => ?_⟩
  rw [e, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  have h0 : Valued.v ((ϖ : Fv w) * u) ≤ 1 := by rw [map_mul, hu, mul_one]; exact unif_le hϖ
  fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact absurd hij (by decide) | simpa using h0
variable (hLS : LocStr) (hC : LocComm) (hG : LocGlob) (hB : Beta) (hU : U.Ok)
def chU (w : Pl F) : Aco E q N m := (GLTwoProductLevel (m := m) hU).chi (localToAdelicGL (cP (E := F) w) (dg1 (uc U w)))
def firstOperatorValues (U : PGLTwoLevelData F E q N m Λ) (w : Pl F) : Fin 3 → OperatorPolynomialRing U :=
  ![1, C (zt U w (U.ϖ w) : Λ) * U.var w, C ((zt U w (U.ϖ w) : Λ) ^ 2)]
def bV (w : Pl F) : Fin 3 → OperatorPolynomialRing U :=
  ![1, C (algebraMap (Aco E q N m) Λ (chU hU w) * (zt U (cP (E := F) w) (U.ϖ (cP (E := F) w)) : Λ) *
      (zt U (cP (E := F) w) (zc U w)⁻¹ : Λ) ^ 2) * U.var (cP (E := F) w),
    C ((zt U (cP (E := F) w) (zc U w)⁻¹ : Λ) ^ 2)]
include hB in
theorem rel_single_scalar (w : Pl F) (z : (Fv w)ˣ) : Rel U.Z.a (twistedIdeleChar U) (MonoidAlgebra.single (localToAdelicGL w (GeneralLinearGroup.scalar (Fin 2) z)) (1 : Aco E q N m))
    (C ((zt U w z : Λ) ^ 2)) := by
  have r := Rel.single (S := Aco E q N m) (a' := U.Z.a) (η := twistedIdeleChar U) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 _ (loc_scalar w z)
  have e : (twistedIdeleChar U (GeneralLinearGroup.det (localToAdelicGL w (GeneralLinearGroup.scalar (Fin 2) z))) : Λ) = (zt U w z : Λ) ^ 2 := by
    rw [det_loc, det_sc, ← zt, localTwistChar_mul, Units.val_mul, sq]
  rw [e] at r
  exact r
include hC hG hB in
theorem rel_sc {w : Pl F} (h : HasLocalOperator U w) (z : (Fv w)ˣ) :
    Rel U.Z.a (twistedIdeleChar U) (LocalHeckeElement (m := m) hU w (GeneralLinearGroup.scalar (Fin 2) z)) (C ((zt U w z : Λ) ^ 2)) :=
  Rel.congr (fun f hf => (twS hB hU f hf).1)
    (T_z hC hG hU h (sc_dom hU z) (sc_dom hU z) (scalar_center w z)).1 (rel_single_scalar hB w z)
include hC hG hB in
theorem rel_one {w : Pl F} (h : HasLocalOperator U w) : Rel U.Z.a (twistedIdeleChar U) (LocalHeckeElement (m := m) hU w 1) (1 : OperatorPolynomialRing U) := by
  have d : IsDom (RestrictedLocalLevel (m := m) hU w) (1 : TameTaylorWilesSystems.Gv w 2) := by
    have := dom_a (m := m) hU (w := w) 0
    rwa [di0] at this
  have e := (T_z hC hG hU h d d (Subgroup.one_mem _)).1
  rw [map_one] at e
  exact Rel.congr (fun f hf => (twS hB hU f hf).1) e Rel.one
include hC hG hB in
theorem rel_a {w : Pl F} (h : HasLocalOperator U w) (a : ℕ) (ha : a < 3) (hw : a = 1 → w ∈ LocalGlobalTorsion.opI U.Yu U.B) :
    Rel U.Z.a (twistedIdeleChar U) (LocalHeckeElement (m := m) hU w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 a))) (firstOperatorValues U w (Fin.ofNat 3 a)) := by
  interval_cases a
  · rw [di0]; exact rel_one hC hG hB hU h
  · exact rel_var hB hU h (hw rfl) hC
  · rw [di2]; exact rel_sc hC hG hB hU h _
include hC hG hB in
theorem rel_b {w : Pl F} (h : HasLocalOperator U w) (b : ℕ) (hb : b < 3) (hw : b = 1 → cP (E := F) w ∈ LocalGlobalTorsion.opI U.Yu U.B) :
    Rel U.Z.a (twistedIdeleChar U) (LocalHeckeElement (m := m) hU (cP (E := F) w) (localDualHom hLS w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b)))) (bV hU w (Fin.ofNat 3 b)) := by
  have hc := hasLocalOperator_conj hU h
  have hτ := (localDualHom_spec hLS w).1
  have tw : ∀ f ∈ U.Z.L.sub Λ, detTwistFunction (twistedIdeleChar U) f ∈ (GLTwoProductLevel (m := m) hU).sub Λ := fun f hf => (twS hB hU f hf).1
  interval_cases b
  · rw [dual_0]; exact rel_one hC hG hB hU hc
  · rw [dual_1 hτ (U.ϖ w) (U.ϖ (cP (E := F) w)) (uc U w) (zc U w) (conjUniformizer_val w) (conjUniformizer_eq w)]
    have hu := valuation_uc hLS hU w
    have hϖ := hU.tm.2 (cP (E := F) w)
    have hm : dg1 (uc U w) ∈ U.J (cP (E := F) w) := by
      rw [level_eq_ite_of_hasLocalOperator hU hc]
      split_ifs
      · exact dg1_mem_parahoric hu _
      · exact dg1_mem_parahoric hu _
    have r0 := rel_var hB hU hc (hw rfl) hC
    have r1 := Rel.smul (chU hU w) r0
    have r2 := Rel.congr tw (T_k hC hG hU hc (dom_a hU 1) (isDom_diagonal_of_unit hU hu) hm) r1
    have r3 := rel_single_scalar (U := U) hB (cP (E := F) w) (zc U w)⁻¹
    have r4 := Rel.mul tw r2 r3
    have r5 := Rel.congr tw (T_z hC hG hU hc (mul_dom hU _ hϖ hu) (sc_dom hU _) (scalar_center _ _)).2 r4
    convert r5 using 1
    show C _ * U.var _ = _
    rw [map_mul, map_mul]
    show _ = C _ * (C _ * U.var _) * C _
    ring
  · rw [dual_2 hτ (U.ϖ w) (zc U w) (conjUniformizer_val w)]; exact rel_sc hC hG hB hU hc _
def satakePolynomial₂ (w : Pl F) (i : ℕ) : OperatorPolynomialRing U :=
  ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, if a + b = i ∧ (w ∉ U.Y ∨ a = min i 2) then
    C ((LocalGlobalTorsion.qw w : Λ) ^ (a * (2 - b))) * firstOperatorValues U w (Fin.ofNat 3 a) * bV hU w (Fin.ofNat 3 b) else 0
theorem rel_sum {ι : Type} (s : Finset ι) {f : ι → MonoidAlgebra (Aco E q N m) (GLa F 2)} {g : ι → OperatorPolynomialRing U}
    (h : ∀ i ∈ s, Rel U.Z.a (twistedIdeleChar U) (f i) (g i)) : Rel U.Z.a (twistedIdeleChar U) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Rel.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Rel.add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
include hC hG hB in
theorem rel_P {w : Pl F} (h : HasLocalOperator U w) (i : ℕ)
    (hc : ∀ a b, a + b = i → (w ∉ U.Y ∨ a = min i 2) → (a = 1 → w ∈ LocalGlobalTorsion.opI U.Yu U.B) ∧ (b = 1 → cP (E := F) w ∈ LocalGlobalTorsion.opI U.Yu U.B)) :
    Rel U.Z.a (twistedIdeleChar U) (ConjugatePairOperator (m := m) hLS hU w i) (satakePolynomial₂ hU w i) := by
  have tw : ∀ f ∈ U.Z.L.sub Λ, detTwistFunction (twistedIdeleChar U) f ∈ (GLTwoProductLevel (m := m) hU).sub Λ := fun f hf => (twS hB hU f hf).1
  refine rel_sum _ fun a ha => rel_sum _ fun b hb => ?_
  by_cases hh : a + b = i ∧ (w ∉ U.Y ∨ a = min i 2)
  · rw [if_pos hh, if_pos hh]
    have r := Rel.smul ((Ideal.absNorm w.asIdeal : Aco E q N m) ^ (a * (2 - b))) (Rel.mul tw
      (rel_a hC hG hB hU h a (Finset.mem_range.1 ha) (hc a b hh.1 hh.2).1)
      (rel_b hLS hC hG hB hU h b (Finset.mem_range.1 hb) (hc a b hh.1 hh.2).2))
    have e : algebraMap (Aco E q N m) Λ ((Ideal.absNorm w.asIdeal : Aco E q N m) ^ (a * (2 - b))) = (LocalGlobalTorsion.qw w : Λ) ^ (a * (2 - b)) := by
      rw [map_pow, map_natCast]
    rw [e, MvPolynomial.algebraMap_eq, ← mul_assoc] at r
    exact r
  · rw [if_neg hh, if_neg hh, zero_smul]
    exact Rel.zero
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco LocStr)
namespace LocalComponentCharacters
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters
export _root_.ArithmeticGroupCohomology.LocalComponentCharacters (cc coef_id dg1 dg1_mem_parahoric)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
theorem localTwistChar_one (w : Pl F) : zt U w 1 = 1 := by
  have := localTwistChar_mul (U := U) w 1 1
  rw [mul_one] at this
  exact left_eq_mul.1 this
theorem localTwistChar_inv (w : Pl F) (a : (Fv w)ˣ) : zt U w a⁻¹ = (zt U w a)⁻¹ := by
  have := localTwistChar_mul (U := U) w a a⁻¹
  rw [mul_inv_cancel, localTwistChar_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm
theorem zt_eq_one_of_valuation_eq_one {w : Pl F} (h1 : U.ψ.Unr w) (h2 : U.θ.Unr w) {u : (Fv w)ˣ} (hu : Valued.v (u : Fv w) = 1) : zt U w u = 1 := by
  rw [zt_eq_eta, PGLTwoLevelData.eta, h1 _ hu, h2 _ hu, map_one, one_mul]
variable (hLS : LocStr) (hU : U.Ok)
include hLS hU in
theorem conjUniformizer_inv {w : Pl F} (h1 : U.ψ.Unr (cP (E := F) w)) (h2 : U.θ.Unr (cP (E := F) w)) :
    zt U (cP (E := F) w) (zc U w)⁻¹ = (zt U (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ := by
  rw [localTwistChar_inv, conjUniformizer_eq, localTwistChar_mul, zt_eq_one_of_valuation_eq_one h1 h2 (valuation_uc hLS hU w), mul_one]
include hLS in
theorem secondOperatorValues_spherical {w : Pl F} (h : w ∉ U.B4) (hs : cP (E := F) w ≠ w) : bV hU w =
    ![1, C (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) * U.var (cP (E := F) w),
      C ((((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) ^ 2)] := by
  have hg : HasLocalOperator U w := Or.inr ⟨h, hs⟩
  have hc := hasLocalOperator_conj hU hg
  obtain ⟨-, hX, -, -, hJ, -⟩ := conj_ne_of_hasLocalOperator hU hc
  have hB : cP (E := F) w ∉ U.B4 := (notMem_of_spherical hU h).2.2.2
  obtain ⟨-, -, hR, -⟩ := notMem_of_spherical hU hB
  have h1 : U.ψ.Unr (cP (E := F) w) := hU.psi.1 _ hX hJ
  have h2 : U.θ.Unr (cP (E := F) w) := hU.the.2 _ hR
  have hm : dg1 (uc U w) ∈ U.J (cP (E := F) w) := by
    rw [level_eq_ite_of_hasLocalOperator hU hc]
    split_ifs
    · exact dg1_mem_parahoric (valuation_uc hLS hU w) _
    · exact dg1_mem_parahoric (valuation_uc hLS hU w) _
  have e1 : chU (m := m) hU w = 1 := LM_s hU hB (by rw [cc]; exact hs.symm) hm
  have e2 := conjUniformizer_inv hLS hU h1 h2
  funext i
  fin_cases i
  · rfl
  · show C _ * _ = C _ * _
    rw [e1, e2, map_one, one_mul, coef_id, zt_eq_eta]
  · show C _ = C _
    rw [e2, ← zt_eq_eta]
theorem firstOperatorValues_eq (w : Pl F) : firstOperatorValues U w = ![1, C (U.eta w (U.ϖ w) : Λ) * U.var w, C ((U.eta w (U.ϖ w) : Λ) ^ 2)] := by
  rw [firstOperatorValues, zt_eq_eta]
include hLS in
theorem sat_sph {w : Pl F} (h : w ∉ U.B4) (hs : cP (E := F) w ≠ w) (i : ℕ) : satakePolynomial₂ hU w i = U.satakeImage w i := by
  have hY : w ∉ U.Y := fun e => (notMem_of_spherical hU h).1 (y_b hU e)
  unfold satakePolynomial₂ PGLTwoLevelData.satakeImage
  rw [secondOperatorValues_spherical hLS hU h hs, firstOperatorValues_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [hY, not_false_eq_true, true_or, and_true]
theorem satakePolynomial_eq_single_term {w : Pl F} (hw : w ∈ U.Y) {i a₀ b₀ : ℕ} (ha : a₀ < 3) (hb : b₀ < 3)
    (h : ∀ a < 3, ∀ b < 3, (a + b = i ∧ a = min i 2) ↔ (a = a₀ ∧ b = b₀)) :
    satakePolynomial₂ hU w i = C ((LocalGlobalTorsion.qw w : Λ) ^ (a₀ * (2 - b₀))) * firstOperatorValues U w (Fin.ofNat 3 a₀) * bV hU w (Fin.ofNat 3 b₀) := by
  have h' : ∀ a < 3, ∀ b < 3, (a + b = i ∧ (w ∉ U.Y ∨ a = min i 2)) ↔ (a = a₀ ∧ b = b₀) := fun a ha' b hb' => by
    simpa [hw] using h a ha' b hb'
  unfold satakePolynomial₂
  rw [Finset.sum_eq_single a₀ (fun a ha' hne => Finset.sum_eq_zero fun b hb' => if_neg fun e =>
      hne ((h' a (Finset.mem_range.1 ha') b (Finset.mem_range.1 hb')).1 e).1) (fun e => absurd (Finset.mem_range.2 ha) e),
    Finset.sum_eq_single b₀ (fun b hb' hne => if_neg fun e => hne ((h' a₀ ha b (Finset.mem_range.1 hb')).1 e).2)
      (fun e => absurd (Finset.mem_range.2 hb) e), if_pos ((h' a₀ ha b₀ hb).2 ⟨rfl, rfl⟩)]
theorem sat_1 {w : Pl F} (hw : w ∈ U.Y) : satakePolynomial₂ hU w 1 = C ((LocalGlobalTorsion.qw w : Λ) ^ 2 * U.eta w (U.ϖ w)) * U.var w := by
  rw [satakePolynomial_eq_single_term hU hw (a₀ := 1) (b₀ := 0) (by norm_num) (by norm_num) (by decide), firstOperatorValues_eq, map_mul]
  show C _ * (C _ * _) * 1 = _
  rw [mul_one, mul_assoc]
theorem restrict_character {w : Pl F} (hc : cP (E := F) w ∈ U.Y) (h2 : U.θ.Unr (cP (E := F) w)) (hv : Valued.v (uc U w : Fv (cP (E := F) w)) = 1) :
    U.res (C (algebraMap (Aco E q N m) Λ (chU hU w))) = 1 := by
  have hm : dg1 (uc U w) ∈ U.J (cP (E := F) w) := by
    rw [J_y hU hc]; exact dg1_mem_parahoric hv _
  have hd : (dg1 (uc U w)).val.det = uc U w := by
    show (Matrix.diagonal _).det = _
    rw [Matrix.det_diagonal]
    simp
  have ct := hU.tm.1 _ hc
  have e1 : U.θ.loc (cP (E := F) w) (dg1 (uc U w)).val.det = 1 := by rw [hd]; exact h2 _ hv
  have e2 : DerivedPatching.psi (cP (E := F) w) (U.c (cP (E := F) w)) (dg1 (uc U w)) = U.c (cP (E := F) w) (uc U w) := by
    rw [DerivedPatching.IwahoriCharacterSystem.psi_eq]
    have a0 : (dg1 (uc U w)).val 0 0 = uc U w := by simp [dg1]
    have a1 : (dg1 (uc U w)).val 1 1 = 1 := by simp [dg1]
    rw [a0, a1, inv_one, ct.1, mul_one]
  rw [chU, LM_y hU hc hm, e1, e2, Units.val_one, map_one, map_one, mul_one]
  exact hU.one _ hc _ hv
theorem sat_2 {w : Pl F} (hw : w ∈ U.Y) : satakePolynomial₂ hU w 2 = C ((LocalGlobalTorsion.qw w : Λ) ^ 4 * (U.eta w (U.ϖ w) : Λ) ^ 2) := by
  rw [satakePolynomial_eq_single_term hU hw (a₀ := 2) (b₀ := 0) (by norm_num) (by norm_num) (by decide), firstOperatorValues_eq, map_mul]
  show C _ * C _ * 1 = _
  rw [mul_one]
include hLS hU in
theorem unr_c {w : Pl F} (hc : cP (E := F) w ∈ U.Y) (h2 : U.θ.Unr (cP (E := F) w)) :
    zt U (cP (E := F) w) (zc U w)⁻¹ = (U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ := by
  obtain ⟨-, hX, -, -, hJ, -⟩ := conj_ne_of_hasLocalOperator hU (Or.inl hc)
  rw [conjUniformizer_inv hLS hU (hU.psi.1 _ hX hJ) h2, zt_eq_eta]
include hLS in
theorem sat_3 {w : Pl F} (hw : w ∈ U.Y) (hc : cP (E := F) w ∈ U.Y) (h2 : U.θ.Unr (cP (E := F) w)) :
    U.res (satakePolynomial₂ hU w 3) = U.res (C ((LocalGlobalTorsion.qw w : Λ) ^ 2 * (U.eta w (U.ϖ w) : Λ) ^ 2 *
      ((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ)) * U.var (cP (E := F) w)) := by
  rw [satakePolynomial_eq_single_term hU hw (a₀ := 2) (b₀ := 1) (by norm_num) (by norm_num) (by decide), firstOperatorValues_eq]
  show U.res (C _ * C _ * (C (_ * _ * _) * _)) = _
  rw [unr_c hLS hU hc h2, zt_eq_eta, mul_assoc (algebraMap _ _ _), coef_id, map_mul (C (R := Λ)) (algebraMap _ _ _)]
  have e := restrict_character hU hc h2 (valuation_uc hLS hU w)
  simp only [map_mul, e, one_mul]
  norm_num
  ring
include hLS in
theorem sat_4 {w : Pl F} (hw : w ∈ U.Y) (hc : cP (E := F) w ∈ U.Y) (h2 : U.θ.Unr (cP (E := F) w)) :
    satakePolynomial₂ hU w 4 = C ((U.eta w (U.ϖ w) : Λ) ^ 2 * (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) ^ 2) := by
  rw [satakePolynomial_eq_single_term hU hw (a₀ := 2) (b₀ := 2) (by norm_num) (by norm_num) (by decide), firstOperatorValues_eq]
  show C _ * C _ * C _ = _
  rw [unr_c hLS hU hc h2]
  simp [map_mul]
end LocalComponentCharacters
end VH

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco ActMk Beta GLa IsDom LocComm LocGlob LocSat LocStr SiegEx detTwistFunction)
open _root_.MiddleDegreeVanishing.VH.LocalComponentCharacters in
open _root_.ArithmeticGroupCohomology.LocalComponentCharacters hiding HasLocalOperator₂ J_k J_y GL2ProductLevel LM_chi LM_s LM_y Phi_K PGL2OperatorPolynomialRing ConjugatePairOperator₂ LevelAtPlace₂ Rw_K T_cm T_k T_mem T_ne T_z DoubleCosetOperatorAt Tw_eq firstOperatorValues₂ firstOperatorValues_eq bV bV_of_spherical c0 c1 chU levelUnitCharacter chi_core chi_lev chr cong_add cong_eq cong_mono cong_mul det_v isDom_dg1 dom_a dom_b ideleCharacterProduct ideleCharacterProduct_val fac glob_i level_eq_ite_of_hasLocalOperator₂ hasLocalOperator_conjPlace conjPlace_ne_of_hasLocalOperator not_mem_exceptional_of_not_mem_B4 hEta hecke_transport_hypotheses jsG jsG_mul jsG_loc_of_not_mem jsG_one degOne_of_mem_Js₂ not_mem_and_ne_of_mem_Js lam_eq lev_loc lk lm_zero locC loc_op ls mapDomain_localOperator_inl mapDomain_localOperator_inr mem_J mul_dom mem_B_of_mem_placesOver place_y psi_one_of_mem_Y localPsiProduct localPsiProduct_mul localPsiProduct_loc_of_not_mem localPsiProduct_one localPsiProduct_loc_of_mem psi_eta rF pow_dvd_degOneToPadicInt_sub degOneToPadicInt_eq_choose degOneToPadicInt_mul degOneToPadicInt_one conjPlace_of_mem_Rs reductionModPrimePow₃ reductionModPrimePow_eq reduction_jsG_eq_prod_sq red_r rel_P rel_a rel_b rel_one rel_sc rel_single_scalar_C_sq rel_sum rel_var restrict_character_at_place satakeImagePolynomial satakeImagePolynomial_eq_single_term sat_1 sat_2 sat_3 sat_4 sat_sph sc_dom scal_mem isTameChar_ch_of_mem_Y tame_of localDualHom_mem_level detCharacterProduct detCharacterProduct_mul detCharacterProduct_n detCharacterProduct_one detCharacterProduct_y eta_det_eq_detCharacterProduct twS twistAux₂ uc valued_uc unr_c conjPlace_of_mem_Xs not_mem_B_of_mem_Xs x_nr y_b conjPlace_of_mem_Y y_ne0 z_chi zc zc_eq_uniformizer character_conjUnit_inv conjUnit_val disjoint_Y_Rs_Xs_pair Y_union_Zs_eq zt zt_eq_eta₂ localTwistChar_inv localCharacterValue_mul localCharacterValue_one zt_eq_one_of_unit in
theorem opsEx'_of (hC : LocComm) (hS : LocSat) (hLS : LocStr) (hSE : SiegEx) (hA : ActMk) (hG : LocGlob) (hB : Beta) : OpsEx' := by
  intro l _ F _ _ E q N m Λ _ _ U D κ Y lam hU hD hY hZ hϖ hI hL hK hf hloc
  obtain ⟨Sa⟩ := hSE (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  have hI4 : ∀ x : D.I, x.1 ∈ U.I4 := fun x => hI ▸ x.2
  have hG' : ∀ x : D.I, HasLocalOperator U x.1.1 := fun x => by
    rcases hI4 x with ⟨h1, h2, -⟩ | ⟨h1, -⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (hU.sub.1 h1)
  have hx := fun x : D.I => hD.idx x.1 x.2
  have ex := fun x : D.I => loc_op hLS hC hG hS hU Y Sa hD hY hZ hL hK hf hloc (hG' x) (hx x).1 x.1.2 (hx x).2.2.2
  choose o h1 h2 h3 using ex
  let G : Set (MonoidAlgebra (Aco E q N m) (GLa F 2)) :=
    {t | ∃ (w : Pl F) (δ : TameTaylorWilesSystems.Gv w 2), HasLocalOperator U w ∧ IsDom (RestrictedLocalLevel (m := m) hU w) δ ∧ t = LocalHeckeElement (m := m) hU w δ}
  have hGh : ∀ t ∈ G, t ∈ (GLTwoProductLevel (m := m) hU).hecke := by
    rintro t ⟨w, δ, h, d, rfl⟩
    exact T_mem hC hG hU h d
  have hGc : ∀ t ∈ G, ∀ t' ∈ G, CommuteModIdeal (GLTwoProductLevel (m := m) hU) t t' := by
    rintro t ⟨w, δ, h, d, rfl⟩ t' ⟨w', δ', h', d', rfl⟩
    by_cases e : w' = w
    · subst e; exact T_cm hC hG hU h d d'
    · exact T_ne hU e δ δ'
  obtain ⟨hH, hcm⟩ := cm_adj hGh hGc
  have hP : ∀ x : D.I, ConjugatePairOperator hLS hU x.1.1 x.1.2 ∈ Algebra.adjoin _ G := fun x => by
    refine Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_ ?_) _
    · exact Algebra.subset_adjoin ⟨_, _, hG' x, dom_a hU a, rfl⟩
    · exact Algebra.subset_adjoin ⟨_, _, hasLocalOperator_conj hU (hG' x), dom_b hLS hU b, rfl⟩
  let oM : D.I → MonoidAlgebra (Aco E q N m) (GLa F 2) := fun x => MonoidAlgebra.mapDomain Sa.pr (o x)
  have hM : ∀ x, oM x ∈ (GLTwoProductLevel (m := m) hU).hecke := fun x => by
    have := add_mem (PrimaryPartSmallLevel.ideal_hecke (h3 x)) (hH (hP x))
    rwa [sub_add_cancel] at this
  have hCm : ∀ x y, oM x * oM y - oM y * oM x ∈ (GLTwoProductLevel (m := m) hU).ideal := fun x y =>
    CommuteModIdeal.congr (hM y) (h3 x) (CommuteModIdeal.symm (CommuteModIdeal.congr (hH (hP x)) (h3 y) (hcm _ (hP y) _ (hP x))))
  obtain ⟨aM, -, hX⟩ := (hA _ _ D.I (GLTwoProductLevel (m := m) hU)).1 oM hM hCm
  have tw : ∀ f ∈ U.Z.L.sub Λ, detTwistFunction (twistedIdeleChar U) f ∈ (GLTwoProductLevel (m := m) hU).sub Λ := fun f hf => (twS hB hU f hf).1
  refine ⟨Sa, siegelRationalToAdelic₂, GLTwoProductLevel hU, productLevelCharacter hU, aM, o, fun x => satakePolynomial₂ hU x.1.1 x.1.2, ?_⟩
  refine ⟨siegelRationalToAdelic_val, rfl, fun g n h => chr hU g n h, fun k hk => lk Y Sa hLS hU hD hY hL hf k hk,
    fun g hg => ls Y Sa hLS hU hL hf g hg, ?_, fun g hg => twistAux₂ hU hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h h' lam' hf' hk
    rw [chi_core Y Sa hU hY hZ hL hK k hk h h', lam_eq hU hf hf' ⟨_, h⟩]
    rfl
  · intro x
    have a := Y.hop x
    have b := h1 x
    rw [hϖ] at a
    have := add_mem a b
    rwa [sub_add_sub_cancel] at this
  · intro x g hg w hw
    have hov : w ∈ UnitaryTraceFormula.ovP F l := hw
    have hn := conj_ne_of_hasLocalOperator hU (hG' x)
    have hn' := conj_ne_of_hasLocalOperator hU (hasLocalOperator_conj hU (hG' x))
    exact h2 x g hg w (fun e => hn.2.2.2.2.2 (e ▸ hov)) (fun e => hn'.2.2.2.2.2 (e ▸ hov))
  · intro x
    rw [hX x, sub_self]
    exact zero_mem _
  · intro x f hf
    have hc : ∀ a b, a + b = x.1.2 → (x.1.1 ∉ U.Y ∨ a = min x.1.2 2) →
        (a = 1 → x.1.1 ∈ LocalGlobalTorsion.opI U.Yu U.B) ∧ (b = 1 → cP (E := F) x.1.1 ∈ LocalGlobalTorsion.opI U.Yu U.B) := fun a b hab hm => by
      rcases hI4 x with ⟨e1, e2, -⟩ | ⟨e1, e2⟩
      · exact ⟨fun _ => Or.inl ⟨(notMem_of_spherical hU e1).1, e2⟩,
          fun _ => Or.inl ⟨(notMem_of_spherical hU (notMem_of_spherical hU e1).2.2.2).1, by rw [cc]; exact e2.symm⟩⟩
      · refine ⟨fun _ => Or.inr e1, fun hb => ?_⟩
        have hm' : a = min x.1.2 2 := hm.resolve_left (fun e => e (hU.sub.1 e1))
        rcases e2 with e | ⟨e, -⟩
        · rw [e] at hab hm'
          omega
        · exact Or.inr e
    have r := Rel.congr tw (h3 x) (rel_P hLS hC hG hB hU (hG' x) x.1.2 hc)
    rw [hX x]
    exact r f hf
  · intro x hx'
    exact sat_sph hLS hU hx' (hx x).2.1 _
  · intro x hw e
    show satakePolynomial₂ hU x.1.1 x.1.2 = _
    rw [e]
    exact sat_1 hU (hU.sub.1 hw)
  · intro x hw hc e1 e2
    have hy := hU.sub.1 hw
    have hcy := hU.sub.1 hc
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · show U.res (satakePolynomial₂ hU x.1.1 x.1.2) = _
      rw [e, sat_2 hU hy]
    · show U.res (satakePolynomial₂ hU x.1.1 x.1.2) = _
      rw [e]
      exact sat_3 hLS hU hy hcy e2
    · show U.res (satakePolynomial₂ hU x.1.1 x.1.2) = _
      rw [e, sat_4 hLS hU hy hcy e2]
end VH

end
end
end MiddleDegreeVanishing
end
end

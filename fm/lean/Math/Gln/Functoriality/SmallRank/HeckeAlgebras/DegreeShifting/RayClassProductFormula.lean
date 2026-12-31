import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitaryU22.FiniteLocalHeckeRing
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.IwahoriCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.AdmissibleCharacters.Places
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F]
def zE (E : Cf l) : ℤ_[l] →+* OE E where
  toFun x := ⟨algebraMap ℚ_[l] (Ql l) (x : ℚ_[l]), ⟨E.algebraMap_mem _, (EllipticTateModule.zO l x).2⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
def rF (l : ℕ) [Fact l.Prime] (w : Pl F) (y : Fv w) : ℤ_[l] :=
  if h : DegOne l w ∧ Valued.v y ≤ 1 then (degreeOneRingHomExists_holds F w l h.1).choose ⟨y, h.2⟩ else 1
theorem degOneToPadicInt_eq_choose {w : Pl F} (h : DegOne l w) {y : Fv w} (hy : Valued.v y ≤ 1) : rF l w y = (degreeOneRingHomExists_holds F w l h).choose ⟨y, hy⟩ :=
  dif_pos ⟨h, hy⟩
theorem degOneToPadicInt_mul {w : Pl F} (h : DegOne l w) {x y : Fv w} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    rF l w (x * y) = rF l w x * rF l w y := by
  have hxy : Valued.v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  rw [degOneToPadicInt_eq_choose h hxy, degOneToPadicInt_eq_choose h hx, degOneToPadicInt_eq_choose h hy, ← map_mul]
  rfl
theorem degOneToPadicInt_one {w : Pl F} (h : DegOne l w) : rF l w 1 = 1 := by
  rw [degOneToPadicInt_eq_choose h (by simp)]
  exact map_one _
theorem pow_dvd_degOneToPadicInt_sub {w : Pl F} (h : DegOne l w) {x : Fv w} (hx : Valued.v x ≤ 1) {m : ℕ} {n : ℤ} (hc : CongruentIntModPow w m x n) :
    (l : ℤ_[l]) ^ m ∣ rF l w x - n := by
  rw [degOneToPadicInt_eq_choose h hx]
  exact (degreeOneRingHomExists_holds F w l h).choose_spec ⟨x, hx⟩ m n hc
def localComponentDet (w : Pl F) (g : GLa F 2) : Fv w := (localComponentGL w g).val.det
theorem localComponentDet_mul (w : Pl F) (g h : GLa F 2) : localComponentDet w (g * h) = localComponentDet w g * localComponentDet w h := by
  simp [localComponentDet, Matrix.det_mul]
theorem localComponentDet_one (w : Pl F) : localComponentDet w (1 : GLa F 2) = 1 := by simp [localComponentDet]
theorem ldet_ne_zero (w : Pl F) (g : GLa F 2) : localComponentDet w g ≠ 0 := by
  have : IsUnit (localComponentGL w g).val.det := (Matrix.isUnit_iff_isUnit_det _).1 (localComponentGL w g).isUnit
  exact this.ne_zero
theorem localIdele_mul_snd (w : Pl F) (a b : (Fv w)ˣ) : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (a * b)).2 = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w a).2 * (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w b).2 := by
  refine Units.ext (AutomorphicRepresentationsGL.ext_ev fun u => ?_)
  by_cases h : u = w
  · subst h; simp [AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_self]
  · simp [AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_ne h]
variable {A : Type} [CommRing A]
theorem loc_mul (η : LocalGlobalTorsion.RC F A) (w : Pl F) {x y : Fv w} (hx : x ≠ 0) (hy : y ≠ 0) :
    η.loc w (x * y) = η.loc w x * η.loc w y := by
  unfold LocalGlobalTorsion.RC.loc
  rw [dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy), ← map_mul, ← localIdele_mul_snd]
  congr 3
  exact Units.ext rfl
theorem loc_one (η : LocalGlobalTorsion.RC F A) (w : Pl F) : η.loc w 1 = 1 := by
  have := loc_mul η w (one_ne_zero) (one_ne_zero)
  simpa using this
theorem rc_prod (η : LocalGlobalTorsion.RC F A) (x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (hx : ∀ w : Pl F, Valued.v (AutomorphicRepresentationsGL.ev w x.val) = 1) (S : Finset (Pl F))
    (hS : ∀ w ∉ S, η.loc w (AutomorphicRepresentationsGL.ev w x.val) = 1) : η.η x = ∏ w ∈ S, η.loc w (AutomorphicRepresentationsGL.ev w x.val) := by
  have h0 : ∀ w : Pl F, AutomorphicRepresentationsGL.ev w x.val ≠ 0 := fun w e => by
    have := hx w
    rw [e, map_zero] at this
    exact zero_ne_one this
  obtain ⟨T, hT⟩ := RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.near1U (K := F) (U := (η.η.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)) η.op (one_mem _)
  let a : ∀ w : Pl F, (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ := fun w => (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 _ (h0 w))).2
  have ha : ∀ w, η.η (a w) = η.loc w (AutomorphicRepresentationsGL.ev w x.val) := fun w => by
    unfold LocalGlobalTorsion.RC.loc
    rw [dif_neg (h0 w)]
  have hev : ∀ (R : Finset (Pl F)) (v : Pl F), AutomorphicRepresentationsGL.ev v (∏ w ∈ R, a w).val = if v ∈ R then AutomorphicRepresentationsGL.ev v x.val else 1 := by
    intro R v
    induction R using Finset.induction_on with
    | empty => simp
    | insert b R hb ih =>
      rw [Finset.prod_insert hb, Units.val_mul, map_mul, ih]
      by_cases e : v = b
      · subst e
        simp [hb, a, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_self]
      · have : AutomorphicRepresentationsGL.ev v (a b).val = 1 := by simp [a, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_ne e]
        simp [this, e]
  let R := T ∪ S
  let P : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ := ∏ w ∈ R, a w
  have hy : x * P⁻¹ ∈ η.η.ker := by
    have hP : ∀ v, AutomorphicRepresentationsGL.ev v (x * P⁻¹).val * (if v ∈ R then AutomorphicRepresentationsGL.ev v x.val else 1) = AutomorphicRepresentationsGL.ev v x.val := fun v => by
      rw [← hev R v, ← map_mul, ← Units.val_mul]
      simp [P]
    refine hT _ (AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun v => ?_) fun v hv => ?_
    · have hne : AutomorphicRepresentationsGL.ev v (x * P⁻¹).val ≠ 0 := Units.ne_zero ((Units.map (AutomorphicRepresentationsGL.ev v).toMonoidHom) (x * P⁻¹))
      have h1 := congrArg Valued.v (hP v)
      rw [map_mul, hx v] at h1
      refine (UnitaryTraceFormula.UnramifiedReciprocity.norm_one_iff hne).2 ?_
      by_cases hv : v ∈ R
      · rw [if_pos hv, hx v, mul_one] at h1; exact h1
      · rw [if_neg hv, map_one, mul_one] at h1; exact h1
    · have h1 := hP v
      rw [if_pos (Finset.mem_union_left _ hv)] at h1
      exact mul_right_cancel₀ (h0 v) (h1.trans (one_mul _).symm)
  have e1 : η.η x = η.η P := by
    have : η.η (x * P⁻¹) = 1 := hy
    rw [map_mul, map_inv] at this
    exact mul_inv_eq_one.1 this
  rw [e1, map_prod, Finset.prod_congr rfl fun w _ => ha w]
  symm
  refine (Finset.prod_subset Finset.subset_union_right fun w _ hw => hS w hw)
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
theorem cc (w : Pl F) : cP (E := F) (cP (E := F) w) = w := AutomorphyLiftingStatement.cPl_cPl w
theorem conjPlace_inj {a b : Pl F} (h : cP (E := F) a = cP (E := F) b) : a = b := by
  rw [← cc a, h, cc]
theorem conjPlace_of_mem_Y (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Y) : cP (E := F) w ∈ U.Y ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l :=
  hU.cj U.Y (by simp) w hw
theorem conjPlace_of_mem_Xs (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Xs) : cP (E := F) w ∈ U.Xs ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l :=
  hU.cj U.Xs (by simp) w hw
theorem conjPlace_of_mem_Rs (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Rs) : cP (E := F) w ∈ U.Rs ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l :=
  hU.cj U.Rs (by simp) w hw
theorem y_b (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Y) : w ∈ U.B := hU.sub.2.1 hw
theorem mem_B_of_mem_placesOver (hU : U.Ok) {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F l) : w ∈ U.B := hU.sub.2.2.1 hw
theorem not_mem_B_of_mem_Xs (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Xs) : w ∉ U.B := Finset.disjoint_left.1 hU.sub.2.2.2.1 hw
theorem x_nr (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Xs) : w ∉ U.Rs := Finset.disjoint_left.1 hU.sub.2.2.2.2 hw
theorem y_ne0 (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Y) : w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ := by
  refine ⟨fun e => (conjPlace_of_mem_Y hU hw).2.2 (e ▸ hU.w0.1), fun e => ?_⟩
  have h := (conjPlace_of_mem_Y hU hw).1
  rw [e, cc] at h
  exact (conjPlace_of_mem_Y hU h).2.2 hU.w0.1
theorem J_y (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Y) : U.J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := by
  rw [hU.lev.2.2 w (fun h => not_mem_B_of_mem_Xs hU h (y_b hU hw)) (y_ne0 hU hw).1 (y_ne0 hU hw).2]
  exact if_pos hw
theorem J_k (hU : U.Ok) {w : Pl F} (hw : w ∉ U.Y) (hx : w ∉ U.Xs) (h0 : w ≠ U.w₀) (hc : w ≠ cP (E := F) U.w₀) :
    U.J w = TameTaylorWilesSystems.Kx w 2 := by
  rw [hU.lev.2.2 w hx h0 hc]
  exact if_neg hw
theorem not_mem_and_ne_of_mem_Js (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Js) : w ∉ U.Y ∧ w ∉ U.Xs ∧ w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ := by
  have h := hU.js w hw
  refine ⟨fun e => (conjPlace_of_mem_Y hU e).2.2 h.1, fun e => not_mem_B_of_mem_Xs hU e (mem_B_of_mem_placesOver hU h.1), h.2.2, fun e => ?_⟩
  have h2 := (hU.js _ h.2.1).2.2
  rw [e, cc] at h2
  exact h2 rfl
theorem level_eq_maximalCompact_of_mem_Js (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Js) : U.J w = TameTaylorWilesSystems.Kx w 2 :=
  J_k hU (not_mem_and_ne_of_mem_Js hU hw).1 (not_mem_and_ne_of_mem_Js hU hw).2.1 (not_mem_and_ne_of_mem_Js hU hw).2.2.1 (not_mem_and_ne_of_mem_Js hU hw).2.2.2
theorem degOne_of_mem_Js₂ (hU : U.Ok) {w : Pl F} (hw : w ∈ U.Js) : DegOne l w := (hU.spl w (hU.js w hw).1).1
theorem mem_J {g : GLa F 2} (hg : g ∈ prodGL U.J) (w : Pl F) : localComponentGL w g ∈ U.J w :=
  Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hg w)
theorem det_v (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) (w : Pl F) : Valued.v (localComponentDet w g) = 1 :=
  (UnitaryTraceFormula.UnramifiedReciprocity.norm_one_iff (ldet_ne_zero w g)).1 (SymplecticTransfer.norm_det_integralGLSubgroup ((hU.lev.1.1 w).2 (mem_J hg w)))
def ofA : PolarisedDeformation.DiamondGroupRing E q N →+* Aco E q N m := AdjoinRoot.of _
def localPsiProduct (U : PGLCohomologyData F E q N m Λ) (g : GLa F 2) : PolarisedDeformation.DiamondGroupRing E q N := ∏ w ∈ U.Y, DerivedPatching.psi w (U.c w) (localComponentGL w g)
def detCharacterProduct (U : PGLCohomologyData F E q N m Λ) (g : GLa F 2) : (OE E)ˣ := ∏ w ∈ U.Y ∪ U.Rs, U.θ.loc w (localComponentDet w g)
def jsG (U : PGLCohomologyData F E q N m Λ) (g : GLa F 2) : OE E := ∏ w ∈ U.Js, zE E (rF l w (localComponentDet w g)) ^ 2
theorem localPsiProduct_one (hU : U.Ok) : localPsiProduct U 1 = 1 := by
  unfold localPsiProduct
  refine Finset.prod_eq_one fun w hw => ?_
  rw [map_one]
  exact (DerivedPatching.IwahoriCharacterSystem.psi_props (hU.tm.1 w hw)).1
theorem localPsiProduct_mul (hU : U.Ok) {g h : GLa F 2} (hg : g ∈ prodGL U.J) (hh : h ∈ prodGL U.J) :
    localPsiProduct U (g * h) = localPsiProduct U g * localPsiProduct U h := by
  unfold localPsiProduct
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
theorem jsG_one (hU : U.Ok) : jsG U 1 = 1 := by
  unfold jsG
  refine Finset.prod_eq_one fun w hw => ?_
  rw [localComponentDet_one, degOneToPadicInt_one (degOne_of_mem_Js₂ hU hw), map_one, one_pow]
theorem jsG_mul (hU : U.Ok) {g h : GLa F 2} (hg : g ∈ prodGL U.J) (hh : h ∈ prodGL U.J) :
    jsG U (g * h) = jsG U g * jsG U h := by
  unfold jsG
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [localComponentDet_mul, degOneToPadicInt_mul (degOne_of_mem_Js₂ hU hw) (det_v hU hg w).le (det_v hU hh w).le, map_mul, mul_pow]
def c0 (hU : U.Ok) : prodGL U.J →* PolarisedDeformation.DiamondGroupRing E q N where
  toFun g := localPsiProduct U g.1 * algebraMap (OE E) _ ((detCharacterProduct U g.1 : (OE E)ˣ) : OE E)
  map_one' := by
    show localPsiProduct U 1 * algebraMap (OE E) _ ((detCharacterProduct U 1 : (OE E)ˣ) : OE E) = 1
    rw [localPsiProduct_one hU, detCharacterProduct_one, Units.val_one, map_one, one_mul]
  map_mul' g h := by
    rw [Subgroup.coe_mul, localPsiProduct_mul hU g.2 h.2, detCharacterProduct_mul, Units.val_mul, map_mul]
    ring
def c1 (hU : U.Ok) : prodGL U.J →* PolarisedDeformation.DiamondGroupRing E q N where
  toFun g := algebraMap (OE E) _ (jsG U g.1)
  map_one' := by
    show algebraMap (OE E) _ (jsG U 1) = 1
    rw [jsG_one hU, map_one]
  map_mul' g h := by rw [Subgroup.coe_mul, jsG_mul hU g.2 h.2, map_mul]
def levelUnitCharacter (hU : U.Ok) : prodGL U.J →* (PolarisedDeformation.DiamondGroupRing E q N)ˣ := (c0 hU).toHomUnits
def GL2ProductLevel (hU : U.Ok) : Level (Aco E q N m) (GLa F 2) :=
  ⟨prodGL U.J, MonoidHom.toHomUnits ((ofA (E := E) (q := q) (N := N) (m := m)).toMonoidHom.comp (c0 hU * c1 hU))⟩
theorem LM_K (hU : U.Ok) : (GL2ProductLevel hU).K = prodGL U.J := rfl
theorem LM_chi (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) :
    (GL2ProductLevel hU).chi g = ofA (localPsiProduct U g * algebraMap (OE E) _ ((detCharacterProduct U g : (OE E)ˣ) : OE E) * algebraMap (OE E) _ (jsG U g)) := by
  unfold Level.chi
  rw [dif_pos (show g ∈ (GL2ProductLevel hU).K from hg)]
  rfl
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
theorem lm_zero (hU : U.Ok) : (l : Λ) ^ m = 0 := by
  have h := AdjoinRoot.eval₂_root (∑ i ∈ Finset.range (l ^ m), Polynomial.X ^ i : Polynomial (PolarisedDeformation.DiamondGroupRing E q N))
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_X] at h
  have h2 := congrArg (algebraMap (Aco E q N m) Λ) h
  simp only [map_sum, map_pow, map_zero] at h2
  rw [hU.root] at h2
  simpa using h2
theorem red_r (hU : U.Ok) {w : Pl F} (hd : DegOne l w) {x : Fv w} (hx : Valued.v x ≤ 1) {n : ℤ} (hc : CongruentIntModPow w m x n) :
    groupRingToCoefficients E q N m Λ (algebraMap (OE E) _ (zE E (rF l w x))) = (n : Λ) := by
  obtain ⟨y, hy⟩ := pow_dvd_degOneToPadicInt_sub hd hx hc
  let f : ℤ_[l] →+* Λ := ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).comp (zE E)
  have e : rF l w x = n + (l : ℤ_[l]) ^ m * y := by rw [← hy]; ring
  show f (rF l w x) = _
  rw [e, map_add, map_mul, map_pow, map_intCast, map_natCast, lm_zero hU, zero_mul, add_zero]
theorem reduction_jsG_eq_prod_sq (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) (n : Pl F → ℤ)
    (h : ∀ w ∈ U.Js, CongruentIntModPow w m (localComponentDet w g) (n w)) :
    groupRingToCoefficients E q N m Λ (algebraMap (OE E) _ (jsG U g)) = ∏ w ∈ U.Js, (n w : Λ) ^ 2 := by
  unfold jsG
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [map_pow, map_pow, red_r hU (degOne_of_mem_Js₂ hU hw) (det_v hU hg w).le (h w hw)]
theorem chr (hU : U.Ok) (g : (GL2ProductLevel (m := m) hU).K) (n : Pl F → ℤ) (h : ∀ w ∈ U.Js, CongruentIntModPow w m (localComponentGL w g.1).val.det (n w)) :
    algebraMap _ Λ ((GL2ProductLevel hU).χ g : Aco E q N m) =
      algebraMap (Aco E q N m) Λ (AdjoinRoot.of _ (levelUnitCharacter hU g : PolarisedDeformation.DiamondGroupRing E q N)) * ∏ w ∈ U.Js, (n w : Λ) ^ 2 := by
  rw [← reduction_jsG_eq_prod_sq hU g.2 n h]
  exact (congrArg (algebraMap (Aco E q N m) Λ) (map_mul ofA _ _)).trans (map_mul _ _ _)
abbrev ideleCharacterProduct (U : PGLCohomologyData F E q N m Λ) : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* Λˣ :=
  U.ψ.η * ((Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom).comp U.θ.η)
theorem ideleCharacterProduct_val (x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) :
    (ideleCharacterProduct U x : Λ) = (U.ψ.η x : Λ) * groupRingToCoefficients E q N m Λ (algebraMap (OE E) _ ((U.θ.η x : (OE E)ˣ) : OE E)) := rfl
theorem ev_det (w : Pl F) (g : GLa F 2) : AutomorphicRepresentationsGL.ev w (GeneralLinearGroup.det g).val = localComponentDet w g :=
  RingHom.map_det (AutomorphicRepresentationsGL.ev w) g.val
theorem eta_det_eq_detCharacterProduct (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) : U.θ.η (GeneralLinearGroup.det g) = detCharacterProduct U g := by
  have := rc_prod U.θ (GeneralLinearGroup.det g) (fun w => by rw [ev_det]; exact det_v hU hg w) (U.Y ∪ U.Rs) (fun w hw => by
    rw [ev_det]
    exact hU.the.2 w (fun h => hw (Finset.mem_union_right _ h)) _ (det_v hU hg w))
  simpa only [ev_det, detCharacterProduct] using this
theorem psi_eta (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) (n : Pl F → ℤ) (h : ∀ w ∈ U.Js, CongruentIntModPow w m (localComponentDet w g) (n w)) :
    (U.ψ.η (GeneralLinearGroup.det g) : Λ) = ∏ w ∈ U.Js, (n w : Λ) ^ 2 := by
  have := rc_prod U.ψ (GeneralLinearGroup.det g) (fun w => by rw [ev_det]; exact det_v hU hg w) (U.Js ∪ U.Xs) (fun w hw => by
    rw [ev_det]
    exact hU.psi.1 w (fun h => hw (Finset.mem_union_right _ h)) (fun h => hw (Finset.mem_union_left _ h)) _ (det_v hU hg w))
  simp only [ev_det] at this
  rw [this, Finset.prod_union (Finset.disjoint_left.2 fun w hw hx => (not_mem_and_ne_of_mem_Js hU hw).2.1 hx)]
  have hX : ∏ w ∈ U.Xs, U.ψ.loc w (localComponentDet w g) = 1 := Finset.prod_eq_one fun w hw =>
    hU.psi.2.1 w hw _ (((hU.lev.2.1 w hw _).1 (mem_J hg w)).2)
  rw [hX, mul_one, Units.coe_prod]
  exact Finset.prod_congr rfl fun w hw => hU.psi.2.2 w hw _ _ (det_v hU hg w) (h w hw)
theorem z_chi (hU : U.Ok) {g : GLa F 2} (hg : g ∈ prodGL U.J) :
    U.Z.L.chi (ProjGenLinGroup.mk g) = groupRingToCoefficients E q N m Λ (localPsiProduct U g) := by
  rw [U.Z.hχ g hg, localPsiProduct, map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [DerivedPatching.IwahoriCharacterSystem.psi_eq, DerivedPatching.IwahoriCharacterSystem.psi_eq, map_mul]
theorem twistAux₂ (hU : U.Ok) {g : GLa F 2} (hg : g ∈ (GL2ProductLevel (m := m) hU).K) :
    algebraMap (Aco E q N m) Λ ((GL2ProductLevel hU).chi g) =
      U.Z.L.chi (ProjGenLinGroup.mk g) * (ideleCharacterProduct U (GeneralLinearGroup.det g) : Λ) := by
  have hg' : g ∈ prodGL U.J := hg
  have hl : l.Prime := Fact.out
  have hn : ∀ w, ∃ n : ℤ, w ∈ U.Js → CongruentIntModPow w m (localComponentDet w g) n := fun w => by
    by_cases h : w ∈ U.Js
    · obtain ⟨n, hn⟩ := (residueMap_holds F w l m hl (degOne_of_mem_Js₂ hU h)).1 _ (det_v hU hg' w).le
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun e => absurd e h⟩
  choose n hn using hn
  rw [LM_chi hU hg', z_chi hU hg', ideleCharacterProduct_val, eta_det_eq_detCharacterProduct hU hg', psi_eta hU hg' n hn, ← reduction_jsG_eq_prod_sq hU hg' n hn]
  show groupRingToCoefficients E q N m Λ _ = _
  rw [map_mul, map_mul]
  ring
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelBlockRelations (ent index_inl index_inr rev_c rev_n cmp_conj one_cc one_apply_natAdd_castAdd)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {F : Fld} [NumberField F] [IsCMField F]
theorem four {P : Fin 4 → Prop} (h1 : ∀ i : Fin 2, P (Fin.castAdd 2 i)) (h2 : ∀ i : Fin 2, P (Fin.natAdd 2 i)) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h1 0
  · exact h1 1
  · exact h2 0
  · exact h2 1
theorem par_iff {w : Pl F} {a : ℕ} (b : Fin a → ℕ) (x : TameTaylorWilesSystems.Gv w a) : x ∈ TameTaylorWilesSystems.Par w b ↔
    (∀ i j, Valued.v (x.val i j) ≤ 1 ∧ Valued.v (x⁻¹.val i j) ≤ 1) ∧ ∀ i j, b j < b i → Valued.v (x.val i j) < 1 :=
  (TameTaylorWilesSystems.finIdx F w a b b 1).2.1 x
variable (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
theorem siegelProj_component_apply (u : Pl F) (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (i j : Fin 2) :
    (localComponentGL u (Sa.pr k)).val i j = (unitaryComponent u k.1).val (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by
  show AutomorphicRepresentationsGL.ev u ((Sa.pr k).val i j) = _
  rw [Sa.projectionVal]
  show AutomorphicRepresentationsGL.ev u (UnitaryLift.mat k.1 (.inl i) (.inl j)) = _
  rw [ent, index_inl, index_inl]
theorem cmpGL_pr_inv_entry_eq (u : Pl F) (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (i j : Fin 2) :
    ((localComponentGL u (Sa.pr k))⁻¹).val i j = ((unitaryComponent u k.1)⁻¹).val (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by
  rw [← map_inv, ← map_inv, ← map_inv, siegelProj_component_apply]
  rfl
theorem proj_mem₂ (u : Pl F) (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) {b : Fin 4 → ℕ} {b' : Fin 2 → ℕ}
    (hb : ∀ i j, b' j < b' i → b (Fin.castAdd 2 j) < b (Fin.castAdd 2 i)) (h : unitaryComponent u k.1 ∈ TameTaylorWilesSystems.Par u b) :
    localComponentGL u (Sa.pr k) ∈ TameTaylorWilesSystems.Par u b' := by
  obtain ⟨h1, h2⟩ := (par_iff _ _).1 h
  refine (par_iff _ _).2 ⟨fun i j => ?_, fun i j hij => ?_⟩
  · rw [siegelProj_component_apply, cmpGL_pr_inv_entry_eq]; exact h1 _ _
  · rw [siegelProj_component_apply]; exact h2 _ _ (hb i j hij)
theorem siegelSection_upperLeft (u : Pl F) (g : GLa F 2) (i j : Fin 2) :
    (unitaryComponent u (Sa.sec g).1).val (Fin.castAdd 2 i) (Fin.castAdd 2 j) = (localComponentGL u g).val i j := by
  rw [← index_inl, ← index_inl, ← ent, Sa.sec_val]
  rfl
theorem siegelSection_upperRight_eq_zero (u : Pl F) (g : GLa F 2) (i j : Fin 2) :
    (unitaryComponent u (Sa.sec g).1).val (Fin.castAdd 2 i) (Fin.natAdd 2 j) = 0 := by
  have e := ent u (Sa.sec g).1 (.inl i) (.inr j.rev)
  rw [index_inl, index_inr, Fin.rev_rev] at e
  rw [← e, Sa.sec_val]
  show AutomorphicRepresentationsGL.ev u 0 = 0
  exact map_zero _
theorem siegelSection_lowerLeft_eq_zero (u : Pl F) (g : GLa F 2) (i j : Fin 2) :
    (unitaryComponent u (Sa.sec g).1).val (Fin.natAdd 2 i) (Fin.castAdd 2 j) = 0 := by
  have e := ent u (Sa.sec g).1 (.inr i.rev) (.inl j)
  rw [index_inl, index_inr, Fin.rev_rev] at e
  rw [← e, Sa.sec_val]
  show AutomorphicRepresentationsGL.ev u 0 = 0
  exact map_zero _
theorem sec_lr (v : Pl F) (g : GLa F 2) (i j : Fin 2) :
    (unitaryComponent (cP (E := F) v) (Sa.sec g).1).val (Fin.natAdd 2 i) (Fin.natAdd 2 j) =
      UnitaryLift.cL rfl (((localComponentGL v g)⁻¹).val j.rev i.rev) := by
  have e : ((Sa.sec g).1)⁻¹ = (Sa.sec g⁻¹).1 := by rw [map_inv]; rfl
  rw [cmp_conj, rev_n, rev_n, ← map_inv, e, siegelSection_upperLeft, ← map_inv]
theorem sec_inv (u : Pl F) (g : GLa F 2) : (unitaryComponent u (Sa.sec g).1)⁻¹ = unitaryComponent u (Sa.sec g⁻¹).1 := by
  rw [← map_inv, map_inv Sa.sec]
  rfl
theorem sec_int {v : Pl F} (hv : ∀ z, Valued.v (UnitaryLift.cL (E := F) (w := v) rfl z) = Valued.v z) (g : GLa F 2)
    (a : ∀ i j, Valued.v ((localComponentGL (cP (E := F) v) g).val i j) ≤ 1) (b : ∀ i j, Valued.v (((localComponentGL v g)⁻¹).val i j) ≤ 1) :
    ∀ i j, Valued.v ((unitaryComponent (cP (E := F) v) (Sa.sec g).1).val i j) ≤ 1 := by
  refine four (P := fun i => ∀ j, _) (fun i => ?_) fun i => ?_
  · refine four (fun j => ?_) fun j => ?_
    · rw [siegelSection_upperLeft]; exact a i j
    · rw [siegelSection_upperRight_eq_zero]; simp
  · refine four (fun j => ?_) fun j => ?_
    · rw [siegelSection_lowerLeft_eq_zero]; simp
    · rw [sec_lr, hv]; exact b _ _
theorem sec_mem {v : Pl F} (hv : ∀ z, Valued.v (UnitaryLift.cL (E := F) (w := v) rfl z) = Valued.v z) (g : GLa F 2) (b : Fin 4 → ℕ)
    (h1 : localComponentGL (cP (E := F) v) g ∈ TameTaylorWilesSystems.Kx (cP (E := F) v) 2) (h2 : localComponentGL v g ∈ TameTaylorWilesSystems.Kx v 2)
    (hs : ∀ i j, b (Fin.castAdd 2 j) < b (Fin.castAdd 2 i) → Valued.v ((localComponentGL (cP (E := F) v) g).val i j) < 1)
    (hs' : ∀ i j, b (Fin.natAdd 2 j) < b (Fin.natAdd 2 i) → Valued.v (((localComponentGL v g)⁻¹).val j.rev i.rev) < 1) :
    unitaryComponent (cP (E := F) v) (Sa.sec g).1 ∈ TameTaylorWilesSystems.Par (cP (E := F) v) b := by
  obtain ⟨i1, -⟩ := (par_iff _ _).1 h1
  obtain ⟨i2, -⟩ := (par_iff _ _).1 h2
  refine (par_iff _ _).2 ⟨fun i j => ⟨sec_int Sa hv g (fun a b => (i1 a b).1) (fun a b => (i2 a b).2) i j, ?_⟩, ?_⟩
  · have e := sec_int Sa hv g⁻¹ (fun a b => by rw [map_inv]; exact (i1 a b).2)
      (fun a b => by rw [map_inv, inv_inv]; exact (i2 a b).1) i j
    rw [sec_inv]
    exact e
  · refine four (P := fun i => ∀ j, _) (fun i => ?_) fun i => ?_
    · refine four (fun j => ?_) fun j => ?_
      · intro h; rw [siegelSection_upperLeft]; exact hs i j h
      · intro h; rw [siegelSection_upperRight_eq_zero]; simp
    · refine four (fun j => ?_) fun j => ?_
      · intro h; rw [siegelSection_lowerLeft_eq_zero]; simp
      · intro h; rw [sec_lr, hv]; exact hs' i j h
def siegelRationalToAdelic₂ : siegel F →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ((unitaryRationalToAdelic F).comp (siegel F).subtype).codRestrict _ fun γ => by
  show (UnitaryLift.mat (unitaryRationalToAdelic F γ.1)).toBlocks₂₁ = 0
  refine Matrix.ext fun i j => ?_
  have h : UnitaryLift.mat γ.1 (.inr i) (.inl j) = 0 := congrFun (congrFun γ.2 i) j
  show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (UnitaryLift.mat γ.1 (.inr i) (.inl j)) = 0
  rw [h, map_zero]
theorem siegelRationalToAdelic_val (γ : siegel F) : (siegelRationalToAdelic₂ γ).1 = unitaryRationalToAdelic F γ.1 := rfl
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
section rel
variable {F : Fld} [NumberField F] {S Λ T' : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [CommRing T'] [Algebra Λ T']
  {L' : Level Λ (PGa F)} (a' : L'.Act T') {L : Level S (GLa F 2)} (η : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* Λˣ)
def Rel (t : MonoidAlgebra S (GLa F 2)) (p : T') : Prop :=
  ∀ f ∈ L'.sub Λ, transl Λ t (detTwistFunction η f) = detTwistFunction η (transl Λ (a'.op p) f)
variable {a' η} {t t' : MonoidAlgebra S (GLa F 2)} {p p' : T'}
namespace TwistedHeckeOperators
theorem twf_map_add (f f' : PGa F → Λ) : detTwistFunction η (f + f') = detTwistFunction η f + detTwistFunction η f' := by
  funext g
  simp only [detTwistFunction, Pi.add_apply, mul_add]
theorem twf_map_smul (c : Λ) (f : PGa F → Λ) : detTwistFunction η (c • f) = c • detTwistFunction η f := by
  funext g
  simp only [detTwistFunction, Pi.smul_apply, smul_eq_mul]
  ring
theorem twf_map_zero : detTwistFunction η (0 : PGa F → Λ) = 0 := by
  funext g
  simp only [detTwistFunction, Pi.zero_apply, mul_zero]
theorem op_alg (c : Λ) {f : PGa F → Λ} (hf : f ∈ L'.sub Λ) :
    transl Λ (a'.op (algebraMap Λ T' c)) f = c • f := by
  rw [Level.Act.congr Λ (a'.alg c) hf, AlgHom.commutes]
  rfl
end TwistedHeckeOperators
open TwistedHeckeOperators
theorem Rel.congr (ht : ∀ f ∈ L'.sub Λ, detTwistFunction η f ∈ L.sub Λ) (h : t - t' ∈ L.ideal) (r : Rel a' η t' p) : Rel a' η t p := by
  intro f hf
  rw [Level.Act.congr Λ h (ht f hf)]
  exact r f hf
theorem Rel.mul (ht : ∀ f ∈ L'.sub Λ, detTwistFunction η f ∈ L.sub Λ) (r : Rel a' η t p) (r' : Rel a' η t' p') : Rel a' η (t * t') (p * p') := by
  intro f hf
  rw [Level.Act.congr Λ (a'.mul p p') hf, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, r' f hf,
    r _ (L'.transl_mem (a'.mem p') hf)]
theorem Rel.add (r : Rel a' η t p) (r' : Rel a' η t' p') : Rel a' η (t + t') (p + p') := by
  intro f hf
  rw [Level.Act.congr Λ (a'.add p p') hf, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, r f hf, r' f hf, twf_map_add]
theorem Rel.smul (s : S) (r : Rel a' η t p) : Rel a' η (s • t) (algebraMap Λ T' (algebraMap S Λ s) * p) := by
  intro f hf
  rw [Level.Act.congr Λ (a'.mul _ p) hf, map_mul, Module.End.mul_apply, op_alg _ (L'.transl_mem (a'.mem p) hf), twf_map_smul,
    map_smul, LinearMap.smul_apply, r f hf]
  exact (algebraMap_smul Λ s _).symm
theorem Rel.zero : Rel a' η (0 : MonoidAlgebra S (GLa F 2)) (0 : T') := by
  intro f hf
  have h := op_alg (a' := a') 0 hf
  rw [map_zero, zero_smul] at h
  rw [h, twf_map_zero, map_zero, LinearMap.zero_apply]
theorem Rel.one : Rel a' η (1 : MonoidAlgebra S (GLa F 2)) (1 : T') := by
  intro f hf
  have h := op_alg (a' := a') 1 hf
  rw [map_one, one_smul] at h
  rw [h, map_one, Module.End.one_apply]
theorem Rel.single (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (e : GLa F 2) (he : e = GeneralLinearGroup.scalar (Fin 2) z) :
    Rel a' η (MonoidAlgebra.single e (1 : S)) (algebraMap Λ T' (η (GeneralLinearGroup.det e) : Λ)) := by
  intro f hf
  have hm : ProjGenLinGroup.mk e = 1 := by rw [he]; exact ProjGenLinGroup.mk_scalar z
  rw [op_alg _ hf, twf_map_smul]
  funext g
  rw [transl_single, one_smul]
  simp only [detTwistFunction, map_mul, hm, mul_one, Units.val_mul, Pi.smul_apply, smul_eq_mul]
  ring
end rel
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
section mat
variable {F : Fld} [NumberField F] [IsCMField F]
theorem scal_val {R : Type} [CommRing R] (z : Rˣ) :
    (GeneralLinearGroup.scalar (Fin 2) z).val = Matrix.diagonal fun _ => (z : R) := by
  simp
theorem det_loc (w : Pl F) (δ : TameTaylorWilesSystems.Gv w 2) : GeneralLinearGroup.det (localToAdelicGL w δ) = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (GeneralLinearGroup.det δ)).2 := by
  apply Units.ext
  apply AutomorphicRepresentationsGL.ext_ev
  intro v
  show AutomorphicRepresentationsGL.ev v (Matrix.det (AutomorphicRepresentationsGL.jM w δ.val)) = AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd w 1 (Matrix.det δ.val))
  rw [RingHom.map_det]
  by_cases h : v = w
  · subst h
    rw [AutomorphicRepresentationsGL.ev_update_self]
    congr 1
    ext a b
    simp [AutomorphicRepresentationsGL.jM, AutomorphicRepresentationsGL.ev_update_self]
  · rw [AutomorphicRepresentationsGL.ev_update_ne h]
    have : (AutomorphicRepresentationsGL.ev v).mapMatrix (AutomorphicRepresentationsGL.jM w δ.val) = 1 := by
      ext a b
      simp [AutomorphicRepresentationsGL.jM, AutomorphicRepresentationsGL.ev_update_ne h, Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev v)]
    rw [this]
    simp
theorem loc_scalar (w : Pl F) (z : (Fv w)ˣ) : localToAdelicGL w (GeneralLinearGroup.scalar (Fin 2) z) =
    GeneralLinearGroup.scalar (Fin 2) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 := by
  apply Units.ext
  refine Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun v => ?_
  show AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd w ((1 : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) a b) ((GeneralLinearGroup.scalar (Fin 2) z).val a b)) =
    AutomorphicRepresentationsGL.ev v ((GeneralLinearGroup.scalar (Fin 2) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2).val a b)
  by_cases hab : a = b
  · subst hab
    by_cases h : v = w
    · subst h
      simp [AutomorphicRepresentationsGL.ev_update_self, AutomorphicRepresentationsGL.localIdeleEmbedding₂]
    · simp [AutomorphicRepresentationsGL.ev_update_ne h, AutomorphicRepresentationsGL.localIdeleEmbedding₂]
  · by_cases h : v = w
    · subst h
      simp [AutomorphicRepresentationsGL.ev_update_self, hab]
    · simp [AutomorphicRepresentationsGL.ev_update_ne h, hab]
theorem scalar_center (w : Pl F) (z : (Fv w)ˣ) : GeneralLinearGroup.scalar (Fin 2) z ∈ Subgroup.center (TameTaylorWilesSystems.Gv w 2) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  show g.val * (GeneralLinearGroup.scalar (Fin 2) z).val = (GeneralLinearGroup.scalar (Fin 2) z).val * g.val
  rw [scal_val]
  ext i j
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
def dg1 {w : Pl F} (u : (Fv w)ˣ) : TameTaylorWilesSystems.Gv w 2 := ⟨Matrix.diagonal ![(u : Fv w), 1], Matrix.diagonal ![((u⁻¹ : (Fv w)ˣ) : Fv w), 1],
  by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; fin_cases i <;> simp,
  by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; fin_cases i <;> simp⟩
theorem diagonalPowerOnSet_inv_apply {w : Pl F} (ϖ : (Fv w)ˣ) (S : Finset (Fin 2)) (i j : Fin 2) :
    ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ S)⁻¹).val i j = if i = j then (if i ∈ S then ((ϖ⁻¹ : (Fv w)ˣ) : Fv w) else 1) else 0 := by
  show Matrix.diagonal _ i j = _
  by_cases h : i = j
  · subst h
    by_cases hs : i ∈ S <;> simp [hs]
  · simp [h]
theorem diagonalPowerOnSet_apply {w : Pl F} (ϖ : (Fv w)ˣ) (S : Finset (Fin 2)) (i j : Fin 2) :
    (TameTaylorWilesSystems.diagonalPowerOnSet ϖ S).val i j = if i = j then (if i ∈ S then (ϖ : Fv w) else 1) else 0 := by
  show Matrix.diagonal _ i j = _
  by_cases h : i = j
  · subst h
    by_cases hs : i ∈ S <;> simp [hs]
  · simp [h]
theorem dual_val {w : Pl F} {τ : TameTaylorWilesSystems.Gv w 2 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 2} (hτ : IsDual w τ) (ϖ : (Fv w)ˣ)
    (z : (Fv (cP (E := F) w))ˣ) (hz : (z : Fv (cP (E := F) w)) = UnitaryLift.cL rfl (ϖ : Fv w)) (S : Finset (Fin 2)) (i j : Fin 2) :
    (τ (TameTaylorWilesSystems.diagonalPowerOnSet ϖ S)).val i j =
      if i = j then (if i.rev ∈ S then ((z⁻¹ : (Fv (cP (E := F) w))ˣ) : Fv (cP (E := F) w)) else 1) else 0 := by
  rw [hτ, diagonalPowerOnSet_inv_apply]
  by_cases h : i = j
  · subst h
    by_cases hs : i.rev ∈ S
    · simp only [if_true, hs, Units.val_inv_eq_inv_val, map_inv₀, hz]
    · simp [hs]
  · have h' : j.rev ≠ i.rev := fun e => h (Fin.rev_injective e).symm
    simp [h, h']
theorem dual_0 {w : Pl F} {τ : TameTaylorWilesSystems.Gv w 2 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 2} (ϖ : (Fv w)ˣ) :
    τ (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 0)) = 1 := by
  have : TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 0) = 1 := by
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    rw [diagonalPowerOnSet_apply]
    simp [TameTaylorWilesSystems.firstS, Matrix.one_apply]
  rw [this, map_one]
theorem dual_2 {w : Pl F} {τ : TameTaylorWilesSystems.Gv w 2 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 2} (hτ : IsDual w τ) (ϖ : (Fv w)ˣ) (z : (Fv (cP (E := F) w))ˣ)
    (hz : (z : Fv (cP (E := F) w)) = UnitaryLift.cL rfl (ϖ : Fv w)) :
    τ (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 2)) = GeneralLinearGroup.scalar (Fin 2) z⁻¹ := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [dual_val hτ ϖ z hz, scal_val]
  have hm : i.rev ∈ TameTaylorWilesSystems.firstS 2 2 := by simp [TameTaylorWilesSystems.firstS]
  by_cases h : i = j
  · subst h
    simp [hm]
  · simp [h]
theorem dual_1 {w : Pl F} {τ : TameTaylorWilesSystems.Gv w 2 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 2} (hτ : IsDual w τ) (ϖ : (Fv w)ˣ)
    (ϖ' u z : (Fv (cP (E := F) w))ˣ) (hz : (z : Fv (cP (E := F) w)) = UnitaryLift.cL rfl (ϖ : Fv w)) (hu : z = ϖ' * u) :
    τ (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) = TameTaylorWilesSystems.diagonalPowerOnSet ϖ' (TameTaylorWilesSystems.firstS 2 1) * dg1 u * GeneralLinearGroup.scalar (Fin 2) z⁻¹ := by
  apply Units.ext
  have e : (TameTaylorWilesSystems.diagonalPowerOnSet ϖ' (TameTaylorWilesSystems.firstS 2 1)).val = Matrix.diagonal ![(ϖ' : Fv (cP (E := F) w)), 1] := by
    refine Matrix.ext fun i j => ?_
    rw [diagonalPowerOnSet_apply]
    fin_cases i <;> fin_cases j <;> simp [TameTaylorWilesSystems.firstS]
  have hzu : (ϖ' : Fv (cP (E := F) w)) * u * (z : Fv (cP (E := F) w))⁻¹ = 1 := by
    rw [hu, Units.val_mul]
    exact mul_inv_cancel₀ (mul_ne_zero ϖ'.ne_zero u.ne_zero)
  refine Matrix.ext fun i j => ?_
  rw [dual_val hτ ϖ z hz, Units.val_mul, Units.val_mul, e]
  show _ = (Matrix.diagonal ![(ϖ' : Fv (cP (E := F) w)), 1] * Matrix.diagonal ![(u : Fv (cP (E := F) w)), 1] *
    (GeneralLinearGroup.scalar (Fin 2) z⁻¹).val) i j
  rw [scal_val, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [TameTaylorWilesSystems.firstS, hzu]
end mat
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
namespace ComponentScalarLevels
theorem cmp_val (w : Pl F) (g : GLa F 2) :
    (localComponentGL w (GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g))).val = Matrix.diagonal fun _ => localComponentDet w g := by
  have e : AutomorphicRepresentationsGL.ev w ((GeneralLinearGroup.det g : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = localComponentDet w g := by
    show AutomorphicRepresentationsGL.ev w g.val.det = (localComponentGL w g).val.det
    rw [RingHom.map_det]
    rfl
  have s : (GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g)).val =
      Matrix.diagonal fun _ => ((GeneralLinearGroup.det g : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by simp
  refine Matrix.ext fun i j => ?_
  show AutomorphicRepresentationsGL.ev w ((GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g)).val i j) = _
  rw [s]
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, e]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]
theorem sc_par {w : Pl F} (b : Fin 2 → ℕ) (x : TameTaylorWilesSystems.Gv w 2) {d : Fv w} (hd : Valued.v d = 1)
    (hx : x.val = Matrix.diagonal fun _ => d) : x ∈ TameTaylorWilesSystems.Par w b := by
  have h0 : d ≠ 0 := fun e => by simp [e] at hd
  have hi : x⁻¹.val = Matrix.diagonal fun _ => d⁻¹ := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hx, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ h0
  refine (par_iff _ _).2 ⟨fun i j => ⟨?_, ?_⟩, fun i j h => ?_⟩
  · rw [hx, Matrix.diagonal_apply]
    split_ifs
    · exact hd.le
    · simp
  · rw [hi, Matrix.diagonal_apply]
    split_ifs
    · rw [map_inv₀, hd, inv_one]
    · simp
  · have hij : i ≠ j := fun e => by simp [e] at h
    rw [hx, Matrix.diagonal_apply_ne _ hij]
    simp
theorem scalar_det_mem_of_isDet1 {w : Pl F} {J : Subgroup (TameTaylorWilesSystems.Gv w 2)} (hJ : IsDet1 w J) {x y : TameTaylorWilesSystems.Gv w 2} (hx : x ∈ J)
    (hd : Valued.v x.val.det = 1) (hy : y.val = Matrix.diagonal fun _ => x.val.det) : y ∈ J := by
  refine (hJ y).2 ⟨sc_par _ y hd hy, ?_⟩
  have h := ((hJ x).1 hx).2
  have e : y.val.det - 1 = (x.val.det - 1) * x.val.det + (x.val.det - 1) := by
    rw [hy, Matrix.det_diagonal, Fin.prod_univ_two]
    ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ h
  rw [map_mul, hd, mul_one]
  exact h
theorem diagonal_det_mem_iwahoriCongruence {w : Pl F} {s : ℕ} {J : Subgroup (TameTaylorWilesSystems.Gv w 2)} (hJ : IsIwahoriCongruenceSubgroup w s J) {x y : TameTaylorWilesSystems.Gv w 2} (hx : x ∈ J)
    (hy : y.val = Matrix.diagonal fun _ => x.val.det) : y ∈ J := by
  have ht : WithZero.exp (-(s : ℤ)) ≤ 1 := by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_le_exp.2 (by omega)
  have h := ((hJ x).1 hx).1
  have a := h 0 0
  have b := h 0 1
  have c := h 1 0
  have d := h 1 1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by simp),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by simp), sub_zero] at a b c d
  have key : Valued.v (x.val.det - 1) ≤ WithZero.exp (-(s : ℤ)) := by
    have e : x.val.det - 1 = (x.val 0 0 - 1) + (x.val 1 1 - 1) + ((x.val 0 0 - 1) * (x.val 1 1 - 1) - x.val 0 1 * x.val 1 0) := by
      rw [Matrix.det_fin_two]
      ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ a d) (Valuation.map_sub_le _ ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' a (d.trans ht)).trans (by simp)
    · rw [map_mul]
      exact (mul_le_mul' b (c.trans ht)).trans (by simp)
  refine (hJ y).2 ⟨fun i j => ?_, ?_⟩
  · rw [hy, Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact key
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      simp
  · rw [hy, Matrix.diagonal_apply_ne _ (by simp)]
    simp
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
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelBlockRelations (ent index_inl index_inr rev_c rev_n cmp_conj one_cc one_apply_natAdd_castAdd)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
theorem one_rev {R : Type} [CommRing R] (i j : Fin 2) :
    (1 : Matrix (Fin 4) (Fin 4) R) (Fin.natAdd 2 j.rev) (Fin.natAdd 2 i.rev) = (1 : Matrix (Fin 2) (Fin 2) R) i j := by
  fin_cases i <;> fin_cases j <;> simp [Fin.rev, Fin.natAdd]
theorem one_apply_rev_rev_fin_two {R : Type} [CommRing R] (i j : Fin 2) :
    (1 : Matrix (Fin 2) (Fin 2) R) j.rev i.rev = (1 : Matrix (Fin 2) (Fin 2) R) i j := by
  fin_cases i <;> fin_cases j <;> simp [Fin.rev]
theorem pos_bd (a b : Fin 4) : -3 ≤ fsPos a - fsPos b := by
  fin_cases a <;> fin_cases b <;> simp [fsPos]
theorem valued_entry_le_of_inP {w : Pl F} {X : Matrix (Fin 4) (Fin 4) (Fv w)} (h : InP w (4 * m) X) (a b : Fin 4) :
    Valued.v (X a b) ≤ WithZero.exp (-(m : ℤ)) :=
  h a b m (by have := pos_bd a b; omega)
theorem valued_entry_le_succ_of_inP {w : Pl F} {X : Matrix (Fin 4) (Fin 4) (Fv w)} (h : InP w (4 * m) X) {a b : Fin 4} (hp : 0 < fsPos a - fsPos b) :
    Valued.v (X a b) ≤ WithZero.exp (-(m + 1 : ℤ)) :=
  h a b (m + 1) (by omega)
theorem valued_sub_one_le_of_mem_iwahoriCongruence {w : Pl F} {J : Subgroup (TameTaylorWilesSystems.Gv w 2)} (h : IsIwahoriCongruenceSubgroup w m J) {g : TameTaylorWilesSystems.Gv w 2} (hg : g ∈ J) (i j : Fin 2) (n : ℤ)
    (hn : n ≤ m ∨ (i = 1 ∧ j = 0 ∧ n ≤ m + 1)) : Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-n) := by
  obtain ⟨h1, h2⟩ := (h g).1 hg
  rcases hn with hn | ⟨rfl, rfl, hn⟩
  · exact (h1 i j).trans (WithZero.exp_le_exp.2 (by omega))
  · have e : (g.val - 1) 1 0 = g.val 1 0 := by simp
    rw [e]
    exact h2.trans (WithZero.exp_le_exp.2 (by omega))
theorem pos_c (i j : Fin 2) (n : ℤ) (h : 4 * (n - 1) < 4 * (m : ℤ) + fsPos (Fin.castAdd 2 i) - fsPos (Fin.castAdd 2 j)) :
    n ≤ m ∨ (i = 1 ∧ j = 0 ∧ n ≤ m + 1) := by
  fin_cases i <;> fin_cases j <;> simp [fsPos] at h ⊢ <;> omega
theorem pos_n (i j : Fin 2) (n : ℤ) (h : 4 * (n - 1) < 4 * (m : ℤ) + fsPos (Fin.natAdd 2 i) - fsPos (Fin.natAdd 2 j)) :
    n ≤ m ∨ (j.rev = 1 ∧ i.rev = 0 ∧ n ≤ m + 1) := by
  fin_cases i <;> fin_cases j <;> simp [fsPos, Fin.rev] at h ⊢ <;> omega
variable {D : Shape F} {κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m} (Y : UnitaryHeckeSystem D (Aco E q N m) κ) (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
  {lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))}
theorem mem_D {k : UUa F} (hk : k ∈ Y.L.K) (u : Pl F) : unitaryComponent u k ∈ D.J u := by
  rw [Y.hK] at hk
  exact Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hk u)
theorem lk (hLS : LocStr) (hU : U.Ok) (hD : D.Ok) (hY : D.Y = U.Y) (hL : U.Lev D.J) (hf : FintzenShinPair U.w₀ l m (D.J U.w₀) lam)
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
theorem castAdd_ne_natAdd_fin_two : ∀ i j : Fin 2, (Fin.castAdd 2 i : Fin 4) ≠ Fin.natAdd 2 j := by decide
theorem b_c : ∀ i j : Fin 2, ¬ ((![0, 0, 1, 1] : Fin 4 → ℕ) (Fin.castAdd 2 j) < ![0, 0, 1, 1] (Fin.castAdd 2 i)) := by decide
theorem b_n : ∀ i j : Fin 2, ¬ ((![0, 0, 1, 1] : Fin 4 → ℕ) (Fin.natAdd 2 j) < ![0, 0, 1, 1] (Fin.natAdd 2 i)) := by decide
theorem ls (hLS : LocStr) (hU : U.Ok) (hL : U.Lev D.J) (hf : FintzenShinPair U.w₀ l m (D.J U.w₀) lam)
    (g : GLa F 2) (hg : g ∈ prodGL U.J) : (Sa.sec g).1 ∈ Y.L.K := by
  rw [Y.hK]
  refine Subgroup.mem_iInf.2 fun w => ?_
  show unitaryComponent w (Sa.sec g).1 ∈ D.J w
  obtain ⟨v, rfl⟩ : ∃ v, w = cP (E := F) v := ⟨cP (E := F) w, (cc w).symm⟩
  have hv := (hLS F v).2.1
  have hK : ∀ u, localComponentGL u g ∈ TameTaylorWilesSystems.Kx u 2 := fun u => (TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃ (v := u) (a := 2)).ge ((hU.lev.1.1 u).2 (mem_J hg u))
  by_cases hYw : cP (E := F) v ∈ U.Y
  · have hv' : v ∈ U.Y := by have := (conjPlace_of_mem_Y hU hYw).1; rwa [cc] at this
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
  · have hvX : v ∈ U.Xs := by have := (conjPlace_of_mem_Xs hU hX).1; rwa [cc] at this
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
  · have ho : cP (E := F) v ∉ U.Y ∪ U.Zs := by
      simp [PGLCohomologyData.Zs, Finset.mem_union, hYw, hR, hX, h0, h1]
    rw [hL.o _ ho]
    exact sec_mem Sa hv g _ (hK _) (hK _) (fun i j h => absurd h (lt_irrefl _)) fun i j h => absurd h (lt_irrefl _)
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
theorem valued_diag_of_mem_iwahori {w : Pl F} {a : TameTaylorWilesSystems.Gv w 2} (ha : a ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) : Valued.v (a.val 0 0) = 1 ∧ Valued.v (a.val 1 1) = 1 ∧
    Valued.v (a.val.det / (a.val 0 0 * a.val 1 1) - 1) < 1 ∧ Valued.v a.val.det = 1 := by
  obtain ⟨hi, hs⟩ := (par_iff _ _).1 ha
  have h10 : Valued.v (a.val 1 0) < 1 := hs 1 0 (by simp)
  have hne : a.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero
  have hdet : Valued.v a.val.det = 1 :=
    (UnitaryTraceFormula.UnramifiedReciprocity.norm_one_iff hne).1 (SymplecticTransfer.norm_det_integralGLSubgroup ((TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃ (v := w) (a := 2)).le (TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _ ha)))
  have ht : Valued.v (a.val 0 1 * a.val 1 0) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hi 0 1).1) h10
  have e : a.val 0 0 * a.val 1 1 = a.val 0 1 * a.val 1 0 + a.val.det := by
    rw [Matrix.det_fin_two]; ring
  have hxy : Valued.v (a.val 0 0 * a.val 1 1) = 1 := by
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hdet]; exact ht), hdet]
  have hxy' := hxy
  rw [map_mul] at hxy'
  have h0 : Valued.v (a.val 0 0) = 1 := le_antisymm (hi 0 0).1 (by
    rw [← hxy']; exact mul_le_of_le_one_right' (hi 1 1).1)
  have h1 : Valued.v (a.val 1 1) = 1 := le_antisymm (hi 1 1).1 (by
    rw [← hxy']; exact mul_le_of_le_one_left' (hi 0 0).1)
  refine ⟨h0, h1, ?_, hdet⟩
  have hz : a.val 0 0 * a.val 1 1 ≠ 0 := fun e0 => by rw [e0, map_zero] at hxy; exact zero_ne_one hxy
  have e3 : a.val.det - a.val 0 0 * a.val 1 1 = -(a.val 0 1 * a.val 1 0) := by rw [e]; ring
  rw [div_sub_one hz, e3, map_div₀, hxy, div_one, Valuation.map_neg]
  exact ht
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
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
variable {D : Shape F} {κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m} (Y : UnitaryHeckeSystem D (Aco E q N m) κ) (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
  {lam lam' : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))}
theorem siegelProj_component_eq_upperLeftBlock (w : Pl F) (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : (localComponentGL w (Sa.pr k)).val = ulB (unitaryComponent w k.1).val :=
  Matrix.ext fun i j => siegelProj_component_apply Sa w k i j
theorem Y_union_Zs_eq (U : PGLCohomologyData F E q N m Λ) : U.Y ∪ U.Zs = (U.Y ∪ (U.Rs \ U.Y)) ∪ (U.Xs ∪ {U.w₀, cP (E := F) U.w₀}) := by
  ext x
  simp only [PGLCohomologyData.Zs, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  tauto
theorem disjoint_Y_Rs_Xs_pair (hU : U.Ok) : Disjoint (U.Y ∪ (U.Rs \ U.Y)) (U.Xs ∪ {U.w₀, cP (E := F) U.w₀}) := by
  rw [Finset.disjoint_left]
  intro w hw hx
  have hov : w ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∉ UnitaryTraceFormula.ovP F l ∧ w ∉ U.Xs := by
    rcases Finset.mem_union.1 hw with h | h
    · exact ⟨(conjPlace_of_mem_Y hU h).2.2, (conjPlace_of_mem_Y hU (conjPlace_of_mem_Y hU h).1).2.2, fun e => not_mem_B_of_mem_Xs hU e (y_b hU h)⟩
    · have h' := (Finset.mem_sdiff.1 h).1
      exact ⟨(conjPlace_of_mem_Rs hU h').2.2, (conjPlace_of_mem_Rs hU (conjPlace_of_mem_Rs hU h').1).2.2, fun e => x_nr hU e h'⟩
  rcases Finset.mem_union.1 hx with h | h
  · exact hov.2.2 h
  · rcases Finset.mem_insert.1 h with e | e
    · exact hov.1 (e ▸ hU.w0.1)
    · have e' := Finset.mem_singleton.1 e
      apply hov.2.1
      rw [e', cc]
      exact hU.w0.1
theorem chi_core (hU : U.Ok) (hY : D.Y = U.Y) (hZ : D.Z = U.Zs) (hL : U.Lev D.J) (hK : U.Kap D.J lam κ)
    (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hk : k.1 ∈ Y.L.K) (h0 : unitaryComponent U.w₀ k.1 ∈ D.J U.w₀) (h' : Sa.pr k ∈ prodGL U.J) :
    Y.L.chi k.1 = ofA (c0 hU ⟨_, h'⟩) * AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨_, h0⟩)).val := by
  have e0 : Y.L.chi k.1 = ∏ w ∈ D.Y ∪ D.Z, κ w (unitaryComponent w k.1) := by
    unfold Level.chi
    rw [dif_pos hk]
    exact Y.hχ ⟨_, hk⟩
  rw [e0, hY, hZ, Y_union_Zs_eq, Finset.prod_union (disjoint_Y_Rs_Xs_pair hU)]
  congr 1
  · let f : Pl F → Aco E q N m := fun w =>
      ofA (algebraMap (OE E) _ ((U.θ.loc w (localComponentDet w (Sa.pr k)) : (OE E)ˣ) : OE E))
    have hR : ∏ w ∈ U.Y ∪ (U.Rs \ U.Y), f w = ofA (algebraMap (OE E) _ ((detCharacterProduct U (Sa.pr k) : (OE E)ˣ) : OE E)) := by
      rw [Finset.union_sdiff_self_eq_union, detCharacterProduct, Units.coe_prod, map_prod, map_prod]
    show _ = ofA (localPsiProduct U (Sa.pr k) * algebraMap (OE E) _ ((detCharacterProduct U (Sa.pr k) : (OE E)ˣ) : OE E))
    rw [map_mul, ← hR, Finset.prod_union Finset.disjoint_sdiff, Finset.prod_union Finset.disjoint_sdiff, localPsiProduct, map_prod]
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
    · have hx' := (conjPlace_of_mem_Xs hU hx).2.2
      rcases Finset.mem_insert.1 hp with e | e
      · exact hx' (e ▸ hU.w0.1)
      · have e' := Finset.mem_singleton.1 e
        have h3 : cP (E := F) w = U.w₀ := by rw [e', cc]
        exact (conjPlace_of_mem_Xs hU (conjPlace_of_mem_Xs hU hx).1).2.2 (h3 ▸ hU.w0.1)
theorem lam_eq (hU : U.Ok) (hf : FintzenShinPair U.w₀ l m (D.J U.w₀) lam) (hf' : FintzenShinPair U.w₀ l m (D.J U.w₀) lam') (k : D.J U.w₀) :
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
  obtain ⟨n, hn⟩ := (residueMap_holds F U.w₀ l m hl hd).1 _ hx
  have e1 := hf.val k n hn
  have e2 := hf'.val k n hn
  exact Multiplicative.toAdd.injective (e1.trans e2.symm)
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end

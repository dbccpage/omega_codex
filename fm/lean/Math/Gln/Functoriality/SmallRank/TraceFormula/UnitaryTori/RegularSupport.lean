import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.RegularElements
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertSemigroup
section
open scoped TensorProduct Topology
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov cP Split LocalOddUnitary chosenPlaceAbove₂ ixE evO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.RegularElementLinearAlgebra
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
theorem gl_val {w : Pl E} (hw : w ∉ Z.SB) (x : (LocalisedAlgebra 𝔅 w)ˣ) : (Z.gl hw x).val = Z.ψ w hw x.val := rfl
theorem reg_of_u {u : Pl E} (hu : u ∉ Z.SB) (γ : 𝔅ˣ) (hs : (Z.gl hu (prW u (rat γ))).val.charpoly.Separable) :
    IsRegularSemisimpleUnit (E := E) (2 * n + 1) γ := by
  rw [gl_val, UnitaryBaseChange.AdelicMatching.prW_rat_val_eq_one_tmul] at hs
  exact minpoly_separable_of_charpoly_separable (Z.ψ u hu).toAlgHom (Z.ψ u hu).injective γ.val hs
theorem reg_conj {u : Pl E} (hu : u ∉ Z.SB) (γ : 𝔅ˣ) (x : FiniteAdelicUnits₃ E 𝔅)
    (hs : (Z.gl hu (prW u (x⁻¹ * rat γ * x))).val.charpoly.Separable) : IsRegularSemisimpleUnit (E := E) (2 * n + 1) γ := by
  refine reg_of_u Z hu γ ?_
  have e : Z.gl hu (prW u (x⁻¹ * rat γ * x)) = (Z.gl hu (prW u x))⁻¹ * Z.gl hu (prW u (rat γ)) * Z.gl hu (prW u x) := by
    simp only [map_mul, map_inv]
  have c : ((Z.gl hu (prW u x))⁻¹ * Z.gl hu (prW u (rat γ)) * Z.gl hu (prW u x)).val.charpoly =
      (Z.gl hu (prW u (rat γ))).val.charpoly := by
    rw [Units.val_mul, Matrix.charpoly_mul_comm, ← Units.val_mul, mul_inv_cancel_left]
  rw [e, c] at hs
  exact hs
theorem rat_star' (b : 𝔅ˣ) : rat (E := E) (star b) = star (rat (E := E) b) := Units.ext (by simp [rat])
variable {Z} {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E} (τ : LevelTestFunction L W) {u : Pl E}
include τ
theorem reg_f (hr : τ.Reg u) (b : UnitarySubgroupOfUnits 𝔅) (x : FiniteAdelicUnitaryGroup₃ E 𝔅) (h : τ.f (x⁻¹ * rationalUnitaryInclusion b * x).1 ≠ 0) : IsRegularSemisimpleUnit (E := E) (2 * n + 1) b.1 := by
  obtain ⟨-, hu, hs⟩ := hr
  have h1 : τ.F (x⁻¹ * rationalUnitaryInclusion b * x).1 ≠ 0 := fun z => h (by unfold LevelTestFunction.f; rw [z, ite_self])
  exact reg_conj Z hu b.1 x.1 (hs _ h1)
theorem reg_φ (hr : τ.Reg u) (b : 𝔅ˣ) (x : FiniteAdelicUnits₃ E 𝔅) (h : τ.φ (star x * rat b * x) ≠ 0) :
    IsRegularSemisimpleUnit (E := E) (2 * n + 1) (twistedNorm₂ b) := by
  obtain ⟨uW, hu, hs⟩ := hr
  set y := star x * rat b * x with hy
  have hφ : (∀ w, cP w ∈ W.W → prW w y ∈ L.Jw w) ∧ τ.F y ≠ 0 := by
    unfold LevelTestFunction.φ at h
    split_ifs at h with c
    · exact ⟨c.2, h⟩
    · exact (h rfl).elim
  have cc : cP (cP u) = u := AutomorphyLiftingStatement.cPl_cPl u
  have h1 : prW (cP u) y ∈ L.Jw (cP u) := hφ.1 _ (by rwa [cc])
  have h2 : prW u (star y) ∈ L.Jw u := by
    have := L.st _ _ h1
    rwa [cc] at this
  have hj := (UnitaryBaseChange.InertHeckeOperators.placeFactor_localAlgebra L u).iJ _ (inv_mem h2)
  have h3 : τ.F (Z.inc u (prW u (star y))⁻¹ * y) ≠ 0 := by
    rw [(τ.inv _ hj y).1]; exact hφ.2
  have e : prW u (Z.inc u (prW u (star y))⁻¹ * y) = prW u (x⁻¹ * rat (twistedNorm₂ b) * x) := by
    rw [map_mul, Z.inc_self, ← map_inv, ← map_mul]
    congr 1
    simp only [hy, twistedNorm₂, map_mul, map_inv, rat_star', star_mul, star_star]
    group
  have := hs _ h3
  rw [e] at this
  exact reg_conj Z hu _ x this
end UnitaryBaseChange.RegularElementLinearAlgebra
end
end
section
open scoped TensorProduct Topology
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov cP Split LocalOddUnitary chosenPlaceAbove₂ ixE evO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.RegularElementLinearAlgebra
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
abbrev LocalOddGL (n : ℕ) (w : Pl E) : Type := AutomorphicComparison.GLv (Fin (2 * n + 1)) w
theorem psi_c (w : Pl E) (hw : w ∉ Z.SB) : Continuous (Z.ψ w hw) := by
  have : IsModuleTopology (Fv E w) (LocalisedAlgebra 𝔅 w) := ⟨rfl⟩
  have : ContinuousAdd (LocalisedAlgebra 𝔅 w) := IsModuleTopology.toContinuousAdd (Fv E w) _
  exact IsModuleTopology.continuous_of_linearMap (Z.ψ w hw).toLinearMap
theorem psi_sc (w : Pl E) (hw : w ∉ Z.SB) : Continuous (Z.ψ w hw).symm := by
  have : IsModuleTopology (Fv E w) (LocalisedAlgebra 𝔅 w) := ⟨rfl⟩
  have : ContinuousAdd (LocalisedAlgebra 𝔅 w) := IsModuleTopology.toContinuousAdd (Fv E w) _
  have : IsModuleTopology (Fv E w) (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fv E w)) :=
    inferInstanceAs (IsModuleTopology _ (Fin _ → Fin _ → Fv E w))
  exact IsModuleTopology.continuous_of_linearMap (Z.ψ w hw).symm.toLinearMap
variable {w : Pl E} (hw : w ∉ Z.SB)
def ai : LocalOddGL n w →* (LocalisedAlgebra 𝔅 w)ˣ := Units.map (Z.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom
theorem frame_frameSection (s) : Z.gl hw (ai Z hw s) = s := Units.ext (by simp [ai, gl_val])
theorem ai_gl_eq_self (x) : ai Z hw (Z.gl hw x) = x := Units.ext (by simp [ai, gl_val])
theorem gl_cont : Continuous (Z.gl hw) := Continuous.units_map _ (psi_c Z w hw)
theorem continuous_ai : Continuous (ai Z hw) := Continuous.units_map _ (psi_sc Z w hw)
def localGLInclusion : LocalOddGL n w →* FiniteAdelicUnits₃ E 𝔅 := (Z.inc w).comp (ai Z hw)
def pW : FiniteAdelicUnits₃ E 𝔅 →* LocalOddGL n w := (Z.gl hw).comp (prW w)
theorem continuous_localGLInclusion : Continuous (localGLInclusion Z hw) := (Z.inc_cont w).comp (continuous_ai Z hw)
theorem continuous_localGLProjection : Continuous (pW Z hw) := (gl_cont Z hw).comp (Z.cont w)
theorem placeProj_localGLInclusion (s) : prW w (localGLInclusion Z hw s) = ai Z hw s := Z.inc_self _ _
theorem placeProj_localGLInclusion_of_ne (s) {u} (h : u ≠ w) : prW u (localGLInclusion Z hw s) = 1 := Z.inc_ne _ _ _ h
theorem pW_incA_eq_self (s) : pW Z hw (localGLInclusion Z hw s) = s := by
  show Z.gl hw (prW w _) = s
  rw [placeProj_localGLInclusion, frame_frameSection]
theorem cl_translate {C X : Type} [TopologicalSpace C] [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    {f : C → X} (hf : Topology.IsClosedEmbedding f) (a b : X) : Topology.IsClosedEmbedding fun h => a * f h * b :=
  ((Homeomorph.mulRight b).isClosedEmbedding.comp (Homeomorph.mulLeft a).isClosedEmbedding).comp hf
theorem conjPlace_eq_self_of_not_split {v : V E} (hv : ¬ Split v) {w' : Pl E} (hw' : w' ∈ v.1) : cP w' = w' := by
  have : ∃ u : Ov v, cP u.1 = u.1 := by
    by_contra c
    exact hv fun u e => c ⟨u, e⟩
  obtain ⟨u, e⟩ := this
  obtain ⟨y, hy⟩ := v.2
  have h1 := hw'; have h2 := u.2
  simp only [hy, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have e' : cP y = y := by
    rcases h2 with h2 | h2
    · rwa [h2] at e
    · rw [h2] at e; exact e.symm.trans (AutomorphyLiftingStatement.cPl_cPl y)
  rcases h1 with h1 | h1
  · rw [h1]; exact e'
  · rw [h1]
    show AutomorphyLiftingStatement.conjPlace E (AutomorphyLiftingStatement.conjPlace E y) = AutomorphyLiftingStatement.conjPlace E y
    rw [show AutomorphyLiftingStatement.conjPlace E y = y from e']
    exact e'
theorem inertProjection_congr {v : V E} (hv : ¬ Split v) {x y : FiniteAdelicUnits₃ E 𝔅} (h : ∀ u, cP u = u → prW u x = prW u y) :
    Z.prI hv x = Z.prI hv y := UnitaryBaseChange.AdelicMatching.pr_eq_of_prW_eq Z (Z.nS hv) fun u hu => h u (conjPlace_eq_self_of_not_split hv hu)
theorem cusp_mul {f : LocalOddGL n w → ℂ} (hf : SimpleTraceFormula.CuspLoc f) (r : LocalOddGL n w) : SimpleTraceFormula.CuspLoc fun h => f (h * r) :=
  fun c hc _ _ ν hν x y => by simpa [mul_assoc] using hf c hc ν hν x (y * r)
variable {Z} {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E} (τ : LevelTestFunction L W)
theorem F_cusp (hc : τ.Cusp w) (c₁ c₂ : FiniteAdelicUnits₃ E 𝔅) : SimpleTraceFormula.CuspLoc fun h => τ.F (c₁ * localGLInclusion Z hw h * c₂) := by
  obtain ⟨-, hw', h⟩ := hc
  set e := (Z.inc w (prW w c₂))⁻¹ * c₂ with he
  have e1 : prW w e = 1 := by simp [he, map_mul, map_inv, Z.inc_self]
  have key : ∀ h, c₁ * localGLInclusion Z hw h * c₂ = (c₁ * e) * Z.inc w (ai Z hw (h * Z.gl hw (prW w c₂))) := fun h => by
    have c := (UnitaryBaseChange.InertHeckeOperators.placeFactor_localAlgebra L w).comm (ai Z hw h * prW w c₂) e e1
    rw [map_mul, ai_gl_eq_self, mul_assoc c₁ e, ← c.eq, ← mul_assoc, map_mul]
    simp only [he, localGLInclusion, MonoidHom.comp_apply]
    group
  simp only [key]
  exact cusp_mul (f := fun h => τ.F ((c₁ * e) * Z.inc w (ai Z hw h))) (h _ _ (frame_frameSection Z hw)) _
end UnitaryBaseChange.RegularElementLinearAlgebra
end
end
section
open scoped TensorProduct Topology
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov cP Split LocalOddUnitary chosenPlaceAbove₂ ixE evO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.RegularElementLinearAlgebra
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
  {w : Pl E} (hw : w ∉ Z.SB) (hc : cP w ≠ w) (δ : FiniteAdelicUnits₃ E 𝔅)
theorem cc (w : Pl E) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
def ConjugatePlacePart : FiniteAdelicUnits₃ E 𝔅 := Z.inc (cP w) (prW (cP w) δ)
def δo : FiniteAdelicUnits₃ E 𝔅 := (Z.inc w (prW w δ))⁻¹ * (ConjugatePlacePart Z (w := w) δ)⁻¹ * δ
theorem prW_Dc_of_ne_conj {u} (h : u ≠ cP w) : prW u (ConjugatePlacePart Z (w := w) δ) = 1 := Z.inc_ne _ _ _ h
theorem prW_conj_Dc : prW (cP w) (ConjugatePlacePart Z (w := w) δ) = prW (cP w) δ := Z.inc_self _ _
theorem sD_ne {u} (h : u ≠ w) : prW u (star (ConjugatePlacePart Z (w := w) δ)) = 1 := UnitaryBaseChange.InertHeckeOperators.star_inc Z _ (by rwa [cc])
theorem sD_self : prW w (star (ConjugatePlacePart Z (w := w) δ)) = prW w (star δ) := by
  have := Z.star_loc (cP w) (ConjugatePlacePart Z (w := w) δ) δ (prW_conj_Dc Z δ)
  rwa [cc] at this
theorem sA_ne (s : LocalOddGL n w) {u} (h : u ≠ cP w) : prW u (star (localGLInclusion Z hw s)) = 1 := UnitaryBaseChange.InertHeckeOperators.star_inc Z _ h
include hc
theorem δo_w : prW w (δo Z (w := w) δ) = 1 := by
  simp [δo, map_mul, map_inv, Z.inc_self, prW_Dc_of_ne_conj Z δ hc.symm]
theorem δo_c : prW (cP w) (δo Z (w := w) δ) = 1 := by
  simp [δo, map_mul, map_inv, Z.inc_ne _ _ _ hc, prW_conj_Dc]
theorem δo_ne {u} (h : u ≠ w) (h' : u ≠ cP w) : prW u (δo Z (w := w) δ) = prW u δ := by
  simp [δo, map_mul, map_inv, Z.inc_ne _ _ _ h, prW_Dc_of_ne_conj Z δ h']
def iH : LocalOddGL n w →* FiniteAdelicUnits₃ E 𝔅 := MonoidHom.mk' (fun s => localGLInclusion Z hw s * ((ConjugatePlacePart Z (w := w) δ)⁻¹ * (star (localGLInclusion Z hw s))⁻¹ * ConjugatePlacePart Z (w := w) δ))
  fun s s' => Z.ext _ _ fun u => by
    by_cases e : u = w
    · subst e
      simp [map_mul, map_inv, placeProj_localGLInclusion, sA_ne Z hw _ hc.symm, prW_Dc_of_ne_conj Z δ hc.symm]
    by_cases e' : u = cP w
    · subst e'
      simp only [map_mul, map_inv, star_mul, mul_inv_rev, placeProj_localGLInclusion_of_ne Z hw _ hc]
      group
    · simp [map_mul, map_inv, placeProj_localGLInclusion_of_ne Z hw _ e, sA_ne Z hw _ e', prW_Dc_of_ne_conj Z δ e']
theorem iH_ap (s) : iH Z hw hc δ s = localGLInclusion Z hw s * ((ConjugatePlacePart Z (w := w) δ)⁻¹ * (star (localGLInclusion Z hw s))⁻¹ * ConjugatePlacePart Z (w := w) δ) := rfl
theorem iH_w (s) : prW w (iH Z hw hc δ s) = ai Z hw s := by
  simp [iH_ap, map_mul, map_inv, placeProj_localGLInclusion, sA_ne Z hw _ hc.symm, prW_Dc_of_ne_conj Z δ hc.symm]
theorem iH_ne (s) {u} (h : u ≠ w) (h' : u ≠ cP w) : prW u (iH Z hw hc δ s) = 1 := by
  simp [iH_ap, map_mul, map_inv, placeProj_localGLInclusion_of_ne Z hw _ h, sA_ne Z hw _ h', prW_Dc_of_ne_conj Z δ h']
theorem iH_pi (s) : pW Z hw (iH Z hw hc δ s) = s := by
  show Z.gl hw (prW w _) = s
  rw [iH_w, frame_frameSection]
def TwistedConjugateElement (h : LocalOddGL n w) : FiniteAdelicUnits₃ E 𝔅 := star (ConjugatePlacePart Z (w := w) δ) * localGLInclusion Z hw h * (ConjugatePlacePart Z (w := w) δ * δo Z (w := w) δ)
def gN : LocalOddGL n w := pW Z hw ((star δ)⁻¹ * δ)
theorem ai_gN_eq_inv_prW_star_mul : ai Z hw (gN Z hw δ) = (prW w (star δ))⁻¹ * prW w δ := by
  rw [gN, pW, MonoidHom.comp_apply, ai_gl_eq_self, map_mul, map_inv]
theorem stab (s) : star (iH Z hw hc δ s) * δ * iH Z hw hc δ s = TwistedConjugateElement Z hw δ (s⁻¹ * gN Z hw δ * s) := Z.ext _ _ fun u => by
  rw [iH_ap, TwistedConjugateElement]
  simp only [star_mul, star_inv, star_star]
  by_cases e : u = w
  · subst e
    simp only [map_mul, map_inv, placeProj_localGLInclusion, sD_self, ai_gN_eq_inv_prW_star_mul Z hw hc δ, δo_w Z hc δ, prW_Dc_of_ne_conj Z δ hc.symm, sA_ne Z hw _ hc.symm]
    group
  by_cases e' : u = cP w
  · subst e'
    simp only [map_mul, map_inv, placeProj_localGLInclusion_of_ne Z hw _ hc, prW_conj_Dc, sD_ne Z δ hc, δo_c Z hc δ]
    group
  · simp only [map_mul, map_inv, placeProj_localGLInclusion_of_ne Z hw _ e, sA_ne Z hw _ e', prW_Dc_of_ne_conj Z δ e', sD_ne Z δ e, δo_ne Z hc δ e e']
    group
theorem Xi_g : TwistedConjugateElement Z hw δ (gN Z hw δ) = δ := Z.ext _ _ fun u => by
  rw [TwistedConjugateElement]
  by_cases e : u = w
  · subst e
    simp only [map_mul, map_inv, placeProj_localGLInclusion, sD_self, ai_gN_eq_inv_prW_star_mul Z hw hc δ, δo_w Z hc δ, prW_Dc_of_ne_conj Z δ hc.symm]
    group
  by_cases e' : u = cP w
  · subst e'
    simp only [map_mul, map_inv, placeProj_localGLInclusion_of_ne Z hw _ hc, prW_conj_Dc, sD_ne Z δ hc, δo_c Z hc δ]
    group
  · simp only [map_mul, map_inv, placeProj_localGLInclusion_of_ne Z hw _ e, prW_Dc_of_ne_conj Z δ e', sD_ne Z δ e, δo_ne Z hc δ e e']
    group
theorem iH_stab {s} (h : s ∈ Subgroup.centralizer {gN Z hw δ}) : star (iH Z hw hc δ s) * δ * iH Z hw hc δ s = δ := by
  have e : s⁻¹ * gN Z hw δ * s = gN Z hw δ := by
    have := Subgroup.mem_centralizer_singleton_iff.1 h
    rw [mul_assoc, ← this]; group
  rw [stab Z hw hc, e, Xi_g Z hw hc]
theorem stab_comm {y : FiniteAdelicUnits₃ E 𝔅} (h1 : star y * δ * y = δ) (h2 : prW w y = 1) (s) : Commute y (iH Z hw hc δ s) := by
  have sw : prW (cP w) (star y) = 1 := by
    have := Z.star_loc w y 1 (by rw [h2, map_one])
    rw [this, star_one, map_one]
  have yc : prW (cP w) y = 1 := by
    have := congrArg (prW (cP w)) h1
    simpa [map_mul, sw] using this
  refine Z.ext _ _ fun u => ?_
  by_cases e : u = w
  · subst e; simp [map_mul, h2]
  by_cases e' : u = cP w
  · subst e'; simp [map_mul, yc]
  · simp [map_mul, iH_ne Z hw hc δ s e e']
end UnitaryBaseChange.RegularElementLinearAlgebra
end
end

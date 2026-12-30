import Gln.Functoriality.SmallRank.TraceFormula.UnitaryClasses.GramDeterminants
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.CentraliserProperness
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.Herbrand
open scoped NumberField Matrix Classical TensorProduct
open NumberField Polynomial Filter Matrix IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryTorusNorm
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.TwistedConjugacyHermitianForms
variable {N : ℕ}
theorem root_int {B Γ : Type} [Field B] [LinearOrderedCommGroupWithZero Γ] (v : Valuation B Γ) (M : Matrix (Fin N) (Fin N) B)
    (h : ∀ i j, v (M i j) ≤ 1) {z : B} (hz : M.charpoly.IsRoot z) : v z ≤ 1 := by
  let M' : Matrix (Fin N) (Fin N) v.integer := fun i j => ⟨M i j, h i j⟩
  refine (Valuation.integer.integers v).mem_of_integral ⟨M'.charpoly, M'.charpoly_monic, ?_⟩
  rw [eval₂_eq_eval_map, ← Matrix.charpoly_map]
  exact hz
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem tensorMatrixEquiv_tmul (R : Type) [CommRing R] [Algebra E R] (a : R) (b : StandardMatrixAlgebra E N) :
    TensorMatrixEquiv E N R (a ⊗ₜ b) = a • b.map (algebraMap E R) := by
  show (matrixEquivTensor (Fin N) E R).symm (a ⊗ₜ b) = _
  rw [matrixEquivTensor_apply_symm]
theorem tensorMatrixEquiv_star (t : FiniteAdelicAlgebra E (StandardMatrixAlgebra E N)) : TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star t) = star (TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
  | tmul a b =>
    rw [TensorProduct.star_tmul, tensorMatrixEquiv_tmul, tensorMatrixEquiv_tmul]
    ext c d
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul', algebraMap_star_comm]
theorem e0_star (x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E N)) : e0 E N (star x) = star (e0 E N x) := Units.ext (tensorMatrixEquiv_star x.val)
theorem e0_rat (b : (StandardMatrixAlgebra E N)ˣ) : e0 E N (rat b) = gA b := Units.ext (by
  show TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 ⊗ₜ b.val) = _
  rw [tensorMatrixEquiv_tmul, one_smul]; rfl)
variable {γ : (StandardMatrixAlgebra E N)ˣ} (T : CMFieldProductDecomposition (E := E) (N := N) γ)
theorem tor_int (s : (ProductFiniteAdeles T.K)ˣ) (y : SimpleTraceFormula.GF E N) (j : T.J) (u : Pl (T.K j))
    (h : ∀ a b, ‖(cp (WeilDeligneTheory.A.und (algebraMap E (T.K j)) u) (y⁻¹ * e0 E N (T.AdelicTorusUnitsHom s) * y)).val a b‖ ≤ 1) :
    Valued.v (s.val j u) ≤ 1 := by
  obtain ⟨x, hx⟩ := (Th (E := E) (K := T.K)).surjective s.val
  let g : FiniteAdelicAlgebra E (∀ j, T.K j) →+* Fv (T.K j) u := (AutomorphicRepresentationsGL.ev u).comp ((Pi.evalRingHom _ j).comp (Th (E := E) (K := T.K)).toRingHom)
  let f : AutomorphicRepresentationsGL.FiniteAdeles₄ E →+* Fv (T.K j) u := (UnitaryTraceComparison.CMClassFieldTheory.fu (E := E) u).comp (AutomorphicRepresentationsGL.ev _)
  have gf : g.comp (algebraMap (AutomorphicRepresentationsGL.FiniteAdeles₄ E) _) = f := RingHom.ext fun a => by
    show AutomorphicRepresentationsGL.ev u (Th (a ⊗ₜ[E] (1 : ∀ j, T.K j)) j) = _
    rw [Th_tmul, Pi.one_apply, map_one, mul_one]; rfl
  have ev : (e0 E N (T.AdelicTorusUnitsHom s)).val = TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (T.AdelicTorusAlgHom x) := by rw [← T.j_Th, hx]; rfl
  have inj : Function.Injective T.AdelicTorusAlgHom := T.isClosedEmbedding_Jt.injective
  have ch : aeval x (y⁻¹ * e0 E N (T.AdelicTorusUnitsHom s) * y).val.charpoly = 0 := inj ((TensorMatrixEquiv E N (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective (by
    rw [← aeval_algHom_apply, ← aeval_algHom_apply, ← ev, map_zero, map_zero, SimpleTraceFormula.AdelicGroupAwayFromS.charpoly_conj_gl_commRing, aeval_self_charpoly]))
  refine root_int _ ((y⁻¹ * e0 E N (T.AdelicTorusUnitsHom s) * y).val.map f) (fun a b => UnitaryTraceComparison.CMClassFieldTheory.ex_le (UnitaryTraceComparison.CMClassFieldTheory.ex_algebraMap_fu u) (WeilDeligneTheory.A.liesOver_placeBelow₂ _ u)
    (Valued.toNormedField.norm_le_one_iff.1 (h a b))) ?_
  have := congrArg g ch
  rw [aeval_def, hom_eval₂, gf, map_zero] at this
  rw [Matrix.charpoly_map, IsRoot, ← eval₂_eq_eval_map, ← hx]
  exact this
theorem tor_nrm (hO : LocalOrbitalIntegralBasics) (hU : UnitaryLift.Unr E) (s : (ProductFiniteAdeles T.K)ˣ) (hs : UnitaryTorusNorm.componentwiseAdelicConjugation T.K s.val = s.val) (y : SimpleTraceFormula.GF E N)
    (h : ∀ w, cP w = w → cp w (y⁻¹ * e0 E N (T.AdelicTorusUnitsHom s) * y) ∈ Kw w N) : ∃ k, s = ConjugateNormHom T.K k := by
  have : ∀ j, ∃ k : (AutomorphyLiftingStatement.Ad (T.K j))ˣ, (UnitaryTorusNorm.hP s j).val = (UnitaryLift.cA (T.K j)).c k.val * k.val := fun j => by
    refine UnitaryTraceComparison.CMClassFieldTheory.ad_norm _ (UnitaryTraceComparison.CMClassFieldTheory.unr_up (E := E) hU) _ (congrFun hs j) fun u hu => ?_
    have o := WeilDeligneTheory.A.liesOver_placeBelow₂ (algebraMap E (T.K j)) u
    have hw := h _ ((WeilDeligneTheory.A.placeUnder_eq_of_liesOver₂ (hu ▸ UnitaryTraceComparison.CMClassFieldTheory.liesOver_conjugate_places o)).symm)
    have a := tor_int T s y j u (((hO E _ N).1 _).1 hw).1
    have b := tor_int T s⁻¹ y j u (((hO E _ N).1 _).1 (by
      convert inv_mem hw using 1; rw [← map_inv, map_inv, map_inv]; congr 1; group)).1
    have c : Valued.v ((UnitaryTorusNorm.hP s j)⁻¹.val u) ≤ 1 := by rw [← UnitaryTorusNorm.hP_inv]; exact b
    rw [v_inv, inv_le_one₀ (zero_lt_iff.2 (v_ne _ _))] at c
    rw [show Valued.v ((UnitaryTorusNorm.hP s j).val u) = 1 from le_antisymm a c]; simp
  choose k hk using this
  exact ⟨UnitaryTorusNorm.hP.symm k, UnitaryTorusNorm.hP_ext fun j => by rw [UnitaryTorusNorm.hP_NF, UnitaryTorusNorm.hP_symm]; exact Units.ext (hk j)⟩
omit T
theorem ent {K : Type} [NormedField K] (γ : Matrix (Fin N) (Fin N) K) (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (h : ∀ i j, ‖γ i j‖ ≤ 1) (p : K[X]) (hp : ∀ n, ‖p.coeff n‖ ≤ 1) (i j) : ‖aeval γ p i j‖ ≤ 1 := by
  let O : Subring K :=
    { carrier := {x | ‖x‖ ≤ 1}, one_mem' := by simp, zero_mem' := by simp
      mul_mem' := fun a b => by simpa using mul_le_one₀ a (norm_nonneg _) b
      add_mem' := fun a b => (hu _ _).trans (max_le a b), neg_mem' := fun a => by simpa using a }
  let M : Matrix (Fin N) (Fin N) O := fun i j => ⟨γ i j, h i j⟩
  have e : ∀ n, γ ^ n = (M ^ n).map O.subtype := fun n => (map_pow O.subtype.mapMatrix M n).symm
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  exact O.sum_mem fun n _ => by rw [e]; exact O.mul_mem (hp n) ((M ^ n) i j).2
theorem exD (hS : SimpleTraceFormula.AdelicGroupProperties) (hO : LocalOrbitalIntegralBasics) (hL : InertPlaceStructure) (hB : Big E N) (γ' : FiniteAdelicUnitaryGroup₂ E N) (hK : ∀ w, cP w = w → cp w γ'.1 ∈ Kw w N) :
    ∃ d : SimpleTraceFormula.GF E N, twistedNorm₂ d = γ'.1 ∧ Commute d γ'.1 ∧ ∀ w, cP w = w → ‖(cp w d).val.det‖ = 1 ∧
      ∃ p : (Fv E w)[X], (∀ n, ‖p.coeff n‖ ≤ 1) ∧ (cp w d).val = aeval (cp w γ'.1).val p := by
  let _ : LinearOrder (Pl E) := linearOrderOfSTO WellOrderingRel
  have l : ∀ w (h : cP w = w), ∃ ξ : Fv E w, ‖ξ‖ ≤ 1 ∧ ‖UnitaryLift.cL h ξ‖ ≤ 1 ∧
      ‖(ξ • (1 : Matrix (Fin N) (Fin N) (Fv E w)) + UnitaryLift.cL h ξ • (cp w γ'.1).val).det‖ = 1 := fun w h => by
    obtain ⟨q, ϖ, hq, e, -⟩ := hL E hB.1 w h
    have := hB.2 w h
    rw [← e] at this
    have k := ((hO E w N).1 _).1 (hK w h)
    obtain ⟨ξ, a, b⟩ := TwistedOrbitalIntegral.exists_integral_det_norm_eq_one (K := InertCompletion w h) hq (by exact_mod_cast (abs_le_of_sq_le_sq' this (by positivity)).2)
      (cp w γ'.1).val k.1
    exact ⟨ξ, a, (hq.iso ξ).trans_le a, b⟩
  choose x x1 x2 x3 using l
  let ξ : AutomorphicRepresentationsGL.FiniteAdeles₄ E := AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun w => if h : cP w = w then x w h else if w < cP w then 0 else 1)
    (.of_forall fun w => by
      split_ifs with h
      · exact x1 w h
      all_goals simp)
  have ξw : ∀ w, AutomorphicRepresentationsGL.ev w ξ = if h : cP w = w then x w h else if w < cP w then 0 else 1 := fun _ => rfl
  let D : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ξ • 1 + star ξ • γ'.1.val
  have Dw : ∀ w, D.map (AutomorphicRepresentationsGL.ev w) = AutomorphicRepresentationsGL.ev w ξ • 1 + AutomorphicRepresentationsGL.ev w (star ξ) • (cp w γ'.1).val := fun w => by
    ext i j; by_cases c : i = j <;> simp [D, cp, c]
  have sw : ∀ w u (h : cP w = u), AutomorphicRepresentationsGL.ev u (star ξ) = UnitaryLift.cL h (AutomorphicRepresentationsGL.ev w ξ) := fun w u h => DefiniteUnitaryGroup.c_apply _ h ξ
  have Di : ∀ w (h : cP w = w), D.map (AutomorphicRepresentationsGL.ev w) = x w h • 1 + UnitaryLift.cL h (x w h) • (cp w γ'.1).val := fun w h => by
    rw [Dw, sw w w h, ξw, dif_pos h]
  have D1 : ∀ w, ‖(D.map (AutomorphicRepresentationsGL.ev w)).det‖ = 1 ∨ D.map (AutomorphicRepresentationsGL.ev w) = (cp w γ'.1).val := fun w => by
    by_cases h : cP w = w
    · left; rw [Di w h, x3]
    have c2 : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
    have h' : ¬ cP (cP w) = cP w := by rw [c2]; exact Ne.symm h
    rw [Dw, sw _ w c2, ξw, ξw, dif_neg h, dif_neg h']
    rcases lt_or_gt_of_ne h with a | a
    · left; rw [if_neg a.not_gt, if_pos (by rwa [c2])]; simp
    · right; rw [if_pos a, if_neg (by rw [c2]; exact a.not_gt)]; simp
  have dw : ∀ w, D.det w = (D.map (AutomorphicRepresentationsGL.ev w)).det := fun w => (AutomorphicRepresentationsGL.ev w).map_det D
  have un : IsUnit D := (isUnit_iff_isUnit_det _).2 (FiniteAdeleRing.isUnit_iff.2 ⟨fun w => by
    rw [dw]
    rcases D1 w with a | a
    · intro e; simp [e] at a
    · rw [a]; exact (cp w γ'.1).det_ne_zero, by
    filter_upwards [(hS E N).ae γ'.1] with w hw
    have : ‖D.det w‖ = 1 := by
      rw [dw]; exact (D1 w).elim id fun a => a ▸ (((hO E w N).1 _).1 hw).2
    exact le_antisymm (Valued.toNormedField.norm_le_one_iff.1 this.le)
      (not_lt.1 fun h' => (Valued.toNormedField.norm_lt_one_iff.2 h').ne this)⟩)
  have u1 : star γ'.1.val * γ'.1.val = 1 := congrArg Units.val γ'.2
  refine ⟨un.unit, Ct.twistedNorm_eq_iff.2 (Units.ext ?_), Commute.units_of_val ?_, fun w h => ⟨?_, C (x w h) + C (UnitaryLift.cL h (x w h)) * X,
    fun n => ?_, ?_⟩⟩
  · show star D * γ'.1.val = D
    simp only [D, star_add, star_smul, star_one, star_star, add_mul, smul_mul_assoc, u1, one_mul]
    exact add_comm _ _
  · exact ((Commute.one_left _).smul_left _).add_left ((Commute.refl _).smul_left _)
  · exact (congrArg (‖·.det‖) (Di w h)).trans (x3 w h)
  · rcases n with _ | _ | n <;> simp [coeff_X, coeff_C, x1, x2]
  · refine (Di w h).trans ?_
    simp [Algebra.algebraMap_eq_smul_one]
end UnitaryTraceFormula.TwistedConjugacyHermitianForms

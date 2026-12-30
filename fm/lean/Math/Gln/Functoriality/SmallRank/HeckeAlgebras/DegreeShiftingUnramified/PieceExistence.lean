import Gln.Functoriality.SmallRank.LinearAlgebra.CommutingMatrices.CommonEigenvectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.IwahoriPieceExistence
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.SubquotientExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.IwahoriHeckeIsoLemmas
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
export _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas (ab_aux blockCharacter_eq_prod_diag valuation_diag_eq_one_of_mem_iwahori₂)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : SubquotientData l F} {Q : Tq P}
variable {θ : LocalGlobalTorsion.RC F (OE P.E')} {R : Finset (Pl F)} {Rn : UnitaryCohomologyData F P.E' P.q P.N P.m}
  {σ : Rn.T →+* P.TT}
  {ι : Ql l ≃+* ℂ} {t : Rn.T →+* Ol l} {Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4)}
def sg (P : SubquotientData l F) (Rn : UnitaryCohomologyData F P.E' P.q P.N P.m) (t : Rn.T →+* Ol l) : PolarisedDeformation.DiamondGroupRing P.E P.q P.N →+* Ol l :=
  (t.comp Rn.cS).comp P.C.g
theorem t_of (hF : Rn.Form ι t Pi) (o : OE P.E') (s : PolarisedDeformation.DiamondGroupRing P.E' P.q P.N) :
    ((t (C (AdjoinRoot.of _ (algebraMap _ _ o * s))) : Ol l) : Ql l) = (o : Ql l) * (t (Rn.cS s) : Ol l) := by
  have h : t (C (AdjoinRoot.of _ (algebraMap _ _ o * s))) = t (Rn.cS (algebraMap _ _ o)) * t (Rn.cS s) := by
    show t (Rn.cS (algebraMap _ _ o * s)) = _
    rw [map_mul, map_mul]
  rw [h, MulMemClass.coe_mul, hF.alg]
theorem loc_inv (η : LocalGlobalTorsion.RC F (OE P.E')) (w : Pl F) {x : Fv w} (hx : x ≠ 0) :
    ((η.loc w x : OE P.E') : Ql l) * ((η.loc w x⁻¹ : OE P.E') : Ql l) = 1 := by
  have h := LocalGlobalTorsion.T.IwahoriTameCharacter₂.loc_mul η w hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, LocalGlobalTorsion.T.IwahoriTameCharacter₂.loc_one] at h
  have h2 := congrArg (fun u : (OE P.E')ˣ => ((u : OE P.E') : Ql l)) h
  simpa using h2.symm
theorem sg_mul_sg_inv_eq_one (hP : P.Ok) (hF : Rn.Form ι t Pi) {v : Pl F} (hv : v ∈ P.Y) {x : Fv v} (hx : Valued.v x = 1) :
    ((sg P Rn t (P.c v x) : Ol l) : Ql l) * (sg P Rn t (P.c v x⁻¹) : Ol l) = 1 := by
  have h := hP.dok.det v x hx
  rw [d0 hv, d1 hv] at h
  have h1 : (P.c v x * P.c v x⁻¹ : PolarisedDeformation.DiamondGroupRing P.E P.q P.N) = 1 := h
  have h2 := congrArg (sg P Rn t) h1
  rw [map_mul, map_one] at h2
  have h3 := congrArg (fun z : Ol l => (z : Ql l)) h2
  simpa using h3
theorem ch4_eq (hP : P.Ok) (hF : Rn.Form ι t Pi) {w : Pl F} (hw : w ∈ P.Y) (κ : Fv w → Fv (cP (E := F) w))
    (hk : ∀ z, κ z = UnitaryLift.cL (E := F) rfl z) (hv : ∀ z, Valued.v (κ z) = Valued.v z) (i : Fin 4) {z : Fv w} (hz : Valued.v z = 1) :
    ((t (C (iwahoriFourCharacter (P.U θ R).ch w i z)) : Ol l) : Ql l) = LocalGlobalTorsion.iwahoriCharacterGL4 P.D θ (sg P Rn t) w κ i z := by
  have hc : cP (E := F) w ∈ P.Y := (hP.dok.cj.2 w hw).1
  have hx : Valued.v (κ z) = 1 := (hv z).trans hz
  have hx0 : κ z ≠ 0 := fun h => by simp [h] at hx
  have e1 := loc_inv θ _ hx0
  have e2 := sg_mul_sg_inv_eq_one hP hF hc hx
  obtain ⟨a1, a2⟩ := ab_aux e1 e2
  fin_cases i
  · show ((t (C (AdjoinRoot.of _ (algebraMap _ _ (θ.loc w z : OE P.E') * P.C.g (P.c w z)))) : Ol l) : Ql l) =
      ((θ.loc w z : OE P.E') : Ql l) * (sg P Rn t (P.D.d w 0 z) : Ol l)
    rw [t_of hF, d0 hw]; rfl
  · show ((t (C (AdjoinRoot.of _ (algebraMap _ _ (θ.loc w z : OE P.E') * P.C.g (P.c w z⁻¹)))) : Ol l) : Ql l) =
      ((θ.loc w z : OE P.E') : Ql l) * (sg P Rn t (P.D.d w 1 z) : Ol l)
    rw [t_of hF, d1 hw]; rfl
  · show ((t (C (AdjoinRoot.of _ (algebraMap _ _ (θ.loc _ (UnitaryLift.cL (E := F) rfl z)⁻¹ : OE P.E') * P.C.g (P.c _ (UnitaryLift.cL (E := F) rfl z)⁻¹⁻¹)))) : Ol l) : Ql l) =
      (((θ.loc _ (κ z) : OE P.E') : Ql l) * (sg P Rn t (P.D.d _ 1 (κ z)) : Ol l))⁻¹
    rw [t_of hF, d1 hc, ← hk, inv_inv]
    exact a1
  · show ((t (C (AdjoinRoot.of _ (algebraMap _ _ (θ.loc _ (UnitaryLift.cL (E := F) rfl z)⁻¹ : OE P.E') * P.C.g (P.c _ (UnitaryLift.cL (E := F) rfl z)⁻¹)))) : Ol l) : Ql l) =
      (((θ.loc _ (κ z) : OE P.E') : Ql l) * (sg P Rn t (P.D.d _ 0 (κ z)) : Ol l))⁻¹
    rw [t_of hF, d0 hc, ← hk]
    exact a2
theorem chi_eq (hP : P.Ok) (hRun : (P.U θ R).Run Rn σ) (hF : Rn.Form ι t Pi) {w : Pl F} (hw : w ∈ P.Y) (κ : Fv w → Fv (cP (E := F) w))
    (hk : ∀ z, κ z = UnitaryLift.cL (E := F) rfl z) (hv : ∀ z, Valued.v (κ z) = Valued.v z) (g : TameTaylorWilesSystems.Gv w 4) (hg : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) :
    ι (t (C (Rn.Y.L.chi (Rn.D.j w g)))) = TameTaylorWilesSystems.chB w (fun i => i.val) (fun i z => ι (LocalGlobalTorsion.iwahoriCharacterGL4 P.D θ (sg P Rn t) w κ i z)) g := by
  rw [blockCharacter_eq_prod_diag, hRun.chi w hw g hg]
  let Hh : Aco P.E' P.q P.N P.m →+* ℂ := (ι.toRingHom.comp (Ol l).subtype).comp (t.comp C)
  show Hh _ = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  show ι ((t (C (iwahoriFourCharacter (P.U θ R).ch w i (g.val i i))) : Ol l) : Ql l) = _
  rw [ch4_eq hP hF hw κ hk hv i (valuation_diag_eq_one_of_mem_iwahori₂ hg i)]
end VH.IwahoriHeckeIsoLemmas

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
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.IwahoriHeckeIsoLemmas
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
export _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas (emb residue_congr_of_coe_eq)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : SubquotientData l F} {Q : Tq P}
variable {θ : LocalGlobalTorsion.RC F (OE P.E')} {R : Finset (Pl F)} {Rn : UnitaryCohomologyData F P.E' P.q P.N P.m}
  {σ : Rn.T →+* P.TT}
  {ι : Ql l ≃+* ℂ} {t : Rn.T →+* Ol l} {Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4)}
theorem exists_integral_lift_residue_eq₂ (hP : P.Ok) (hRun : (P.U θ R).Run Rn σ) (hF : Rn.Form ι t Pi) (o : OE P.E) :
    ∃ x : Ol l, (x : Ql l) = o ∧ residue (Ol l) x = rs P.E o := by
  obtain ⟨o', ho⟩ := emb hP.le o
  refine ⟨t (Rn.cS (algebraMap _ _ o')), by rw [hF.alg, ho], ?_⟩
  rw [hF.red, res_cS hP hRun, AlgHom.commutes]
  exact (residue_congr_of_coe_eq ho).symm
theorem q_one (hP : P.Ok) {v : Pl F} (hv : v ∈ P.Y) : (LocalGlobalTorsion.qw v : kl l) = 1 := by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have h := (CharP.natCast_eq_natCast (kl l) l).2 (hP.dok.q v hv)
  simpa using h
theorem residue_eta_uniformizer₂ (hP : P.Ok) (hQ : Q.Ok) {v : Pl F} (hv : v ∈ P.Y) :
    LocalLiftingRing.A.rr Q.pc.T ((Q.pc.eta θ v ((P.U θ R).ϖ v) : Q.pc.T.Rˣ) : Q.pc.T.R) =
      P.C.e (((P.U θ R).eta v ((P.U θ R).ϖ v) : (P.C.L)ˣ) : P.C.L) := by
  have hvo := (hP.dok.cj.2 v hv).2.2
  have h := congrArg P.C.e (eta_q hP (θ := θ) (R := R) hvo)
  rw [map_mul, map_pow, map_natCast, q_one hP hv, one_pow, one_mul] at h
  have h2 := φ_res hP hQ ((P.eL θ v (P.ϖ v) : (P.C.L)ˣ) : P.C.L)
  have h3 : ((Q.pc.eta θ v (P.ϖ v) : Q.pc.T.Rˣ) : Q.pc.T.R) = Q.φ ((P.eL θ v (P.ϖ v) : (P.C.L)ˣ) : P.C.L) :=
    congrArg Units.val (piece_eta_eq_map hQ θ v (P.ϖ v))
  exact (congrArg (LocalLiftingRing.A.rr Q.pc.T) h3).trans (h2.trans h.symm)
theorem residue_eta_uniformizer_inv₂ (hP : P.Ok) (hQ : Q.Ok) {v : Pl F} (hv : v ∈ P.Y) :
    LocalLiftingRing.A.rr Q.pc.T (((Q.pc.eta θ v ((P.U θ R).ϖ v))⁻¹ : Q.pc.T.Rˣ) : Q.pc.T.R) =
      P.C.e ((((P.U θ R).eta v ((P.U θ R).ϖ v))⁻¹ : (P.C.L)ˣ) : P.C.L) := by
  have h1 : LocalLiftingRing.A.rr Q.pc.T (((Q.pc.eta θ v ((P.U θ R).ϖ v))⁻¹ : Q.pc.T.Rˣ) : Q.pc.T.R) *
      LocalLiftingRing.A.rr Q.pc.T ((Q.pc.eta θ v ((P.U θ R).ϖ v) : Q.pc.T.Rˣ) : Q.pc.T.R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h2 : P.C.e ((((P.U θ R).eta v ((P.U θ R).ϖ v))⁻¹ : (P.C.L)ˣ) : P.C.L) *
      P.C.e (((P.U θ R).eta v ((P.U θ R).ϖ v) : (P.C.L)ˣ) : P.C.L) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [residue_eta_uniformizer₂ hP hQ hv] at h1
  rw [eq_inv_of_mul_eq_one_left h1, eq_inv_of_mul_eq_one_left h2]
theorem residue_eval_algebraMap₂ (hP : P.Ok) (hQ : Q.Ok) (o : OE P.E) : LocalLiftingRing.A.rr Q.pc.T (Q.pc.ev (algebraMap _ _ o)) = rs P.E o := by
  obtain ⟨o', ho⟩ := emb hP.le o
  rw [piece_eval_algebraMap hP o o' ho, LocalLiftingRing.A.residueMap_algebraMap₃]
  exact (residue_congr_of_coe_eq ho).symm
theorem uC (x : P.C.L) : (P.U θ R).res (C x) = P.C.e x := res_C x
theorem res_var_eq_of_mem (hP : P.Ok) {v : Pl F} (hv : v ∈ P.Yu) : (P.U θ R).res ((P.U θ R).var v) = rs P.E (P.u v) := by
  have h : v ∈ LocalGlobalTorsion.opI P.Yu P.B := Or.inr hv
  have e : (P.U θ R).var v = X ⟨v, h⟩ := dif_pos h
  rw [e]
  have h2 := hP.aw ⟨v, h⟩
  rw [if_pos hv] at h2
  refine (res_X hP ⟨v, h⟩).trans ?_
  rw [h2]
theorem e_ne (x : (P.C.L)ˣ) : P.C.e (x : P.C.L) ≠ 0 := (x.isUnit.map P.C.e).ne_zero
theorem r_one (hP : P.Ok) (hRun : (P.U θ R).Run Rn σ) (hF : Rn.Form ι t Pi) {w : Pl F} (hw : w ∈ P.Y) (hu : w ∈ P.Yu) :
    residue (Ol l) (t (seqAt (D := Rn.D) X w 1)) =
      P.C.e (((P.U θ R).eta w ((P.U θ R).ϖ w) : (P.C.L)ˣ) : P.C.L) * rs P.E (P.u w) := by
  rw [hF.red, res_sig hRun]
  refine (congrArg (P.U θ R).res (hRun.u₁ w hu).2).trans ?_
  rw [map_mul, uC, res_var_eq_of_mem hP hu, map_mul, map_pow, map_natCast, q_one hP hw, one_pow, one_mul]
end VH.IwahoriHeckeIsoLemmas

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
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.IwahoriHeckeIsoLemmas
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
export _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas (diagonalPowerOnSet_first_zero_eq_one heckeOperator_congr_character heckeOperator_one_apply_of_isotypic iso_congr kp valuation_kp near_gen near_of)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : SubquotientData l F} {Q : Tq P}
variable {θ : LocalGlobalTorsion.RC F (OE P.E')} {R : Finset (Pl F)} {Rn : UnitaryCohomologyData F P.E' P.q P.N P.m}
  {σ : Rn.T →+* P.TT}
  {ι : Ql l ≃+* ℂ} {t : Rn.T →+* Ol l} {Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4)}
theorem near_hi (hP : P.Ok) (hQ : Q.Ok) (hRun : (P.U θ R).Run Rn σ) (hF : Rn.Form ι t Pi) {w : Pl F} (hw : w ∈ P.Y) (hu : w ∈ P.Yu)
    (hc : cP (E := F) w ∈ P.Yu) (h1 : θ.Unr w) (h2 : θ.Unr (cP (E := F) w)) (U : ℕ → Ql l)
    (hU : ∀ j, j ≠ 0 → U j = (t (seqAt (D := Rn.D) X w j) : Ol l)) :
    LocalGlobalTorsion.Near Q.pc.T (LocalGlobalTorsion.qw w * U 2 / U 1 * P.u w) (Q.pc.eta θ w (P.ϖ w) * (LocalGlobalTorsion.qw w : Q.pc.T.R)) ∧
    LocalGlobalTorsion.Near Q.pc.T (LocalGlobalTorsion.qw w ^ 2 * U 3 / U 2) (((Q.pc.eta θ (cP (E := F) w) (P.ϖ (cP (E := F) w)))⁻¹ : Q.pc.T.Rˣ) * (LocalGlobalTorsion.qw w : Q.pc.T.R) ^ 2 *
      Q.pc.ev (algebraMap _ _ (P.u (cP (E := F) w)))) ∧
    LocalGlobalTorsion.Near Q.pc.T (LocalGlobalTorsion.qw w ^ 3 * U 4 / U 3 * P.u (cP (E := F) w))
      (((Q.pc.eta θ (cP (E := F) w) (P.ϖ (cP (E := F) w)))⁻¹ : Q.pc.T.Rˣ) * (LocalGlobalTorsion.qw w : Q.pc.T.R) ^ 3) := by
  have hcY : cP (E := F) w ∈ P.Y := (hP.dok.cj.2 w hw).1
  obtain ⟨-, e2, e3, e4⟩ := hRun.u₂ w hu hc h1 h2
  have hq := q_one hP hw
  obtain ⟨A, hA⟩ : ∃ A, A = P.C.e (((P.U θ R).eta w ((P.U θ R).ϖ w) : (P.C.L)ˣ) : P.C.L) := ⟨_, rfl⟩
  obtain ⟨Bc, hB⟩ : ∃ B, B = P.C.e ((((P.U θ R).eta (cP (E := F) w) ((P.U θ R).ϖ (cP (E := F) w)))⁻¹ : (P.C.L)ˣ) : P.C.L) := ⟨_, rfl⟩
  have hA0 : A ≠ 0 := hA ▸ e_ne _
  have hB0 : Bc ≠ 0 := hB ▸ e_ne _
  have ru : rs P.E (P.u w) ≠ 0 := ((hP.dok.un w).map (rs P.E)).ne_zero
  have rc : rs P.E (P.u (cP (E := F) w)) ≠ 0 := ((hP.dok.un _).map (rs P.E)).ne_zero
  have r1 := r_one hP hRun hF hw hu
  have r2 : residue (Ol l) (t (seqAt (D := Rn.D) X w 2)) = A ^ 2 := by
    rw [hF.red, e2, uC, map_mul, map_pow, map_pow, map_natCast, hq, one_pow, one_mul, ← hA]
  have r3 : residue (Ol l) (t (seqAt (D := Rn.D) X w 3)) = A ^ 2 * Bc * rs P.E (P.u (cP (E := F) w)) := by
    rw [hF.red, e3, map_mul, uC, res_var_eq_of_mem hP hc, map_mul, map_mul, map_pow, map_pow, map_natCast, hq, one_pow, one_mul, ← hA, ← hB]
  have r4 : residue (Ol l) (t (seqAt (D := Rn.D) X w 4)) = A ^ 2 * Bc ^ 2 := by
    rw [hF.red, e4, uC, map_mul, map_pow, map_pow, ← hA, ← hB]
  rw [← hA] at r1
  have n1 : residue (Ol l) (t (seqAt (D := Rn.D) X w 1)) ≠ 0 := by rw [r1]; exact mul_ne_zero hA0 ru
  have n2 : residue (Ol l) (t (seqAt (D := Rn.D) X w 2)) ≠ 0 := by rw [r2]; exact pow_ne_zero _ hA0
  have n3 : residue (Ol l) (t (seqAt (D := Rn.D) X w 3)) ≠ 0 := by
    rw [r3]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hA0) hB0) rc
  have ea : LocalLiftingRing.A.rr Q.pc.T ((Q.pc.eta θ w (P.ϖ w) : Q.pc.T.Rˣ) : Q.pc.T.R) = A :=
    (residue_eta_uniformizer₂ (Q := Q) (θ := θ) (R := R) hP hQ hw).trans hA.symm
  have eb : LocalLiftingRing.A.rr Q.pc.T (((Q.pc.eta θ (cP (E := F) w) (P.ϖ (cP (E := F) w)))⁻¹ : Q.pc.T.Rˣ) : Q.pc.T.R) = Bc :=
    (residue_eta_uniformizer_inv₂ (Q := Q) (θ := θ) (R := R) hP hQ hcY).trans hB.symm
  obtain ⟨uw, uw1, uw2⟩ := exists_integral_lift_residue_eq₂ hP hRun hF (P.u w)
  obtain ⟨uc, uc1, uc2⟩ := exists_integral_lift_residue_eq₂ hP hRun hF (P.u (cP (E := F) w))
  rw [hU 1 one_ne_zero, hU 2 two_ne_zero, hU 3 (by norm_num), hU 4 (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨z, z1, z2⟩ := near_gen (LocalGlobalTorsion.qw w) (t (seqAt (D := Rn.D) X w 2)) (t (seqAt (D := Rn.D) X w 1)) n1
    refine near_of Q.pc (z * uw) (by rw [MulMemClass.coe_mul, uw1, z1]) ?_
    rw [map_mul, ea, map_natCast, hq, map_mul, z2, uw2, r1, r2, hq]
    field_simp
  · obtain ⟨z, z1, z2⟩ := near_gen (LocalGlobalTorsion.qw w ^ 2) (t (seqAt (D := Rn.D) X w 3)) (t (seqAt (D := Rn.D) X w 2)) n2
    refine near_of Q.pc z (by rw [z1, Nat.cast_pow]) ?_
    rw [map_mul, map_mul, eb, map_pow, map_natCast, hq, residue_eval_algebraMap₂ hP hQ, z2, r3, r2, Nat.cast_pow, hq]
    field_simp
  · obtain ⟨z, z1, z2⟩ := near_gen (LocalGlobalTorsion.qw w ^ 3) (t (seqAt (D := Rn.D) X w 4)) (t (seqAt (D := Rn.D) X w 3)) n3
    refine near_of Q.pc (z * uc) (by rw [MulMemClass.coe_mul, uc1, z1, Nat.cast_pow]) ?_
    rw [map_mul, eb, map_pow, map_natCast, hq, map_mul, z2, uc2, r4, r3, Nat.cast_pow, hq]
    field_simp
theorem at_y (hP : P.Ok) (hQ : Q.Ok) (hRun : (P.U θ R).Run Rn σ) (hF : Rn.Form ι t Pi) {w : Pl F} (hw : w ∈ P.Y) :
    LocalGlobalTorsion.AtY ι Q.pc θ (sg P Rn t) Pi w := by
  have hY : w ∈ Rn.D.Y := by rw [hRun.eqs.1]; exact hw
  obtain ⟨y, hy0, hyI, hyH⟩ := hF.iwahoriVectorExists w hY
  have hψ := chi_eq (θ := θ) (R := R) hP hRun hF hw (kp w) (fun _ => rfl) (valuation_kp w)
  have hyI' := iso_congr hψ hyI
  refine ⟨kp w, y, valuation_kp w, hy0, hyI', fun hu => ?_⟩
  have hu' : w ∈ P.Yu := hu
  obtain ⟨U, hU0, hU⟩ : ∃ U : ℕ → Ql l, U 0 = 1 ∧ ∀ j, j ≠ 0 → U j = (t (seqAt (D := Rn.D) X w j) : Ol l) :=
    ⟨fun j => if j = 0 then 1 else (t (seqAt (D := Rn.D) X w j) : Ol l), by simp, fun j hj => by simp [hj]⟩
  have hϖ : Rn.D.ϖ w = P.ϖ w := congrFun hRun.eqs.2.2.2.1 w
  refine ⟨U, ?_, ?_, fun h1 h2 hc => near_hi hP hQ hRun hF hw hu' hc h1 h2 U hU⟩
  · refine near_of Q.pc (t (seqAt (D := Rn.D) X w 1)) (hU 1 one_ne_zero).symm ?_
    have ea : LocalLiftingRing.A.rr Q.pc.T ((Q.pc.eta θ w (P.ϖ w) : Q.pc.T.Rˣ) : Q.pc.T.R) =
        P.C.e (((P.U θ R).eta w ((P.U θ R).ϖ w) : (P.C.L)ˣ) : P.C.L) := residue_eta_uniformizer₂ hP hQ hw
    rw [r_one hP hRun hF hw hu']
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) ea (residue_eval_algebraMap₂ hP hQ (P.u w)))
  · intro j hj hor
    by_cases h0 : j = 0
    · subst h0
      rw [hU0, map_one, one_smul, diagonalPowerOnSet_first_zero_eq_one]
      exact heckeOperator_one_apply_of_isotypic _ _ _ hyI'
    · have hI : (w, j) ∈ Rn.D.I := by
        rcases hor with rfl | ⟨a, b, c⟩
        · exact (hRun.u₁ w hu').1
        · exact (hRun.u₂ w hu' c a b).1 j (by omega) hj
      have h := hyH j hI
      rw [heckeOperator_congr_character _ _ _ hψ, hϖ] at h
      rw [hU j h0, seqAt, dif_pos hI]
      exact h
end VH.IwahoriHeckeIsoLemmas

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
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.IwahoriHeckeIsoLemmas
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
export _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas (closure_re emb)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : SubquotientData l F} {Q : Tq P}
def em (Rn : UnitaryCohomologyData F P.E' P.q P.N P.m) {R : Finset (Pl F)} (hB : Rn.B = P.B ∪ P.X ∪ R) (x : LocalGlobalTorsion.Gd P.D (P.X ∪ R) × ℕ) :
    {w : Pl F // w ∉ Rn.B ∧ cP (E := F) w ≠ w} × ℕ :=
  (⟨x.1.1, by rw [hB, Finset.union_assoc]; exact x.1.2.1, x.1.2.2⟩, x.2)
theorem lft (hR : RunEx2) (hM : _root_.LocallySymmetricDeRham.MiddleDegreeUnitary3) (hRm : ResMap) (ι : Ql l ≃+* ℂ) (b1 : ModularityOverCMFields.IsAdmissibleCMField F) (b2 : UnitaryTraceFormula.IsLargeCMField F 5)
    (hL : LargeUnramifiedPrimes.Lrg hM.choose l F) (hP : P.Ok) (hQ : Q.Ok) (hb : P.b < 4 * commonResidueDegree F l)
    (hc : 2 * commonResidueDegree F l * P.Js.card + P.b + P.n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F)) (θ : LocalGlobalTorsion.RC F (OE P.E')) (R : Finset (Pl F))
    (hA : LocalGlobalTorsion.Adm Q.pc P.X θ R) : LocalGlobalTorsion.IsLimitOfGL4CuspForms ι Q.pc P.w₀ P.X θ R := by
  obtain ⟨Rn, σ, hRun, hS₀, hsub⟩ := hR l F P.E' P.q P.N P.m P.C.L (P.U θ R) P.b P.n (ok_of_admissible hP hRm hA) hb hc
  have hok := cohomologyData_admissible hP hQ hA hRun
  obtain ⟨J, fj, θ', Pi, hF, hC⟩ := mid hM ι b1 b2 hL hP hQ hok (res_var hP hS₀) hRun hsub
  have hB : Rn.B = P.B ∪ P.X ∪ R := hRun.eqs.2.2.1
  let f : (LocalGlobalTorsion.Gd P.D (P.X ∪ R) × ℕ) ⊕ PolarisedDeformation.DiamondGroupRing P.E P.q P.N → ({w : Pl F // w ∉ Rn.B ∧ cP (E := F) w ≠ w} × ℕ) ⊕ PolarisedDeformation.DiamondGroupRing P.E' P.q P.N :=
    Sum.map (em Rn hB) P.C.g
  refine ⟨J, fj, Pi, fun j => sg P Rn (θ' j), fun j x => θ' j (Rn.relationCoordinates (Sum.inl (em Rn hB x))), fun j => ⟨(hF j).coh.1, (hF j).coh.2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw h0 h1
    refine (hF j).sph w fun hm => hw ?_
    rw [hRun.eqs.1, hRun.eqs.2.1] at hm
    have hm' : w ∈ P.Y ∪ ((R \ P.Y) ∪ P.X ∪ {P.w₀, cP (E := F) P.w₀}) := hm
    have hw' : w ∈ P.Y ∪ P.X ∪ R → w ∈ P.D.Y ∪ P.X ∪ R := id
    apply hw'
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hm' ⊢
    tauto
  · intro o
    obtain ⟨o', ho⟩ := emb hP.le o
    show ((θ' j (Rn.cS (P.C.g (algebraMap _ _ o))) : Ol l) : Ql l) = o
    rw [hP.coefficientSubquotientHypotheses.oo o o' ho, (hF j).alg, ho]
  · intro x
    exact (hF j).sat x.1.1 (em Rn hB x).1.2.1 x.1.2.2 x.2
  · intro w hw
    exact at_y hP hQ hRun (hF j) hw
  · have h := closure_re Q.A _ _ f hC
    have e1 : (xx Q θ Rn ∘ f) = Sum.elim (fun x : LocalGlobalTorsion.Gd P.D (P.X ∪ R) × ℕ => (Q.pc.P4 θ x.1.1).coeff x.2)
        fun z : PolarisedDeformation.DiamondGroupRing P.E P.q P.N => Q.pc.ev (P.D.s z) := by
      funext s
      rcases s with x | z
      · rfl
      · exact (piece_eval_C z).symm
    have e2 : (fun j => (fun i => θ' j (Rn.relationCoordinates i)) ∘ f) = fun j => Sum.elim (fun x => θ' j (Rn.relationCoordinates (Sum.inl (em Rn hB x)))) (sg P Rn (θ' j)) := by
      funext j s
      rcases s with x | z <;> rfl
    rw [e1, e2] at h
    exact h
end VH.IwahoriHeckeIsoLemmas
namespace UnramifiedPieceExistence
open _root_.LocallySymmetricDeRham
open _root_.MiddleDegreeVanishing.VH
open _root_.ArithmeticGroupCohomology hiding BlocksU DegOne PGLLevelDescent SiegelStratumEmbedding₂ FintzenShinPairExists₂ FintzenShinPair PGLCohomologyFinite StablePlaceSetExists ParabolicLocalCoordinates LargePrimeSplits PieceEx PGLCohomologyData ResMap RunEx2
open _root_.MiddleDegreeVanishing.VH.IwahoriHeckeIsoLemmas
open _root_.ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas hiding PieceExistenceData Tq at_y ch4_eq chi_eq d0 d1 e_ne e_reduction_eq_residue_aug e_reduce_g_eq_residue_aug e_reduce_g_algebraMap ell_aux em eta_q good i_C i_X lft loc_inv mid near_hi pair piece_ev_C piece_eta_eq_units_map smul_eq_zero_of_piece_ev_eq_zero piece_ok_of_ok piece_heckeOperator_eq coeff_pair_mem_compatiblePairsSubring ps_fst ps_snd q_one r_one res_C res_X res_cS res_i res_sig res_var residue_var_eq run_hypotheses_of_admissible residue_eta_uniformizer residue_eta_uniformizer_inv residue_eval_algebraMap residual_heckePolynomial sg eigenvalue_mul_eigenvalue_inv_eq_one sig_cS t_eq t_of exists_heckeQuotient_ok finite_module_of_ok₂ exists_finite_faithful_quotient_of_module exists_res_i_eq_residue exists_pow_smul_eq_zero_of_res_eq_zero₂ exists_finite_faithful_quotient uC exists_integral_lift_residue_eq ok_of_admissible u_psi v_nat_one xx φ_act φ_alg φ_res
theorem pieceEx_of (hR : VH.RunEx2) (hM : _root_.LocallySymmetricDeRham.MiddleDegreeUnitary3) (hT : ArithmeticGroupCohomology.LocalHeckeRingExists) (_hS : VH.LargePrimePlacesUnramified) (hRm : VH.ResMap) : VH.PieceEx := by
  refine ⟨hM.choose, ?_⟩
  intro l _ F _ _ ι E E' q N m Y Yu B X c ϖ a u ρb w₀ C J Z' ψ cyc n b Js b1 b2 hL h5 hspl hok haw hfrm hle hfd hm hC hw0 hxs hlev hj0 hj1
    hpv hcv hcu hcl hpu hpx hpl hb hcard hjs hfin hne
  let P : SubquotientData l F := ⟨E, E', q, N, m, Y, Yu, B, X, Js, c, ϖ, a, u, ρb, w₀, C, J, Z', ψ, cyc, n, b⟩
  have hP : P.Ok := ⟨h5, hspl, hok, haw, hfrm, hle, hfd, hm, hC, hw0, hxs, hlev, hj0, hj1, hpv, hcv, hcu, hcl, hpu, hpx, hpl, hjs, hfin, hne⟩
  obtain ⟨Q, hQ⟩ := exists_hecke_quotient_ok hT hP
  exact ⟨Q.pc, piece_ok_of_resMap hP hQ hRm, fun θ R hA => lft hR hM hRm ι b1 b2 hL hP hQ hb hcard θ R hA, fun f hf x hx => smul_eq_zero_of_piece_eval_eq_zero hQ f hf x hx⟩
end UnramifiedPieceExistence

end
end
end MiddleDegreeVanishing
end
end

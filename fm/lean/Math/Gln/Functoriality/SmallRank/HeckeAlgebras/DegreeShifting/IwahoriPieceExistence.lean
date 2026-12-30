import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.IwahoriRestriction
import Gln.Functoriality.SmallRank.ClassFieldTheory.AdmissibleCharacters.Places
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
section gen
variable {K : Type} [Field K] [NumberField K] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {a : ℕ}
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
theorem mem_iso {ρ : Representation A (TameTaylorWilesSystems.Gv v a) M} {U : Subgroup (TameTaylorWilesSystems.Gv v a)} {ψ : TameTaylorWilesSystems.Gv v a → A} {y : M} :
    y ∈ TameTaylorWilesSystems.Iso ρ U ψ ↔ ∀ u ∈ U, ρ u y = ψ u • y := by
  simp [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]
theorem iso_congr {ρ : Representation A (TameTaylorWilesSystems.Gv v a) M} {U : Subgroup (TameTaylorWilesSystems.Gv v a)} {ψ ψ' : TameTaylorWilesSystems.Gv v a → A}
    (h : ∀ g ∈ U, ψ g = ψ' g) {y : M} (hy : y ∈ TameTaylorWilesSystems.Iso ρ U ψ) : y ∈ TameTaylorWilesSystems.Iso ρ U ψ' :=
  mem_iso.2 fun u hu => by rw [← h u hu]; exact mem_iso.1 hy u hu
theorem heckeOperator_congr_character (ρ : Representation A (TameTaylorWilesSystems.Gv v a) M) (U V : Subgroup (TameTaylorWilesSystems.Gv v a)) {ψ ψ' : TameTaylorWilesSystems.Gv v a → A}
    (h : ∀ g ∈ U, ψ g = ψ' g) (g : TameTaylorWilesSystems.Gv v a) : TameTaylorWilesSystems.hkR ρ U V ψ g = TameTaylorWilesSystems.hkR ρ U V ψ' g := by
  unfold TameTaylorWilesSystems.hkR
  refine finsum_congr fun c => ?_
  rw [h _ (c.out : U)⁻¹.2]
theorem diagonalPowerOnSet_first_zero_eq_one (ϖ : (Fv v)ˣ) : TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a 0) = (1 : TameTaylorWilesSystems.Gv v a) := by
  apply Units.ext
  ext i j
  simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, TameTaylorWilesSystems.firstS, Matrix.one_apply, Matrix.diagonal_apply]
theorem heckeOperator_one_apply_of_isotypic (ρ : Representation A (TameTaylorWilesSystems.Gv v a) M) (U : Subgroup (TameTaylorWilesSystems.Gv v a)) (ψ : TameTaylorWilesSystems.Gv v a → A) {y : M}
    (hy : y ∈ TameTaylorWilesSystems.Iso ρ U ψ) : TameTaylorWilesSystems.hkR ρ U U ψ 1 y = y := by
  have hc : TameTaylorWilesSystems.cap U U 1 = ⊤ := by
    ext x
    simp [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf]
  have hs : Subsingleton (U ⧸ TameTaylorWilesSystems.cap U U 1) := by
    rw [hc]
    exact QuotientGroup.subsingleton_quotient_top
  haveI : Unique (U ⧸ TameTaylorWilesSystems.cap U U 1) := Unique.mk' _
  have key : ∀ u : U, ψ (u⁻¹ : U).val • ρ u.val y = y := fun u => by
    have e1 := mem_iso.1 hy (u⁻¹ : U).1 (u⁻¹ : U).2
    rw [← map_smul, ← e1, ← Module.End.mul_apply, ← map_mul]
    simp
  rw [TameTaylorWilesSystems.hkR, finsum_unique, mul_one, LinearMap.smul_apply]
  exact key _
theorem valuation_diag_eq_one_of_mem_iwahori₂ {g : TameTaylorWilesSystems.Gv v a} (hg : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (i : Fin a) : Valued.v (g.val i i) = 1 := by
  rw [← TameTaylorWilesSystems.ParahoricCharacters.blockDet_eq_diag_entry]
  exact TameTaylorWilesSystems.ParahoricHeckeTheory.valued_blockDet_eq_one (by rw [← TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq]; exact hg) _
theorem blockCharacter_eq_prod_diag (χ : Fin a → Fv v → A) (g : TameTaylorWilesSystems.Gv v a) :
    TameTaylorWilesSystems.chB v (fun i : Fin a => i.val) χ g = ∏ i, χ i (g.val i i) := by
  unfold TameTaylorWilesSystems.chB
  exact Finset.prod_congr rfl fun i _ => by rw [TameTaylorWilesSystems.ParahoricCharacters.blockDet_eq_diag_entry]
end gen
theorem closure_re {l : ℕ} [Fact l.Prime] {E : Cf l} (T : CompleteNoetherianLocalAlgebra E) {X₁ X₂ J : Type} (x : X₁ → T.R) (val : J → X₁ → Ol l) (f : X₂ → X₁)
    (h : LocalGlobalTorsion.SatisfiesPointRelations T x val) : LocalGlobalTorsion.SatisfiesPointRelations T (x ∘ f) fun j => val j ∘ f := by
  intro B _ u v hc Q hQ
  have := h B u v hc (rename f Q) (fun j => by rw [eval_rename]; exact hQ j)
  rw [eval₂_rename] at this
  exact this
end ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : PieceExistenceData l F} {Q : Tq P}
variable {θ : LocalGlobalTorsion.RC F (OE P.E')} {R : Finset (Pl F)} {Rn : UnitaryCohomologyData F P.E' P.q P.N P.m}
  {σ : Rn.T →+* P.TT}
  {ι : Ql l ≃+* ℂ} {t : Rn.T →+* Ol l} {Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4)}
def sg (P : PieceExistenceData l F) (Rn : UnitaryCohomologyData F P.E' P.q P.N P.m) (t : Rn.T →+* Ol l) : PolarisedDeformation.DiamondGroupRing P.E P.q P.N →+* Ol l :=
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
theorem ab_aux {t₁ t₂ a b : Ql l} (h1 : t₁ * t₂ = 1) (h2 : a * b = 1) : t₂ * a = (t₁ * b)⁻¹ ∧ t₂ * b = (t₁ * a)⁻¹ := by
  constructor <;> (apply eq_inv_of_mul_eq_one_left; linear_combination (t₂ * t₁) * h2 + h1)
theorem eigenvalue_mul_eigenvalue_inv_eq_one (hP : P.Ok) (hF : Rn.Form ι t Pi) {v : Pl F} (hv : v ∈ P.Y) {x : Fv v} (hx : Valued.v x = 1) :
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
  have e2 := eigenvalue_mul_eigenvalue_inv_eq_one hP hF hc hx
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
end ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : PieceExistenceData l F} {Q : Tq P}
variable {θ : LocalGlobalTorsion.RC F (OE P.E')} {R : Finset (Pl F)} {Rn : UnitaryCohomologyData F P.E' P.q P.N P.m}
  {σ : Rn.T →+* P.TT}
  {ι : Ql l ≃+* ℂ} {t : Rn.T →+* Ol l} {Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4)}
theorem near_gen (c : ℕ) (x y : Ol l) (hy : residue (Ol l) y ≠ 0) :
    ∃ z : Ol l, (z : Ql l) = c * (x : Ql l) / (y : Ql l) ∧ residue (Ol l) z = c * residue (Ol l) x / residue (Ol l) y := by
  obtain ⟨u, rfl⟩ := (residue_ne_zero_iff_isUnit y).1 hy
  refine ⟨c * x * (↑u⁻¹ : Ol l), ?_, ?_⟩
  · have h : (((u : Ol l) : Ql l)) * ((↑u⁻¹ : Ol l) : Ql l) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
    have hc : ((c : Ol l) : Ql l) = c := by simp
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hc, eq_inv_of_mul_eq_one_right h, div_eq_mul_inv]
  · have h : residue (Ol l) (u : Ol l) * residue (Ol l) (↑u⁻¹ : Ol l) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [map_mul, map_mul, map_natCast, eq_inv_of_mul_eq_one_right h, div_eq_mul_inv]
theorem near_of {E' : Cf l} {E : Cf l} {D : LocalGlobalTorsion.PGL2HeckeData F E} (c : LocalGlobalTorsion.Pc D E') {x : Ql l} {a : c.T.R} (x₀ : Ol l) (h1 : (x₀ : Ql l) = x)
    (h2 : LocalLiftingRing.A.rr c.T a = residue (Ol l) x₀) : LocalGlobalTorsion.Near c.T x a := ⟨x₀, h1, rsd_iff_residue_eq.2 h2⟩
theorem exists_integral_lift_residue_eq (hP : P.Ok) (hRun : (P.U θ R).Run Rn σ) (hF : Rn.Form ι t Pi) (o : OE P.E) :
    ∃ x : Ol l, (x : Ql l) = o ∧ residue (Ol l) x = rs P.E o := by
  obtain ⟨o', ho⟩ := emb hP.le o
  refine ⟨t (Rn.cS (algebraMap _ _ o')), by rw [hF.alg, ho], ?_⟩
  rw [hF.red, res_cS hP hRun, AlgHom.commutes]
  exact (residue_congr_of_coe_eq ho).symm
theorem q_one (hP : P.Ok) {v : Pl F} (hv : v ∈ P.Y) : (LocalGlobalTorsion.qw v : kl l) = 1 := by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have h := (CharP.natCast_eq_natCast (kl l) l).2 (hP.dok.q v hv)
  simpa using h
theorem residue_eta_uniformizer (hP : P.Ok) (hQ : Q.Ok) {v : Pl F} (hv : v ∈ P.Y) :
    LocalLiftingRing.A.rr Q.pc.T ((Q.pc.eta θ v ((P.U θ R).ϖ v) : Q.pc.T.Rˣ) : Q.pc.T.R) =
      P.C.e (((P.U θ R).eta v ((P.U θ R).ϖ v) : (P.C.L)ˣ) : P.C.L) := by
  have hvo := (hP.dok.cj.2 v hv).2.2
  have h := congrArg P.C.e (eta_q hP (θ := θ) (R := R) hvo)
  rw [map_mul, map_pow, map_natCast, q_one hP hv, one_pow, one_mul] at h
  have h2 := φ_res hP hQ ((P.eL θ v (P.ϖ v) : (P.C.L)ˣ) : P.C.L)
  have h3 : ((Q.pc.eta θ v (P.ϖ v) : Q.pc.T.Rˣ) : Q.pc.T.R) = Q.φ ((P.eL θ v (P.ϖ v) : (P.C.L)ˣ) : P.C.L) :=
    congrArg Units.val (piece_eta_eq_units_map hQ θ v (P.ϖ v))
  exact (congrArg (LocalLiftingRing.A.rr Q.pc.T) h3).trans (h2.trans h.symm)
theorem residue_eta_uniformizer_inv (hP : P.Ok) (hQ : Q.Ok) {v : Pl F} (hv : v ∈ P.Y) :
    LocalLiftingRing.A.rr Q.pc.T (((Q.pc.eta θ v ((P.U θ R).ϖ v))⁻¹ : Q.pc.T.Rˣ) : Q.pc.T.R) =
      P.C.e ((((P.U θ R).eta v ((P.U θ R).ϖ v))⁻¹ : (P.C.L)ˣ) : P.C.L) := by
  have h1 : LocalLiftingRing.A.rr Q.pc.T (((Q.pc.eta θ v ((P.U θ R).ϖ v))⁻¹ : Q.pc.T.Rˣ) : Q.pc.T.R) *
      LocalLiftingRing.A.rr Q.pc.T ((Q.pc.eta θ v ((P.U θ R).ϖ v) : Q.pc.T.Rˣ) : Q.pc.T.R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h2 : P.C.e ((((P.U θ R).eta v ((P.U θ R).ϖ v))⁻¹ : (P.C.L)ˣ) : P.C.L) *
      P.C.e (((P.U θ R).eta v ((P.U θ R).ϖ v) : (P.C.L)ˣ) : P.C.L) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [residue_eta_uniformizer hP hQ hv] at h1
  rw [eq_inv_of_mul_eq_one_left h1, eq_inv_of_mul_eq_one_left h2]
theorem residue_eval_algebraMap (hP : P.Ok) (hQ : Q.Ok) (o : OE P.E) : LocalLiftingRing.A.rr Q.pc.T (Q.pc.ev (algebraMap _ _ o)) = rs P.E o := by
  obtain ⟨o', ho⟩ := emb hP.le o
  rw [(piece_ok_of_ok hP hQ).alg o o' ho, LocalLiftingRing.A.residueMap_algebraMap₃]
  exact (residue_congr_of_coe_eq ho).symm
theorem uC (x : P.C.L) : (P.U θ R).res (C x) = P.C.e x := res_C x
theorem residue_var_eq (hP : P.Ok) {v : Pl F} (hv : v ∈ P.Yu) : (P.U θ R).res ((P.U θ R).var v) = rs P.E (P.u v) := by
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
  rw [map_mul, uC, residue_var_eq hP hu, map_mul, map_pow, map_natCast, q_one hP hw, one_pow, one_mul]
end ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : PieceExistenceData l F} {Q : Tq P}
variable {θ : LocalGlobalTorsion.RC F (OE P.E')} {R : Finset (Pl F)} {Rn : UnitaryCohomologyData F P.E' P.q P.N P.m}
  {σ : Rn.T →+* P.TT}
  {ι : Ql l ≃+* ℂ} {t : Rn.T →+* Ol l} {Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4)}
def kp (w : Pl F) : Fv w ≃+* Fv (cP (E := F) w) :=
  RingEquiv.ofRingHom (UnitaryLift.cL (E := F) rfl) (UnitaryLift.cL (E := F) (AutomorphyLiftingStatement.cPl_cPl w))
    (RingHom.ext fun x => DefiniteUnitaryGroup.localConj_localConj₂ _ (AutomorphyLiftingStatement.cPl_cPl w) rfl x) (RingHom.ext fun x => DefiniteUnitaryGroup.localConj_localConj₂ _ rfl (AutomorphyLiftingStatement.cPl_cPl w) x)
theorem valuation_kp (w : Pl F) (z : Fv w) : Valued.v (kp w z) = Valued.v z := DefiniteUnitaryGroup.valuation_localConj (UnitaryLift.cA F) rfl z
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
    rw [hF.red, e3, map_mul, uC, residue_var_eq hP hc, map_mul, map_mul, map_pow, map_pow, map_natCast, hq, one_pow, one_mul, ← hA, ← hB]
  have r4 : residue (Ol l) (t (seqAt (D := Rn.D) X w 4)) = A ^ 2 * Bc ^ 2 := by
    rw [hF.red, e4, uC, map_mul, map_pow, map_pow, ← hA, ← hB]
  rw [← hA] at r1
  have n1 : residue (Ol l) (t (seqAt (D := Rn.D) X w 1)) ≠ 0 := by rw [r1]; exact mul_ne_zero hA0 ru
  have n2 : residue (Ol l) (t (seqAt (D := Rn.D) X w 2)) ≠ 0 := by rw [r2]; exact pow_ne_zero _ hA0
  have n3 : residue (Ol l) (t (seqAt (D := Rn.D) X w 3)) ≠ 0 := by
    rw [r3]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hA0) hB0) rc
  have ea : LocalLiftingRing.A.rr Q.pc.T ((Q.pc.eta θ w (P.ϖ w) : Q.pc.T.Rˣ) : Q.pc.T.R) = A :=
    (residue_eta_uniformizer (Q := Q) (θ := θ) (R := R) hP hQ hw).trans hA.symm
  have eb : LocalLiftingRing.A.rr Q.pc.T (((Q.pc.eta θ (cP (E := F) w) (P.ϖ (cP (E := F) w)))⁻¹ : Q.pc.T.Rˣ) : Q.pc.T.R) = Bc :=
    (residue_eta_uniformizer_inv (Q := Q) (θ := θ) (R := R) hP hQ hcY).trans hB.symm
  obtain ⟨uw, uw1, uw2⟩ := exists_integral_lift_residue_eq hP hRun hF (P.u w)
  obtain ⟨uc, uc1, uc2⟩ := exists_integral_lift_residue_eq hP hRun hF (P.u (cP (E := F) w))
  rw [hU 1 one_ne_zero, hU 2 two_ne_zero, hU 3 (by norm_num), hU 4 (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨z, z1, z2⟩ := near_gen (LocalGlobalTorsion.qw w) (t (seqAt (D := Rn.D) X w 2)) (t (seqAt (D := Rn.D) X w 1)) n1
    refine near_of Q.pc (z * uw) (by rw [MulMemClass.coe_mul, uw1, z1]) ?_
    rw [map_mul, ea, map_natCast, hq, map_mul, z2, uw2, r1, r2, hq]
    field_simp
  · obtain ⟨z, z1, z2⟩ := near_gen (LocalGlobalTorsion.qw w ^ 2) (t (seqAt (D := Rn.D) X w 3)) (t (seqAt (D := Rn.D) X w 2)) n2
    refine near_of Q.pc z (by rw [z1, Nat.cast_pow]) ?_
    rw [map_mul, map_mul, eb, map_pow, map_natCast, hq, residue_eval_algebraMap hP hQ, z2, r3, r2, Nat.cast_pow, hq]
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
        P.C.e (((P.U θ R).eta w ((P.U θ R).ϖ w) : (P.C.L)ˣ) : P.C.L) := residue_eta_uniformizer hP hQ hw
    rw [r_one hP hRun hF hw hu']
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) ea (residue_eval_algebraMap hP hQ (P.u w)))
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
end ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {P : PieceExistenceData l F} {Q : Tq P}
def em (Rn : UnitaryCohomologyData F P.E' P.q P.N P.m) {R : Finset (Pl F)} (hB : Rn.B = P.B ∪ P.X ∪ R) (x : LocalGlobalTorsion.Gd P.D (P.X ∪ R) × ℕ) :
    {w : Pl F // w ∉ Rn.B ∧ cP (E := F) w ≠ w} × ℕ :=
  (⟨x.1.1, by rw [hB, Finset.union_assoc]; exact x.1.2.1, x.1.2.2⟩, x.2)
theorem lft (hR : RunEx2) (hM : SiegelMiddleDegreeResidue) (hS : LargePrimeSplits) (hRm : ResMap) (ι : Ql l ≃+* ℂ) (b1 : ModularityOverCMFields.IsAdmissibleCMField F) (b2 : UnitaryTraceFormula.IsLargeCMField F 5)
    (hL : PolarisedDeformation.Lrg hM.choose l F) (hP : P.Ok) (hQ : Q.Ok) (hb : P.b ≤ 3)
    (hc : 2 * P.Js.card + P.b + P.n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F)) (θ : LocalGlobalTorsion.RC F (OE P.E')) (R : Finset (Pl F))
    (hA : LocalGlobalTorsion.Adm Q.pc P.X θ R) : LocalGlobalTorsion.IsLimitOfGL4CuspForms ι Q.pc P.w₀ P.X θ R := by
  obtain ⟨Rn, σ, hRun, hS₀, hsub⟩ := hR l F P.E' P.q P.N P.m P.C.L (P.U θ R) P.b P.n (ok_of_admissible hP hRm hA) hb hc
  have hok := run_hypotheses_of_admissible hP hQ hS hA hRun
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
    rw [hP.coefficientPieceHypotheses.oo o o' ho, (hF j).alg, ho]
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
      · exact (piece_ev_C z).symm
    have e2 : (fun j => (fun i => θ' j (Rn.relationCoordinates i)) ∘ f) = fun j => Sum.elim (fun x => θ' j (Rn.relationCoordinates (Sum.inl (em Rn hB x)))) (sg P Rn (θ' j)) := by
      funext j s
      rcases s with x | z <;> rfl
    rw [e1, e2] at h
    exact h
end ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
namespace LocallySymmetricDeRham
open ArithmeticGroupCohomology ArithmeticGroupCohomology.IwahoriHeckeIsoLemmas
theorem pieceEx_of (hR : ArithmeticGroupCohomology.RunEx2) (hM : ArithmeticGroupCohomology.SiegelMiddleDegreeResidue) (hT : ArithmeticGroupCohomology.LocalHeckeRingExists) (hS : ArithmeticGroupCohomology.LargePrimeSplits) (hRm : ArithmeticGroupCohomology.ResMap) : ArithmeticGroupCohomology.PieceEx := by
  refine ⟨hM.choose, ?_⟩
  intro l _ F _ _ ι E E' q N m Y Yu B X c ϖ a u ρb w₀ C J Z' ψ cyc n b Js b1 b2 hL h5 hspl hok haw hle hfd hm hC hw0 hxs hlev hj0 hj1
    hpv hcv hcu hcl hpu hpx hpl hb hcard hjs hfin hne
  let P : PieceExistenceData l F := ⟨E, E', q, N, m, Y, Yu, B, X, Js, c, ϖ, a, u, ρb, w₀, C, J, Z', ψ, cyc, n, b⟩
  have hP : P.Ok := ⟨h5, hspl, hok, haw, hle, hfd, hm, hC, hw0, hxs, hlev, hj0, hj1, hpv, hcu, hcl, hpu, hpx, hpl, hjs, hfin, hne⟩
  obtain ⟨Q, hQ⟩ := exists_heckeQuotient_ok hT hP
  exact ⟨Q.pc, piece_ok_of_ok hP hQ, fun θ R hA => lft hR hM hS hRm ι b1 b2 hL hP hQ hb hcard θ R hA, fun f hf x hx => smul_eq_zero_of_piece_ev_eq_zero hQ f hf x hx⟩
end LocallySymmetricDeRham
end
end

import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.IdealsProductZero
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace UnipotentInvariantForms
open GLTwoDatum
theorem exp_sq {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (T : A) (h : T * T = 0) :
    NormedSpace.exp T = 1 + T := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  beta_reduce
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    have : 2 ≤ n := Nat.succ_le_of_lt (by simpa using hn)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le this
    rw [pow_add, sq, h]
    simp
section mat
variable {R : Type} [CommRing R]
theorem mul_un_comm_of_mem_ZN {g : GL (Fin 2) R} (hg : g ∈ CentralUnipotentSubgroup R) (x : R) : g * un x = un x * g := by
  obtain ⟨h1, h2⟩ := hg
  refine Units.ext ?_
  ext p q
  fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two, upperUnipotent_val₆, h1, h2, mul_comm, add_comm]
theorem diagonal_mul_unipotent₂ (t : Rˣ) (x : R) : dgU R t * un x = un (t.val * x) * dgU R t := by
  refine Units.ext ?_
  ext p q
  fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two, upperUnipotent_val₆, dgU, dgM]
theorem unipotent_mem (a : R) : un a ∈ UnitriangularSubgroup₂ R := ⟨by simp [upperUnipotent_val₆], by simp [upperUnipotent_val₆], by simp [upperUnipotent_val₆]⟩
theorem eq_unipotent_of_mem {g : GL (Fin 2) R} (hg : g ∈ UnitriangularSubgroup₂ R) : g = un (g.val 0 1) := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine Units.ext ?_
  ext p q
  fin_cases p <;> fin_cases q <;> simp [upperUnipotent_val₆, h1, h2, h3]
end mat
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
def ra : GL (Fin 2) E →* ArchimedeanTimesFiniteGL2 E := (UnitaryTraceFormula.eH E 1).toMulEquiv.toMonoidHom.comp (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin 2))
def tw : ArchimedeanTimesFiniteGL2 E := UnitaryTraceFormula.eH E 1 (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)))
theorem ra_eq_prod_mk (b : GL (Fin 2) E) : ra b = (fun i => (A0 E 1).gl i b, rat b) := UnitaryTraceFormula.adelicEquiv_rational b
theorem ra_fst_val_eq_map (b : GL (Fin 2) E) (i : AutomorphicRepresentationsGL.CP E) : ((ra b).1 i).val = b.val.map (AutomorphicRepresentationsGL.coE i) := by
  rw [ra_eq_prod_mk]; rfl
theorem ra_snd_eq_rat (b : GL (Fin 2) E) : (ra b).2 = rat b := by rw [ra_eq_prod_mk]
theorem ra_un_fst_eq_un (x : E) (i : AutomorphicRepresentationsGL.CP E) : (ra (un x)).1 i = un (AutomorphicRepresentationsGL.coE i x) := Units.ext (by
  rw [ra_fst_val_eq_map]
  ext p q
  fin_cases p <;> fin_cases q <;> simp [upperUnipotent_val₆])
theorem finiteComponent_rational_val (b : GL (Fin 2) E) : (e0 E (1 + 1) (ra b).2).val = b.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  rw [ra_snd_eq_rat]; exact UnitaryTraceFormula.MatrixAlgebraLatticeDatum.e0_rat b
theorem finiteComponent_rational_unipotent (x : E) : e0 E (1 + 1) (ra (un x)).2 = un (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x) := Units.ext (by
  rw [finiteComponent_rational_val]
  ext p q
  fin_cases p <;> fin_cases q <;> simp [upperUnipotent_val₆])
theorem tw_comm (x : ArchimedeanTimesFiniteGL2 E) : tw * x = x * tw := by
  obtain ⟨y, rfl⟩ := (UnitaryTraceFormula.eH E 1).surjective x
  rw [tw, ← map_mul, ← map_mul, AutomorphicRepresentationsGL.adelicScalar_comm]
theorem tw_fst (k : ℤ) (i : AutomorphicRepresentationsGL.CP E) : ((tw ^ k : ArchimedeanTimesFiniteGL2 E).1 i) =
    Matrix.GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k := by
  rw [tw, ← map_zpow]
  exact UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_scalar_two_zpow (A0 E 1) 1 k i
theorem tw_snd (k : ℤ) : (tw ^ k : ArchimedeanTimesFiniteGL2 E).2 = 1 := by
  have : (tw : ArchimedeanTimesFiniteGL2 E).2 = 1 := by
    show (e0 E (1 + 1)).symm (Matrix.GeneralLinearGroup.scalar _ 1) = 1
    simp
  show MonoidHom.snd _ _ (tw ^ k : ArchimedeanTimesFiniteGL2 E) = 1
  rw [map_zpow]
  show (tw : ArchimedeanTimesFiniteGL2 E).2 ^ k = 1
  rw [this, one_zpow]
def tk (k : ℤ) : ℂˣ := Units.mk0 (2 : ℂ) two_ne_zero ^ k
theorem ent (b : GL (Fin 2) E) (k : ℤ) (i : AutomorphicRepresentationsGL.CP E) (p q : Fin 2) :
    ((ra b * tw ^ k).1 i).val p q = AutomorphicRepresentationsGL.coE i (b.val p q) * (tk k).val := by
  show ((ra b).1 i * (tw ^ k : ArchimedeanTimesFiniteGL2 E).1 i).val p q = _
  rw [Units.val_mul, ra_fst_val_eq_map, tw_fst, ← map_zpow, Matrix.GeneralLinearGroup.coe_scalar]
  simp [tk, Matrix.scalar_apply, Matrix.mul_diagonal]
variable [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem mem_lat (u : GLTwoHarmonicDatum E) {x : ArchimedeanTimesFiniteGL2 E} : x ∈ u.Γ ↔ ∃ (b : GL (Fin 2) E) (k : ℤ), x = ra b * tw ^ k := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨p, rfl⟩ := SimpleTraceFormula.Soft.mem_Gam.1 hg
    exact ⟨p.1, p.2, by
      show UnitaryTraceFormula.eH E 1 _ = _
      rw [map_mul, map_zpow]
      rfl⟩
  · rintro ⟨b, k, rfl⟩
    refine ⟨_, SimpleTraceFormula.Soft.mem_Gam.2 ⟨(b, k), rfl⟩, ?_⟩
    show UnitaryTraceFormula.eH E 1 _ = _
    rw [map_mul, map_zpow]
    rfl
def i0 : AutomorphicRepresentationsGL.CP E := ⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩
theorem rational_mul_zpow_mem_centerUnipotent (u : GLTwoHarmonicDatum E) {b : GL (Fin 2) E} (hb : b ∈ CentralUnipotentSubgroup E) (k : ℤ) : ra b * tw ^ k ∈ RationalCentralUnipotent u := by
  refine ⟨(mem_lat u).2 ⟨b, k, rfl⟩, fun i _ => ?_⟩
  refine ⟨?_, ?_⟩
  · exact (ent b k i 1 0).trans (by rw [hb.1]; simp)
  · exact (ent b k i 0 0).trans (by rw [hb.2]; exact (ent b k i 1 1).symm)
theorem exists_rational_mul_zpow_of_mem_centerUnipotent (u : GLTwoHarmonicDatum E) {γ : ArchimedeanTimesFiniteGL2 E} (h : γ ∈ RationalCentralUnipotent u) : ∃ b ∈ CentralUnipotentSubgroup E, ∃ k : ℤ, γ = ra b * tw ^ k := by
  obtain ⟨b, k, rfl⟩ := (mem_lat u).1 h.1
  obtain ⟨z1, z2⟩ := h.2 i0 trivial
  have z3 := (ent b k i0 1 0).symm.trans z1
  have z4 := ((ent b k i0 0 0).symm.trans z2).trans (ent b k i0 1 1)
  refine ⟨b, ⟨?_, ?_⟩, k, rfl⟩
  · simpa using z3
  · exact (AutomorphicRepresentationsGL.coE i0).injective (mul_right_cancel₀ (tk k).ne_zero z4)
theorem rational_mul_zpow_mem_borel (u : GLTwoHarmonicDatum E) {C : Cusps u.S u.Γ (KfTwo E) 1} (hC : u.IsCuspGL2 C) {b : GL (Fin 2) E} (hb : b.val 1 0 = 0) (k : ℤ) :
    ra b * tw ^ k ∈ RationalBorelSubgroup₂ u C :=
  ⟨(mem_lat u).2 ⟨b, k, rfl⟩, (hC.par _).2 fun i => (ent b k i 1 0).trans (by rw [hb]; simp)⟩
theorem exists_rational_mul_zpow_of_mem_borel (u : GLTwoHarmonicDatum E) {C : Cusps u.S u.Γ (KfTwo E) 1} (hC : u.IsCuspGL2 C) {γ : ArchimedeanTimesFiniteGL2 E} (h : γ ∈ RationalBorelSubgroup₂ u C) :
    ∃ (b : GL (Fin 2) E) (k : ℤ), b.val 1 0 = 0 ∧ γ = ra b * tw ^ k := by
  obtain ⟨b, k, rfl⟩ := (mem_lat u).1 h.1
  have z1 := (ent b k i0 1 0).symm.trans ((hC.par _).1 h.2 i0)
  exact ⟨b, k, by simpa using z1, rfl⟩
theorem torus_eq_rational_diagonal (t : Eˣ) : sg t = ra (dgU E t) := by
  refine Prod.ext (funext fun (i : AutomorphicRepresentationsGL.CP E) => Units.ext ?_) ?_
  · refine Eq.trans ?_ (ra_fst_val_eq_map _ i).symm
    show (dgU ℂ _).val = _
    have e : ((AutomorphicRepresentationsGL.principalIdele₂ E t).1.2 i).val = AutomorphicRepresentationsGL.coE i t.val := rfl
    refine Matrix.ext fun p q => ?_
    fin_cases p <;> fin_cases q <;> simp [dgU, dgM, e]
  · show (e0 E (1 + 1)).symm _ = _
    rw [ContinuousMulEquiv.symm_apply_eq]
    refine Units.ext ?_
    rw [finiteComponent_rational_val]
    have e : ((AutomorphicRepresentationsGL.principalIdele₂ E t).2).val = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) t.val := rfl
    refine Matrix.ext fun p q => ?_
    fin_cases p <;> fin_cases q <;> simp [dgU, dgM, e]
def UnipotentLieElement (u : GLTwoHarmonicDatum E) (z : AutomorphicRepresentationsGL.CP E → ℂ) : u.S.g := ⟨fun i => !![0, z i; 0, 0], by rw [u.top]; trivial⟩
theorem Yz_val (u : GLTwoHarmonicDatum E) (z : AutomorphicRepresentationsGL.CP E → ℂ) (i : AutomorphicRepresentationsGL.CP E) : (UnipotentLieElement u z).1 i = !![0, z i; 0, 0] := rfl
theorem Yz_mem (u : GLTwoHarmonicDatum E) (z : AutomorphicRepresentationsGL.CP E → ℂ) : (UnipotentLieElement u z).1 ∈ nLie E := fun i => by simp [Yz_val]
theorem Yz_of (u : GLTwoHarmonicDatum E) {Z : u.S.g} (h : Z.1 ∈ nLie E) : Z = UnipotentLieElement u fun i => Z.1 i 0 1 := by
  refine Subtype.ext (funext fun i => ?_)
  ext p q
  obtain ⟨h1, h2, h3⟩ := h i
  fin_cases p <;> fin_cases q <;> simp [Yz_val, h1, h2, h3]
theorem Yz_add (u : GLTwoHarmonicDatum E) (z z' : AutomorphicRepresentationsGL.CP E → ℂ) : UnipotentLieElement u (z + z') = UnipotentLieElement u z + UnipotentLieElement u z' := by
  refine Subtype.ext (funext fun i => ?_)
  ext p q
  fin_cases p <;> fin_cases q <;> simp [Yz_val]
theorem Yz_smul (u : GLTwoHarmonicDatum E) (t : ℝ) (z : AutomorphicRepresentationsGL.CP E → ℂ) : UnipotentLieElement u (t • z) = t • UnipotentLieElement u z := by
  refine Subtype.ext (funext fun i => ?_)
  ext p q
  fin_cases p <;> fin_cases q <;> simp [Yz_val]
theorem r_ex (u : GLTwoHarmonicDatum E) (z : AutomorphicRepresentationsGL.CP E → ℂ) (s : ℝ) : u.S.r (u.S.ex (UnipotentLieElement u z) s) = 1 + s • (UnipotentLieElement u z).1 := by
  rw [u.S.r_ex]
  refine exp_sq _ (funext fun i => ?_)
  ext p q
  fin_cases p <;> fin_cases q <;> simp [Yz_val, Matrix.mul_apply, Fin.sum_univ_two]
theorem exp_unipotentLieElement (u : GLTwoHarmonicDatum E) (z : AutomorphicRepresentationsGL.CP E → ℂ) (s : ℝ) (i : AutomorphicRepresentationsGL.CP E) : u.S.ex (UnipotentLieElement u z) s i = un ((s : ℂ) * z i) := Units.ext (by
  rw [← u.r, r_ex]
  ext p q
  fin_cases p <;> fin_cases q <;> simp [Yz_val, upperUnipotent_val₆])
end UnipotentInvariantForms
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace UnipotentInvariantForms
open GLTwoDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem centerUnipotent_le_borel (u : GLTwoHarmonicDatum E) {C : Cusps u.S u.Γ (KfTwo E) 1} (hC : u.IsCuspGL2 C) : RationalCentralUnipotent u ≤ RationalBorelSubgroup₂ u C := fun γ h =>
  ⟨h.1, (hC.par _).2 fun i => (h.2 i trivial).1⟩
theorem auxElement_mem (u : GLTwoHarmonicDatum E) {C : Cusps u.S u.Γ (KfTwo E) 1} (hC : u.IsCuspGL2 C) (t : Eˣ) : GLTwoDatum.sg t ∈ RationalBorelSubgroup₂ u C := by
  have := rational_mul_zpow_mem_borel u hC (b := dgU E t) (by simp [dgU, dgM]) 0
  rwa [zpow_zero, mul_one, ← torus_eq_rational_diagonal] at this
theorem diagonal_mul_mul_inv_mem_centerUnipotent (t q : Eˣ) {b : GL (Fin 2) E} (hb : b.val 1 0 = 0) (hq : q.val * b.val 1 1 = b.val 0 0) :
    dgU E t * b * (dgU E (t * q))⁻¹ ∈ CentralUnipotentSubgroup E := by
  have e : (dgU E (t * q))⁻¹ = dgU E (t * q)⁻¹ := (map_inv _ _).symm
  rw [e]
  have ht : t.val ≠ 0 := t.ne_zero
  have hq0 : q.val ≠ 0 := q.ne_zero
  refine ⟨?_, ?_⟩
  · simp [dgU, dgM, Matrix.mul_apply, Fin.sum_univ_two, hb]
  · simp [dgU, dgM, Matrix.mul_apply, Fin.sum_univ_two, hb, ← hq]
    field_simp
theorem perm (u : GLTwoHarmonicDatum E) {C : Cusps u.S u.Γ (KfTwo E) 1} (hC : u.IsCuspGL2 C) {γ : ArchimedeanTimesFiniteGL2 E} (h : γ ∈ RationalBorelSubgroup₂ u C) :
    ∃ π : Eˣ ≃ Eˣ, ∀ t, GLTwoDatum.sg t * γ * (GLTwoDatum.sg (π t))⁻¹ ∈ RationalCentralUnipotent u := by
  obtain ⟨b, k, hb, rfl⟩ := exists_rational_mul_zpow_of_mem_borel u hC h
  have hd : b.val.det = b.val 0 0 * b.val 1 1 := by rw [Matrix.det_fin_two, hb]; ring
  have h0 : b.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero
  have ha : b.val 0 0 ≠ 0 := fun e => h0 (by rw [hd, e, zero_mul])
  have hd' : b.val 1 1 ≠ 0 := fun e => h0 (by rw [hd, e, mul_zero])
  let q : Eˣ := Units.mk0 (b.val 0 0 / b.val 1 1) (div_ne_zero ha hd')
  refine ⟨Equiv.mulRight q, fun t => ?_⟩
  have hz := rational_mul_zpow_mem_centerUnipotent u (diagonal_mul_mul_inv_mem_centerUnipotent t q hb (by simp [q, hd'])) k
  have e : GLTwoDatum.sg t * (ra b * tw ^ k) * (GLTwoDatum.sg (t * q))⁻¹ = ra (dgU E t * b * (dgU E (t * q))⁻¹) * tw ^ k := by
    have c : tw ^ k * (ra (dgU E (t * q)))⁻¹ = (ra (dgU E (t * q)))⁻¹ * tw ^ k :=
      ((Commute.zpow_left (show Commute tw (ra (dgU E (t * q)))⁻¹ from tw_comm _) k)).eq
    rw [torus_eq_rational_diagonal, torus_eq_rational_diagonal, map_mul ra (dgU E t * b), map_mul ra (dgU E t) b, map_inv ra]
    simp only [mul_assoc]
    rw [c]
  exact e ▸ hz
theorem torus_normalizes_nLie (u : GLTwoHarmonicDatum E) (t : Eˣ) (Z : u.S.g) (hZ : Z.1 ∈ nLie E) : ∃ Z' : u.S.g, Z'.1 ∈ nLie E ∧
    u.S.r (GLTwoDatum.sg t).1 * Z.1 = Z'.1 * u.S.r (GLTwoDatum.sg t).1 ∧ ∀ s, (GLTwoDatum.sg t).1 * u.S.ex Z s = u.S.ex Z' s * (GLTwoDatum.sg t).1 := by
  obtain ⟨z, rfl⟩ : ∃ z, Z = UnipotentLieElement u z := ⟨_, Yz_of u hZ⟩
  have hs : ∀ i : AutomorphicRepresentationsGL.CP E, (GLTwoDatum.sg t).1 i = dgU ℂ ((AutomorphicRepresentationsGL.principalIdele₂ E t).1.2 i) := fun i => rfl
  refine ⟨UnipotentLieElement u fun i => ((AutomorphicRepresentationsGL.principalIdele₂ E t).1.2 i).val * z i, Yz_mem u _, funext fun (i : AutomorphicRepresentationsGL.CP E) => ?_, fun s => funext fun (i : AutomorphicRepresentationsGL.CP E) => ?_⟩
  · show u.S.r _ i * (UnipotentLieElement u z).1 i = (UnipotentLieElement u _).1 i * u.S.r _ i
    rw [u.r, hs, Yz_val, Yz_val]
    refine Matrix.ext fun p q => ?_
    fin_cases p <;> fin_cases q <;> simp [dgU, dgM, Matrix.mul_apply, Fin.sum_univ_two]
  · show (GLTwoDatum.sg t).1 i * u.S.ex (UnipotentLieElement u z) s i = u.S.ex (UnipotentLieElement u _) s i * (GLTwoDatum.sg t).1 i
    rw [exp_unipotentLieElement, exp_unipotentLieElement, hs, diagonal_mul_unipotent₂]
    congr 2
    ring
theorem sec (u : GLTwoHarmonicDatum E) {C : Cusps u.S u.Γ (KfTwo E) 1} (hC : u.IsCuspGL2 C) : Sec u.S (RationalBorelSubgroup₂ u C) (RationalCentralUnipotent u) (nLie E) (GLTwoDatum.sg (E := E)) where
  le := centerUnipotent_le_borel u hC
  mem t := auxElement_mem u hC t
  perm γ h := perm u hC h
  ad t Z h := torus_normalizes_nLie u t Z h
theorem exp_mem_unipotent_of_mem_nLie (u : GLTwoHarmonicDatum E) (Z : u.S.g) (hZ : Z.1 ∈ nLie E) (s : ℝ) : (u.S.ex Z s, (1 : GLTwoFiniteAdelic E)) ∈ AdelicUnipotentSubgroup E := by
  obtain ⟨z, rfl⟩ : ∃ z, Z = UnipotentLieElement u z := ⟨_, Yz_of u hZ⟩
  refine ⟨fun (i : AutomorphicRepresentationsGL.CP E) _ => ?_, Subgroup.one_mem _⟩
  show u.S.ex (UnipotentLieElement u z) s i ∈ UnitriangularSubgroup₂ ℂ
  rw [exp_unipotentLieElement]
  exact unipotent_mem _
theorem comm_n (u : GLTwoHarmonicDatum E) (Z Z' : u.S.g) (hZ : Z.1 ∈ nLie E) (hZ' : Z'.1 ∈ nLie E) :
    Z.1 * Z'.1 = Z'.1 * Z.1 ∧ ∀ s, u.S.r (u.S.ex Z s) * Z'.1 = Z'.1 * u.S.r (u.S.ex Z s) ∧
    u.S.ex (Z + Z') s = u.S.ex Z s * u.S.ex Z' s ∧ ∀ t, u.S.ex Z s * u.S.ex Z' t = u.S.ex Z' t * u.S.ex Z s ∧ u.S.ex (t • Z) s = u.S.ex Z (t * s) := by
  obtain ⟨z, rfl⟩ : ∃ z, Z = UnipotentLieElement u z := ⟨_, Yz_of u hZ⟩
  obtain ⟨z', rfl⟩ : ∃ z, Z' = UnipotentLieElement u z := ⟨_, Yz_of u hZ'⟩
  refine ⟨funext fun (i : AutomorphicRepresentationsGL.CP E) => ?_, fun s => ⟨?_, ?_, fun t => ⟨?_, ?_⟩⟩⟩
  · show (UnipotentLieElement u z).1 i * (UnipotentLieElement u z').1 i = (UnipotentLieElement u z').1 i * (UnipotentLieElement u z).1 i
    rw [Yz_val, Yz_val]
    refine Matrix.ext fun p q => ?_
    fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine funext fun (i : AutomorphicRepresentationsGL.CP E) => ?_
    show u.S.r _ i * (UnipotentLieElement u z').1 i = (UnipotentLieElement u z').1 i * u.S.r _ i
    rw [u.r, exp_unipotentLieElement, Yz_val, upperUnipotent_val₆]
    refine Matrix.ext fun p q => ?_
    fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine funext fun (i : AutomorphicRepresentationsGL.CP E) => ?_
    show u.S.ex _ s i = u.S.ex _ s i * u.S.ex _ s i
    rw [← Yz_add, exp_unipotentLieElement, exp_unipotentLieElement, exp_unipotentLieElement, ← upperUnipotent_add₂, Pi.add_apply, mul_add]
  · refine funext fun (i : AutomorphicRepresentationsGL.CP E) => ?_
    show u.S.ex _ s i * u.S.ex _ t i = u.S.ex _ t i * u.S.ex _ s i
    rw [exp_unipotentLieElement, exp_unipotentLieElement, ← upperUnipotent_add₂, ← upperUnipotent_add₂]
    exact congrArg un (add_comm _ _)
  · refine funext fun (i : AutomorphicRepresentationsGL.CP E) => ?_
    show u.S.ex _ s i = u.S.ex _ (t * s) i
    rw [← Yz_smul, exp_unipotentLieElement, exp_unipotentLieElement]
    congr 1
    simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]
    ring
theorem cen_n (u : GLTwoHarmonicDatum E) {γ : ArchimedeanTimesFiniteGL2 E} (h : γ ∈ RationalCentralUnipotent u) (Z : u.S.g) (hZ : Z.1 ∈ nLie E) :
    u.S.r γ.1 * Z.1 = Z.1 * u.S.r γ.1 ∧ ∀ s, γ.1 * u.S.ex Z s = u.S.ex Z s * γ.1 := by
  obtain ⟨z, rfl⟩ : ∃ z, Z = UnipotentLieElement u z := ⟨_, Yz_of u hZ⟩
  refine ⟨funext fun (i : AutomorphicRepresentationsGL.CP E) => ?_, fun s => funext fun (i : AutomorphicRepresentationsGL.CP E) => ?_⟩
  · show u.S.r _ i * (UnipotentLieElement u z).1 i = (UnipotentLieElement u z).1 i * u.S.r _ i
    obtain ⟨h1, h2⟩ := h.2 i trivial
    replace h1 : (γ.1 i).val 1 0 = 0 := h1
    replace h2 : (γ.1 i).val 0 0 = (γ.1 i).val 1 1 := h2
    rw [u.r, Yz_val]
    refine Matrix.ext fun p q => ?_
    fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, mul_comm]
  · show γ.1 i * u.S.ex _ s i = u.S.ex _ s i * γ.1 i
    rw [exp_unipotentLieElement]
    exact mul_un_comm_of_mem_ZN (h.2 i trivial) _
end UnipotentInvariantForms
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace UnipotentInvariantForms
open GLTwoDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
abbrev rk (E : CharactersWithLocalConditions.Fld) [NumberField E] : ℕ := Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E))
def wb (j : Fin (rk E)) : 𝓞 E := RingOfIntegers.basis E ((Fintype.equivFin _).symm j)
theorem span_lat (z : AutomorphicRepresentationsGL.CP E → ℂ) : ∃ a : Fin (rk E) → ℝ, z = ∑ j, a j • fun i : AutomorphicRepresentationsGL.CP E => AutomorphicRepresentationsGL.coE i (wb j : E) := by
  let B := mixedEmbedding.latticeBasis E
  let x : mixedEmbedding.mixedSpace E := (0, z)
  refine ⟨fun j => B.repr x ((Fintype.equivFin _).symm j), ?_⟩
  have h := congrArg Prod.snd (B.sum_repr x)
  rw [Prod.snd_sum] at h
  rw [← Equiv.sum_comp (Fintype.equivFin _).symm] at h
  refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Prod.smul_snd]
  congr 1
  funext i
  simp only [B, mixedEmbedding.latticeBasis_apply, mixedEmbedding.mixedEmbedding_apply_isComplex, integralBasis_apply]
  rfl
variable [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
def rn (x : E) : GLTwoFiniteAdelic E := (ra (un x)).2
theorem rn_add (x x' : E) : rn (x + x') = rn x * rn x' := by
  simp only [rn, upperUnipotent_add₂, map_mul, Prod.snd_mul]
theorem rn_eq (x : E) : rn x = (e0 E (1 + 1)).symm (un (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)) := by
  rw [ContinuousMulEquiv.eq_symm_apply]
  exact finiteComponent_rational_unipotent x
def cj (y : GLTwoFiniteAdelic E) : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* GLTwoFiniteAdelic E :=
  (MulAut.conj y⁻¹).toMonoidHom.comp (e0 E (1 + 1)).symm.toMulEquiv.toMonoidHom
theorem conjHom_apply₅ (y : GLTwoFiniteAdelic E) (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : cj y g = y⁻¹ * (e0 E (1 + 1)).symm g * y := by
  show y⁻¹ * (e0 E (1 + 1)).symm g * (y⁻¹)⁻¹ = _
  rw [inv_inv]
theorem continuous_conjHom₂ (y : GLTwoFiniteAdelic E) : Continuous (cj y) := by
  have : (cj y : _ → _) = fun g => y⁻¹ * (e0 E (1 + 1)).symm g * y := funext (conjHom_apply₅ y)
  rw [this]
  exact (continuous_const.mul (e0 E (1 + 1)).symm.continuous).mul continuous_const
theorem isOpen_comap_conjHom {K : Subgroup (GLTwoFiniteAdelic E)} (hK : IsOpen (K : Set (GLTwoFiniteAdelic E))) (y : GLTwoFiniteAdelic E) :
    IsOpen (K.comap (cj y) : Set (GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := hK.preimage (continuous_conjHom₂ y)
def UnipotentPeriods (K : Subgroup (GLTwoFiniteAdelic E)) (y : GLTwoFiniteAdelic E) : Set ℕ :=
  {m | 0 < m ∧ ∀ j : Fin (rk E), y⁻¹ * rn (m • (wb j : E)) * y ∈ K}
theorem Pd_nonempty_of_isOpen {K : Subgroup (GLTwoFiniteAdelic E)} (hK : IsOpen (K : Set (GLTwoFiniteAdelic E))) (y : GLTwoFiniteAdelic E) : (UnipotentPeriods K y).Nonempty := by
  have h := fun j : Fin (rk E) => mult (isOpen_comap_conjHom hK y) (wb j)
  choose m hm hV using h
  refine ⟨∏ j, m j, Finset.prod_pos fun j _ => hm j, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ j)
  have h2 : un (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (wb j : E)) ^ (∏ j, m j) ∈ K.comap (cj y) := by
    rw [hc, pow_mul]
    exact Subgroup.pow_mem _ (hV j) _
  rw [← un_nsmul_eq_pow, ← map_nsmul] at h2
  have h3 := Subgroup.mem_comap.1 h2
  rwa [conjHom_apply₅, ← rn_eq] at h3
theorem Pd_mul_left_of_mem_ZN (K : Subgroup (GLTwoFiniteAdelic E)) {b : GL (Fin 2) E} (hb : b ∈ CentralUnipotentSubgroup E) (y : GLTwoFiniteAdelic E) : UnipotentPeriods K ((ra b).2 * y) = UnipotentPeriods K y := by
  have e : ∀ x : E, ((ra b).2 * y)⁻¹ * rn x * ((ra b).2 * y) = y⁻¹ * rn x * y := fun x => by
    have c : rn x * (ra b).2 = (ra b).2 * rn x := by
      show (ra (un x)).2 * (ra b).2 = (ra b).2 * (ra (un x)).2
      rw [← Prod.snd_mul, ← Prod.snd_mul, ← map_mul, ← map_mul, mul_un_comm_of_mem_ZN hb]
    rw [mul_inv_rev]
    simp only [mul_assoc]
    rw [← mul_assoc (rn x), c, mul_assoc, inv_mul_cancel_left]
  ext m
  simp only [UnipotentPeriods, Set.mem_ofPred_eq, e]
theorem Pd_mul_right_of_mem (K : Subgroup (GLTwoFiniteAdelic E)) {k : GLTwoFiniteAdelic E} (hk : k ∈ K) (y : GLTwoFiniteAdelic E) : UnipotentPeriods K (y * k) = UnipotentPeriods K y := by
  have e : ∀ x : GLTwoFiniteAdelic E, (y * k)⁻¹ * x * (y * k) = k⁻¹ * (y⁻¹ * x * y) * k := fun x => by group
  ext m
  simp only [UnipotentPeriods, Set.mem_ofPred_eq, e]
  refine and_congr_right fun _ => forall_congr' fun j => ⟨fun h => ?_, fun h => K.mul_mem (K.mul_mem (K.inv_mem hk) h) hk⟩
  have := K.mul_mem (K.mul_mem hk h) (K.inv_mem hk)
  simpa [mul_assoc] using this
def mP (K : Subgroup (GLTwoFiniteAdelic E)) (y : GLTwoFiniteAdelic E) : ℝ := (sInf (UnipotentPeriods K y) : ℕ)
variable (u : GLTwoHarmonicDatum E)
def UnipotentLatticeBasis₂ (j : Fin (rk E)) : u.S.g := UnipotentLieElement u fun i : AutomorphicRepresentationsGL.CP E => AutomorphicRepresentationsGL.coE i (wb j : E)
theorem span_Y (Z : u.S.g) (hZ : Z.1 ∈ nLie E) : ∃ a : Fin (rk E) → ℝ, Z = ∑ j, a j • UnipotentLatticeBasis₂ u j := by
  obtain ⟨a, ha⟩ := span_lat fun i => Z.1 i 0 1
  let l : (AutomorphicRepresentationsGL.CP E → ℂ) →ₗ[ℝ] u.S.g := ⟨⟨UnipotentLieElement u, Yz_add u⟩, Yz_smul u⟩
  refine ⟨a, (Yz_of u hZ).trans ?_⟩
  rw [ha]
  exact (map_sum l _ _).trans (Finset.sum_congr rfl fun j _ => map_smul l _ _)
theorem per_mem {K : Subgroup (GLTwoFiniteAdelic E)} (hK : IsOpen (K : Set (GLTwoFiniteAdelic E))) (y : GLTwoFiniteAdelic E) (j : Fin (rk E)) :
    ∃ k ∈ K, (u.S.ex (UnipotentLatticeBasis₂ u j) (mP K y), y * k * y⁻¹) ∈ RationalCentralUnipotent u := by
  have hm := Nat.sInf_mem (Pd_nonempty_of_isOpen hK y)
  set M := sInf (UnipotentPeriods K y) with hM
  refine ⟨_, hm.2 j, ?_⟩
  have e : (u.S.ex (UnipotentLatticeBasis₂ u j) (mP K y), y * (y⁻¹ * rn (M • (wb j : E)) * y) * y⁻¹) = ra (un (M • (wb j : E))) * tw ^ (0 : ℤ) := by
    rw [zpow_zero, mul_one]
    refine Prod.ext (funext fun (i : AutomorphicRepresentationsGL.CP E) => ?_) ?_
    · refine Eq.trans ?_ (ra_un_fst_eq_un _ i).symm
      show u.S.ex (UnipotentLatticeBasis₂ u j) (mP K y) i = _
      rw [UnipotentLatticeBasis₂, exp_unipotentLieElement]
      simp [mP, ← hM]
    · show _ = rn _
      group
  rw [e]
  exact rational_mul_zpow_mem_centerUnipotent u (b := un _) ⟨by simp [upperUnipotent_val₆], by simp [upperUnipotent_val₆]⟩ 0
end UnipotentInvariantForms
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace UnipotentInvariantForms
open GLTwoDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
theorem open_lev {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (hJ : IsLev J) :
    OpenLev (levelWithCentre (E := E) J) ∧ (levelWithCentre (E := E) J).K ≤ KfTwo E := by
  refine ⟨⟨fun u => by
    show ‖((1 : ℂˣ) : ℂ)‖ = 1
    simp, (ArithmeticGroupCohomology.prodGL J).comap (e0 E (1 + 1)).toMulEquiv.toMonoidHom, ?_, ?_,
    fun g hg => ⟨e0 E (1 + 1) g, hg, rfl⟩, fun u hu => rfl⟩, ?_⟩
  · exact (ModularityOverCMFields.PGLTwoReductionCM.prodGL_open hJ).preimage (e0 E (1 + 1)).continuous
  · exact (e0 E (1 + 1)).toHomeomorph.isCompact_preimage.2 (prodGL_cpt hJ)
  · refine Subgroup.comap_mono (Subgroup.map_mono ?_)
    exact iInf_mono fun w => Subgroup.comap_mono (hJ.1 w).2
theorem lev_open {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (hJ : IsLev J) : IsOpen ((levelWithCentre (E := E) J).K : Set (GLTwoFiniteAdelic E)) := by
  obtain ⟨_, Q, hQ, -, h, -⟩ := (open_lev hJ).1
  exact Subgroup.isOpen_mono h hQ
theorem unipotent_datum_of_level (u : GLTwoHarmonicDatum E) {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (hJ : IsLev J) : IsPeriodicAbelianSubspace u.S (RationalCentralUnipotent u) (levelWithCentre J) (nLie E) where
  comm Z Z' h h' := comm_n u Z Z' h h'
  cen γ h Z hZ := cen_n u h Z hZ
  per := by
    have hK := lev_open hJ
    refine ⟨rk E, UnipotentLatticeBasis₂ u, mP (levelWithCentre J).K, fun j => Yz_mem u _, span_Y u, fun y => ?_, fun γ h y => ?_, fun k hk y => ?_, fun y j => ?_⟩
    · exact Nat.cast_pos.2 (Nat.sInf_mem (Pd_nonempty_of_isOpen hK y)).1
    · obtain ⟨b, hb, k, rfl⟩ := exists_rational_mul_zpow_of_mem_centerUnipotent u h
      have e : (ra b * tw ^ k).2 = (ra b).2 := by
        show (ra b).2 * (tw ^ k : ArchimedeanTimesFiniteGL2 E).2 = _
        rw [tw_snd, mul_one]
      rw [e, mP, mP, Pd_mul_left_of_mem_ZN _ hb]
    · rw [mP, mP, Pd_mul_right_of_mem _ hk]
    · obtain ⟨k, hk, h⟩ := per_mem u hK y j
      exact ⟨⟨k, hk⟩, rfl, h⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem inv_fin (u : GLTwoHarmonicDatum E) {C : Cusps u.S u.Γ (KfTwo E) 1} (hC : u.IsCuspGL2 C) {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (hJ : IsLev J)
    {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S (RationalBorelSubgroup₂ u C) (levelWithCentre J) c) (hi : IsLeftExpInvariant u.S (nLie E) c) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (x : GiTwo E) (y : GLTwoFiniteAdelic E) :
    c (x, (e0 E (1 + 1)).symm (un a) * y) = c (x, y) := by
  obtain ⟨e, he⟩ := near (isOpen_comap_conjHom (lev_open hJ) y) a
  have hk := Subgroup.mem_comap.1 he
  rw [conjHom_apply₅] at hk
  set k := y⁻¹ * (e0 E (1 + 1)).symm (un (a - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) e)) * y with hkd
  have e1 : (e0 E (1 + 1)).symm (un a) * y = (rn e * y) * k := by
    have : un a = un (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) e) * un (a - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) e) := by rw [← upperUnipotent_add₂]; congr 1; ring
    rw [this, map_mul, ← rn_eq, hkd]
    group
  have e2 := hc.1.lev ⟨k, hk⟩ (x, rn e * y)
  have e3 : c (x, (rn e * y) * k) = c (x, rn e * y) := by
    refine e2.trans ?_
    show ((1 : ℂˣ) : ℂ) • _ = _
    simp
  let Z := UnipotentLieElement u fun i : AutomorphicRepresentationsGL.CP E => -AutomorphicRepresentationsGL.coE i e
  have e4 : (ra (un e)).1⁻¹ = u.S.ex Z 1 := by
    refine funext fun (i : AutomorphicRepresentationsGL.CP E) => ?_
    show ((ra (un e)).1 i)⁻¹ = u.S.ex (UnipotentLieElement u _) 1 i
    rw [ra_un_fst_eq_un, exp_unipotentLieElement, ← upperUnipotent_neg₂]
    simp
  have hb : ra (un e) ∈ RationalBorelSubgroup₂ u C := by
    have := rational_mul_zpow_mem_borel u hC (b := un e) (by simp [upperUnipotent_val₆]) 0
    rwa [zpow_zero, mul_one] at this
  have e5 := hc.1.inv _ hb ((ra (un e)).1⁻¹ * x, y)
  have e6 : ra (un e) * ((ra (un e)).1⁻¹ * x, y) = (x, rn e * y) := Prod.ext (by simp) rfl
  rw [e6, e4, hi Z (Yz_mem u _) 1 (x, y)] at e5
  rw [e1, e3, e5]
set_option backward.isDefEq.respectTransparency false in
theorem form_of_borel_of_unipotent_invariant (u : GLTwoHarmonicDatum E) {C : Cusps u.S u.Γ (KfTwo E) 1} (hC : u.IsCuspGL2 C) {J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)} (hJ : IsLev J)
    {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S (RationalBorelSubgroup₂ u C) (levelWithCentre J) c) (hi : IsLeftExpInvariant u.S (nLie E) c) : Form u.S (RationalBorelAdelicUnipotent u C) (levelWithCentre J) c := by
  let I : Subgroup (ArchimedeanTimesFiniteGL2 E) :=
    { carrier := {g | ∀ x, c (g * x) = c x}
      one_mem' := fun x => by simp
      mul_mem' := fun {a b} ha hb x => by
        rw [mul_assoc, ha, hb]
      inv_mem' := fun {a} ha x => by
        have := ha (a⁻¹ * x)
        rw [mul_inv_cancel_left] at this
        exact this.symm }
  have h1 : RationalBorelSubgroup₂ u C ≤ I := fun γ h x => hc.1.inv γ h x
  have h2 : AdelicUnipotentSubgroup E ≤ I := fun g h x => by
    have hf : g.1 = u.S.ex (UnipotentLieElement u fun i => (g.1 i).val 0 1) 1 := funext fun (i : AutomorphicRepresentationsGL.CP E) => by
      rw [exp_unipotentLieElement]
      simpa using eq_unipotent_of_mem (h.1 i trivial)
    have hs : g.2 = (e0 E (1 + 1)).symm (un ((e0 E (1 + 1) g.2).val 0 1)) := by
      rw [ContinuousMulEquiv.eq_symm_apply]
      exact eq_unipotent_of_mem h.2
    have e : g * x = (g.1 * x.1, (e0 E (1 + 1)).symm (un ((e0 E (1 + 1) g.2).val 0 1)) * x.2) := by
      refine Prod.ext rfl ?_
      show g.2 * x.2 = _
      rw [← hs]
    rw [e, inv_fin u hC hJ hc hi, hf]
    exact hi _ (Yz_mem u _) 1 x
  have h3 : RationalBorelAdelicUnipotent u C ≤ I := sup_le h1 h2
  exact ⟨⟨hc.1.eqK, fun γ h x => h3 h x, hc.1.lev⟩, hc.2⟩
end UnipotentInvariantForms
end LocallySymmetricDeRham
end
end
section
namespace LocallySymmetricDeRham
namespace GLTwoDatum
theorem nEx_holds : NEx := fun E _ _ _ _ u C hC =>
  ⟨UnipotentInvariantForms.sec u hC, fun Z h s => UnipotentInvariantForms.exp_mem_unipotent_of_mem_nLie u Z h s, fun J hJ =>
    ⟨UnipotentInvariantForms.unipotent_datum_of_level u hJ, UnipotentInvariantForms.open_lev hJ, fun c h h' => UnipotentInvariantForms.form_of_borel_of_unipotent_invariant u hC hJ h h'⟩⟩
end GLTwoDatum
end LocallySymmetricDeRham
end

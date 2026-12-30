import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.Statements
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.CharacterExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.GaloisCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.DegreeOnePlaces
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open UnitarySimilitudeShimura (RationalFiniteAdeles Opp SplitE GLw KOs hk subgroupFixedVectors rt DoubleCosetFunctions EigV qw)
open UnitarySimilitudeShimura.Ex (AdelicCentre₂ WM)
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
variable {d : CMQuaternionData}

theorem th_sc (z : (Ad d.K)ˣ) : QuaternionJacquetLanglands.θ d.C (GeneralLinearGroup.scalar _ z) = GeneralLinearGroup.scalar _ (d.C.u z)⁻¹ := by
  show GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (GeneralLinearGroup.map d.C.c.toRingHom (GeneralLinearGroup.scalar _ z)))⁻¹ *
    GeneralLinearGroup.map d.C.c.toRingHom (GeneralLinearGroup.scalar _ z) = _
  rw [GeneralLinearGroup.map_scalar, GeneralLinearGroup.det_scalar, ← map_mul]
  congr 1
  have : Units.map (d.C.c.toRingHom : Ad d.K →* Ad d.K) z = d.C.u z := rfl
  rw [this, Fintype.card_fin]
  group

def scalarSimilitude : AdelicCentre₂ d.C →* G2 d where
  toFun z := ⟨GeneralLinearGroup.scalar _ z.1, Subgroup.subset_closure (by
    obtain ⟨ν, hν⟩ := z.2
    refine ⟨ν, ?_⟩
    have e : Units.map (RationalFiniteAdeles d.K).subtype.toMonoidHom ν = z.1 * d.C.u z.1 := hν.symm
    rw [S2, th_sc, ← map_mul, e, mul_comm, mul_inv_cancel_right])⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)

theorem component_centralInclusion_val (u : Pl d.K) (z : AdelicCentre₂ d.C) : (p2 d u (scalarSimilitude z)).val = Matrix.scalar _ ((z.1 : Ad d.K) u) := by
  show (SimpleTraceFormula.cp u (GeneralLinearGroup.scalar _ z.1)).val = _
  rw [SimpleTraceFormula.cp, GeneralLinearGroup.map_scalar]
  rfl

theorem eq_of_p2 {g g' : G2 d} (h : ∀ u, (p2 d u g).val = (p2 d u g').val) : g = g' := by
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => FiniteAdeleRing.ext _ fun u => ?_))
  exact congrFun (congrFun (h u) i) j

theorem jZ_mem_center (z : AdelicCentre₂ d.C) : scalarSimilitude z ∈ Subgroup.center (G2 d) :=
  Subgroup.mem_center_iff.2 fun _ => Subtype.ext (GeneralLinearGroup.scalar_commute _ _).symm

section chi
variable {y : G2 d → ℂ} (hy : y ≠ 0) (hc : ∀ c ∈ Subgroup.center (G2 d), ∃ a : ℂ, rt _ c y = a • y)

theorem eq_of_smul_eq_smul_of_ne_zero₂ (hy : y ≠ 0) {a b : ℂ} (h : a • y = b • y) : a = b := smul_left_injective ℂ hy h

def chA (z : AdelicCentre₂ d.C) : ℂ := (hc _ (jZ_mem_center z)).choose
theorem rightTranslation_central_eq_centralCharacter_smul (z : AdelicCentre₂ d.C) : rt _ (scalarSimilitude z) y = chA hc z • y := (hc _ (jZ_mem_center z)).choose_spec

def chM : AdelicCentre₂ d.C →* ℂ where
  toFun := chA hc
  map_one' := eq_of_smul_eq_smul_of_ne_zero₂ hy (by rw [← rightTranslation_central_eq_centralCharacter_smul hc, map_one, map_one, one_smul]; rfl)
  map_mul' a b := eq_of_smul_eq_smul_of_ne_zero₂ hy (by
    rw [← rightTranslation_central_eq_centralCharacter_smul hc, map_mul, map_mul, Module.End.mul_apply, rightTranslation_central_eq_centralCharacter_smul hc b, map_smul, rightTranslation_central_eq_centralCharacter_smul hc a, smul_smul,
      mul_comm])

def chi : AdelicCentre₂ d.C →* ℂˣ := (chM hy hc).toHomUnits

theorem chi_spec (z : AdelicCentre₂ d.C) : rt _ (scalarSimilitude z) y = ((chi hy hc z : ℂˣ) : ℂ) • y := rightTranslation_central_eq_centralCharacter_smul hc z

theorem chi_eq {z : AdelicCentre₂ d.C} {a : ℂ} (h : rt _ (scalarSimilitude z) y = a • y) : ((chi hy hc z : ℂˣ) : ℂ) = a :=
  eq_of_smul_eq_smul_of_ne_zero₂ hy (by rw [← chi_spec hy hc, h])

theorem chi_one {z : AdelicCentre₂ d.C} (h : rt _ (scalarSimilitude z) y = y) : chi hy hc z = 1 :=
  Units.ext (chi_eq hy hc (by rw [h, Units.val_one, one_smul]) |>.trans rfl)

variable {K' : Subgroup (G2 d)} (hm : y ∈ DoubleCosetFunctions K' (D2 d))

include hm in
theorem chi_K {z : AdelicCentre₂ d.C} (h : scalarSimilitude z ∈ K') : chi hy hc z = 1 :=
  chi_one hy hc (UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hm.1 _ h)

include hm in
theorem chi_rat {z : AdelicCentre₂ d.C} (h : z ∈ UnitarySimilitudeShimura.Ex.RationalCentre d.C) : chi hy hc z = 1 := by
  obtain ⟨x, hx⟩ := UnitarySimilitudeShimura.Ex.mem_rationalCentre.1 h
  have hD : scalarSimilitude z ∈ D2 d := Subgroup.subset_closure (by
    have e : (scalarSimilitude z).1.val = (x : d.K) • (d.Q.ι 1).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) := by
      ext i j
      rw [show (scalarSimilitude z).1.val = Matrix.scalar _ (z.1 : Ad d.K) from rfl, ← hx]
      simp [Matrix.one_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Algebra.smul_def]
    change (scalarSimilitude z).1.val ∈ Submodule.span d.K (Set.range fun x : d.Q.D => (d.Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K))
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  refine chi_one hy hc (funext fun g => ?_)
  show y (g * scalarSimilitude z) = y g
  rw [Subgroup.mem_center_iff.1 (jZ_mem_center z) g]
  exact hm.2 _ hD g

theorem ex_M (hK : IsOpen (K' : Set (G2 d))) : ∃ M, 0 < M ∧ ∀ z : AdelicCentre₂ d.C, z.1 ∈ WM d.K M → scalarSimilitude z ∈ K' := by
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 hK
  have hs : Continuous (GeneralLinearGroup.scalar (Fin 2) : (Ad d.K)ˣ → FiniteAdelicGL2 d.K) :=
    Continuous.units_map _ (continuous_matrix fun i j => by
      by_cases h : i = j
      · simpa [Matrix.scalar_apply, h] using continuous_id'
      · simp [Matrix.scalar_apply, h, continuous_const])
  have h1 : (1 : (Ad d.K)ˣ) ∈ GeneralLinearGroup.scalar (Fin 2) ⁻¹' O := by
    have : (1 : G2 d) ∈ Subtype.val ⁻¹' O := by rw [e]; exact one_mem K'
    simpa using this
  obtain ⟨M, hM, hW⟩ := UnitarySimilitudeShimura.Ex.nb1 ((hO.preimage hs).mem_nhds h1)
  refine ⟨M, hM, fun z hz => ?_⟩
  have : scalarSimilitude z ∈ Subtype.val ⁻¹' O := hW hz
  rw [e] at this
  exact this

end chi
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter Matrix
open QuaternionJacquetLanglands (FiniteAdelicGL2)
open UnitarySimilitudeShimura (RationalFiniteAdeles Opp SplitE GLw KOs hk subgroupFixedVectors rt DoubleCosetFunctions EigV qw)
open UnitarySimilitudeShimura.Ex (AdelicCentre₂ WM)
open HilbertGaloisRepresentation.A (CMQuaternionData)
open WeilDeligneTheory.F (atI isLocalIdeleAtFinitePlace_localIdele CompletionUnits mem_completionUnits_iff_valued)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
variable {d : CMQuaternionData}

theorem u_u (a : (Ad d.K)ˣ) : d.C.u (d.C.u a) = a := Units.ext (d.C.invol _)

def nz : (Ad d.K)ˣ →* AdelicCentre₂ d.C where
  toFun a := ⟨a * (d.C.u a)⁻¹, 1, by
    simp only [map_mul, map_inv, u_u, map_one]
    group⟩
  map_one' := by ext1; simp
  map_mul' a b := by
    ext1
    simp only [map_mul, Subgroup.coe_mul, mul_inv]
    ac_rfl

theorem nz_mul (a : (Ad d.K)ˣ) (u : Pl d.K) :
    (((nz a).1 : (Ad d.K)ˣ) : Ad d.K) u * d.C.c (a : Ad d.K) u = (a : Ad d.K) u := by
  have e : (nz a).1 * d.C.u a = a := inv_mul_cancel_right _ _
  exact congrArg (fun t : (Ad d.K)ˣ => (t : Ad d.K) u) e

variable {w : Pl d.K}

theorem nz_at (hc : conjPlace d.K w ≠ w) (b : (Ew d.K w)ˣ) :
    (((nz (atI w b).2).1 : (Ad d.K)ˣ) : Ad d.K) w = b ∧
    (∀ u, u ≠ w → u ≠ conjPlace d.K w → (((nz (atI w b).2).1 : (Ad d.K)ˣ) : Ad d.K) u = 1) ∧
    (((nz (atI w b).2).1 : (Ad d.K)ˣ) : Ad d.K) (conjPlace d.K w) * DefiniteUnitaryGroup.cw d.C rfl (b : Ew d.K w) = 1 := by
  obtain ⟨-, h1, h2⟩ := isLocalIdeleAtFinitePlace_localIdele w b
  have c1 : ∀ u, conjPlace d.K u ≠ w → d.C.c ((atI w b).2 : Ad d.K) u = 1 := fun u hu => by
    rw [DefiniteUnitaryGroup.c_apply d.C (cPl_cPl u)]
    erw [h2 _ hu]
    exact map_one _
  refine ⟨?_, fun u e1 e2 => ?_, ?_⟩
  · have := nz_mul (atI w b).2 w
    rw [c1 w hc, mul_one] at this
    exact this.trans h1
  · have := nz_mul (atI w b).2 u
    rw [c1 u fun e => e2 (by rw [← e, cPl_cPl]), mul_one] at this
    exact this.trans (h2 u e1)
  · have := nz_mul (atI w b).2 (conjPlace d.K w)
    rw [DefiniteUnitaryGroup.c_apply d.C rfl] at this
    erw [h1, h2 _ hc] at this
    exact this

theorem th_at {g : FiniteAdelicGL2 d.K} (hg : QuaternionJacquetLanglands.θ d.C g = g) {u : Pl d.K} (h : conjPlace d.K w = u) {b : Ew d.K w} {n : Ew d.K u}
    (hb : (SimpleTraceFormula.cp w g).val = Matrix.scalar _ b) (hn : n * DefiniteUnitaryGroup.cw d.C h b = 1) :
    (SimpleTraceFormula.cp u g).val = Matrix.scalar _ n := by
  set β := DefiniteUnitaryGroup.cw d.C h b with hβ
  set D := GeneralLinearGroup.det (GeneralLinearGroup.map d.C.c.toRingHom g) with hD
  have h1 : GeneralLinearGroup.map d.C.c.toRingHom g = GeneralLinearGroup.scalar _ D * g := by
    have e : GeneralLinearGroup.scalar _ D⁻¹ * GeneralLinearGroup.map d.C.c.toRingHom g = g := hg
    conv_rhs => rw [← e]
    rw [map_inv, mul_inv_cancel_left]
  have hX : ∀ i j, d.C.c (g.val i j) u = Matrix.scalar (Fin 2) β i j := fun i j => by
    rw [DefiniteUnitaryGroup.c_apply d.C h]
    have e : g.val i j w = Matrix.scalar (Fin 2) b i j := congrFun (congrFun hb i) j
    rw [e]
    by_cases hij : i = j <;> simp [hij, hβ]
  have hDu : (D : Ad d.K) u = β ^ 2 := by
    have e : (D : Ad d.K) = d.C.c (g.val 0 0) * d.C.c (g.val 1 1) - d.C.c (g.val 0 1) * d.C.c (g.val 1 0) := by
      show (g.val.map d.C.c).det = _
      rw [Matrix.det_fin_two]
      rfl
    rw [e, ad_sub, ad_mul, ad_mul, hX, hX, hX, hX]
    simp
    ring
  have en : ∀ i j, Matrix.scalar (Fin 2) β i j = β ^ 2 * g.val i j u := fun i j => by
    have e : d.C.c (g.val i j) u = ((GeneralLinearGroup.scalar _ D * g).val i j) u :=
      congrArg (fun t : FiniteAdelicGL2 d.K => (t.val i j) u) h1
    rw [← hX, ← hDu, ← ad_mul]
    refine e.trans ?_
    show ((Matrix.scalar (Fin 2) (D : Ad d.K) * g.val) i j) u = _
    simp [Matrix.scalar_apply, Matrix.diagonal_mul]
  refine Matrix.ext fun i j => ?_
  show g.val i j u = Matrix.scalar (Fin 2) n i j
  have e1 : n ^ 2 * β ^ 2 = 1 := by rw [← mul_pow, hn, one_pow]
  calc g.val i j u = n ^ 2 * (β ^ 2 * g.val i j u) := by rw [← mul_assoc, e1, one_mul]
    _ = n ^ 2 * Matrix.scalar (Fin 2) β i j := by rw [en]
    _ = Matrix.scalar (Fin 2) n i j := by
      by_cases hij : i = j
      · simp only [hij, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
        linear_combination n * hn
      · simp [hij]

theorem i_sc (hc : conjPlace d.K w ≠ w) {i : GLw w 2 →* G2 d} (hi : I2 d w i) (b : (Ew d.K w)ˣ) :
    scalarSimilitude (nz (atI w b).2) = i (GeneralLinearGroup.scalar _ b) := by
  obtain ⟨n1, n2, n3⟩ := nz_at hc b
  have hw : (p2 d w (i (GeneralLinearGroup.scalar _ b))).val = Matrix.scalar _ (b : Ew d.K w) := by
    rw [(hi _).1]; rfl
  refine eq_of_p2 fun u => ?_
  rw [component_centralInclusion_val]
  by_cases e1 : u = w
  · subst e1
    rw [n1, hw]
  by_cases e2 : u = conjPlace d.K w
  · subst e2
    have hg : QuaternionJacquetLanglands.θ d.C (i (GeneralLinearGroup.scalar _ b)).1 = (i (GeneralLinearGroup.scalar _ b)).1 := by
      have := (hi (GeneralLinearGroup.scalar _ b)).2.1
      simpa [S2] using this
    exact (th_at hg rfl hw n3).symm
  · rw [(hi _).2.2 u e1 e2, n2 u e1 e2]
    simp
end HilbertGaloisRepresentation
end
end

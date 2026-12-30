import Gln.Functoriality.SmallRank.NumberFields.SUnits.Chevalley
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.ImaginaryQuadraticFields
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.LocalLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.SmallLevelSystem
import Gln.Functoriality.SmallRank.Heights.UnitaryU22.ProductFormula
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.LevelDescent
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitaryU22.IwahoriSystem
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.FinitenessAnyLevel
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.CoefficientRing
import Gln.Functoriality.SmallRank.NumberFields.CMFields.LargeDecompositionPlaces
import Gln.Functoriality.SmallRank.PadicGroups.FintzenShin.ParahoricBruhatDecomposition
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.HermitianMatrixCells
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.NeatCongruenceSubgroups
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.Main
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.ShapeExistence
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.SubquotientExistence
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.SatakePolynomialIdentity
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitaryU22.FiniteLocalHeckeRing
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.FixedPointsInvolution
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.MultiAdditiveCocycles
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Main
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitaryU22.CoefficientBaseChange
import Gln.Functoriality.SmallRank.HomologicalAlgebra.CohomologyTheories.ProjectiveModulesPID
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.DualComplex
import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.AnnihilatorsIdempotents
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.RestrictionLemmas
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.PointsSeparate
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.HeightFunctions
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CoboundaryAntisymmetrisation
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.CyclotomicCharacterReduction
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.OperatorExistence
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.IwahoriPieceExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.MiddleDegreeCuspForm
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.TrivialCharacter
section
open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory.B
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0)
namespace ArithmeticGroupCohomology.ChevalleyDegreeOne
def DegOne {k : Fld} [NumberField k] (t : HeightOneSpectrum (𝓞 k)) : Prop :=
  ∃ (Q : Ideal Zb) (_ : Q.IsMaximal), placeUnderMaximalIdeal₃ k Q = t ∧ Dec Q ≤ Gal k

lemma ex_prime (hC : Chebotarev) {N : Fld} [FiniteDimensional ℚ N] (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (y : Qb) :
    ∃ Q : Ideal Zb, Q.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ Q) ∧ Dec Q ≤ Gal N ∧
      (y ∉ N → ∃ φ ∈ Dec Q, φ y ≠ y) := by
  obtain ⟨Q, hQ, h1, h2, h3⟩ := exists_t hC (k := Q0) (N := N) bot_le B hB y
  refine ⟨Q, hQ, h1, fun g hg => h2 ⟨hg, SolubleTowers.ImaginaryQuadraticFields.gal_q0 g⟩, fun hy => ?_⟩
  obtain ⟨φ, hφ, hne⟩ := h3 hy
  exact ⟨φ, hφ.1, hne⟩

lemma exists_T (hC : Chebotarev) (k : Fld) [NumberField k] (S B : Finset (HeightOneSpectrum (𝓞 k)))
    {m : ℕ} (hm : 0 < m) {ζ : Qb} (hζ : IsPrimitiveRoot ζ m) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T B ∧ (∀ t ∈ T, DegOne t) ∧
      ∀ u : kˣ, (∀ v ∉ S, (m : ℤ) ∣ ord v u) →
      (∀ t ∈ T, ∃ c : k, t.valuation k (c ^ m / u - 1) < 1) →
      ∃ y : Qb, y ^ m = ((u : k) : Qb) ∧ ∀ h ∈ Gal k, h ζ = ζ → h y = y := by
  have := fd_adjoin ζ
  obtain ⟨B', hB, -, hB'⟩ := exists_B B hm.ne'
  obtain ⟨U, hU⟩ := vFinite k m hm S
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hm
  choose Q hQ hQB hQs hQy using fun u : kˣ => ex_prime hC (N := k ⊔ IntermediateField.adjoin ℚ {ζ}) B' hB (y u)
  have hQk : ∀ u, Dec (Q u) ≤ Gal k := fun u => (hQs u).trans (Gal_anti le_sup_left)
  refine ⟨U.image fun u => placeUnderMaximalIdeal₃ k (Q u), Finset.disjoint_left.2 fun v hv => ?_, fun t ht => ?_, fun u hu hT => ?_⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
    exact (hB' _ (hQB u)).1
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨Q u, hQ u, rfl, hQk u⟩
  obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
  have hyN : y u₀ ∈ k ⊔ IntermediateField.adjoin ℚ {ζ} := by
    by_contra hc
    obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
    obtain ⟨c, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
    refine hne (root_fixed_of_approximation₂ (hB' _ (hQB u₀)).2 u₀ (c := c / b) ?_ (hy u₀) (hQk u₀ hφ) hφ
      fun e he => NumberField.RingOfIntegers.ext ?_)
    · rw [div_pow, div_div, mul_comm]; simpa using hz
    · exact fix_mu' hm hζ (mem_Gal_adjoin.1 (Gal_anti le_sup_right (hQs u₀ hφ)))
        (congrArg (fun x : Zb => (x : Qb)) he)
  refine ⟨y u₀ * ((b : k) : Qb), by rw [mul_pow, hy]; simp, fun h hh e => ?_⟩
  rw [map_mul, mem_Gal.1 hh _ (b : k).2,
    mem_Gal.1 (show h ∈ Gal _ by rw [Gal_sup]; exact ⟨hh, mem_Gal_adjoin.2 e⟩) _ hyN]

theorem chevalley_unit_congruence_degree_one (hC : Chebotarev) (k : Fld) [NumberField k] (B : Finset (HeightOneSpectrum (𝓞 k))) (n : ℕ)
    (hn : 0 < n) : ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T B ∧ (∀ t ∈ T, DegOne t) ∧ ∀ u : kˣ,
      (∀ v : HeightOneSpectrum (𝓞 k), v.valuation k (u : k) = 1) → (∀ t ∈ T, t.valuation k ((u : k) - 1) < 1) →
      ∃ b : kˣ, (∀ v : HeightOneSpectrum (𝓞 k), v.valuation k (b : k) = 1) ∧ u = b ^ n := by
  let W := NumberField.Units.torsionOrder k
  have hW : W ≠ 0 := NumberField.Units.torsionOrder_ne_zero k
  obtain ⟨B', hB, -, hB'⟩ := exists_B B hW
  have : FiniteDimensional ℚ k := inferInstance
  obtain ⟨Q, hQ, hQB, hQk, -⟩ := ex_prime hC (N := k) B' hB 0
  obtain ⟨e, he, hE⟩ := unit_pow (placeUnderMaximalIdeal₃ k Q)
  have hm : 0 < n * e * W := by positivity
  have : NeZero (n * e * W) := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (n * e * W)
  obtain ⟨T, h1, hD, h2⟩ := exists_T hC k ∅ B hm hζ
  refine ⟨insert (placeUnderMaximalIdeal₃ k Q) T, Finset.disjoint_insert_left.2 ⟨(hB' Q hQB).1, h1⟩, fun t ht => ?_, fun u hu hT => ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨Q, hQ, rfl, hQk⟩
    · exact hD t ht
  obtain ⟨y, hy, hf⟩ := h2 u (fun v hv => by simp [ord, hu v]) fun t ht =>
    ⟨1, by simpa using v_inv (hT t (Finset.mem_insert_of_mem ht))⟩
  obtain ⟨d, j, ej, hj, w, hw⟩ := sah_lemma_cyclotomic hm hζ u hy hf
  have hd : d ≠ 0 := by rintro rfl; omega
  have : NeZero d := ⟨hd⟩
  have hp : IsPrimitiveRoot (⟨ζ ^ j, hj⟩ : k) d :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap k Qb) (hζ.pow hm (by rw [ej, mul_comm]))
      (algebraMap k Qb).injective
  obtain ⟨s, hs⟩ : d ∣ W := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hp
  have h3 : u ^ W = ((w ^ s) ^ (e * n)) ^ W := by
    conv_lhs => rw [hs, pow_mul, hw]
    simp only [← pow_mul]; congr 1; ring
  generalize w ^ s = x at h3
  have h0 := hT _ (Finset.mem_insert_self _ _)
  have hv : ∀ v : HeightOneSpectrum (𝓞 k), v.valuation k (u : k) = 1 → v.valuation k (x : k) = 1 :=
    fun v h => by
      have := congrArg (fun z : kˣ => v.valuation k (z : k)) h3
      simp only [Units.val_pow_eq_pow_val, map_pow, h, one_pow, ← pow_mul] at this
      exact (pow_eq_one_iff_left (by positivity)).1 this.symm
  have h4 : (u : k) * ((x : k) ^ e) ⁻¹ ^ n = 1 :=
    v_root (v_mul h0 (v_pow (v_inv (hE _ (hv _ (v_one h0)))) n)) (n := W)
      (by simpa using ((placeUnderMaximalIdeal₃ k Q).valuation_eq_one_iff_notMem (K := k) (r := (W : 𝓞 k))).2
            fun h => (hB' Q hQB).2 ((nat_mem_under k Q W).1 h))
      (by
        have := congrArg (fun z : kˣ => (z : k)) h3
        simp only [Units.val_pow_eq_pow_val] at this
        rw [mul_pow, this, inv_pow, ← pow_mul (x : k) e n, ← mul_pow, mul_inv_cancel₀ (by simp), one_pow])
  refine ⟨x ^ e, fun v => by simp [hv v (hu v)], Units.ext ?_⟩
  rw [inv_pow, mul_inv_eq_one₀ (by simp)] at h4
  simpa using h4
end ArithmeticGroupCohomology.ChevalleyDegreeOne
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
namespace ArithmeticGroupCohomology.ChevalleyDegreeOne
lemma split_of_deg {F : Fld} [NumberField F] [IsCMField F] {t : Pl F} (h : DegOne t) : cP (E := F) t ≠ t := by
  obtain ⟨Q, hQ, rfl, hD⟩ := h
  exact (UnitaryTraceFormula.TwistedSpectralSide.split_iff _).1 ((AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.split_iff (k := F) Q).2 fun g hg => hD hg.1)
lemma val_unit {F : Fld} [NumberField F] (v : Pl F) (u : (𝓞 F)ˣ) : v.valuation F ((u : 𝓞 F) : F) = 1 :=
  (v.valuation_eq_one_iff_notMem (K := F) (r := (u : 𝓞 F))).2 fun h =>
    v.isPrime.ne_top ((Ideal.eq_top_of_isUnit_mem _ h u.isUnit))
lemma unit_of_val {F : Fld} [NumberField F] (b : Fˣ) (h : ∀ v : Pl F, v.valuation F (b : F) = 1) :
    ∃ y : (𝓞 F)ˣ, ((y : 𝓞 F) : F) = b := by
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F (b : F) fun v => (h v).le
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F ((b : F)⁻¹) fun v => by
    rw [map_inv₀, h v, inv_one]
  have e : x * z = 1 := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 F) F (x * z) = 1
    rw [map_mul, hx, hz, mul_inv_cancel₀ b.ne_zero]
  exact ⟨⟨x, z, e, by rw [mul_comm]; exact e⟩, hx⟩
end ArithmeticGroupCohomology.ChevalleyDegreeOne
namespace ArithmeticGroupCohomology
open ChevalleyDegreeOne
theorem chevalleySplitModuli_of_chebotarev (hC : CharactersWithLocalConditions.Chebotarev) : ArithmeticGroupCohomology.ChevalleySplitModuli := by
  intro F _ _ Av n hn
  have cc : ∀ w : Pl F, cP (E := F) (cP (E := F) w) = w := AutomorphyLiftingStatement.cPl_cPl
  obtain ⟨T, hd, hs, hu⟩ := chevalley_unit_congruence_degree_one hC F (Av ∪ Av.image (cP (E := F))) n hn
  have hA : ∀ t ∈ T, t ∉ Av ∧ cP (E := F) t ∉ Av := fun t ht => by
    have := Finset.disjoint_left.1 hd ht
    simp only [Finset.mem_union, not_or, Finset.mem_image, not_exists, not_and] at this
    exact ⟨this.1, fun h => this.2 _ h (cc t)⟩
  refine ⟨T ∪ T.image (cP (E := F)), Finset.disjoint_left.2 fun w hw hv => ?_, fun w hw => ?_, fun u hX => ?_⟩
  · rcases Finset.mem_union.1 hw with h | h
    · exact (hA w h).1 hv
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact (hA t ht).2 hv
  · rcases Finset.mem_union.1 hw with h | h
    · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), split_of_deg (hs w h)⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      refine ⟨by rw [cc]; exact Finset.mem_union_left _ ht, ?_⟩
      rw [cc]; exact fun e => split_of_deg (hs t ht) e.symm
  · obtain ⟨b, hb, e⟩ := hu (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) (fun v => val_unit v u) fun t ht => by
      have := (t.valuation_lt_one_iff_mem (K := F) ((u : 𝓞 F) - 1)).2 (hX t (Finset.mem_union_left _ ht))
      simpa using this
    obtain ⟨y, hy⟩ := unit_of_val b hb
    refine ⟨y, Units.ext (RingOfIntegers.ext ?_)⟩
    have := congrArg (fun z : Fˣ => (z : F)) e
    simp only [Units.coe_map, Units.val_pow_eq_pow_val, ← hy] at this
    simpa using this
end ArithmeticGroupCohomology
end
section
namespace ArithmeticGroupCohomology
theorem pglCohomologyFinite_of_topFin (hF : TopFin) : PGLCohomologyFinite := DerivedPatching.finP_of_topFin_geo_neat hF geoP neatLevelPGL₂ compTest
theorem pglLevelDescent_of_topFin (hF : TopFin) : PGLLevelDescent :=
  pglDescent_of_levelDescent actMk locGlob locComm siegelSystemExists_holds levDesc levInj (pglCohomologyFinite_of_topFin hF) semiMap
theorem runEx2_top (hO : OpsEx') (hE : SiegelStratumEmbedding₂) : RunEx2 :=
  runEx2_of (shapeEx_of fsEx LocallySymmetricDeRham.localUnitaryEmbedding_holds (unitarySystemExists_of_local actMk locGlob locComm locStr) locStr) hO
    (subEx_of (beta semiMap compTest resInj) hE resLev2 actMk) satAlg
theorem degreeShifting_of_chebotarev_topFin (hC : CharactersWithLocalConditions.Chebotarev) (hF : TopFin) (hP : PieceEx) (hPs : PsiEx2) : LocalGlobalTorsion.DegreeShiftingUniform :=
  degreeShiftingUniform_of hP (pglLevelDescent_of_topFin hF) siegelSystemExists_holds (pglCohomologyFinite_of_topFin hF) (chevalleySplitModuli_of_chebotarev hC) hPs lamEx lrgSplit fsEx stablePlaceSetExists_holds
end ArithmeticGroupCohomology
end
section
namespace ArithmeticGroupCohomology
theorem baseChU_holds : UnitaryCohomologyBaseChange := UniformisedCompactification.GroupCohomologyBaseChange.baseChU Top.topFinH geoU UniformisedCompactification.UniversalCoefficientTorsion.universalCoefficientsDvr_holds levDesc
theorem pglCohomologyFinite : PGLCohomologyFinite := pglCohomologyFinite_of_topFin topFin
theorem midU2_of_abs (G : BaseChangeAndInduction.Glob) (hV : MiddleDegreeVanishing.Van) (hC : LocallySymmetricDeRham.Chr) (hS : IntegralDiagramChase) : SiegelMiddleDegreeResidue :=
  midU2_top G hV hC topBd topFin hS baseChU_holds
end ArithmeticGroupCohomology
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CompleteFiltrationCohomologyTorsion
open ShapiroFreeRep (funMap)
open LocallySymmetricDeRham.KernelRepresentationShift (kerRep kerIncl kerLift shortExact_of)
variable {Γ 𝒢 T : Type} [Group Γ] [Group 𝒢] [CommRing T]

theorem map_scalar {M : Rep T Γ} (i : M ⟶ M) (r : T) (hi : ∀ x, i.hom x = r • x) (j : ℕ) (x : groupCohomology M j) :
    (groupCohomology.map (.id Γ) i j).hom x = r • x := by
  induction x using groupCohomology_induction_on with | h z => ?_
  have h1 : (groupCohomology.map (.id Γ) i j).hom ((groupCohomology.π M j).hom z) =
      (groupCohomology.π M j).hom ((groupCohomology.cocyclesMap (.id Γ) i j).hom z) :=
    congr(($(groupCohomology.π_map (.id Γ) i j)).hom z)
  have h2 : (groupCohomology.cocyclesMap (.id Γ) i j).hom z = r • z := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles M j)).1 inferInstance
    have h3 := congr(($(HomologicalComplex.cyclesMap_i (groupCohomology.cochainsMap (.id Γ) i) j)).hom z)
    refine h3.trans ?_
    rw [map_smul]
    funext g
    exact hi _
  rw [h1, h2, map_smul]

section geom
variable {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n)

theorem strict (hC : X.Conn) (M : Rep T Γ) (s : T) (a : X.Lin ⊕ X.Pln → M.V) (y : X.Flag → M.V)
    (h : ∀ p : X.Flag, a (.inl p.1.1) - a (.inr p.1.2) = s • y p) :
    ∃ (a' : X.Lin ⊕ X.Pln → M.V) (m : M.V), ∀ v, a v = s • a' v + m := by
  obtain ⟨⟨ℓ₀⟩, hc⟩ := hC
  have hP : ∀ v, ∃ z, a v - a (.inl ℓ₀) = s • z := fun v =>
    hc (fun v => ∃ z, a v - a (.inl ℓ₀) = s • z) (fun ℓ W hi => by
      have e := h ⟨(ℓ, W), hi⟩
      simp only at e
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨z - y ⟨(ℓ, W), hi⟩, ?_⟩
        rw [smul_sub, ← hz, ← e]; abel
      · rintro ⟨z, hz⟩
        refine ⟨z + y ⟨(ℓ, W), hi⟩, ?_⟩
        rw [smul_add, ← hz, ← e]; abel) (.inl ℓ₀) v ⟨0, by simp⟩
  choose a' ha' using hP
  exact ⟨a', a (.inl ℓ₀), fun v => by rw [← ha' v]; abel⟩

theorem bdry_apply (M : Rep T Γ) (f : X.Lin ⊕ X.Pln → M.V) (p : X.Flag) :
    (X.bdry M).hom f p = f (.inl p.1.1) - f (.inr p.1.2) := rfl

theorem Cpl_pi' {V : Type} [AddCommGroup V] [Module T V] (r : T) (h : IsIterateComplete (su V r)) (Y : Type) :
    IsIterateComplete (su (Y → V) r) := by
  have e : su (Y → V) r = piMap Y (su V r) := by
    ext x i; rfl
  rw [e]; exact h.pi Y

theorem isIterateComplete_stein (hC : X.Conn) (M : Rep T Γ) (r : T) (hM : IsIterateComplete (su M.V r)) : IsIterateComplete (su (X.stein M).V r) := by
  refine IsIterateComplete.quot (A := X.Lin ⊕ X.Pln → M.V) (B := X.Flag → M.V) r (X.bdry M).hom.toLinearMap
    (Cpl_pi' r hM _) (Cpl_pi' r hM _) fun n a => ?_
  rintro ⟨y, hy⟩
  obtain ⟨a', m, ham⟩ := strict X hC M (r ^ n) a y fun p => congrFun hy p
  refine ⟨a', fun _ => m, funext ham, ?_⟩
  funext p
  exact sub_self m

def steinMap {M M' : Rep T Γ} (f : M ⟶ M') : X.stein M ⟶ X.stein M' :=
  Rep.ofHom ⟨Submodule.mapQ _ _ (funMap X.Flag f).hom.toLinearMap (by
      rintro _ ⟨g, rfl⟩
      exact ⟨(funMap (X.Lin ⊕ X.Pln) f).hom g, funext fun p => (map_sub f.hom _ _).symm⟩),
    fun γ => Submodule.linearMap_qext _ (LinearMap.ext fun b => congrArg (Submodule.Quotient.mk (p := _))
      (LinearMap.congr_fun ((funMap X.Flag f).hom.isIntertwining' γ) b))⟩

def steinQ (M : Rep T Γ) : funRep X.Flag M ⟶ X.stein M :=
  Rep.ofHom ⟨Submodule.mkQ _, fun _ => rfl⟩

theorem steinMap_mk {M M' : Rep T Γ} (f : M ⟶ M') (b : X.Flag → M.V) :
    (steinMap X f).hom ((steinQ X M).hom b) = (steinQ X M').hom ((funMap X.Flag f).hom b) := rfl

theorem steinQ_surj (M : Rep T Γ) : Function.Surjective (steinQ X M).hom :=
  Submodule.mkQ_surjective _

theorem steinQ_eq_zero (M : Rep T Γ) (b : X.Flag → M.V) :
    (steinQ X M).hom b = 0 ↔ ∃ a, (X.bdry M).hom a = b :=
  Submodule.Quotient.mk_eq_zero _

end geom
end CompleteFiltrationCohomologyTorsion
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CompleteFiltrationCohomologyTorsion
open ShapiroFreeRep (funMap funShortComplex)
open FiniteLengthDevissage (coefficientShortComplex₃ coefficientShortComplex₃_exact)
open StratumEmbeddingCup (fnHom fnHom_val)
open LocallySymmetricDeRham.KernelRepresentationShift (kerRep kerIncl kerLift)
variable {Γ 𝒢 T : Type} [Group Γ] [Group 𝒢] [CommRing T]

theorem sEx (S : ShortComplex (Rep T Γ)) (inj : Function.Injective S.f.hom)
    (surj : Function.Surjective S.g.hom) (ex : ∀ v, S.g.hom v = 0 → v ∈ Set.range S.f.hom) : S.ShortExact where
  exact := (forget₂ (Rep T Γ) (ModuleCat T)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun x hx => ex x hx
  mono_f := (Rep.mono_iff_injective _).2 inj
  epi_g := (Rep.epi_iff_surjective _).2 surj

section ses
variable {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n)

theorem steinMap_zero {M M' : Rep T Γ} (i : M ⟶ M) (p : M ⟶ M') (h0 : i ≫ p = 0) :
    steinMap X i ≫ steinMap X p = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  obtain ⟨b, rfl⟩ := steinQ_surj X M z
  show (steinMap X p).hom ((steinMap X i).hom ((steinQ X M).hom b)) = 0
  rw [steinMap_mk, steinMap_mk]
  have : (funMap X.Flag p).hom ((funMap X.Flag i).hom b) = 0 := by
    funext x
    exact congrArg (fun u => u.hom (b x)) h0
  rw [this]
  exact map_zero _

theorem stein_ker (hC : X.Conn) {M : Rep T Γ} (r : T) (i : M ⟶ M) (hi : ∀ x, i.hom x = r • x)
    (inj : Function.Injective i.hom) (z : (X.stein M).V) (hz : (steinMap X i).hom z = 0) : z = 0 := by
  obtain ⟨b, rfl⟩ := steinQ_surj X M z
  have h1 : (steinQ X M).hom ((funMap X.Flag i).hom b) = 0 := hz
  obtain ⟨a, ha⟩ := (steinQ_eq_zero X M _).1 h1
  obtain ⟨a', m, ham⟩ := strict X hC M r a b fun q => by
    have e : a (.inl q.1.1) - a (.inr q.1.2) = i.hom (b q) := congrFun ha q
    rw [e]; exact hi _
  refine (steinQ_eq_zero X M b).2 ⟨a', funext fun q => inj ?_⟩
  have e : a (.inl q.1.1) - a (.inr q.1.2) = i.hom (b q) := congrFun ha q
  rw [ham, ham, add_sub_add_right_eq_sub] at e
  rw [bdry_apply, hi, smul_sub]
  exact e

theorem stein_surj {M M' : Rep T Γ} (p : M ⟶ M') (surj : Function.Surjective p.hom) :
    Function.Surjective (steinMap X p).hom := by
  intro z
  obtain ⟨b', rfl⟩ := steinQ_surj X M' z
  choose s hs using surj
  refine ⟨(steinQ X M).hom fun q => s (b' q), ?_⟩
  rw [steinMap_mk]
  congr 1
  funext q
  exact hs _

theorem stein_mid {M M' : Rep T Γ} (r : T) (i : M ⟶ M) (p : M ⟶ M') (hi : ∀ x, i.hom x = r • x)
    (surj : Function.Surjective p.hom) (ex : ∀ x, p.hom x = 0 → ∃ y, x = r • y) (z : (X.stein M).V)
    (hz : (steinMap X p).hom z = 0) : ∃ y, (steinMap X i).hom y = z := by
  obtain ⟨b, rfl⟩ := steinQ_surj X M z
  have h1 : (steinQ X M').hom ((funMap X.Flag p).hom b) = 0 := hz
  obtain ⟨a', ha'⟩ := (steinQ_eq_zero X M' _).1 h1
  choose s hs using surj
  let a : X.Lin ⊕ X.Pln → M.V := fun v => s (a' v)
  have h2 : ∀ q, ∃ y, b q - (a (.inl q.1.1) - a (.inr q.1.2)) = r • y := fun q => ex _ (by
    have e3 : a' (.inl q.1.1) - a' (.inr q.1.2) = p.hom (b q) := congrFun ha' q
    rw [map_sub, map_sub, hs, hs, e3, sub_self])
  choose y hy using h2
  refine ⟨(steinQ X M).hom y, ?_⟩
  rw [steinMap_mk]
  have e4 : (funMap X.Flag i).hom y = b - (X.bdry M).hom a := funext fun q => by
    show i.hom (y q) = b q - (a (.inl q.1.1) - a (.inr q.1.2))
    rw [hy]; exact hi _
  rw [e4]
  have e5 : (steinQ X M).hom ((X.bdry M).hom a) = 0 := (steinQ_eq_zero X M _).2 ⟨a, rfl⟩
  have e6 := map_sub (steinQ X M).hom.toLinearMap b ((X.bdry M).hom a)
  exact e6.trans (by
    show (steinQ X M).hom b - (steinQ X M).hom ((X.bdry M).hom a) = _
    rw [e5, sub_zero])

theorem stein_inj (hC : X.Conn) {M : Rep T Γ} (r : T) (i : M ⟶ M) (hi : ∀ x, i.hom x = r • x)
    (inj : Function.Injective i.hom) : Function.Injective (steinMap X i).hom := by
  intro u v h
  have e : (steinMap X i).hom.toLinearMap (u - v) = 0 := by
    rw [map_sub]; exact sub_eq_zero.2 h
  exact sub_eq_zero.1 (stein_ker X hC r i hi inj _ e)

theorem shortExact_steinMap (hC : X.Conn) {M M' : Rep T Γ} (r : T) (i : M ⟶ M) (p : M ⟶ M') (hi : ∀ x, i.hom x = r • x)
    (h0 : i ≫ p = 0) (inj : Function.Injective i.hom) (surj : Function.Surjective p.hom)
    (ex : ∀ x, p.hom x = 0 → ∃ y, x = r • y) :
    (ShortComplex.mk (steinMap X i) (steinMap X p) (steinMap_zero X i p h0)).ShortExact := by
  have h1 := stein_inj X hC r i hi inj
  have h2 := stein_surj X p surj
  have h3 : ∀ v, (steinMap X p).hom v = 0 → v ∈ Set.range (steinMap X i).hom :=
    fun z hz => stein_mid X r i p hi surj ex z hz
  exact sEx (ShortComplex.mk (steinMap X i) (steinMap X p) (steinMap_zero X i p h0)) h1 h2 h3

abbrev SteinbergQuotientKernel (M : Rep T Γ) : Rep T Γ := kerRep (steinQ X M)

theorem bdry_steinQ (M : Rep T Γ) (a : X.Lin ⊕ X.Pln → M.V) : (steinQ X M).hom ((X.bdry M).hom a) = 0 :=
  (steinQ_eq_zero X M _).2 ⟨a, rfl⟩

def boundaryToSteinbergKernel (M : Rep T Γ) : funRep (X.Lin ⊕ X.Pln) M ⟶ SteinbergQuotientKernel X M := kerLift (steinQ X M) (X.bdry M) (bdry_steinQ X M)

theorem qmap_comp_kerIncl_eq_bdry (M : Rep T Γ) : boundaryToSteinbergKernel X M ≫ kerIncl (steinQ X M) = X.bdry M := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  rfl

theorem const_q (M : Rep T Γ) : constHom (X.Lin ⊕ X.Pln) M ≫ boundaryToSteinbergKernel X M = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  funext p
  exact sub_self m

theorem shortExact_const_boundary (hC : X.Conn) (M : Rep T Γ) :
    (ShortComplex.mk (constHom (X.Lin ⊕ X.Pln) M) (boundaryToSteinbergKernel X M) (const_q X M)).ShortExact := by
  refine sEx _ ?_ ?_ ?_
  · intro m m' h
    obtain ⟨⟨ℓ₀⟩, -⟩ := hC
    exact congrFun h (.inl ℓ₀)
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := (steinQ_eq_zero X M b).1 hb
    exact ⟨a, rfl⟩
  · intro a ha
    have h1 : (X.bdry M).hom a = 0 := congrArg Subtype.val ha
    obtain ⟨a', m, ham⟩ := strict X hC M 0 a 0 fun q => by
      have := congrFun h1 q
      rw [bdry_apply] at this
      exact this.trans (by rw [zero_smul]; rfl)
    refine ⟨m, funext fun v => ?_⟩
    rw [ham]; simp; rfl

theorem incl_zero (M : Rep T Γ) : kerIncl (steinQ X M) ≫ steinQ X M = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  exact z.2

theorem shortExact_steinbergKernel (M : Rep T Γ) :
    (ShortComplex.mk (kerIncl (steinQ X M)) (steinQ X M) (incl_zero X M)).ShortExact :=
  sEx _ (LocallySymmetricDeRham.KernelRepresentationShift.kerIncl_inj _) (steinQ_surj X M) fun v hv => LocallySymmetricDeRham.KernelRepresentationShift.kerIncl_range _ v hv

end ses

section fn
variable {S : Type} [CommRing S] [Algebra S T] {L : Level S 𝒢} {N : Type} [AddCommGroup N] [Module S N]

theorem out_mem (g : 𝒢) : (QuotientGroup.mk g : 𝒢 ⧸ L.K).out⁻¹ * g ∈ L.K :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' _)

def cc (L : Level S 𝒢) (g : 𝒢) : Sˣ := L.χ ⟨_, out_mem (L := L) g⟩

theorem cc_mul (g : 𝒢) (k : L.K) : cc L (g * k) = cc L g * L.χ k := by
  have e : (QuotientGroup.mk (g * k) : 𝒢 ⧸ L.K) = QuotientGroup.mk g := QuotientGroup.mk_mul_of_mem g k.2
  rw [cc, cc, ← map_mul]
  congr 1
  apply Subtype.ext
  simp [e, mul_assoc]

def fnEquiv (a : L.Act T) : Fn a N ≃+ (𝒢 ⧸ L.K → N) where
  toFun f q := f.val q.out
  invFun h := ⟨fun g => (cc L g).val • h (QuotientGroup.mk g), fun k g => by
    have e : (QuotientGroup.mk (g * k) : 𝒢 ⧸ L.K) = QuotientGroup.mk g := QuotientGroup.mk_mul_of_mem g k.2
    show (cc L (g * k)).val • h (QuotientGroup.mk (g * k)) = (L.χ k).val • (cc L g).val • h (QuotientGroup.mk g)
    rw [cc_mul, e, smul_smul, Units.val_mul, mul_comm]⟩
  left_inv f := Fn.ext fun g => by
    show (cc L g).val • f.val (QuotientGroup.mk g : 𝒢 ⧸ L.K).out = f.val g
    have h : f.val ((QuotientGroup.mk g : 𝒢 ⧸ L.K).out * ((QuotientGroup.mk g : 𝒢 ⧸ L.K).out⁻¹ * g)) =
        (cc L g).val • f.val (QuotientGroup.mk g : 𝒢 ⧸ L.K).out := f.2 ⟨_, out_mem (L := L) g⟩ _
    rw [mul_inv_cancel_left] at h
    exact h.symm
  right_inv h := funext fun q => by
    have e : (QuotientGroup.mk q.out : 𝒢 ⧸ L.K) = q := QuotientGroup.out_eq' q
    have c1 : cc L q.out = 1 := by
      rw [cc, ← map_one L.χ]
      congr 1
      apply Subtype.ext
      simp [e]
    show (cc L q.out).val • h (QuotientGroup.mk q.out) = h q
    rw [c1, e]
    simp
  map_add' _ _ := rfl

theorem algSmul_val (a : L.Act T) (c : S) (f : Fn a N) (g : 𝒢) : (algebraMap S T c • f).val g = c • f.val g := by
  rw [algebraMap_smul]; rfl

theorem cpl_su_fn (a : L.Act T) (r : S) (h : IsIterateComplete (su N r)) : IsIterateComplete (su (Fn a N) (algebraMap S T r)) := by
  refine (h.pi (𝒢 ⧸ L.K)).of_equiv (fnEquiv a).symm fun x => ?_
  apply (fnEquiv a).injective
  funext q
  have e : (fnEquiv a) (su (Fn a N) (algebraMap S T r) ((fnEquiv a).symm x)) q =
      r • ((fnEquiv a).symm x).val q.out := algSmul_val a r _ _
  rw [e]
  have e2 : ((fnEquiv a).symm x).val q.out = x q := congrFun ((fnEquiv a).right_inv x) q
  rw [e2, AddEquiv.apply_symm_apply]
  rfl

end fn

section main
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] [Algebra A T] [Algebra O T] [IsScalarTower O A T]
variable {L : Level A 𝒢} (a : L.Act T) (ι : Γ →* 𝒢) (ϖ : O) (N : Ideal A)

theorem mem_span_smul {M : Type} [AddCommGroup M] [Module A M] (s : A) (x : M) :
    x ∈ (Ideal.span {s} • ⊤ : Submodule A M) ↔ ∃ y, x = s • y := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, trivial, h.symm⟩⟩

def mulN (r : A) (c : ℕ) : N →ₗ[A] N := (r ^ c) • LinearMap.id

theorem mulN_inj (r : A) (hr : ∀ x : A, r * x = 0 → x = 0) (c : ℕ) : Function.Injective (mulN N r c) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h1 : ∀ c (y : A), r ^ c * y = 0 → y = 0 := fun c => by
    induction c with
    | zero => simp
    | succ c ih => exact fun y hy => ih y (hr _ (by rw [← mul_assoc, ← pow_succ']; exact hy))
  exact Subtype.ext (h1 c _ (congrArg Subtype.val hx))

theorem mulN_exact (r : A) (c : ℕ) : Function.Exact (mulN N r c) (Submodule.mkQ (Ideal.span {r ^ c} • ⊤ : Submodule A N)) := by
  intro x
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_span_smul]
  exact ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩

theorem mulN_zero (r : A) (c : ℕ) (x : N) : (Submodule.mkQ (Ideal.span {r ^ c} • ⊤ : Submodule A N)) (mulN N r c x) = 0 :=
  (mulN_exact N r c _).2 ⟨x, rfl⟩

abbrev scS (r : A) (c : ℕ) : ShortComplex (Rep T Γ) :=
  coefficientShortComplex₃ a (mulN N r c) (Submodule.mkQ (Ideal.span {r ^ c} • ⊤ : Submodule A N)) ι (mulN_zero N r c)

theorem scalarComplex_shortExact (r : A) (hr : ∀ x : A, r * x = 0 → x = 0) (c : ℕ) : (scS a ι N r c).ShortExact :=
  coefficientShortComplex₃_exact a _ _ ι _ (mulN_inj N r hr c) (mulN_exact N r c) (Submodule.mkQ_surjective _)

theorem scalarComplex_f_apply (c : ℕ) (x : Fn a N) :
    (scS a ι N (algebraMap O A ϖ) c).f.hom x = (algebraMap O T ϖ) ^ c • x := by
  refine Fn.ext (a := a) fun g => ?_
  rw [IsScalarTower.algebraMap_apply O A T, ← map_pow]
  exact (algSmul_val a _ x g).symm

theorem adicComplete_module [IsNoetherianRing O] (hO : IsAdicComplete (Ideal.span {ϖ}) O) (hA : Module.Finite O A) :
    IsIterateComplete (su N (algebraMap O A ϖ)) := by
  have : IsNoetherian O A := isNoetherian_of_isNoetherianRing_of_finite O A
  have : Module.Finite O N := Module.Finite.of_injective ((N.subtype).restrictScalars O) Subtype.val_injective
  have h := (adic_iff ϖ).1 (finite_adic (M := N) (Ideal.span {ϖ}))
  have e : su N (algebraMap O A ϖ) = su N ϖ := by
    ext x
    exact congrArg Subtype.val (algebraMap_smul A ϖ x)
  rw [e]; exact h

theorem adicComplete_coef [IsNoetherianRing O] (hO : IsAdicComplete (Ideal.span {ϖ}) O) (hA : Module.Finite O A) :
    IsIterateComplete (su (coef a N ι).V (algebraMap O T ϖ)) := by
  have h := cpl_su_fn a (algebraMap O A ϖ) (adicComplete_module ϖ N hO hA)
  rw [← IsScalarTower.algebraMap_apply O A T] at h
  exact h

end main
end CompleteFiltrationCohomologyTorsion
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CompleteFiltrationCohomologyTorsion
open ShapiroFreeRep (funMap funShortComplex funShortComplex_shortExact₂ exact_one exact_three)
open LocallySymmetricDeRham.KernelRepresentationShift (kerRep kerIncl kerLift)
variable {Γ 𝒢 T : Type} [Group Γ] [Group 𝒢] [CommRing T]

theorem bound_tors {O H : Type} [CommRing O] [IsNoetherianRing O] [Algebra O T] [AddCommGroup H] [Module T H] (ϖ : O)
    (hf : Module.Finite O (RestrictScalars O T H)) :
    ∃ C : ℕ, ∀ x : H, (∃ c : ℕ, (algebraMap O T ϖ) ^ c • x = 0) → (algebraMap O T ϖ) ^ C • x = 0 := by
  letI : Module O H := Module.compHom H (algebraMap O T)
  have hs : ∀ (c : O) (x : H), c • x = algebraMap O T c • x := fun _ _ => rfl
  let e : RestrictScalars O T H →ₗ[O] H :=
    { toFun := RestrictScalars.addEquiv O T H
      map_add' := map_add _
      map_smul' := fun c x => by
        rw [RestrictScalars.addEquiv_map_smul]; rfl }
  have hfin : Module.Finite O H := Module.Finite.of_surjective e (RestrictScalars.addEquiv O T H).surjective
  have hn : IsNoetherian O H := isNoetherian_of_isNoetherianRing_of_finite O H
  let F : ℕ →o Submodule O H :=
    { toFun := fun c => LinearMap.ker ((ϖ ^ c) • (LinearMap.id : H →ₗ[O] H))
      monotone' := fun c d hcd x hx => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hcd
        have hx' : ϖ ^ c • x = 0 := hx
        show ϖ ^ (c + k) • x = 0
        rw [add_comm, pow_add, mul_smul, hx', smul_zero] }
  obtain ⟨C, hC⟩ := monotone_stabilizes_iff_noetherian.2 hn F
  have he : ∀ (c : ℕ) (x : H), ϖ ^ c • x = (algebraMap O T ϖ) ^ c • x := fun c x => by
    rw [hs, map_pow]
  refine ⟨C, fun x ⟨c, hc⟩ => ?_⟩
  rw [← he] at hc ⊢
  rcases le_total C c with h | h
  · have : x ∈ F c := hc
    rw [← hC c h] at this
    exact this
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, pow_add, mul_smul, hc, smul_zero]

section chase
variable {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n)

def eP (M : Rep T Γ) : funRep X.Pln M ⟶ funRep (X.Lin ⊕ X.Pln) M :=
  Rep.ofHom ⟨{ toFun := fun f => Sum.elim 0 f
               map_add' := fun f g => by ext v; cases v <;> simp
               map_smul' := fun c f => by ext v; cases v <;> simp },
    fun γ => LinearMap.ext fun f => by
      funext v
      cases v with
      | inl ℓ => exact (map_zero (M.ρ γ)).symm
      | inr W => rfl⟩

def restrictToPlanes (M : Rep T Γ) : funRep (X.Lin ⊕ X.Pln) M ⟶ funRep X.Pln M :=
  Rep.ofHom ⟨LinearMap.funLeft T M.V Sum.inr, fun _ => rfl⟩

theorem eP_comp_rP_eq_id (M : Rep T Γ) : eP X M ≫ restrictToPlanes X M = 𝟙 _ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  rfl

theorem constHom_comp_restrictPlanes (M : Rep T Γ) : constHom (X.Lin ⊕ X.Pln) M ≫ restrictToPlanes X M = constHom X.Pln M := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  rfl

theorem exact_two {S : ShortComplex (Rep T Γ)} (hS : S.ShortExact) (j : ℕ) :
    Function.Exact (groupCohomology.map (.id Γ) S.f j).hom (groupCohomology.map (.id Γ) S.g j).hom :=
  LinearMap.exact_iff.2 (groupCohomology.mapShortComplex₂_exact hS j).moduleCat_range_eq_ker.symm

theorem comp_apply {A B C : Rep T Γ} (f : A ⟶ B) (g : B ⟶ C) (j : ℕ) (x : groupCohomology A j) :
    (groupCohomology.map (.id Γ) (f ≫ g) j).hom x =
      (groupCohomology.map (.id Γ) g j).hom ((groupCohomology.map (.id Γ) f j).hom x) := by
  rw [groupCohomology.map_id_comp]
  rfl

theorem chase (hC : X.Conn) (M : Rep T Γ) (m : ℕ) (t₁ t₂ : T)
    (hSt : ∀ w : groupCohomology (X.stein M) m, t₂ • w = 0) (x : groupCohomology (funRep X.Pln M) (m + 1))
    (hv : t₁ • (groupCohomology.map (.id Γ) (eP X M ≫ X.bdry M) (m + 1)).hom x = 0) :
    (t₂ * t₁) • x ∈ LinearMap.range (toStr X.Pln M (m + 1)) := by
  let mp {A B : Rep T Γ} (f : A ⟶ B) := (groupCohomology.map (.id Γ) f (m + 1)).hom
  set z := mp (eP X M) x with hz
  have h1 : mp (kerIncl (steinQ X M)) (mp (boundaryToSteinbergKernel X M) (t₁ • z)) = 0 := by
    rw [map_smul, map_smul]
    show t₁ • mp (kerIncl (steinQ X M)) (mp (boundaryToSteinbergKernel X M) z) = 0
    have e : mp (kerIncl (steinQ X M)) (mp (boundaryToSteinbergKernel X M) z) = mp (X.bdry M) z := by
      show _ = (groupCohomology.map (.id Γ) (X.bdry M) (m + 1)).hom z
      rw [← qmap_comp_kerIncl_eq_bdry X M, comp_apply]
    rw [e]
    have e2 : mp (X.bdry M) z = (groupCohomology.map (.id Γ) (eP X M ≫ X.bdry M) (m + 1)).hom x :=
      (comp_apply _ _ _ _).symm
    rw [e2]; exact hv
  obtain ⟨w, hw⟩ := (exact_one (shortExact_steinbergKernel X M) m _).1 h1
  have h2 : mp (boundaryToSteinbergKernel X M) ((t₂ * t₁) • z) = 0 := by
    rw [mul_smul, map_smul, ← hw, ← map_smul, hSt, map_zero]
  obtain ⟨y, hy⟩ := (exact_two (shortExact_const_boundary X hC M) (m + 1) _).1 h2
  refine ⟨y, ?_⟩
  have h3 : mp (restrictToPlanes X M) ((t₂ * t₁) • z) = (t₂ * t₁) • x := by
    rw [map_smul, hz]
    congr 1
    have := comp_apply (eP X M) (restrictToPlanes X M) (m + 1) x
    rw [eP_comp_rP_eq_id] at this
    rw [← show _ = mp (restrictToPlanes X M) (mp (eP X M) x) from this]
    simp [groupCohomology.map_id]
  rw [← h3, ← hy]
  have e5 : groupCohomology.map (.id Γ) (constHom (X.Lin ⊕ X.Pln) M ≫ restrictToPlanes X M) (m + 1) =
      groupCohomology.map (.id Γ) (constHom X.Pln M) (m + 1) :=
    congrArg (fun f => groupCohomology.map (.id Γ) f (m + 1)) (constHom_comp_restrictPlanes X M)
  exact (congrArg (fun f => f.hom y) e5).symm.trans (comp_apply (constHom (X.Lin ⊕ X.Pln) M) (restrictToPlanes X M) (m + 1) y)

theorem tors_step {M M' : Rep T Γ} (i : M ⟶ M) (p : M ⟶ M') (h : i ≫ p = 0) (r t : T)
    (hi : ∀ x, i.hom x = r • x) (hS : (ShortComplex.mk i p h).ShortExact) (m : ℕ)
    (k : ∀ y : groupCohomology M' m, t • y = 0) (x : groupCohomology M (m + 1)) (hx : r • x = 0) : t • x = 0 := by
  have h1 : (groupCohomology.map (.id Γ) i (m + 1)).hom x = 0 := by
    rw [map_scalar i r hi, hx]
  obtain ⟨y, hy⟩ := (exact_one hS m x).1 h1
  have e : t • x = (groupCohomology.δ hS m (m + 1) rfl).hom (t • y) := by
    rw [map_smul, hy]
  rw [e, show t • y = 0 from k y, map_zero]

end chase
end CompleteFiltrationCohomologyTorsion
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham
open CharactersWithLocalConditions LocalLiftingRing ArithmeticGroupCohomology ArithmeticGroupCohomology.CompleteFiltrationCohomologyTorsion ArithmeticGroupCohomology.ShapiroFreeRep

theorem s6abs_of (hL : ArithmeticGroupCohomology.DiesAdicLift) : ArithmeticGroupCohomology.IntegralDiagramChase := by
  intro O A T Γ 𝒢 _ _ _ _ _ _ _ _ _ _ ι L a n X ϖ N 𝔪 n₀ h𝔪 hϖ hC hn hA hr hO hStr hStD hStF hD hF
  obtain ⟨m, rfl⟩ : ∃ m, n₀ = m + 1 := ⟨n₀ - 1, by omega⟩
  have hD' : LocalisationVanishes 𝔪 (coh a (QuotientByPowerSMul N (algebraMap O A ϖ) 1) ι m) := hD
  have hStD' : LocalisationVanishes 𝔪 (groupCohomology (X.stein (coef a (QuotientByPowerSMul N (algebraMap O A ϖ) 1) ι)) m) := hStD
  have hStF' : Module.Finite O (RestrictScalars O T
      (groupCohomology (X.stein (coef a (QuotientByPowerSMul N (algebraMap O A ϖ) 1) ι)) m)) := hStF
  have hses := scalarComplex_shortExact a ι N (algebraMap O A ϖ) hr
  have hi1 : ∀ x, (scS a ι N (algebraMap O A ϖ) 1).f.hom x = algebraMap O T ϖ • x := fun x => by
    exact (scalarComplex_f_apply a ι ϖ N 1 x).trans (by rw [pow_one]; rfl)
  have hFn := hL O T Γ ϖ _ _ _ _ (scS a ι N (algebraMap O A ϖ) 1).zero
    hO ((adic_iff (algebraMap O T ϖ)).2 (adicComplete_coef a ι ϖ N hO hA)) hi1 (hses 1)
  have c1 := (hFn (m + 1)).1 hF
  refine ⟨c1, ?_, fun c => ?_⟩
  · obtain ⟨t₀, ht₀, k₀⟩ := hD'
    obtain ⟨C, hCb⟩ := bound_tors ϖ c1
    have tors1 : ∀ x : coh a N ι (m + 1), algebraMap O T ϖ • x = 0 → t₀ • x = 0 := fun x hx =>
      tors_step (M := coef a N ι) (M' := coef a (QuotientByPowerSMul N (algebraMap O A ϖ) 1) ι) _ _
        (scS a ι N (algebraMap O A ϖ) 1).zero _ t₀ hi1 (hses 1) m k₀ x hx
    have torsc : ∀ (c : ℕ) (x : coh a N ι (m + 1)), (algebraMap O T ϖ) ^ c • x = 0 → t₀ ^ c • x = 0 := fun c => by
      induction c with
      | zero => simp
      | succ c ih =>
        intro x hx
        rw [pow_succ', mul_smul] at hx
        rw [pow_succ, mul_smul]
        apply ih
        rw [smul_comm]
        exact tors1 _ hx
    refine ⟨t₀ ^ C, fun h => ht₀ (h𝔪.mem_of_pow_mem _ h), fun x hx => torsc C x (hCb x hx)⟩
  · obtain ⟨t₁, ht₁, k₁⟩ := (hStr c m).1
    have hre : LinearMap.range (scS a ι N (algebraMap O A ϖ) 1).f.hom.toLinearMap =
        LinearMap.ker (scS a ι N (algebraMap O A ϖ) 1).g.hom.toLinearMap :=
      ((hses 1).exact.map (forget₂ (Rep T Γ) (ModuleCat T))).moduleCat_range_eq_ker
    have hst := shortExact_steinMap X hC (algebraMap O T ϖ) _ _ hi1 (scS a ι N (algebraMap O A ϖ) 1).zero
      ((Rep.mono_iff_injective _).1 (hses 1).mono_f) ((Rep.epi_iff_surjective _).1 (hses 1).epi_g)
      (fun x hx => by
        have : x ∈ LinearMap.ker (scS a ι N (algebraMap O A ϖ) 1).g.hom.toLinearMap := hx
        rw [← hre] at this
        obtain ⟨y, rfl⟩ := this
        exact ⟨y, hi1 y⟩)
    have hsc : ∀ x, (steinMap X (scS a ι N (algebraMap O A ϖ) 1).f).hom x = algebraMap O T ϖ • x := fun x => by
      obtain ⟨b, rfl⟩ := steinQ_surj X _ x
      rw [steinMap_mk]
      have e : (funMap X.Flag (scS a ι N (algebraMap O A ϖ) 1).f).hom b = algebraMap O T ϖ • b :=
        funext fun q => hi1 (b q)
      rw [e]
      exact map_smul (steinQ X _).hom.toLinearMap _ _
    obtain ⟨t₂, ht₂, k₂⟩ := (hL O T Γ ϖ _ _ _ _ (steinMap_zero X _ _ (scS a ι N (algebraMap O A ϖ) 1).zero)
      hO ((adic_iff (algebraMap O T ϖ)).2 (isIterateComplete_stein X hC _ _ (adicComplete_coef a ι ϖ N hO hA))) hsc hst m).2 𝔪 h𝔪 hϖ hStF' hStD'
    refine ⟨t₂ * t₁, fun h => (h𝔪.mem_or_mem h).elim ht₂ ht₁, fun x hx => chase X hC _ m t₁ t₂ k₂ x ?_⟩
    have hic : ∀ b, (funMap X.Flag (scS a ι N (algebraMap O A ϖ) c).f).hom b = (algebraMap O T ϖ) ^ c • b :=
      fun b => funext fun q => scalarComplex_f_apply a ι ϖ N c (b q)
    set v := (groupCohomology.map (.id Γ) (eP X (coef a N ι) ≫ X.bdry (coef a N ι)) (m + 1)).hom x with hv
    have h0 : (algebraMap O T ϖ) ^ c • v = 0 := by
      rw [hv, ← map_smul, hx, map_zero]
    exact tors_step (M := funRep X.Flag (coef a N ι))
      (M' := funRep X.Flag (coef a (QuotientByPowerSMul N (algebraMap O A ϖ) c) ι)) _ _
      (funShortComplex X.Flag (scS a ι N (algebraMap O A ϖ) c)).zero _ t₁ hic (funShortComplex_shortExact₂ X.Flag (hses c)) m k₁ v h0
end LocallySymmetricDeRham
end
end
section
namespace ArithmeticGroupCohomology
theorem siegelMiddleDegreeResidue_of_vanishing_of_finite (hV : MiddleDegreeVanishing.Van) (hB : TopBd) (hF : TopFin) (hH : Top.TopFinH) : SiegelMiddleDegreeResidue :=
  midU2_top BaseChangeAndInduction.Main.glob hV LocallySymmetricDeRham.chr_holds hB hF (LocallySymmetricDeRham.s6abs_of diesLift) (UniformisedCompactification.GroupCohomologyBaseChange.baseChU hH geoU UniformisedCompactification.UniversalCoefficientTorsion.universalCoefficientsDvr_holds levDesc)
end ArithmeticGroupCohomology
end
section
open Matrix NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl)
open SymplecticTransfer (qv IsIntegralMatrix₃)
open TameTaylorWilesSystems (Fv Gv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F}

theorem norm_le_one_iff_valued_le_one₄ (x : Fv w) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff
theorem norm_lt_one_iff_valued_lt_one₃ (x : Fv w) : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff

def IwahoriOrMaximalLevel₂ (w : Pl F) (t : Bool) (n : ℕ) : Subgroup (Gv w n) := if t then TameTaylorWilesSystems.IwahoriSubgroup₃ w n else TameTaylorWilesSystems.Kx w n

theorem mem_parahoric_iff_norm {t : Bool} {n : ℕ} {x : Gv w n} : x ∈ IwahoriOrMaximalLevel₂ w t n ↔
    (∀ i j, ‖x.val i j‖ ≤ 1 ∧ ‖(x⁻¹).val i j‖ ≤ 1) ∧ (t = true → ∀ i j, j < i → ‖x.val i j‖ < 1) := by
  cases t
  · have := (TameTaylorWilesSystems.finIdx F w n (fun _ => 0) (fun _ => 0) 1).2.1 x
    simp only [IwahoriOrMaximalLevel₂, Bool.false_eq_true, if_false, TameTaylorWilesSystems.Kx]
    rw [this]
    simp [norm_le_one_iff_valued_le_one₄]
  · have := (TameTaylorWilesSystems.finIdx F w n (fun i => i.val) (fun i => i.val) 1).2.1 x
    simp only [IwahoriOrMaximalLevel₂, if_true, TameTaylorWilesSystems.IwahoriSubgroup₃]
    rw [this]
    simp [norm_le_one_iff_valued_le_one₄, norm_lt_one_iff_valued_lt_one₃]

theorem PK_false_eq_Kx {n : ℕ} : IwahoriOrMaximalLevel₂ w false n = TameTaylorWilesSystems.Kx w n := rfl
theorem PK_true_eq_Iw {n : ℕ} : IwahoriOrMaximalLevel₂ w true n = TameTaylorWilesSystems.IwahoriSubgroup₃ w n := rfl

theorem PK_le_PK_false {t : Bool} {n : ℕ} : IwahoriOrMaximalLevel₂ w t n ≤ IwahoriOrMaximalLevel₂ w false n := fun x h =>
  mem_parahoric_iff_norm.2 ⟨(mem_parahoric_iff_norm.1 h).1, by simp⟩

theorem PK_false_eq_integralGL {n : ℕ} : IwahoriOrMaximalLevel₂ w false n = SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  ext x
  rw [mem_parahoric_iff_norm, SymplecticTransfer.mem_integralGLSubgroup]
  simp only [IsIntegralMatrix₃]
  exact ⟨fun h => ⟨fun i j => (h.1 i j).1, fun i j => (h.1 i j).2⟩, fun h => ⟨fun i j => ⟨h.1 i j, h.2 i j⟩, by simp⟩⟩

theorem int_blk {A B C D : Matrix (Fin 2) (Fin 2) (Fv w)} (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (hC : ∀ i j, ‖C i j‖ ≤ 1) (hD : ∀ i j, ‖D i j‖ ≤ 1) (i j) : ‖blk A B C D i j‖ ≤ 1 := by
  rcases fin4_eq i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases fin4_eq j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simpa only [blk_cc] using hA i j
  · simpa only [blocks_apply_castAdd_natAdd] using hB i j
  · simpa only [blocks_apply_natAdd_castAdd] using hC i j
  · simpa only [blk_nn] using hD i j

theorem one_int (i j : Fin 2) : ‖(1 : Matrix (Fin 2) (Fin 2) (Fv w)) i j‖ ≤ 1 := by
  rw [one_apply]; split_ifs <;> simp

theorem zero_int (i j : Fin 2) : ‖(0 : Matrix (Fin 2) (Fin 2) (Fv w)) i j‖ ≤ 1 := by simp

theorem castAdd_two_lt_natAdd_two (i j : Fin 2) : Fin.castAdd 2 i < Fin.natAdd 2 j := by
  simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
theorem cc_lt {i j : Fin 2} : Fin.castAdd 2 j < Fin.castAdd 2 i ↔ j < i := by
  simp only [Fin.lt_def, Fin.val_castAdd]
theorem nn_lt {i j : Fin 2} : Fin.natAdd 2 j < Fin.natAdd 2 i ↔ j < i := by
  simp only [Fin.lt_def, Fin.val_natAdd]; omega

theorem blockDiagonal_mem_parahoric {t : Bool} {a d : Gv w 2} (ha : a ∈ IwahoriOrMaximalLevel₂ w t 2) (hd : d ∈ IwahoriOrMaximalLevel₂ w t 2) : bd a d ∈ IwahoriOrMaximalLevel₂ w t 4 := by
  have ha' := mem_parahoric_iff_norm.1 ha
  have hd' := mem_parahoric_iff_norm.1 hd
  refine mem_parahoric_iff_norm.2 ⟨fun i j => ⟨?_, ?_⟩, fun ht i j l => ?_⟩
  · exact int_blk (fun i j => (ha'.1 i j).1) zero_int zero_int (fun i j => (hd'.1 i j).1) i j
  · exact int_blk (fun i j => (ha'.1 i j).2) zero_int zero_int (fun i j => (hd'.1 i j).2) i j
  · rw [bd_val]
    rcases fin4_eq i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases fin4_eq j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [blk_cc]; exact ha'.2 ht i j (cc_lt.1 l)
    · exact absurd l (not_lt.2 (castAdd_two_lt_natAdd_two i j).le)
    · rw [blocks_apply_natAdd_castAdd]; simp
    · rw [blk_nn]; exact hd'.2 ht i j (nn_lt.1 l)

theorem upperUnipotent_mem_parahoric (t : Bool) {Y : Matrix (Fin 2) (Fin 2) (Fv w)} (hY : ∀ i j, ‖Y i j‖ ≤ 1) : nU Y ∈ IwahoriOrMaximalLevel₂ w t 4 := by
  refine mem_parahoric_iff_norm.2 ⟨fun i j => ⟨?_, ?_⟩, fun ht i j l => ?_⟩
  · exact int_blk one_int hY zero_int one_int i j
  · exact int_blk one_int (fun i j => by simpa using hY i j) zero_int one_int i j
  · rw [upperUnipotent_val₇]
    rcases fin4_eq i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases fin4_eq j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [blk_cc, one_apply_ne (by rintro rfl; exact lt_irrefl _ l)]; simp
    · exact absurd l (not_lt.2 (castAdd_two_lt_natAdd_two i j).le)
    · rw [blocks_apply_natAdd_castAdd]; simp
    · rw [blk_nn, one_apply_ne (by rintro rfl; exact lt_irrefl _ l)]; simp

theorem levi_part_mem_PK {t : Bool} (Bk : BlockParabolicLeviData (Fv w)) (p : Bk.P) (hp : p.1 ∈ IwahoriOrMaximalLevel₂ w t 4) :
    (Bk.pr p).1 ∈ IwahoriOrMaximalLevel₂ w t 2 ∧ (Bk.pr p).2 ∈ IwahoriOrMaximalLevel₂ w t 2 := by
  have h := mem_parahoric_iff_norm.1 hp
  have e1 : (Bk.pr p).1.val = ulB p.1.val := (Bk.val p).1
  have e2 : (Bk.pr p).2.val = lowerRightBlock₂ p.1.val := (Bk.val p).2
  have f1 : ((Bk.pr p).1⁻¹).val = ulB (p.1⁻¹).val := by
    have := (Bk.val p⁻¹).1
    rwa [map_inv] at this
  have f2 : ((Bk.pr p).2⁻¹).val = lowerRightBlock₂ (p.1⁻¹).val := by
    have := (Bk.val p⁻¹).2
    rwa [map_inv] at this
  refine ⟨mem_parahoric_iff_norm.2 ⟨fun i j => ?_, fun ht i j l => ?_⟩, mem_parahoric_iff_norm.2 ⟨fun i j => ?_, fun ht i j l => ?_⟩⟩
  · rw [e1, f1]; exact h.1 _ _
  · rw [e1]; exact h.2 ht (Fin.castAdd 2 i) (Fin.castAdd 2 j) (cc_lt.2 l)
  · rw [e2, f2]; exact h.1 _ _
  · rw [e2]; exact h.2 ht (Fin.natAdd 2 i) (Fin.natAdd 2 j) (nn_lt.2 l)

end ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
end
end
section
open Matrix NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl)
open SymplecticTransfer (qv IsIntegralMatrix₃)
open TameTaylorWilesSystems (Fv Gv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F}

def dv {n : ℕ} (ϖ : (Fv w)ˣ) (S : Finset (Fin n)) (i : Fin n) : Fv w := if i ∈ S then ϖ.val else 1

theorem diagonalPowerOnSet_val₂ {n : ℕ} (ϖ : (Fv w)ˣ) (S : Finset (Fin n)) : (TameTaylorWilesSystems.diagonalPowerOnSet ϖ S).val = diagonal (dv ϖ S) := by
  show diagonal _ = diagonal _
  congr 1; funext i
  by_cases h : i ∈ S <;> simp [h, dv]

theorem diagonalPowerOnSet_inv_val₂ {n : ℕ} (ϖ : (Fv w)ˣ) (S : Finset (Fin n)) :
    ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ S)⁻¹).val = diagonal fun i => (dv ϖ S i)⁻¹ := by
  show diagonal _ = diagonal _
  congr 1; funext i
  by_cases h : i ∈ S <;> simp [h, dv]

theorem nu_unif {ϖ : (Fv w)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) : ‖ϖ.val‖ = (qv w)⁻¹ := by
  rw [SymplecticTransfer.norm_of_val w h, _root_.zpow_neg_one]

theorem nu_lt {ϖ : (Fv w)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) : ‖ϖ.val‖ < 1 := by
  rw [nu_unif h]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)

theorem nu_pos (ϖ : (Fv w)ˣ) : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero

theorem norm_dv_le_one {n : ℕ} {ϖ : (Fv w)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) (S : Finset (Fin n)) (i) : ‖dv ϖ S i‖ ≤ 1 := by
  unfold dv; split_ifs
  · exact (nu_lt h).le
  · simp

theorem integral_diagonalPowerOnSet₂ {n : ℕ} {ϖ : (Fv w)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) (S : Finset (Fin n)) : IsIntegralMatrix₃ w (TameTaylorWilesSystems.diagonalPowerOnSet ϖ S).val := fun i j => by
  rw [diagonalPowerOnSet_val₂, diagonal_apply]; split_ifs
  · exact norm_dv_le_one h S i
  · simp

theorem integral_smul_diagonalPowerOnSet_inv {n : ℕ} {ϖ : (Fv w)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) (S : Finset (Fin n)) :
    IsIntegralMatrix₃ w (ϖ.val • ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ S)⁻¹).val) := fun i j => by
  rw [diagonalPowerOnSet_inv_val₂, Matrix.smul_apply, diagonal_apply]; split_ifs
  · unfold dv; split_ifs
    · simp
    · simpa using (nu_lt h).le
  · simp

theorem integral_of_mem_doubleCoset {n : ℕ} {ϖ : (Fv w)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) (S : Finset (Fin n)) {k1 k2 g : Gv w n}
    (h1 : k1 ∈ IwahoriOrMaximalLevel₂ w false n) (h2 : k2 ∈ IwahoriOrMaximalLevel₂ w false n) (e : g = k1 * TameTaylorWilesSystems.diagonalPowerOnSet ϖ S * k2) :
    IsIntegralMatrix₃ w g.val ∧ IsIntegralMatrix₃ w (ϖ.val • (g⁻¹).val) := by
  rw [PK_false_eq_integralGL, SymplecticTransfer.mem_integralGLSubgroup] at h1 h2
  subst e
  refine ⟨(h1.1.mul (integral_diagonalPowerOnSet₂ h S)).mul h2.1, ?_⟩
  have : ϖ.val • ((k1 * TameTaylorWilesSystems.diagonalPowerOnSet ϖ S * k2)⁻¹).val =
      (k2⁻¹).val * (ϖ.val • ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ S)⁻¹).val) * (k1⁻¹).val := by
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [this]
  exact (h2.2.mul (integral_smul_diagonalPowerOnSet_inv h S)).mul h1.2

def d2 (ϖ : (Fv w)ˣ) (a : ℕ) : Gv w 2 := TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 a)

def e2 (ϖ : (Fv w)ˣ) (a : ℕ) (j : Fin 2) : Fv w := if j.val < a then ϖ.val else 1

theorem dv_firstS_eq_e2 (ϖ : (Fv w)ˣ) (a : ℕ) : dv ϖ (TameTaylorWilesSystems.firstS 2 a) = e2 ϖ a := by
  funext j; simp [dv, e2, TameTaylorWilesSystems.firstS]

theorem d2_val (ϖ : (Fv w)ˣ) (a : ℕ) : (d2 ϖ a).val = diagonal (e2 ϖ a) := by
  rw [d2, diagonalPowerOnSet_val₂, dv_firstS_eq_e2]

theorem d2_inv_val (ϖ : (Fv w)ˣ) (a : ℕ) : ((d2 ϖ a)⁻¹).val = diagonal fun j => (e2 ϖ a j)⁻¹ := by
  rw [d2, diagonalPowerOnSet_inv_val₂, dv_firstS_eq_e2]

theorem d2_det (ϖ : (Fv w)ˣ) {a : ℕ} (h : a ≤ 2) : (d2 ϖ a).val.det = ϖ.val ^ a := by
  rw [d2_val, det_diagonal, Fin.prod_univ_two]
  interval_cases a <;> simp [e2, pow_two]

theorem blockDiagonal_diagonalPowerOnSet (ϖ : (Fv w)ˣ) {S1 S2 : Finset (Fin 2)} {S : Finset (Fin 4)}
    (h1 : ∀ j : Fin 2, (Fin.castAdd 2 j : Fin 4) ∈ S ↔ j ∈ S1)
    (h2 : ∀ j : Fin 2, (Fin.natAdd 2 j : Fin 4) ∈ S ↔ j ∈ S2) : bd (TameTaylorWilesSystems.diagonalPowerOnSet ϖ S1) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ S2) = TameTaylorWilesSystems.diagonalPowerOnSet ϖ S := by
  refine Units.ext ?_
  rw [bd_val, diagonalPowerOnSet_val₂, diagonalPowerOnSet_val₂, diagonalPowerOnSet_val₂]
  refine Matrix.ext fun i j => ?_
  rcases fin4_eq i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases fin4_eq j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [blk_cc]
    by_cases e : i = j
    · subst e; rw [diagonal_apply_eq, diagonal_apply_eq]; simp only [dv, h1]
    · rw [diagonal_apply_ne _ e]; exact (diagonal_apply_ne _ (fun x => e (Fin.castAdd_injective _ _ x))).symm
  · rw [blocks_apply_castAdd_natAdd, diagonal_apply_ne _ (castAdd_two_lt_natAdd_two i j).ne]; rfl
  · rw [blocks_apply_natAdd_castAdd, diagonal_apply_ne _ (castAdd_two_lt_natAdd_two j i).ne']; rfl
  · rw [blk_nn]
    by_cases e : i = j
    · subst e; rw [diagonal_apply_eq, diagonal_apply_eq]; simp only [dv, h2]
    · rw [diagonal_apply_ne _ e]; exact (diagonal_apply_ne _ (fun x => e (Fin.natAdd_injective _ _ x))).symm

def Sab (a b : ℕ) : Finset (Fin 4) := Finset.univ.filter fun i => i.val < a ∨ (2 ≤ i.val ∧ i.val < 2 + b)

theorem bd_d2 (ϖ : (Fv w)ˣ) {a b : ℕ} (ha : a ≤ 2) : bd (d2 ϖ a) (d2 ϖ b) = TameTaylorWilesSystems.diagonalPowerOnSet ϖ (Sab a b) :=
  blockDiagonal_diagonalPowerOnSet ϖ (fun j => by
      simp only [Sab, TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castAdd]; omega)
    (fun j => by simp only [Sab, TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd]; omega)

theorem Sab_card {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) : (Sab a b).card = a + b := by
  interval_cases a <;> interval_cases b <;> decide

theorem first_card {i : ℕ} (hi : i ≤ 4) : (TameTaylorWilesSystems.firstS 4 i).card = i := by
  interval_cases i <;> decide

theorem Sab_first {a b i : ℕ} (h : a + b = i) (hm : a = min i 2) : Sab a b = TameTaylorWilesSystems.firstS 4 i := by
  ext j
  simp only [Sab, TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem permGL_conj_dia {n : ℕ} (ϖ : (Fv w)ˣ) (σ : Equiv.Perm (Fin n)) (m : Fin n → ℤ) :
    (SymplecticTransfer.permGL (Fv w) σ)⁻¹ * TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ m * SymplecticTransfer.permGL (Fv w) σ = TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ (m ∘ σ) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [SymplecticTransfer.mul_permGL, SymplecticTransfer.permGL_inv_mul]
  have e : ∀ m : Fin n → ℤ, (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ m).val = diagonal fun i => ((ϖ ^ m i : (Fv w)ˣ) : Fv w) := fun _ => rfl
  rw [e, e]
  simp [diagonal_apply]

theorem diagonalPowerOnSet_conj_perm {n : ℕ} (ϖ : (Fv w)ˣ) {S T : Finset (Fin n)} (h : S.card = T.card) :
    ∃ k ∈ IwahoriOrMaximalLevel₂ w false n, TameTaylorWilesSystems.diagonalPowerOnSet ϖ S = k⁻¹ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ T * k := by
  obtain ⟨σ, hσ⟩ := LocalHarmonicAnalysis.Sph.ind_perm h
  refine ⟨SymplecticTransfer.permGL (Fv w) σ, by rw [PK_false_eq_integralGL]; exact SymplecticTransfer.permGL_mem σ, ?_⟩
  have := permGL_conj_dia ϖ σ (LocalHarmonicAnalysis.Sph.ind T)
  rw [hσ] at this
  exact this.symm

end ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
end
end
section
open Matrix NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl)
open SymplecticTransfer (qv IsIntegralMatrix₃)
open TameTaylorWilesSystems (Fv Gv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F}

abbrev FreeEntryPositions (a b : ℕ) : Type := {j : Fin 2 // j.val < a} × {k : Fin 2 // b ≤ k.val}

def FreeEntryMatrix (R : Finset (Fv w)) {a b : ℕ} (Y : FreeEntryPositions a b → R) : Matrix (Fin 2) (Fin 2) (Fv w) :=
  fun j k => if h : j.val < a ∧ b ≤ k.val then ((Y (⟨j, h.1⟩, ⟨k, h.2⟩) : R) : Fv w) else 0

abbrev IndexPairsOfSum (i : ℕ) (t : Bool) : Type := {p : Fin 3 × Fin 3 // (p.1 : ℕ) + p.2 = i ∧ (t = false ∨ (p.1 : ℕ) = min i 2)}

abbrev Q2 (ϖ : (Fv w)ˣ) (t : Bool) (a : ℕ) : Type := IwahoriOrMaximalLevel₂ w t 2 ⧸ TameTaylorWilesSystems.cap (IwahoriOrMaximalLevel₂ w t 2) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ a)

abbrev CosetRepresentativeIndex (ϖ : (Fv w)ˣ) (R : Finset (Fv w)) (i : ℕ) (t : Bool) : Type :=
  Σ p : IndexPairsOfSum i t, Q2 ϖ t p.1.1 × Q2 ϖ t p.1.2 × (FreeEntryPositions p.1.1 p.1.2 → R)

def lv {ϖ : (Fv w)ˣ} {R : Finset (Fv w)} {i : ℕ} {t : Bool} (r : CosetRepresentativeIndex ϖ R i t) : Gv w 4 :=
  bd r.2.1.out.1 r.2.2.1.out.1

def BlockDiagonalDelta {ϖ : (Fv w)ˣ} {R : Finset (Fv w)} {i : ℕ} {t : Bool} (r : CosetRepresentativeIndex ϖ R i t) : Gv w 4 :=
  bd (d2 ϖ r.1.1.1) (d2 ϖ r.1.1.2)

def gr {ϖ : (Fv w)ˣ} {R : Finset (Fv w)} {i : ℕ} {t : Bool} (r : CosetRepresentativeIndex ϖ R i t) : Gv w 4 :=
  lv r * nU (FreeEntryMatrix R r.2.2.2) * BlockDiagonalDelta r

theorem mem_cap {G : Type} [Group G] (K : Subgroup G) (δ : G) (c : K) :
    c ∈ TameTaylorWilesSystems.cap K K δ ↔ δ⁻¹ * c.1 * δ ∈ K := by
  show c.1 ∈ K.map (MulAut.conj δ).toMonoidHom ↔ _
  constructor
  · rintro ⟨y, hy, e⟩
    rw [← e]; simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem out_eq {G : Type} [Group G] (K : Subgroup G) (δ : G) {x x' : K ⧸ TameTaylorWilesSystems.cap K K δ}
    (h : δ⁻¹ * ((x.out.1)⁻¹ * x'.out.1) * δ ∈ K) : x = x' := by
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' x']
  exact QuotientGroup.eq.2 ((mem_cap _ _ _).2 (by simpa using h))

theorem norm_det_mul₃ {n : ℕ} (g h : Gv w n) : ‖(g * h).val.det‖ = ‖g.val.det‖ * ‖h.val.det‖ := by
  rw [Units.val_mul, det_mul, norm_mul]

theorem norm_det_inv₃ {n : ℕ} (g : Gv w n) : ‖(g⁻¹).val.det‖ = ‖g.val.det‖⁻¹ := by
  have h := norm_det_mul₃ g⁻¹ g
  rw [inv_mul_cancel, Units.val_one, det_one, norm_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem norm_det_eq_one_of_mem_parahoric {t : Bool} {n : ℕ} {g : Gv w n} (h : g ∈ IwahoriOrMaximalLevel₂ w t n) : ‖g.val.det‖ = 1 := by
  have := PK_le_PK_false h
  rw [PK_false_eq_integralGL] at this
  exact SymplecticTransfer.norm_det_integralGLSubgroup this

theorem lvl {ϖ : (Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {t : Bool} {a a' : ℕ} (ha : a ≤ 2) (ha' : a' ≤ 2) {x x' : Gv w 2}
    (hx : x ∈ IwahoriOrMaximalLevel₂ w t 2) (hx' : x' ∈ IwahoriOrMaximalLevel₂ w t 2) (h : (x * d2 ϖ a)⁻¹ * (x' * d2 ϖ a') ∈ IwahoriOrMaximalLevel₂ w t 2) : a = a' := by
  have e := norm_det_eq_one_of_mem_parahoric h
  rw [norm_det_mul₃, norm_det_inv₃, norm_det_mul₃, norm_det_mul₃, norm_det_eq_one_of_mem_parahoric hx, norm_det_eq_one_of_mem_parahoric hx', one_mul, one_mul, d2_det ϖ ha, d2_det ϖ ha', norm_pow,
    norm_pow] at e
  have p0 : ‖ϖ.val‖ ^ a ≠ 0 := pow_ne_zero _ (nu_pos ϖ).ne'
  have e' : ‖ϖ.val‖ ^ a = ‖ϖ.val‖ ^ a' := by
    field_simp at e
    exact e.symm ▸ rfl
  exact pow_right_injective₀ (nu_pos ϖ) (nu_lt hϖ).ne e'

theorem gr_mem {ϖ : (Fv w)ˣ} {R : Finset (Fv w)} {i : ℕ} {t : Bool} (Bk : BlockParabolicLeviData (Fv w)) (r : CosetRepresentativeIndex ϖ R i t) :
    gr r ∈ Bk.P := mul_mem (mul_mem (bd_mem Bk _ _) (upperUnipotent_mem_parabolic Bk _)) (bd_mem Bk _ _)

theorem leviProjection_cosetRepresentative {ϖ : (Fv w)ˣ} {R : Finset (Fv w)} {i : ℕ} {t : Bool} (Bk : BlockParabolicLeviData (Fv w)) (r : CosetRepresentativeIndex ϖ R i t) :
    Bk.pr ⟨gr r, gr_mem Bk r⟩ = (r.2.1.out.1 * d2 ϖ r.1.1.1, r.2.2.1.out.1 * d2 ϖ r.1.1.2) := by
  have e : (⟨gr r, gr_mem Bk r⟩ : Bk.P) = ⟨_, bd_mem Bk r.2.1.out.1 r.2.2.1.out.1⟩ * ⟨_, upperUnipotent_mem_parabolic Bk (FreeEntryMatrix R r.2.2.2)⟩ *
      ⟨_, bd_mem Bk (d2 ϖ r.1.1.1) (d2 ϖ r.1.1.2)⟩ := rfl
  rw [e, map_mul, map_mul, leviProjection_blockDiagonal₂, leviProjection_blockDiagonal₂, pr_nU_eq_one, mul_one]
  rfl

theorem ent_conj (ϖ : (Fv w)ˣ) (a b : ℕ) (Z : Matrix (Fin 2) (Fin 2) (Fv w)) (j k : Fin 2) :
    (((d2 ϖ a)⁻¹).val * Z * (d2 ϖ b).val) j k = (e2 ϖ a j)⁻¹ * Z j k * e2 ϖ b k := by
  rw [d2_inv_val, d2_val, mul_diagonal, diagonal_mul]

theorem inj_r {ϖ : (Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {R : Finset (Fv w)} {i : ℕ} {t : Bool}
    (hR : ∀ a ∈ R, ∀ b ∈ R, ‖a - b‖ ≤ (qv w)⁻¹ → a = b) (Bk : BlockParabolicLeviData (Fv w)) (r s : CosetRepresentativeIndex ϖ R i t)
    (h : (gr r)⁻¹ * gr s ∈ IwahoriOrMaximalLevel₂ w t 4) : r = s := by
  have hX : ((⟨gr r, gr_mem Bk r⟩ : Bk.P)⁻¹ * ⟨gr s, gr_mem Bk s⟩).1 ∈ IwahoriOrMaximalLevel₂ w t 4 := h
  have hpr := levi_part_mem_PK Bk _ hX
  rw [map_mul, map_inv, leviProjection_cosetRepresentative, leviProjection_cosetRepresentative] at hpr
  obtain ⟨h1, h2⟩ := hpr
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv] at h1 h2
  obtain ⟨⟨⟨a, b⟩, hab⟩, x, y, Y⟩ := r
  obtain ⟨⟨⟨a', b'⟩, hab'⟩, x', y', Y'⟩ := s
  simp only at h1 h2
  obtain rfl : a = a' := Fin.ext (lvl hϖ (by omega) (by omega) x.out.2 x'.out.2 h1)
  obtain rfl : b = b' := Fin.ext (lvl hϖ (by omega) (by omega) y.out.2 y'.out.2 h2)
  obtain rfl : x = x' := out_eq _ _ (by
    have : (d2 ϖ a)⁻¹ * ((x.out.1)⁻¹ * x'.out.1) * d2 ϖ a = (x.out.1 * d2 ϖ a)⁻¹ * (x'.out.1 * d2 ϖ a) := by group
    rw [this]; exact h1)
  obtain rfl : y = y' := out_eq _ _ (by
    have : (d2 ϖ b)⁻¹ * ((y.out.1)⁻¹ * y'.out.1) * d2 ϖ b = (y.out.1 * d2 ϖ b)⁻¹ * (y'.out.1 * d2 ϖ b) := by group
    rw [this]; exact h2)
  have e : (gr (⟨⟨(a, b), hab⟩, x, y, Y⟩ : CosetRepresentativeIndex ϖ R i t))⁻¹ * gr (⟨⟨(a, b), hab'⟩, x, y, Y'⟩ : CosetRepresentativeIndex ϖ R i t) =
      nU (((d2 ϖ a)⁻¹).val * (FreeEntryMatrix R Y' - FreeEntryMatrix R Y) * (d2 ϖ b).val) := by
    rw [← bd_conj, sub_eq_add_neg, add_comm, ← upperUnipotent_mul₄, ← upperUnipotent_inv₃]
    simp only [gr, lv, BlockDiagonalDelta]
    group
  rw [e] at h
  have hint := fun j k : Fin 2 => ((mem_parahoric_iff_norm.1 h).1 (Fin.castAdd 2 j) (Fin.natAdd 2 k)).1
  simp only [upperUnipotent_val₇, blocks_apply_castAdd_natAdd, ent_conj] at hint
  have : Y = Y' := by
    funext ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    refine Subtype.ext (hR _ (Y _).2 _ (Y' _).2 ?_)
    have := hint j k
    have c1 : e2 ϖ a j = ϖ.val := by simp [e2, hj]
    have c2 : e2 ϖ b k = 1 := by simp [e2, not_lt.2 hk]
    have y1 : FreeEntryMatrix R Y j k = (Y (⟨j, hj⟩, ⟨k, hk⟩) : R) := by simp [FreeEntryMatrix, hj, hk]
    have y2 : FreeEntryMatrix R Y' j k = (Y' (⟨j, hj⟩, ⟨k, hk⟩) : R) := by simp [FreeEntryMatrix, hj, hk]
    rw [c1, c2, Matrix.sub_apply, y1, y2, mul_one, norm_mul, norm_inv] at this
    rw [norm_sub_rev, ← nu_unif hϖ]
    have p := nu_pos ϖ
    rw [inv_mul_le_iff₀ p, mul_one] at this
    exact this
  rw [this]

end ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
end
end
section
open Matrix NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl)
open SymplecticTransfer (qv IsIntegralMatrix₃)
open TameTaylorWilesSystems (Fv Gv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F}

theorem int_Z {ϖ : (Fv w)ˣ} {a b : ℕ} {Z : Matrix (Fin 2) (Fin 2) (Fv w)}
    (h1 : IsIntegralMatrix₃ w (bd (d2 ϖ a) (d2 ϖ b) * nU Z).val)
    (h2 : IsIntegralMatrix₃ w (ϖ.val • ((bd (d2 ϖ a) (d2 ϖ b) * nU Z)⁻¹).val)) (j k : Fin 2) :
    ‖e2 ϖ a j * Z j k‖ ≤ 1 ∧ ‖ϖ.val * (Z j k * (e2 ϖ b k)⁻¹)‖ ≤ 1 := by
  constructor
  · have := h1 (Fin.castAdd 2 j) (Fin.natAdd 2 k)
    simp only [Units.val_mul, bd_val, upperUnipotent_val₇, blk_mul, blocks_apply_castAdd_natAdd] at this
    simpa [d2_val, diagonal_mul] using this
  · have := h2 (Fin.castAdd 2 j) (Fin.natAdd 2 k)
    rw [_root_.mul_inv_rev, upperUnipotent_inv₃, bd_inv, Matrix.smul_apply] at this
    simp only [Units.val_mul, bd_val, upperUnipotent_val₇, blk_mul, blocks_apply_castAdd_natAdd] at this
    rw [d2_inv_val ϖ b] at this
    simpa [mul_diagonal] using this

theorem cov_r {ϖ : (Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {R : Finset (Fv w)} {i : ℕ} {t : Bool}
    (hR : ∀ x, ‖x‖ ≤ 1 → ∃ a ∈ R, ‖a - x‖ ≤ (qv w)⁻¹) (Bk : BlockParabolicLeviData (Fv w)) {T : Finset (Fin 4)}
    {κ k0 : Gv w 4} (hκ : κ ∈ IwahoriOrMaximalLevel₂ w t 4) (hk0 : k0 ∈ IwahoriOrMaximalLevel₂ w t 4) (p : Bk.P) (e : κ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ T = p.1 * k0)
    (ab : IndexPairsOfSum i t) {j1 j2 j3 j4 : Gv w 2} (h1 : j1 ∈ IwahoriOrMaximalLevel₂ w t 2) (h2 : j2 ∈ IwahoriOrMaximalLevel₂ w t 2) (h3 : j3 ∈ IwahoriOrMaximalLevel₂ w t 2)
    (h4 : j4 ∈ IwahoriOrMaximalLevel₂ w t 2) (hpr : Bk.pr p = (j1 * d2 ϖ ab.1.1 * j2, j3 * d2 ϖ ab.1.2 * j4)) :
    ∃ r : CosetRepresentativeIndex ϖ R i t, (gr r)⁻¹ * (κ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ T) ∈ IwahoriOrMaximalLevel₂ w t 4 := by
  set a : ℕ := (↑ab.1.1 : ℕ)
  set b : ℕ := (↑ab.1.2 : ℕ)
  let x₀ : Q2 ϖ t a := QuotientGroup.mk ⟨j1, h1⟩
  let y₀ : Q2 ϖ t b := QuotientGroup.mk ⟨j3, h3⟩
  obtain ⟨c1, hc1⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap (IwahoriOrMaximalLevel₂ w t 2) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ a)) (⟨j1, h1⟩ : IwahoriOrMaximalLevel₂ w t 2)
  obtain ⟨c3, hc3⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap (IwahoriOrMaximalLevel₂ w t 2) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ b)) (⟨j3, h3⟩ : IwahoriOrMaximalLevel₂ w t 2)
  set x : Gv w 2 := x₀.out.1 with hxd
  set y : Gv w 2 := y₀.out.1 with hyd
  have hx : x = j1 * c1.1.1 := congrArg Subtype.val hc1
  have hy : y = j3 * c3.1.1 := congrArg Subtype.val hc3
  have xK : x ∈ IwahoriOrMaximalLevel₂ w t 2 := x₀.out.2
  have yK : y ∈ IwahoriOrMaximalLevel₂ w t 2 := y₀.out.2
  have m1 := (mem_cap _ _ _).1 c1.2
  have m3 := (mem_cap _ _ _).1 c3.2
  set u : Gv w 2 := ((d2 ϖ a)⁻¹ * c1.1.1 * d2 ϖ a)⁻¹ * j2 with hu
  set v : Gv w 2 := ((d2 ϖ b)⁻¹ * c3.1.1 * d2 ϖ b)⁻¹ * j4 with hv
  have uK : u ∈ IwahoriOrMaximalLevel₂ w t 2 := mul_mem (inv_mem m1) h2
  have vK : v ∈ IwahoriOrMaximalLevel₂ w t 2 := mul_mem (inv_mem m3) h4
  let q : Bk.P := (⟨bd x y, bd_mem Bk x y⟩ : Bk.P)⁻¹ * p
  have hq : Bk.pr q = (d2 ϖ a * u, d2 ϖ b * v) := by
    simp only [q, map_mul, map_inv, leviProjection_blockDiagonal₂, hpr]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, Prod.fst_inv, hx, hu]; group
    · simp only [Prod.snd_mul, Prod.snd_inv, hy, hv]; group
  obtain ⟨Zb, hZ⟩ := P_decomp Bk q
  rw [hq] at hZ
  simp only at hZ
  set Z := u.val * Zb * (v⁻¹).val with hZd
  have e1 : bd u v * nU Zb = nU Z * bd u v := by
    have h0 := bd_conj u⁻¹ v⁻¹ Zb
    rw [bd_inv, inv_inv, inv_inv, ← hZd] at h0
    have h1 : bd u⁻¹ v⁻¹ * bd u v = 1 := by
      rw [bd_mul, inv_mul_cancel, inv_mul_cancel]
      exact Units.ext (by simp [blk_one])
    rw [← h0, mul_assoc _ (bd u⁻¹ v⁻¹), h1, mul_one]
  set D := bd (d2 ϖ a) (d2 ϖ b) with hD
  have f2 : q.1 = D * nU Z * bd u v := by
    rw [hZ, ← bd_mul, mul_assoc, e1, mul_assoc]
  have qv' : q.1 = (bd x y)⁻¹ * p.1 := rfl
  have e3 : D * nU Z = ((bd x y)⁻¹ * κ) * TameTaylorWilesSystems.diagonalPowerOnSet ϖ T * (k0⁻¹ * (bd u v)⁻¹) := by
    have : p.1 = κ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ T * k0⁻¹ := by rw [e]; group
    rw [show D * nU Z = q.1 * (bd u v)⁻¹ by rw [f2]; group, qv', this]; group
  obtain ⟨i1, i2⟩ := integral_of_mem_doubleCoset hϖ T (PK_le_PK_false (mul_mem (inv_mem (blockDiagonal_mem_parahoric xK yK)) hκ))
    (PK_le_PK_false (mul_mem (inv_mem hk0) (inv_mem (blockDiagonal_mem_parahoric uK vK)))) e3
  have iZ := int_Z (a := a) (b := b) i1 i2
  have ex : ∀ p : FreeEntryPositions a b, ∃ c ∈ R, ‖c - ϖ.val * Z p.1.1 p.2.1‖ ≤ (qv w)⁻¹ := fun p => hR _ (by
    have := (iZ p.1.1 p.2.1).2
    simpa [e2, not_lt.2 p.2.2] using this)
  choose rep repR hrep using ex
  let Y : FreeEntryPositions a b → R := fun p => ⟨rep p, repR p⟩
  refine ⟨⟨ab, x₀, y₀, Y⟩, ?_⟩
  have e4 : (gr (⟨ab, x₀, y₀, Y⟩ : CosetRepresentativeIndex ϖ R i t))⁻¹ * (κ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ T) =
      nU (Z + ((d2 ϖ a)⁻¹).val * (-(FreeEntryMatrix R Y)) * (d2 ϖ b).val) * bd u v * k0 := by
    rw [e, add_comm, ← upperUnipotent_mul₄, ← bd_conj, ← upperUnipotent_inv₃]
    have : p.1 = bd x y * (D * nU Z * bd u v) := by rw [← f2, qv']; group
    rw [this]
    simp only [gr, lv, BlockDiagonalDelta]
    rw [← hD, ← hxd, ← hyd]
    group
  rw [e4]
  refine mul_mem (mul_mem (upperUnipotent_mem_parahoric t fun j k => ?_) (blockDiagonal_mem_parahoric uK vK)) hk0
  rw [Matrix.add_apply, ent_conj]
  have hZ1 := iZ j k
  by_cases hj : j.val < a
  · by_cases hk : b ≤ k.val
    · have c1 : e2 ϖ a j = ϖ.val := by simp [e2, hj]
      have c2 : e2 ϖ b k = 1 := by simp [e2, not_lt.2 hk]
      have y1 : FreeEntryMatrix R Y j k = rep (⟨j, hj⟩, ⟨k, hk⟩) := by simp [FreeEntryMatrix, hj, hk, Y]
      have := hrep (⟨j, hj⟩, ⟨k, hk⟩)
      simp only at this
      rw [c1, c2, Matrix.neg_apply, y1, mul_one]
      have ne : ϖ.val ≠ 0 := ϖ.ne_zero
      have : Z j k + ϖ.val⁻¹ * -rep (⟨j, hj⟩, ⟨k, hk⟩) = ϖ.val⁻¹ * -(rep (⟨j, hj⟩, ⟨k, hk⟩) - ϖ.val * Z j k) := by
        field_simp; ring
      rw [this, norm_mul, norm_neg, norm_inv, nu_unif hϖ, inv_inv]
      have q0 : 0 < qv w := SymplecticTransfer.residueCard_pos₃ w
      calc _ ≤ qv w * (qv w)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ q0.ne'
    · have c2 : e2 ϖ b k = ϖ.val := by simp [e2, not_le.1 hk]
      have y1 : FreeEntryMatrix R Y j k = 0 := by simp [FreeEntryMatrix, hk]
      rw [Matrix.neg_apply, y1]
      have := hZ1.2
      rw [c2] at this
      have ne : ϖ.val ≠ 0 := ϖ.ne_zero
      have e' : ϖ.val * (Z j k * ϖ.val⁻¹) = Z j k := by field_simp
      rw [e'] at this
      simpa using this
  · have c1 : e2 ϖ a j = 1 := by simp [e2, hj]
    have y1 : FreeEntryMatrix R Y j k = 0 := by simp [FreeEntryMatrix, hj]
    rw [Matrix.neg_apply, y1]
    have := hZ1.1
    rw [c1] at this
    simpa using this

end ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
end
end
section
open Matrix NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl)
open SymplecticTransfer (qv IsIntegralMatrix₃)
open TameTaylorWilesSystems (Fv Gv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F}

theorem diagonalPowerOnSet_mul₂ {n : ℕ} (ϖ ε : (Fv w)ˣ) (S : Finset (Fin n)) :
    TameTaylorWilesSystems.diagonalPowerOnSet (ϖ * ε) S = TameTaylorWilesSystems.diagonalPowerOnSet ϖ S * TameTaylorWilesSystems.diagonalPowerOnSet ε S := by
  refine Units.ext ?_
  rw [Units.val_mul, diagonalPowerOnSet_val₂, diagonalPowerOnSet_val₂, diagonalPowerOnSet_val₂, diagonal_mul_diagonal]
  congr 1; funext i
  by_cases h : i ∈ S <;> simp [dv, h]

theorem diagonalPowerOnSet_mem_parahoric {n : ℕ} {ε : (Fv w)ˣ} (hε : ‖ε.val‖ = 1) (t : Bool) (S : Finset (Fin n)) :
    TameTaylorWilesSystems.diagonalPowerOnSet ε S ∈ IwahoriOrMaximalLevel₂ w t n := by
  refine mem_parahoric_iff_norm.2 ⟨fun i j => ⟨?_, ?_⟩, fun _ i j l => ?_⟩
  · rw [diagonalPowerOnSet_val₂, diagonal_apply]; split_ifs
    · unfold dv; split_ifs <;> simp [hε]
    · simp
  · rw [diagonalPowerOnSet_inv_val₂, diagonal_apply]; split_ifs
    · unfold dv; split_ifs <;> simp [hε]
    · simp
  · rw [diagonalPowerOnSet_val₂, diagonal_apply_ne _ l.ne']; simp

theorem cocharacter_indicator_eq_diagonalPowerOnSet {n : ℕ} (S : Finset (Fin n)) : SymplecticTransfer.tμ n w (LocalHarmonicAnalysis.Sph.ind S) = TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) S := Units.ext rfl

def S1 (S : Finset (Fin 4)) : Finset (Fin 2) := Finset.univ.filter fun j => (Fin.castAdd 2 j : Fin 4) ∈ S
def S2 (S : Finset (Fin 4)) : Finset (Fin 2) := Finset.univ.filter fun j => (Fin.natAdd 2 j : Fin 4) ∈ S

theorem card_S : ∀ S : Finset (Fin 4), (S1 S).card + (S2 S).card = S.card := by
  unfold S1 S2; decide

theorem first2_card {a : ℕ} (h : a ≤ 2) : (TameTaylorWilesSystems.firstS 2 a).card = a := by
  interval_cases a <;> decide

theorem card_finset_fin_two_le (S : Finset (Fin 2)) : S.card ≤ 2 := by
  simpa using Finset.card_le_univ S

theorem diag_mem_doubleCoset {ϖ ϖ₀ : (Fv w)ˣ} (h : ‖ϖ₀.val‖ = ‖ϖ.val‖) (S : Finset (Fin 2)) :
    ∃ j ∈ IwahoriOrMaximalLevel₂ w false 2, ∃ j' ∈ IwahoriOrMaximalLevel₂ w false 2, TameTaylorWilesSystems.diagonalPowerOnSet ϖ₀ S = j * d2 ϖ S.card * j' := by
  obtain ⟨k, hk, e⟩ := diagonalPowerOnSet_conj_perm ϖ (S := S) (T := TameTaylorWilesSystems.firstS 2 S.card) (first2_card (card_finset_fin_two_le S)).symm
  have hε : ‖(ϖ⁻¹ * ϖ₀).val‖ = 1 := by
    have : ‖ϖ.val‖ ≠ 0 := (nu_pos ϖ).ne'
    simp [h, this]
  refine ⟨k⁻¹, inv_mem hk, k * TameTaylorWilesSystems.diagonalPowerOnSet (ϖ⁻¹ * ϖ₀) S, mul_mem hk (diagonalPowerOnSet_mem_parahoric hε _ S), ?_⟩
  have : TameTaylorWilesSystems.diagonalPowerOnSet ϖ₀ S = TameTaylorWilesSystems.diagonalPowerOnSet ϖ S * TameTaylorWilesSystems.diagonalPowerOnSet (ϖ⁻¹ * ϖ₀) S := by rw [← diagonalPowerOnSet_mul₂]; simp
  rw [this, e, d2]; group

theorem lowerLeftBlock_eq_zero_of_uniT {u : Gv w 4} (hu : SymplecticTransfer.UniT u) : lowerLeftBlock u.val = 0 := by
  refine Matrix.ext fun i j => ?_
  exact (hu (Fin.natAdd 2 i) (Fin.castAdd 2 j) (castAdd_two_lt_natAdd_two j i).le).trans (one_apply_ne (castAdd_two_lt_natAdd_two j i).ne')

theorem cov_sph {ϖ : (Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {R : Finset (Fv w)} {i : ℕ} (hi : i ≤ 4)
    (hR : ∀ x, ‖x‖ ≤ 1 → ∃ a ∈ R, ‖a - x‖ ≤ (qv w)⁻¹) (Bk : BlockParabolicLeviData (Fv w)) {κ : Gv w 4}
    (hκ : κ ∈ IwahoriOrMaximalLevel₂ w false 4) : ∃ r : CosetRepresentativeIndex ϖ R i false, (gr r)⁻¹ * (κ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i)) ∈ IwahoriOrMaximalLevel₂ w false 4 := by
  set T := TameTaylorWilesSystems.firstS 4 i with hT
  set ϖ₀ := SymplecticTransfer.unif w with h0
  have n0 : ‖ϖ₀.val‖ = ‖ϖ.val‖ := by rw [nu_unif hϖ]; exact SymplecticTransfer.norm_unif (F := F) (v := w)
  obtain ⟨S, hS, u, hu, k', hk', e⟩ := LocalHarmonicAnalysis.Sph.cover (v := w) T (k := κ) (by rw [← PK_false_eq_integralGL]; exact hκ)
  rw [← PK_false_eq_integralGL] at hk'
  have hε : ‖(ϖ₀⁻¹ * ϖ).val‖ = 1 := by
    have : ‖ϖ₀.val‖ ≠ 0 := by rw [n0]; exact (nu_pos ϖ).ne'
    simp [n0.symm, this]
  have hd : TameTaylorWilesSystems.diagonalPowerOnSet ϖ T = TameTaylorWilesSystems.diagonalPowerOnSet ϖ₀ T * TameTaylorWilesSystems.diagonalPowerOnSet (ϖ₀⁻¹ * ϖ) T := by rw [← diagonalPowerOnSet_mul₂]; simp
  rw [cocharacter_indicator_eq_diagonalPowerOnSet, cocharacter_indicator_eq_diagonalPowerOnSet, ← h0] at e
  have hK : u ∈ IwahoriOrMaximalLevel₂ w false 4 := by rw [PK_false_eq_integralGL]; exact hu.2
  have huP : u ∈ Bk.P := (mem_P Bk).2 (lowerLeftBlock_eq_zero_of_uniT hu.1)
  have hb : TameTaylorWilesSystems.diagonalPowerOnSet ϖ₀ S = bd (TameTaylorWilesSystems.diagonalPowerOnSet ϖ₀ (S1 S)) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ₀ (S2 S)) :=
    (blockDiagonal_diagonalPowerOnSet ϖ₀ (fun j => by simp [S1]) (fun j => by simp [S2])).symm
  obtain ⟨j1, m1, j2, m2, f1⟩ := diag_mem_doubleCoset n0 (S1 S)
  obtain ⟨j3, m3, j4, m4, f2⟩ := diag_mem_doubleCoset n0 (S2 S)
  obtain ⟨p1, p2⟩ := levi_part_mem_PK Bk ⟨u, huP⟩ hK
  let p : Bk.P := ⟨u, huP⟩ * ⟨_, bd_mem Bk (TameTaylorWilesSystems.diagonalPowerOnSet ϖ₀ (S1 S)) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ₀ (S2 S))⟩
  have hsum : (S1 S).card + (S2 S).card = i := by rw [card_S, hS, hT, first_card hi]
  have ca : (S1 S).card < 3 := Nat.lt_succ_of_le (card_finset_fin_two_le _)
  have cb : (S2 S).card < 3 := Nat.lt_succ_of_le (card_finset_fin_two_le _)
  let ab : IndexPairsOfSum i false := ⟨(⟨_, ca⟩, ⟨_, cb⟩), hsum, Or.inl rfl⟩
  refine cov_r hϖ hR Bk hκ (k0 := k' * TameTaylorWilesSystems.diagonalPowerOnSet (ϖ₀⁻¹ * ϖ) T) (mul_mem hk' (diagonalPowerOnSet_mem_parahoric hε _ T)) p ?_ ab
    (mul_mem p1 m1) m2 (mul_mem p2 m3) m4 ?_
  · show κ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ T = u * bd _ _ * _
    rw [← hb, hd, ← mul_assoc, e]; group
  · simp only [p, map_mul, leviProjection_blockDiagonal₂]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, ab]; rw [f1]; group
    · simp only [Prod.snd_mul, ab]; rw [f2]; group

end ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
end
end
section
open Matrix NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl)
open SymplecticTransfer (qv IsIntegralMatrix₃)
open TameTaylorWilesSystems (Fv Gv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F}

theorem sum_lt' {ι : Type} {s : Finset ι} {f : ι → Fv w} (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp
  · obtain ⟨i, a, b⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ne f
    exact b.trans_lt (h i a)

theorem norm_mul_lt_one_of_le_of_lt {x y : Fv w} (h : ‖x‖ ≤ 1 ∧ ‖y‖ < 1 ∨ ‖x‖ < 1 ∧ ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact (mul_le_of_le_one_left (norm_nonneg _) a).trans_lt b
  · exact (mul_le_of_le_one_right (norm_nonneg _) b).trans_lt a

theorem sub_one' {x y : Fv w} (hx : ‖x‖ = 1) (hy : ‖y‖ < 1) : ‖x - y‖ = 1 := by
  have h1 : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le hx.le (by rw [norm_neg]; exact hy.le))
  refine le_antisymm h1 ?_
  by_contra h
  have h2 := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel, hx] at h2
  exact absurd h2 (not_le.2 (max_lt (not_le.1 h) hy))

theorem norm_diag_eq_one_of_mem_iwahori₃ {n : ℕ} {κ : Gv w n} (h : κ ∈ IwahoriOrMaximalLevel₂ w true n) (j : Fin n) : ‖κ.val j j‖ = 1 := by
  have a := mem_parahoric_iff_norm.1 h
  have b := mem_parahoric_iff_norm.1 (inv_mem h)
  have e : ∑ l, κ.val j l * (κ⁻¹).val l j = 1 := by
    have h0 : κ.val * (κ⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have := congrFun (congrFun h0 j) j
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at e
  have hs : ‖∑ l ∈ Finset.univ.erase j, κ.val j l * (κ⁻¹).val l j‖ < 1 := sum_lt' fun l hl => by
    have ne := Finset.ne_of_mem_erase hl
    rcases lt_or_gt_of_ne ne with c | c
    · exact norm_mul_lt_one_of_le_of_lt (Or.inr ⟨a.2 rfl j l c, (a.1 _ _).2⟩)
    · exact norm_mul_lt_one_of_le_of_lt (Or.inl ⟨(a.1 _ _).1, b.2 rfl l j c⟩)
  have e' : κ.val j j * (κ⁻¹).val j j = 1 - ∑ l ∈ Finset.univ.erase j, κ.val j l * (κ⁻¹).val l j := by
    rw [← e]; ring
  have n1 : ‖κ.val j j‖ * ‖(κ⁻¹).val j j‖ = 1 := by rw [← norm_mul, e', sub_one' (x := (1 : Fv w)) norm_one hs]
  refine le_antisymm (a.1 _ _).1 ?_
  by_contra c
  have := mul_lt_mul'' (not_le.1 c) (lt_of_le_of_ne (a.1 j j).2 fun x => by
    rw [x, mul_one] at n1; exact (not_le.1 c).ne n1) (norm_nonneg _) (norm_nonneg _)
  rw [n1] at this; simp at this

def lowerUnipotentBlock₄ (E : Matrix (Fin 2) (Fin 2) (Fv w)) : Gv w 4 :=
  ⟨blk 1 0 E 1, blk 1 0 (-E) 1, by simp [blk_mul, blk_one], by simp [blk_mul, blk_one]⟩

theorem lowerUnipotent_val₅ (E : Matrix (Fin 2) (Fin 2) (Fv w)) : (lowerUnipotentBlock₄ E).val = blk 1 0 E 1 := rfl
theorem nL_inv_eq_nL_neg (E : Matrix (Fin 2) (Fin 2) (Fv w)) : (lowerUnipotentBlock₄ E)⁻¹ = lowerUnipotentBlock₄ (-E) := Units.ext rfl

theorem nL_mem_PK_of_norm_lt_one {E : Matrix (Fin 2) (Fin 2) (Fv w)} (h : ∀ i j, ‖E i j‖ < 1) : lowerUnipotentBlock₄ E ∈ IwahoriOrMaximalLevel₂ w true 4 := by
  refine mem_parahoric_iff_norm.2 ⟨fun i j => ⟨?_, ?_⟩, fun _ i j l => ?_⟩
  · exact int_blk one_int zero_int (fun i j => (h i j).le) one_int i j
  · exact int_blk one_int zero_int (fun i j => by simpa using (h i j).le) one_int i j
  · rw [lowerUnipotent_val₅]
    rcases fin4_eq i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases fin4_eq j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [blk_cc, one_apply_ne (by rintro rfl; exact lt_irrefl _ l)]; simp
    · exact absurd l (not_lt.2 (castAdd_two_lt_natAdd_two i j).le)
    · rw [blocks_apply_natAdd_castAdd]; exact h i j
    · rw [blk_nn, one_apply_ne (by rintro rfl; exact lt_irrefl _ l)]; simp

theorem blockDiagonal_conj_lowerUnipotent₂ (a d : Gv w 2) (E : Matrix (Fin 2) (Fin 2) (Fv w)) :
    (bd a d)⁻¹ * lowerUnipotentBlock₄ E * bd a d = lowerUnipotentBlock₄ ((d⁻¹).val * E * a.val) := by
  refine Units.ext ?_
  simp only [Units.val_mul, bd_inv, bd_val, lowerUnipotent_val₅, blk_mul]
  simp [Matrix.mul_assoc]

theorem lr_entry (κ : Gv w 4) (i j : Fin 2) : lowerRightBlock₂ κ.val i j = κ.val (Fin.natAdd 2 i) (Fin.natAdd 2 j) := rfl
theorem lowerLeftBlock_apply₂ (κ : Gv w 4) (i j : Fin 2) : lowerLeftBlock κ.val i j = κ.val (Fin.natAdd 2 i) (Fin.castAdd 2 j) := rfl

theorem lowerLeftBlock_mul_blocks (g : Matrix (Fin 4) (Fin 4) (Fv w)) (A B C D : Matrix (Fin 2) (Fin 2) (Fv w)) :
    lowerLeftBlock (g * blk A B C D) = lowerLeftBlock g * A + lowerRightBlock₂ g * C := by
  conv_lhs => rw [← blk_eta g]
  rw [blk_mul, lowerLeftBlock_blocks]

theorem lr_det {κ : Gv w 4} (h : κ ∈ IwahoriOrMaximalLevel₂ w true 4) : ‖(lowerRightBlock₂ κ.val).det‖ = 1 := by
  have a := mem_parahoric_iff_norm.1 h
  have d00 : ‖lowerRightBlock₂ κ.val 0 0‖ = 1 := by rw [lr_entry]; exact norm_diag_eq_one_of_mem_iwahori₃ h _
  have d11 : ‖lowerRightBlock₂ κ.val 1 1‖ = 1 := by rw [lr_entry]; exact norm_diag_eq_one_of_mem_iwahori₃ h _
  have d10 : ‖lowerRightBlock₂ κ.val 1 0‖ < 1 := by
    rw [lr_entry]; exact a.2 rfl _ _ (nn_lt.2 Fin.zero_lt_one)
  have d01 : ‖lowerRightBlock₂ κ.val 0 1‖ ≤ 1 := by rw [lr_entry]; exact (a.1 _ _).1
  rw [det_fin_two]
  exact sub_one' (by rw [norm_mul, d00, d11, one_mul]) (norm_mul_lt_one_of_le_of_lt (Or.inl ⟨d01, d10⟩))

theorem schur {κ : Gv w 4} (Bk : BlockParabolicLeviData (Fv w)) (h : κ ∈ IwahoriOrMaximalLevel₂ w true 4) :
    ∃ E : Matrix (Fin 2) (Fin 2) (Fv w), (∀ i j, ‖E i j‖ < 1) ∧ κ * lowerUnipotentBlock₄ (-E) ∈ Bk.P := by
  have a := mem_parahoric_iff_norm.1 h
  have dd := lr_det h
  have d0 : (lowerRightBlock₂ κ.val).det ≠ 0 := fun e => by rw [e] at dd; simp at dd
  obtain ⟨dG, hdG⟩ : ∃ dG : Gv w 2, dG.val = lowerRightBlock₂ κ.val := ⟨GeneralLinearGroup.mkOfDetNeZero _ d0, rfl⟩
  have dK : dG ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => by
    rw [hdG, lr_entry]; exact (a.1 _ _).1, by rw [hdG]; exact dd⟩
  have di := (SymplecticTransfer.mem_integralGLSubgroup.1 dK).2
  have c1 : ∀ i j, ‖lowerLeftBlock κ.val i j‖ < 1 := fun i j => by rw [lowerLeftBlock_apply₂]; exact a.2 rfl _ _ (castAdd_two_lt_natAdd_two j i)
  refine ⟨(dG⁻¹).val * lowerLeftBlock κ.val, fun i j => ?_, (mem_P Bk).2 ?_⟩
  · rw [mul_apply]
    exact sum_lt' fun l _ => norm_mul_lt_one_of_le_of_lt (Or.inl ⟨di i l, c1 l j⟩)
  · rw [Units.val_mul, lowerUnipotent_val₅, lowerLeftBlock_mul_blocks, Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc, ← hdG, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.one_mul, add_neg_cancel]

theorem exists_cosetRepresentative_iwahori {ϖ : (Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {R : Finset (Fv w)} {i : ℕ} (hi : i ≤ 4)
    (hR : ∀ x, ‖x‖ ≤ 1 → ∃ a ∈ R, ‖a - x‖ ≤ (qv w)⁻¹) (Bk : BlockParabolicLeviData (Fv w)) {κ : Gv w 4}
    (hκ : κ ∈ IwahoriOrMaximalLevel₂ w true 4) : ∃ r : CosetRepresentativeIndex ϖ R i true, (gr r)⁻¹ * (κ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i)) ∈ IwahoriOrMaximalLevel₂ w true 4 := by
  obtain ⟨E, hE, hP⟩ := schur Bk hκ
  set m := κ * lowerUnipotentBlock₄ (-E) with hm
  have mK : m ∈ IwahoriOrMaximalLevel₂ w true 4 := mul_mem hκ (by rw [← nL_inv_eq_nL_neg]; exact inv_mem (nL_mem_PK_of_norm_lt_one hE))
  have ka : min i 2 < 3 := by omega
  have kb : i - min i 2 < 3 := by omega
  let ab : IndexPairsOfSum i true := ⟨(⟨_, ka⟩, ⟨_, kb⟩), by simp only []; omega, Or.inr rfl⟩
  set a := min i 2 with ha
  set b := i - a with hb
  have hδ : TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i) = bd (d2 ϖ a) (d2 ϖ b) := by
    rw [bd_d2 ϖ (by omega), Sab_first (by omega) rfl]
  obtain ⟨p1, p2⟩ := levi_part_mem_PK Bk ⟨m, hP⟩ mK
  let p : Bk.P := ⟨m, hP⟩ * ⟨_, bd_mem Bk (d2 ϖ a) (d2 ϖ b)⟩
  refine cov_r hϖ hR Bk hκ (k0 := (bd (d2 ϖ a) (d2 ϖ b))⁻¹ * lowerUnipotentBlock₄ E * bd (d2 ϖ a) (d2 ϖ b)) ?_ p ?_ ab
    p1 (one_mem _) p2 (one_mem _) ?_
  · rw [blockDiagonal_conj_lowerUnipotent₂]
    refine nL_mem_PK_of_norm_lt_one fun j k => ?_
    rw [d2_inv_val, d2_val, mul_diagonal, diagonal_mul, norm_mul, norm_mul, norm_inv]
    by_cases hj : j.val < b
    · have c1 : e2 ϖ b j = ϖ.val := by simp [e2, hj]
      have c2 : e2 ϖ a k = ϖ.val := by
        have : k.val < a := by omega
        simp [e2, this]
      rw [c1, c2, mul_comm (‖ϖ.val‖)⁻¹, mul_assoc, inv_mul_cancel₀ (nu_pos ϖ).ne', mul_one]
      exact hE j k
    · have c1 : e2 ϖ b j = 1 := by simp [e2, hj]
      have c2 : ‖e2 ϖ a k‖ ≤ 1 := by rw [← dv_firstS_eq_e2]; exact norm_dv_le_one hϖ _ k
      rw [c1, norm_one, inv_one, one_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) c2).trans_lt (hE j k)
  · show κ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i) = m * bd _ _ * _
    rw [hδ, hm, ← nL_inv_eq_nL_neg]; group
  · simp only [p, map_mul, leviProjection_blockDiagonal₂]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, mul_one]; rfl
    · simp only [Prod.snd_mul, mul_one]; rfl

end ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
end
end
section
open Matrix NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl)
open SymplecticTransfer (qv IsIntegralMatrix₃)
open TameTaylorWilesSystems (Fv Gv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {S : Type} [CommRing S]

theorem finite_cosetQuotient_gl_two (ϖ : (Fv w)ˣ) (t : Bool) (a : ℕ) : Finite (Q2 ϖ t a) := by
  cases t
  · exact (TameTaylorWilesSystems.finIdx F w 2 (fun _ => 0) (fun _ => 0) (d2 ϖ a)).1
  · exact (TameTaylorWilesSystems.finIdx F w 2 (fun i => i.val) (fun i => i.val) (d2 ϖ a)).1

instance fintype_Q2 (ϖ : (Fv w)ˣ) (t : Bool) (a : ℕ) : Fintype (Q2 ϖ t a) :=
  have := finite_cosetQuotient_gl_two ϖ t a
  Fintype.ofFinite _

theorem norm_Ym_le_one {R : Finset (Fv w)} (hR : ∀ a ∈ R, ‖a‖ ≤ 1) {a b : ℕ} (Y : FreeEntryPositions a b → R) (j k : Fin 2) :
    ‖FreeEntryMatrix R Y j k‖ ≤ 1 := by
  unfold FreeEntryMatrix; split_ifs
  · exact hR _ (Y _).2
  · simp

theorem upperUnipotent_mul_blockDiagonal_diag (Y : Matrix (Fin 2) (Fin 2) (Fv w)) (a d : Gv w 2) (i : Fin 4) :
    (nU Y * bd a d).val i i = (bd a d).val i i := by
  simp only [Units.val_mul, upperUnipotent_val₇, bd_val, blk_mul]
  rcases fin4_eq i with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp only [blk_cc]; simp
  · simp only [blk_nn]; simp

theorem diag_conj (ϖ : (Fv w)ˣ) (T : Finset (Fin 4)) (c : Gv w 4) (i : Fin 4) :
    ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ T)⁻¹ * c * TameTaylorWilesSystems.diagonalPowerOnSet ϖ T).val i i = c.val i i := by
  rw [Units.val_mul, Units.val_mul, diagonalPowerOnSet_inv_val₂, diagonalPowerOnSet_val₂, mul_diagonal, diagonal_mul]
  have : dv ϖ T i ≠ 0 := by
    unfold dv; split_ifs
    · exact ϖ.ne_zero
    · exact one_ne_zero
  field_simp

theorem part1 {ϖ : (Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {R : Finset (Fv w)} {i : ℕ} {t : Bool} (hi : i ≤ 4)
    (hR1 : ∀ a ∈ R, ‖a‖ ≤ 1) (hR2 : ∀ x, ‖x‖ ≤ 1 → ∃ a ∈ R, ‖a - x‖ ≤ (qv w)⁻¹)
    (hR3 : ∀ a ∈ R, ∀ b ∈ R, ‖a - b‖ ≤ (qv w)⁻¹ → a = b) (Bk : BlockParabolicLeviData (Fv w)) (L : Level S (Gv w 4))
    (hK : L.K = IwahoriOrMaximalLevel₂ w t 4)
    (hD : ∀ g ∈ L.K, ∀ g' ∈ L.K, (∀ i, g.val i i = g'.val i i) → L.chi g = L.chi g') :
    L.hk (MonoidHom.id _) L.K (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i)) -
      ∑ r : CosetRepresentativeIndex ϖ R i t, MonoidAlgebra.single (gr r) (L.chi (lv r)⁻¹) ∈ L.ideal := by
  have ex : ∀ r : CosetRepresentativeIndex ϖ R i t, ∃ k ∈ IwahoriOrMaximalLevel₂ w t 4, BlockDiagonalDelta r = k⁻¹ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i) * k := fun r => by
    have h2 : ((r.1.1.1 : Fin 3) : ℕ) ≤ 2 := by omega
    have h3 : ((r.1.1.2 : Fin 3) : ℕ) ≤ 2 := by omega
    have h4 := r.1.2.1
    cases t
    · obtain ⟨k, hk, e⟩ := diagonalPowerOnSet_conj_perm ϖ (S := Sab r.1.1.1 r.1.1.2) (T := TameTaylorWilesSystems.firstS 4 i)
        (by rw [Sab_card h2 h3, first_card hi, h4])
      exact ⟨k, hk, by rw [← e]; exact bd_d2 ϖ h2⟩
    · refine ⟨1, one_mem _, ?_⟩
      have := r.1.2.2.resolve_left (by simp)
      rw [inv_one, one_mul, mul_one, ← Sab_first h4 this]
      exact bd_d2 ϖ h2
  choose kk hkk ekk using ex
  have hlv : ∀ r : CosetRepresentativeIndex ϖ R i t, lv r ∈ IwahoriOrMaximalLevel₂ w t 4 := fun r => blockDiagonal_mem_parahoric r.2.1.out.2 r.2.2.1.out.2
  have hnu : ∀ r : CosetRepresentativeIndex ϖ R i t, nU (FreeEntryMatrix R r.2.2.2) ∈ IwahoriOrMaximalLevel₂ w t 4 := fun r => upperUnipotent_mem_parahoric t (norm_Ym_le_one hR1 _)
  have main := hecke_sub_sum_representatives_mem_ideal L (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i)) (ι := CosetRepresentativeIndex ϖ R i t) gr
    (fun r => lv r * nU (FreeEntryMatrix R r.2.2.2) * (kk r)⁻¹) kk
    (fun r => by rw [hK]; exact mul_mem (mul_mem (hlv r) (hnu r)) (inv_mem (hkk r)))
    (fun r => by rw [hK]; exact hkk r)
    (fun r => by
      show lv r * nU (FreeEntryMatrix R r.2.2.2) * BlockDiagonalDelta r = _
      rw [ekk]; group)
    (fun r s h => inj_r hϖ hR3 Bk r s (by rw [← hK]; exact h))
    (fun x hx => by
      rw [hK] at hx ⊢
      cases t
      · exact cov_sph hϖ hi hR2 Bk hx
      · exact exists_cosetRepresentative_iwahori hϖ hi hR2 Bk hx)
    (fun c hc hc' => hD _ hc' _ hc (diag_conj ϖ _ c))
  refine (congrArg (· ∈ L.ideal) (congrArg (_ - ·) (Finset.sum_congr rfl fun r _ => ?_))).mpr main
  congr 1
  have m1 : (kk r) ∈ L.K := by rw [hK]; exact hkk r
  have m2 : (nU (FreeEntryMatrix R r.2.2.2))⁻¹ * (lv r)⁻¹ ∈ L.K := by
    rw [hK]; exact mul_mem (inv_mem (hnu r)) (inv_mem (hlv r))
  have m3 : (lv r)⁻¹ ∈ L.K := by rw [hK]; exact inv_mem (hlv r)
  have e1 : (lv r * nU (FreeEntryMatrix R r.2.2.2) * (kk r)⁻¹)⁻¹ = kk r * ((nU (FreeEntryMatrix R r.2.2.2))⁻¹ * (lv r)⁻¹) := by group
  rw [e1, chi_mul L m1 m2, hD _ m2 _ m3 fun i => by
    rw [upperUnipotent_inv₃]; show _ = _
    have := upperUnipotent_mul_blockDiagonal_diag (-FreeEntryMatrix R r.2.2.2) (r.2.1.out.1)⁻¹ (r.2.2.1.out.1)⁻¹ i
    rw [← bd_inv] at this
    exact this]
  have := chi_inv_mul L m1
  linear_combination (-L.chi (lv r)⁻¹) * this

end ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
end
end
section
open Matrix NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl)
open SymplecticTransfer (qv IsIntegralMatrix₃)
open TameTaylorWilesSystems (Fv Gv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {S : Type} [CommRing S]

theorem mapDomain_finset_sum₃ {A B ι : Type} [Group A] [Group B] (f : A → B) (s : Finset ι) (g : ι → MonoidAlgebra S A) :
    MonoidAlgebra.mapDomain f (∑ r ∈ s, g r) = ∑ r ∈ s, MonoidAlgebra.mapDomain f (g r) := by
  induction s using Finset.induction_on with
  | empty => simp [MonoidAlgebra.mapDomain_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.mapDomain_add, ih]

theorem H_eq (M : Level S (Gv w 2 × Gv w 2)) (ϖ : (Fv w)ˣ) (t : Bool) (a b : ℕ) :
    M.hk (MonoidHom.inl _ _) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ a) * M.hk (MonoidHom.inr _ _) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ b) =
    ∑ x : Q2 ϖ t a, ∑ y : Q2 ϖ t b, MonoidAlgebra.single (x.out.1 * d2 ϖ a, y.out.1 * d2 ϖ b)
      (M.chi (x.out.1⁻¹, 1) * M.chi (1, y.out.1⁻¹)) := by
  unfold Level.hk
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [MonoidAlgebra.single_mul_single]
  congr 1
  simp

theorem sum_AB {A : Type} [AddCommMonoid A] (i : ℕ) (t : Bool) (G : ℕ → ℕ → A) :
    ∑ p : IndexPairsOfSum i t, G p.1.1 p.1.2 = ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
      if a + b = i ∧ (t = false ∨ a = min i 2) then G a b else 0 := by
  rw [Finset.sum_range]
  simp_rw [Finset.sum_range]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) (fun p : Fin 3 × Fin 3 => G p.1 p.2)).symm

theorem card_freeEntryPositions : ∀ a b : Fin 3, Fintype.card (FreeEntryPositions a b) = a * (2 - b) := by decide

theorem part2 {ϖ : (Fv w)ˣ} {R : Finset (Fv w)} {i : ℕ} {t : Bool} (hq : R.card = Ideal.absNorm w.asIdeal)
    (Bk : BlockParabolicLeviData (Fv w)) (L : Level S (Gv w 4)) (M : Level S (Gv w 2 × Gv w 2)) (hK : L.K = IwahoriOrMaximalLevel₂ w t 4)
    (hM : M.K = (IwahoriOrMaximalLevel₂ w t 2).prod (IwahoriOrMaximalLevel₂ w t 2)) (hc : ∀ k : Bk.P, k.1 ∈ L.K → M.chi (Bk.pr k) = L.chi k.1) :
    ∑ r : CosetRepresentativeIndex ϖ R i t, MonoidAlgebra.single (Bk.pr ⟨gr r, gr_mem Bk r⟩) (L.chi (lv r)⁻¹) =
    ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
      (if a + b = i ∧ (t = false ∨ a = min i 2) then ((Ideal.absNorm w.asIdeal : S) ^ (a * (2 - b))) else 0) •
        (M.hk (MonoidHom.inl _ _) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ a) * M.hk (MonoidHom.inr _ _) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ b)) := by
  have term : ∀ (p : IndexPairsOfSum i t) (x : Q2 ϖ t p.1.1) (y : Q2 ϖ t p.1.2) (Y : FreeEntryPositions p.1.1 p.1.2 → R),
      MonoidAlgebra.single (Bk.pr ⟨gr (⟨p, x, y, Y⟩ : CosetRepresentativeIndex ϖ R i t), gr_mem Bk _⟩)
        (L.chi (lv (⟨p, x, y, Y⟩ : CosetRepresentativeIndex ϖ R i t))⁻¹) =
      MonoidAlgebra.single (x.out.1 * d2 ϖ p.1.1, y.out.1 * d2 ϖ p.1.2)
        (M.chi (x.out.1⁻¹, 1) * M.chi (1, y.out.1⁻¹)) := fun p x y Y => by
    rw [leviProjection_cosetRepresentative]
    congr 1
    have hx : (x.out.1)⁻¹ ∈ IwahoriOrMaximalLevel₂ w t 2 := inv_mem x.out.2
    have hy : (y.out.1)⁻¹ ∈ IwahoriOrMaximalLevel₂ w t 2 := inv_mem y.out.2
    have h1 : ((x.out.1)⁻¹, (1 : Gv w 2)) ∈ M.K := by rw [hM]; exact ⟨hx, one_mem _⟩
    have h2 : ((1 : Gv w 2), (y.out.1)⁻¹) ∈ M.K := by rw [hM]; exact ⟨one_mem _, hy⟩
    rw [← chi_mul M h1 h2]
    have h3 := hc ⟨bd (x.out.1)⁻¹ (y.out.1)⁻¹, bd_mem Bk _ _⟩ (by rw [hK]; exact blockDiagonal_mem_parahoric hx hy)
    rw [leviProjection_blockDiagonal₂] at h3
    simpa [lv, bd_inv] using h3.symm
  have step : ∑ r : CosetRepresentativeIndex ϖ R i t, MonoidAlgebra.single (Bk.pr ⟨gr r, gr_mem Bk r⟩) (L.chi (lv r)⁻¹) =
      ∑ p : IndexPairsOfSum i t, ((Ideal.absNorm w.asIdeal : S) ^ ((p.1.1 : ℕ) * (2 - (p.1.2 : ℕ)))) •
        (M.hk (MonoidHom.inl _ _) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ p.1.1) * M.hk (MonoidHom.inr _ _) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ p.1.2)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, term, Finset.sum_const, Finset.card_univ, H_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.card_fun, Fintype.card_coe, card_freeEntryPositions, hq, ← Nat.cast_smul_eq_nsmul S, Nat.cast_pow]
  rw [step]
  have := sum_AB i t (fun a b => ((Ideal.absNorm w.asIdeal : S) ^ (a * (2 - b))) •
    (M.hk (MonoidHom.inl _ _) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ a) * M.hk (MonoidHom.inr _ _) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ b)))
  rw [this]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem sat_main {ϖ : (Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {i : ℕ} {t : Bool} (hi : i ≤ 4) (Bk : BlockParabolicLeviData (Fv w))
    (L : Level S (Gv w 4)) (M : Level S (Gv w 2 × Gv w 2)) (hK : L.K = IwahoriOrMaximalLevel₂ w t 4)
    (hM : M.K = (IwahoriOrMaximalLevel₂ w t 2).prod (IwahoriOrMaximalLevel₂ w t 2)) (hc : ∀ k : Bk.P, k.1 ∈ L.K → M.chi (Bk.pr k) = L.chi k.1)
    (hD : ∀ g ∈ L.K, ∀ g' ∈ L.K, (∀ i, g.val i i = g'.val i i) → L.chi g = L.chi g') :
    ∃ o : MonoidAlgebra S Bk.P,
      L.hk (MonoidHom.id _) L.K (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i)) - MonoidAlgebra.mapDomain Bk.P.subtype o ∈ L.ideal ∧
      MonoidAlgebra.mapDomain Bk.pr o - ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
        (if a + b = i ∧ (t = false ∨ a = min i 2) then ((Ideal.absNorm w.asIdeal : S) ^ (a * (2 - b))) else 0) •
          (M.hk (MonoidHom.inl _ _) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ a) * M.hk (MonoidHom.inr _ _) (IwahoriOrMaximalLevel₂ w t 2) (d2 ϖ b)) ∈ M.ideal := by
  obtain ⟨R, hc0, hR1, hR2, hR3⟩ := DefiniteUnitaryGroup.sat_res w
  have hq : R.card = Ideal.absNorm w.asIdeal := Nat.cast_injective (R := ℝ) hc0
  refine ⟨∑ r : CosetRepresentativeIndex ϖ R i t, MonoidAlgebra.single ⟨gr r, gr_mem Bk r⟩ (L.chi (lv r)⁻¹), ?_, ?_⟩
  · rw [mapDomain_finset_sum₃]
    simp only [MonoidAlgebra.mapDomain_single]
    exact part1 hϖ hi hR1 hR2 hR3 Bk L hK hD
  · rw [mapDomain_finset_sum₃]
    simp only [MonoidAlgebra.mapDomain_single]
    rw [part2 hq Bk L M hK hM hc, sub_self]
    exact zero_mem _

end ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
end
end
section
open Matrix NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv Gv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace IwahoriLevelLeviDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F}

theorem Kx_ne_Iw_four : TameTaylorWilesSystems.Kx w 4 ≠ TameTaylorWilesSystems.IwahoriSubgroup₃ w 4 := fun e => by
  have h1 : SymplecticTransfer.permGL (Fv w) (Equiv.swap 0 1) ∈ IwahoriOrMaximalLevel₂ w false 4 := by
    rw [PK_false_eq_integralGL]; exact SymplecticTransfer.permGL_mem _
  have h2 : SymplecticTransfer.permGL (Fv w) (Equiv.swap 0 1) ∈ IwahoriOrMaximalLevel₂ w true 4 := by
    rw [PK_true_eq_Iw, ← e]; exact h1
  have h3 := (mem_parahoric_iff_norm.1 h2).2 rfl 1 0 (by decide)
  have h4 : (SymplecticTransfer.permGL (Fv w) (Equiv.swap (0 : Fin 4) 1)).val 1 0 = 1 := by
    have := SymplecticTransfer.mul_permGL (A := Fv w) (Equiv.swap (0 : Fin 4) 1) 1 1 0
    rw [one_mul, Equiv.swap_apply_left] at this
    simpa using this
  rw [h4, norm_one] at h3
  exact lt_irrefl _ h3

end IwahoriLevelLeviDecomposition
open IwahoriLevelLeviDecomposition in
theorem locSat (h : LocComm) : LocSat := by
  intro F _ _ w S _ Bk L M e ϖ J i hL hϖ hi hJ hM hc
  by_cases hx : L.K = TameTaylorWilesSystems.Kx w 4
  · rw [if_pos hx] at hJ
    subst hJ
    have hχ : L.χ = 1 := by
      rcases hL with h' | h'
      · exact h'.2
      · exact absurd (hx.symm.trans h'.1) Kx_ne_Iw_four
    have h1 : ∀ g, L.chi g = 1 := fun g => by
      unfold Level.chi; split_ifs
      · rw [hχ]; rfl
      · rfl
    obtain ⟨o, a1, a2⟩ := sat_main (t := false) hϖ hi Bk L M hx hM hc
      (fun g _ g' _ _ => by rw [h1, h1])
    refine ⟨o, a1, ?_⟩
    have ec : ∀ a : ℕ, (L.K = TameTaylorWilesSystems.Kx w 4 ∨ a = min i 2) ↔ (false = false ∨ a = min i 2) := fun a => by
      simp [hx]
    refine (congrArg (· ∈ M.ideal) (congrArg (_ - ·) (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_))).mpr a2
    by_cases c : a + b = i ∧ (L.K = TameTaylorWilesSystems.Kx w 4 ∨ a = min i 2)
    · rw [if_pos c, if_pos ((and_congr_right' (ec a)).1 c)]; rfl
    · rw [if_neg c, if_neg (mt (and_congr_right' (ec a)).2 c)]; rfl
  · rw [if_neg hx] at hJ
    subst hJ
    rcases hL with h' | ⟨hI, -, hv⟩
    · exact absurd h'.1 hx
    obtain ⟨o, a1, a2⟩ := sat_main (t := true) hϖ hi Bk L M hI hM hc
      (fun g hg g' hg' hd => by
        rw [chi_mem L hg, chi_mem L hg', hv, hv]
        exact Finset.prod_congr rfl fun j _ => by rw [hd j])
    refine ⟨o, a1, ?_⟩
    have ec : ∀ a : ℕ, (L.K = TameTaylorWilesSystems.Kx w 4 ∨ a = min i 2) ↔ (true = false ∨ a = min i 2) := fun a => by
      simp [hx]
    refine (congrArg (· ∈ M.ideal) (congrArg (_ - ·) (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_))).mpr a2
    by_cases c : a + b = i ∧ (L.K = TameTaylorWilesSystems.Kx w 4 ∨ a = min i 2)
    · rw [if_pos c, if_pos ((and_congr_right' (ec a)).1 c)]; rfl
    · rw [if_neg c, if_neg (mt (and_congr_right' (ec a)).2 c)]; rfl
end ArithmeticGroupCohomology
end
end
section
namespace ArithmeticGroupCohomology
theorem siegelStratumEmbedding : SiegelStratumEmbedding₂ := siegelStratumEmbedding_of_embedding emb_holds locStr siegEx
theorem runEx2_holds : RunEx2 :=
  runEx2_top (opsEx'_of locComm (locSat locComm) locStr siegEx actMk locGlob (beta semiMap compTest resInj)) siegelStratumEmbedding
theorem siegelMiddleDegreeResidue_of_vanishing (hV : MiddleDegreeVanishing.Van) : SiegelMiddleDegreeResidue := siegelMiddleDegreeResidue_of_vanishing_of_finite hV topBd topFin Top.topFinH
theorem degreeShiftingUniform_of_vanishing₂ (hV : MiddleDegreeVanishing.Van) : LocalGlobalTorsion.DegreeShiftingUniform :=
  degreeShifting_of_chebotarev_topFin (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) topFin (LocallySymmetricDeRham.pieceEx_of runEx2_holds (siegelMiddleDegreeResidue_of_vanishing hV) localHeckeRingExists_holds lrgSplit residueMap_holds) psiEx2
end ArithmeticGroupCohomology
end
section
namespace MiddleDegreeVanishing
open _root_.ArithmeticGroupCohomology in
theorem midU3_of_van (hV : Van) : LocallySymmetricDeRham.MiddleDegreeUnitary3 :=
  LocallySymmetricDeRham.midU3_fin BaseChangeAndInduction.Main.glob (diesOverFiniteFieldOfVanishing_holds hV genNe) devChi levDesc baseChU_holds LocallySymmetricDeRham.chr_holds (LocallySymmetricDeRham.s6abs_of diesLift) steinF steinDv
    (strDies l4) (transpU locStr locComm actMk locGlob) topBd topSt geoU' shapiroLemma_holds topFin
end MiddleDegreeVanishing
end

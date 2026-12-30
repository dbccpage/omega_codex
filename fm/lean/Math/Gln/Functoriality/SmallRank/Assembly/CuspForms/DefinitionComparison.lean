import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LatticeQuotientMeasure
import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.EigenvectorExistence
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.LocalConverse
import Gln.Functoriality.SmallRank.Assembly.CuspForms.VectorForm
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteAndInfinitePlaces
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionForm
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
section
open NumberField IsDedekindDomain MeasureTheory Matrix
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open LatticeQuotientHaarMeasure HeckeSumCosetOrbit
theorem bB1 : FunctionFormSatakeComparison := fun K _ _ n φ => by
  refine ⟨fun v a => (vec_iff v φ a).trans (sat_iff v hkL φ a), fun c => ?_, ?_⟩
  · refine ⟨c.pos, ⟨c.cont, c.rat, fun z => ?_, c.bdd, fun i h0 h1 μ _ D hD g => setIntegral_unipotentOfBlock_mul_eq_zero c.cont c.rat c.cusp h0 h1 μ D hD g,
      c.ne_zero⟩, c.eigen.mono fun v ⟨α, h⟩ => ⟨α, (sat_iff v hkL φ α).1 ((vec_iff v φ α).1 h)⟩⟩
    obtain ⟨k, -, h⟩ := c.central z
    exact ⟨k, fun g => by rw [← scal_eq]; exact h g⟩
  · rintro ⟨hn, hc, he⟩
    exact ⟨hn, hc.ne, hc.cont, hc.bdd, hc.inv, fun z => central hc z, cusp_fwd' hc,
      he.mono fun v ⟨α, h⟩ => ⟨α, (vec_iff v φ α).2 ((sat_iff v hkL φ α).2 h)⟩⟩
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)
namespace CuspFormWellDefinedness
theorem exists_pi (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) :
    ∃ (π : Cusp K (Fin n)) (v : Pl K), π.Unitary ∧ ∀ w, w ≠ v → (π.loc w).Sph := by
  obtain ⟨v⟩ : Nonempty (Pl K) := inferInstance
  have sf := SimpleTraceFormula.soft K n
  have lv := sf.hasCompactOpenSubgroupBasis_local
  obtain ⟨μ, uμ⟩ : ∃ μ : Measure (GLv (Fin n) v), SimpleTraceFormula.IsTwoSidedHaarMeasure μ := ⟨Measure.haar, sf.localHaarTwoSided v _ inferInstance⟩
  obtain ⟨⟨t⟩, h⟩ := SimpleTraceFormula.simpleSupercuspidal_types K v n μ hn
  obtain ⟨a, -, b⟩ := h t
  obtain ⟨ρ, g, i, -⟩ := a 1 one_ne_zero
  obtain ⟨-, sc, -⟩ := (b ρ g).2 1 i
  let R : ∀ w : Pl K, Rp (GLv (Fin n) w) := Function.update (fun _ => Classical.arbitrary _) v ρ
  obtain ⟨π, -, hU, -, hs⟩ := SimpleTraceFormula.supercuspidalGlobalises_holds K n 1 {v} R hn one_pos ⟨v, by simp⟩ fun w hw => by
    rw [Finset.mem_singleton.1 hw]
    show AutomorphicRepresentationsGL.SC (R v)
    rw [show R v = ρ from Function.update_self ..]
    exact sc
  exact ⟨π, v, hU, fun w hw => hs w (by simpa using hw)⟩
end CuspFormWellDefinedness
open CuspFormWellDefinedness in
theorem cuspFormExistsEveryRank_holds : CuspFormExistsEveryRank := fun F _ _ n hn => by
  obtain ⟨π, v, hU, hs⟩ := exists_pi F n hn
  obtain ⟨f, hf, h1, h2⟩ := up F ⟨⟨n, π⟩, hn, hU⟩
  refine ⟨f, hf, ?_, fun τ => ⟨_, h2 τ⟩⟩
  filter_upwards [eventually_cofinite_ne v] with w hw
  exact ⟨_, h1 w (hs w hw)⟩
theorem satakeInfCharWellDefined_holds : SatakeInfCharWellDefined := fun F _ _ f => by
  obtain ⟨π, -, h1, h2, -⟩ := dnF F f
  exact ⟨fun v a b ha hb => (h1 v a ha).2.symm.trans (h1 v b hb).2, fun τ l l' a b => (h2 τ l a).symm.trans (h2 τ l' b)⟩
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
namespace CuspFormFaithfulness
variable {K : Type} [Field K] [NumberField K]
theorem uniq {n : ℕ} (π π' : Cusp K (Fin n)) (n0 : 0 < n) (h : ∀ᶠ v in cofinite, satR π v = satR π' v) : π = π' := by
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one K 1 1 (fun _ => n) (fun _ => n) (fun _ => π) (fun _ => π') (fun _ => n0) (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll K n π).unr, (LocalHarmonicAnalysis.flathAll K n π').unr] with v e a b
    obtain ⟨-, l, s, t⟩ := satakeLocalComponentProperties_holds K n π v
    obtain ⟨-, l', s', t'⟩ := satakeLocalComponentProperties_holds K n π' v
    obtain ⟨α, p⟩ := s.1 (a _ l)
    obtain ⟨α', p'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => p, fun _ => p', by simp only [← t α p, ← t' α' p', e]⟩)
  obtain ⟨_, u⟩ := k 0
  exact LocalHarmonicAnalysis.multiplicityOne₄ K n _ _ u
theorem dn (f : Form K) (π : UC K) (h : IsVectorOf₂ f π) : (∀ v a, Sat v f.φ a → sph π v ∧ sat π v = a) ∧
    (∀ τ l, HasInfinitesimalCharacter τ f.φ l → inf π τ = l) ∧ (TpR π → f.Tempered) := by
  obtain ⟨π', e, a, b, -, d⟩ := dnF K f
  have : π' = π := by
    obtain ⟨⟨n, ρ⟩, p, u⟩ := π
    obtain ⟨⟨n', ρ'⟩, p', u'⟩ := π'
    obtain ⟨h1, h2⟩ := h
    obtain rfl : n' = f.n := e
    obtain rfl : f.n = n := h1
    obtain rfl : ρ' = ρ := uniq _ _ p (by
      filter_upwards [h2] with v hv
      exact (a v _ hv).2)
    rfl
  subst this
  exact ⟨a, b, d⟩
theorem ex (π : UC K) : ∃ f, IsVectorOf₂ f π ∧ ∀ τ, HasInfinitesimalCharacter τ f.φ (inf π τ) := by
  obtain ⟨f, e, hs, hI⟩ := up K π
  refine ⟨f, ⟨e, ?_⟩, hI⟩
  obtain ⟨⟨n, ρ⟩, p, u⟩ := π
  obtain rfl : f.n = n := e
  filter_upwards [(LocalHarmonicAnalysis.flathAll K f.n ρ).unr] with v a
  exact hs v (a _ (satakeLocalComponentProperties_holds K f.n ρ v).2.1)
theorem tmp (f : Form K) (π : UC K) (h : IsVectorOf₂ f π) (v : Pl K) (hj : CasselmanExponentBound₂ (π.1.2.loc v)) : IsTemperedAtPlace (finitePlaceEmbedding v) f.φ := by
  have hs := (dn f π h).1
  obtain ⟨⟨n, ρ⟩, p, u⟩ := π
  obtain ⟨m, pos, φ, c⟩ := f
  obtain rfl : m = n := h.1
  obtain ⟨e, he⟩ := exists_adelicModelComparison K m
  obtain ⟨-, hjF, -, -, -⟩ := isoB K m e he
  refine temperedAtOfKFiniteVector_holds exists_adelicModelComparison isoB sanDom isoD bdd spec2 hkL satakeLocalComponentProperties_holds upH quotientMeasurePeterssonProduct_holds K m φ ρ e pos u he hs _ (finitePlaceEmbedding v) fun φ' B hS => ?_
  simp only [hjF]
  exact l2G l2F satakeLocalComponentProperties_holds K m φ' ρ B v hS hj
theorem conv (cg : FormCoefficientToAllCoefficients) (f : Form K) (π : UC K) (h : IsVectorOf₂ f π) (v : Pl K) (t : IsTemperedAtPlace (finitePlaceEmbedding v) f.φ) : CasselmanExponentBound₂ (π.1.2.loc v) := by
  obtain ⟨⟨n, ρ⟩, p, u⟩ := π
  obtain ⟨m, pos, φ, c⟩ := f
  obtain rfl : m = n := h.1
  obtain ⟨ψ, hψ, hS, μ, h1, h2, h3⟩ := t
  obtain ⟨ad, B, hB, l, -⟩ := cg strongMultiplicityOneSatake_holds K m ψ ρ v μ pos hψ (by
    filter_upwards [h.2, hS] with w a b
    exact b _ a) h1 h2
  exact (casselmanCriterionConverse_holds K m v (ρ.loc v) B (satakeLocalComponentProperties_holds K m ρ v).1 ad hB).1 (l fun ν hν r hr => h3 ν hν r hr)
end CuspFormFaithfulness
open CuspFormFaithfulness
theorem temperedIffFormTempered_holds : TemperedIffFormTempered := fun cg k _ π => by
  have third : ∀ v f, IsVectorOf₂ f π → (SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) ↔ IsTemperedAtPlace (finitePlaceEmbedding v) f.φ) := fun v f h =>
    ⟨fun t => tmp f π h v (jacB k π v t), fun t => jacquetTemperedOfCasselmanBound_holds.1 k π v (conv cg f π h v t)⟩
  obtain ⟨f, hf, hI⟩ := ex π
  refine ⟨⟨f, hf⟩, ⟨fun T g hg => (dn g π hg).2.2 ((b3 parU jacB).1 k π T), fun H => ?_⟩, third⟩
  have t := H f hf
  have z := halfIntegralExponentsVanish_holds k π fun τ w hw => t.2.2.2.2.2 τ _ (hI τ) w hw
  exact ⟨fun v => (third v f hf).2 (t.1 v), z.1, z.2⟩
theorem realPlaceConditionIffForm_holds : RealPlaceConditionIffForm := fun F _ _ π => by
  constructor
  · rintro ⟨w, H⟩
    obtain ⟨f, hf, hI⟩ := ex π
    have hr : (InfinitePlace.mk w.1.embedding).IsReal := by
      rw [InfinitePlace.mk_embedding]; exact w.2
    have e : (⟨_, hr⟩ : RP F) = w := Subtype.ext (InfinitePlace.mk_embedding _)
    have hi : inf π w.1.embedding = pz (restrictRealParameterToComplex (π.1.2.parR w)) := by
      show π.1.2.inf _ = _
      rw [Cusp.inf, dif_pos hr, e]
    refine ⟨f, w.1.embedding, _, hf, hI _, fun z hz => ?_⟩
    rw [hi] at hz
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 hb
    obtain ⟨h1, h2⟩ := H a ha
    obtain ⟨c, x⟩ := a
    rcases c with c | c
    · simp only at h2
      subst h2
      simp at hb
      subst hb
      simp
    · simp at h1
  · rintro ⟨f, τ, l, hf, hI, hz⟩
    have hr : (InfinitePlace.mk τ).IsReal := IsTotallyReal.isReal _
    have hi : l = pz (restrictRealParameterToComplex (π.1.2.parR ⟨_, hr⟩)) := by
      rw [← (dn f π hf).2.1 τ l hI]
      show π.1.2.inf _ = _
      rw [Cusp.inf, dif_pos hr]
    rw [hi] at hz
    refine ⟨⟨_, hr⟩, fun a ha => ?_⟩
    replace ha : a ∈ π.1.2.parR ⟨_, hr⟩ := ha
    obtain ⟨c, x⟩ := a
    rcases c with c | c
    · have hm : ((0 : ℤ), (x : ℂ) + c.2 * I) ∈ restrictRealParameterToComplex (π.1.2.parR ⟨_, hr⟩) :=
        Multiset.mem_bind.2 ⟨(.inl c, x), ha, by simp⟩
      have := hz _ (Multiset.mem_map_of_mem _ hm)
      simp at this
      exact ⟨rfl, this⟩
    · have hm : ((((c.1 : ℕ) : ℤ)), (x : ℂ) + c.2 * I) ∈ restrictRealParameterToComplex (π.1.2.parR ⟨_, hr⟩) :=
        Multiset.mem_bind.2 ⟨(.inr c, x), ha, by simp⟩
      have hm' : ((-((c.1 : ℕ) : ℤ)), (x : ℂ) + c.2 * I) ∈ restrictRealParameterToComplex (π.1.2.parR ⟨_, hr⟩) :=
        Multiset.mem_bind.2 ⟨(.inr c, x), ha, by simp⟩
      have a := hz _ (Multiset.mem_map_of_mem _ hm)
      have b := hz _ (Multiset.mem_map_of_mem _ hm')
      simp at a b
      have : ((c.1 : ℕ) : ℝ) = 0 := by linarith
      exact absurd (by exact_mod_cast this) c.1.ne_zero
end RamanujanSelberg
end
end
section
open NumberField
namespace RamanujanSelberg
theorem rAll : AllRepresentationClauses := fun F _ _ _ => ⟨(representation_clauses_hold F).1, (representation_clauses_hold F).2.1, (representation_clauses_hold F).2.2.1, r5 F, fun K _ _ _ =>
  ⟨fun L _ _ _ _ _ _ h => r3 F K L h, r16 F K⟩⟩
theorem totallyReal_parts_with_part3_at_unramified (F : Type) [Field F] [NumberField F] (h : IsTotallyReal F) :
    UnitaryCuspidalRepresentation.VectorFormAutomorphicInduction F ∧ UnitaryCuspidalRepresentation.VectorFormTensorProductLift F ∧ Part3S F ∧ UnitaryCuspidalRepresentation.VectorFormSymmetricPowerLift F ∧ UnitaryCuspidalRepresentation.VectorFormArtinAutomorphy F ∧ UnitaryCuspidalRepresentation.VectorFormBaseChange F := bA2 bA1 main F h
theorem totallyRealFunctorialityTheorem_of_converse (c : FormCoefficientToAllCoefficients) : CuspidalFunctoriality.TheoremC := bB3 bB1 bB2 strongMultiplicityOneSatake_holds casselmanCriterionConverse_holds c jacquetTemperedOfCasselmanBound_holds dnF up upS' rkL rks rAll
theorem cuspidalFunctoriality_theorem_holds : CuspidalFunctoriality.TheoremC := totallyRealFunctorialityTheorem_of_converse formCoefficientToAllCoefficients_holds
theorem checks : CuspFormExistsEveryRank ∧ SatakeInfCharWellDefined ∧ RankOneCuspFormHeckeCharacter ∧ RealPlaceConditionIffForm ∧ ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : AutomorphicRepresentationsGL.UC k), (∃ f, IsVectorOf₂ f π) ∧
    (TotallyRealAndCMFunctoriality.Tempered π ↔ ∀ f, IsVectorOf₂ f π → f.Tempered) ∧
    ∀ v f, IsVectorOf₂ f π → (SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) ↔ IsTemperedAtPlace (finitePlaceEmbedding v) f.φ) := ⟨cuspFormExistsEveryRank_holds, satakeInfCharWellDefined_holds, rankOneCuspFormHeckeCharacter_holds, realPlaceConditionIffForm_holds, temperedIffFormTempered_holds formCoefficientToAllCoefficients_holds⟩
end RamanujanSelberg
end

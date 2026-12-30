import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.UnipotentHaarMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]

def ConjFixedAdeles (g : GlobalChoices k) : AddSubgroup (RamanujanSelberg.Ad k) where
  carrier := {x | g.c x = x}
  add_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq, map_add] at *; rw [ha, hb]
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq, map_neg] at *; rw [ha]

lemma mem_Ap (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) : x ∈ ConjFixedAdeles g ↔ g.c x = x := Iff.rfl

lemma mem_Am (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) : x ∈ AntiInvariantAdeles g.c ↔ g.c x = -x := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx => exact hx
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
    | neg x _ hx => rw [map_neg, hx]
  · intro h; exact AddSubgroup.subset_closure h

lemma closed_Ap (g : GlobalChoices k) : IsClosed ((ConjFixedAdeles g : AddSubgroup (RamanujanSelberg.Ad k)) : Set (RamanujanSelberg.Ad k)) :=
  isClosed_eq g.hc.1 continuous_id

lemma closed_Am (g : GlobalChoices k) : IsClosed ((AntiInvariantAdeles g.c : AddSubgroup (RamanujanSelberg.Ad k)) : Set (RamanujanSelberg.Ad k)) := by
  have : ((AntiInvariantAdeles g.c : AddSubgroup (RamanujanSelberg.Ad k)) : Set (RamanujanSelberg.Ad k)) = {x | g.c x = -x} := Set.ext fun x => mem_Am g x
  rw [this]; exact isClosed_eq g.hc.1 continuous_neg

def hh (k : Fld) [NumberField k] [IsCMField k] : RamanujanSelberg.Ad k := algebraMap k (RamanujanSelberg.Ad k) (1 / 2)

lemma two_mul_adeleHalf : (2 : RamanujanSelberg.Ad k) * hh k = 1 := by
  have : (2 : RamanujanSelberg.Ad k) = algebraMap k (RamanujanSelberg.Ad k) 2 := (map_ofNat (algebraMap k (RamanujanSelberg.Ad k)) 2).symm
  rw [this, hh, ← map_mul]; norm_num

lemma conj_adeleHalf (g : GlobalChoices k) : g.c (hh k) = hh k := by
  rw [hh, g.hc.2]; congr 1; simp

lemma hh_mul_add_self (x : RamanujanSelberg.Ad k) : hh k * (x + x) = x := by
  rw [← two_mul, ← mul_assoc, mul_comm (hh k), two_mul_adeleHalf, one_mul]

def SA (g : GlobalChoices k) : (ConjFixedAdeles g × AntiInvariantAdeles g.c) ≃ₜ+ RamanujanSelberg.Ad k where
  toFun q := q.1.1 + q.2.1
  invFun x := (⟨hh k * (x + g.c x), by
      rw [mem_Ap, map_mul, conj_adeleHalf, map_add, (cInvAll_holds k g) x, add_comm]⟩,
    ⟨hh k * (x - g.c x), by
      rw [mem_Am, map_mul, conj_adeleHalf, map_sub, (cInvAll_holds k g) x, ← mul_neg, neg_sub]⟩)
  left_inv q := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := q
    rw [mem_Ap] at ha; rw [mem_Am] at hb
    ext
    · simp only [map_add, ha, hb]; rw [show a + b + (a + -b) = a + a by abel, hh_mul_add_self]
    · simp only [map_add, ha, hb]; rw [show a + b - (a + -b) = b + b by abel, hh_mul_add_self]
  right_inv x := by
    simp only
    rw [← mul_add, show x + g.c x + (x - g.c x) = x + x by abel, hh_mul_add_self]
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add]; abel
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.mul (continuous_id.add g.hc.1)).subtype_mk _
    · exact (continuous_const.mul (continuous_id.sub g.hc.1)).subtype_mk _

lemma SA_apply (g : GlobalChoices k) (q : ConjFixedAdeles g × AntiInvariantAdeles g.c) : SA g q = q.1.1 + q.2.1 := rfl

instance lcAp (g : GlobalChoices k) : LocallyCompactSpace (ConjFixedAdeles g) := (closed_Ap g).isClosedEmbedding_subtypeVal.locallyCompactSpace
instance lcAm (g : GlobalChoices k) : LocallyCompactSpace (AntiInvariantAdeles g.c) := (closed_Am g).isClosedEmbedding_subtypeVal.locallyCompactSpace

theorem split_meas (g : GlobalChoices k) : ∃ μp : Measure (ConjFixedAdeles g), μp.IsAddHaarMeasure ∧ g.μ = (μp.prod g.μm).map (SA g) := by
  have hm : g.μm.IsAddHaarMeasure := g.hμm.1
  have hμ : g.μ.IsAddHaarMeasure := g.hμ.1
  have : SecondCountableTopology (RamanujanSelberg.Ad k) := inferInstance
  have : SecondCountableTopology (AntiInvariantAdeles g.c) :=
    inferInstanceAs (SecondCountableTopology ((AntiInvariantAdeles g.c : AddSubgroup (RamanujanSelberg.Ad k)) : Set (RamanujanSelberg.Ad k)))
  have : SecondCountableTopology (ConjFixedAdeles g) :=
    inferInstanceAs (SecondCountableTopology ((ConjFixedAdeles g : AddSubgroup (RamanujanSelberg.Ad k)) : Set (RamanujanSelberg.Ad k)))
  have : LocallyCompactSpace (AntiInvariantAdeles g.c) := lcAm g
  have : LocallyCompactSpace (ConjFixedAdeles g) := lcAp g
  have : SigmaCompactSpace (AntiInvariantAdeles g.c) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaCompactSpace (ConjFixedAdeles g) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : BorelSpace (ConjFixedAdeles g × AntiInvariantAdeles g.c) := Prod.borelSpace
  have : SigmaFinite g.μm := inferInstance
  let μ₀ : Measure (ConjFixedAdeles g) := Measure.addHaar
  have : SigmaFinite μ₀ := inferInstance
  have : (μ₀.prod g.μm).IsAddHaarMeasure := inferInstance
  have h0 : ((μ₀.prod g.μm).map (SA g)).IsAddHaarMeasure := (SA g).isAddHaarMeasure_map _
  obtain ⟨c, hc⟩ : ∃ c : NNReal, g.μ = c • (μ₀.prod g.μm).map (SA g) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul g.μ ((μ₀.prod g.μm).map (SA g))⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact (Measure.IsAddHaarMeasure.toIsOpenPosMeasure (μ := g.μ)).open_pos Set.univ isOpen_univ Set.univ_nonempty (by rw [hc]; rfl)
  refine ⟨c • μ₀, ?_, ?_⟩
  · exact Measure.IsAddHaarMeasure.nnreal_smul μ₀ hc0
  · rw [hc, Measure.prod_smul_left, Measure.map_smul]
    first | exact (SA g).continuous.measurable.aemeasurable | exact (map_continuous (SA g)).aemeasurable | fun_prop
end ArtinGaloisProofs.OrbitalDecomposition

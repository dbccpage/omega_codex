import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentQuotient.ProductMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]

lemma countable_principalAdeles : Countable (kA k) := by
  have : Countable k := inferInstance
  exact Function.Surjective.countable (f := fun c : k => (⟨algebraMap k _ c, c, rfl⟩ : kA k))
    fun ⟨_, c, rfl⟩ => ⟨c, rfl⟩

lemma SA_symm_add (g : GlobalChoices k) (a : ConjFixedAdeles g) (m : AntiInvariantAdeles g.c) : (SA g).symm (a.1 + m.1) = (a, m) := by
  rw [← SA_apply g (a, m), ContinuousAddEquiv.symm_apply_apply]

lemma SA_symm_fst_mem_kP (g : GlobalChoices k) (γ : kA k) : ((SA g).symm γ.1).1.1 ∈ conjFixedRationalPoints g := by
  obtain ⟨c₀, hc⟩ := AddMonoidHom.mem_range.1 γ.2
  have hγ : γ.1 = algebraMap k (RamanujanSelberg.Ad k) c₀ := hc.symm
  refine ⟨⟨(1 / 2) * (c₀ + IsCMField.complexConj k c₀), ?_⟩, ((SA g).symm _).1.2⟩
  show _ = hh k * (γ.1 + g.c γ.1)
  rw [hγ, map_mul, map_add, g.hc.2]; rfl

lemma antiFixedPart_mem_principalAdeles (g : GlobalChoices k) (γ : kA k) : ((SA g).symm γ.1).2.1 ∈ kA k := by
  obtain ⟨c₀, hc⟩ := AddMonoidHom.mem_range.1 γ.2
  have hγ : γ.1 = algebraMap k (RamanujanSelberg.Ad k) c₀ := hc.symm
  refine AddMonoidHom.mem_range.2 ⟨(1 / 2) * (c₀ - IsCMField.complexConj k c₀), ?_⟩
  show algebraMap k (RamanujanSelberg.Ad k) _ = hh k * (γ.1 - g.c γ.1)
  rw [hγ, map_mul, map_sub, g.hc.2]; rfl

lemma fixedPart_eq_of_mem_conjFixedFundamentalDomain (g : GlobalChoices k) (a : ConjFixedAdeles g) (γ γ' : kA k) (h1 : (a - ((SA g).symm γ.1).1).1 ∈ ConjFixedFundamentalDomain g)
    (h2 : (a - ((SA g).symm γ'.1).1).1 ∈ ConjFixedFundamentalDomain g) : ((SA g).symm γ.1).1 = ((SA g).symm γ'.1).1 := by
  set p := ((SA g).symm γ.1).1
  set p' := ((SA g).symm γ'.1).1
  have hs : (a - p).1 ∈ ApR g := (a - p).2
  have u := exact_p g _ hs
  have e0 : (0 : RamanujanSelberg.Ad k) ∈ conjFixedRationalPoints g ∧ 0 + (a - p).1 ∈ ConjFixedFundamentalDomain g := ⟨⟨⟨0, map_zero _⟩, map_zero _⟩, by rwa [zero_add]⟩
  have hkp := SA_symm_fst_mem_kP g γ
  have hkp' := SA_symm_fst_mem_kP g γ'
  have e1 : (p - p').1 ∈ conjFixedRationalPoints g ∧ (p - p').1 + (a - p).1 ∈ ConjFixedFundamentalDomain g := by
    refine ⟨⟨?_, (p - p').2⟩, ?_⟩
    · obtain ⟨c1, hc1⟩ := hkp.1
      obtain ⟨c2, hc2⟩ := hkp'.1
      exact ⟨c1 - c2, by rw [map_sub, hc1, hc2]; rfl⟩
    · have : (p - p').1 + (a - p).1 = (a - p').1 := by simp only [AddSubgroup.coe_sub]; abel
      rw [this]; exact h2
  have h0 : (p - p').1 = 0 := u.unique e1 e0
  exact sub_eq_zero.1 (Subtype.ext h0)

theorem mu_Dp (g : GlobalChoices k) (μp : Measure (ConjFixedAdeles g)) [μp.IsAddHaarMeasure] (hsplit : g.μ = (μp.prod g.μm).map (SA g)) :
    μp {a : ConjFixedAdeles g | a.1 ∈ ConjFixedFundamentalDomain g} = 1 := by
  have : g.μ.IsAddHaarMeasure := g.hμ.1
  have : LocallyCompactSpace (ConjFixedAdeles g) := lcAp g
  have : SigmaCompactSpace (ConjFixedAdeles g) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite μp := inferInstance
  have : BorelSpace (ConjFixedAdeles g × AntiInvariantAdeles g.c) := Prod.borelSpace
  have := countable_principalAdeles (k := k)
  obtain ⟨Dm, hDm, hDm1⟩ := g.hμm.2
  obtain ⟨Dg, hDg, hDg1⟩ := g.hμ.2
  let SAm : (ConjFixedAdeles g × AntiInvariantAdeles g.c) ≃ᵐ RamanujanSelberg.Ad k := (SA g).toHomeomorph.toMeasurableEquiv
  have hco : ∀ q, SAm q = SA g q := fun q => rfl
  have hco' : ∀ x, SAm.symm x = (SA g).symm x := fun x => rfl
  have hs' : g.μ = (μp.prod g.μm).map SAm := hsplit
  have hmp : MeasurePreserving SAm.symm g.μ (μp.prod g.μm) := ⟨SAm.symm.measurable, by rw [hs', MeasurableEquiv.map_symm_map]⟩
  let Dp' : Set (ConjFixedAdeles g) := {a : ConjFixedAdeles g | a.1 ∈ ConjFixedFundamentalDomain g}
  let T : Set (RamanujanSelberg.Ad k) := SAm.symm ⁻¹' (Dp' ×ˢ Dm)
  have hsub : ∀ (γ : kA k) (x : RamanujanSelberg.Ad k), SAm.symm (-γ.1 + x) =
      (((SA g).symm x).1 - ((SA g).symm γ.1).1, ((SA g).symm x).2 - ((SA g).symm γ.1).2) := by
    intro γ x
    rw [hco', map_add, map_neg]; ext <;> simp [sub_eq_neg_add]
  have hT : IsAddFundamentalDomain (kA k) T g.μ := by
    refine ⟨?_, ?_, ?_⟩
    · exact ((meas_Dp g).nullMeasurableSet.prod hDm.nullMeasurableSet).preimage hmp.quasiMeasurePreserving
    · have h1 : ∀ᵐ q ∂(μp.prod g.μm), ∃ δ : (kA k).addSubgroupOf (AntiInvariantAdeles g.c), δ +ᵥ q.2 ∈ Dm :=
        Measure.quasiMeasurePreserving_snd.ae hDm.ae_covers
      filter_upwards [hmp.quasiMeasurePreserving.ae h1] with x hx
      obtain ⟨δ, hδ⟩ := hx
      set a := (SAm.symm x).1
      set m := (SAm.symm x).2
      obtain ⟨α, ⟨⟨hαk, hαc⟩, hαD⟩, -⟩ := exact_p g a.1 a.2
      obtain ⟨c₁, hc₁⟩ := hαk
      have hδk : δ.1.1 ∈ kA k := AddSubgroup.mem_addSubgroupOf.1 δ.2
      refine ⟨⟨α + δ.1.1, add_mem (AddMonoidHom.mem_range.2 ⟨c₁, hc₁⟩) hδk⟩, ?_⟩
      show SAm.symm (α + δ.1.1 + x) ∈ Dp' ×ˢ Dm
      have hx : x = a.1 + m.1 := by rw [← SA_apply g, ← hco, MeasurableEquiv.apply_symm_apply]
      have hsum : α + δ.1.1 + x = (⟨α + a.1, add_mem hαc a.2⟩ : ConjFixedAdeles g).1 + (δ.1 + m).1 := by
        rw [hx]; simp only [AddSubgroup.coe_add]; abel
      rw [hsum, hco', SA_symm_add]
      exact ⟨hαD, hδ⟩
    · intro γ γ' hne
      show g.μ ((γ +ᵥ T) ∩ (γ' +ᵥ T)) = 0
      let δ : (kA k).addSubgroupOf (AntiInvariantAdeles g.c) := ⟨((SA g).symm γ.1).2, AddSubgroup.mem_addSubgroupOf.2 (antiFixedPart_mem_principalAdeles g γ)⟩
      let δ' : (kA k).addSubgroupOf (AntiInvariantAdeles g.c) := ⟨((SA g).symm γ'.1).2, AddSubgroup.mem_addSubgroupOf.2 (antiFixedPart_mem_principalAdeles g γ')⟩
      rw [hs', MeasurableEquiv.map_apply]
      have key : ∀ q ∈ SAm ⁻¹' ((γ +ᵥ T) ∩ (γ' +ᵥ T)), ((SA g).symm γ.1).1 = ((SA g).symm γ'.1).1 ∧
          q.2 - ((SA g).symm γ.1).2 ∈ Dm ∧ q.2 - ((SA g).symm γ'.1).2 ∈ Dm := by
        rintro ⟨a, m⟩ ⟨h1, h2⟩
        rw [Set.mem_vadd_set_iff_neg_vadd_mem] at h1 h2
        change SAm.symm (-γ.1 + SAm (a, m)) ∈ Dp' ×ˢ Dm at h1
        change SAm.symm (-γ'.1 + SAm (a, m)) ∈ Dp' ×ˢ Dm at h2
        rw [hsub, hco, ContinuousAddEquiv.symm_apply_apply] at h1 h2
        exact ⟨fixedPart_eq_of_mem_conjFixedFundamentalDomain g a γ γ' h1.1 h2.1, h1.2, h2.2⟩
      by_cases hgp : ((SA g).symm γ.1).1 = ((SA g).symm γ'.1).1
      · have hne' : δ ≠ δ' := by
          intro hδ
          apply hne
          have h2 : ((SA g).symm γ.1).2 = ((SA g).symm γ'.1).2 := congrArg Subtype.val hδ
          apply Subtype.ext
          rw [SA_decomp g γ.1, SA_decomp g γ'.1, hgp, h2]
        refine measure_mono_null (t := Set.univ ×ˢ ((δ +ᵥ Dm) ∩ (δ' +ᵥ Dm))) ?_ ?_
        · intro q hq
          obtain ⟨-, h1, h2⟩ := key q hq
          refine ⟨trivial, ?_, ?_⟩
          · rw [Set.mem_vadd_set_iff_neg_vadd_mem]; convert h1 using 1; rw [sub_eq_neg_add]; rfl
          · rw [Set.mem_vadd_set_iff_neg_vadd_mem]; convert h2 using 1; rw [sub_eq_neg_add]; rfl
        · have h0 : g.μm ((δ +ᵥ Dm) ∩ (δ' +ᵥ Dm)) = 0 := hDm.aedisjoint hne'
          rw [Measure.prod_prod, h0, mul_zero]
      · exact measure_mono_null (t := ∅) (fun q hq => hgp (key q hq).1) measure_empty
  have e1 : g.μ T = 1 := by rw [hT.measure_eq hDg, hDg1]
  rw [hs', MeasurableEquiv.map_apply] at e1
  have e2 : SAm ⁻¹' T = Dp' ×ˢ Dm := by ext q; simp [T]
  rw [e2, Measure.prod_prod, hDm1, mul_one] at e1
  exact e1
end ArtinGaloisProofs.OrbitalDecomposition

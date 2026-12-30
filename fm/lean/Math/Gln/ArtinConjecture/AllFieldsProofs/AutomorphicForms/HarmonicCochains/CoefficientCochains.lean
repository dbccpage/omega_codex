import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.InvariantCochainBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalFactors.FactorParameters
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.ProductLaplacians
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SL2Algebra
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.TrivialCoefficients
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGalois.ArchimedeanStandardDatum
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_ClassCo
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem maps_perm {N : ℕ} {M : Submodule ℂ (GL (Fin N) ℂ → ℂ)} (k k' : Fin N → ℤ) (π : Equiv.Perm (Fin N))
    (h : ∀ i, k i = k' (π i))
    (m : AutomorphicRepresentationsGL.Maps (MonoidHom.id _) (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (k i) 0)) M) :
    AutomorphicRepresentationsGL.Maps (MonoidHom.id _) (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (k' i) 0)) M := by
  rw [AutomorphicRepresentationsGL.BadulescuRenardClassification.span_principalSeriesKFinite] at m ⊢
  have := LocalHarmonicAnalysis.Lr.I.perm (LocalHarmonicAnalysis.Lr.swap_complex_of_ext LocalHarmonicAnalysis.Lr.ext) π.symm (fun i => (k i, (0 : ℂ))) (fun _ => rfl) m
  simpa only [h, Equiv.apply_symm_apply] using this

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (AutomorphicCohomology.GfN E n)]
  {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}

theorem place_bound (hC : ThetaMeasures.CoBound) (u : GeneralLinearDatum₂ l) (i : (A0 E n).I) {Y : SymplecticTransfer.URep (GL (Fin (n + 1)) ℂ)} {u₀ : Y.E}
    (u0 : u₀ ≠ 0) (hs : ∀ j, (l.a (AutomorphicRepresentationsGL.coE i) j + l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j.rev : ℝ) = l.ex)
    (hp : AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) (Finset.univ.val.map fun j : Fin (n + 1) =>
      (l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j.rev - l.a (AutomorphicRepresentationsGL.coE i) j - (((n + 1 : ℕ) : ℤ) - 1 - 2 * j), (0 : ℂ)))) :
    Module.rank ℂ ((u.c i).RelativeLieCochains (LocalHarmonicAnalysis.ur Y)) ≤ 2 ^ (n + 1) := by
  obtain ⟨e, -, he, m⟩ := hp
  rw [UnitaryBaseChange.ExteriorWeightCohomology.kFiniteCoefficientSpan_eq] at m
  have z : ∀ j, (e j).2 = 0 := fun j => by
    have : e j ∈ Finset.univ.val.map e := Multiset.mem_map.2 ⟨j, by simp, rfl⟩
    rw [← he] at this
    obtain ⟨r, -, q⟩ := Multiset.mem_map.1 this
    rw [← q]
  have e1 := congrArg (Multiset.map fun p : ℤ × ℂ => (p.1 : ℂ)) he
  rw [Multiset.map_map, Multiset.map_map] at e1
  obtain ⟨π, hπ⟩ := UnitaryBaseChange.ExteriorWeightCohomology.ex_perm e1.symm
  simp only [z] at m
  have m' := maps_perm (fun j => (e j).1) (ArtinGalois.CochainHighestWeightDetection.k0 (l.a (AutomorphicRepresentationsGL.coE i)) (l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)))) π
    (fun j => Int.cast_injective (α := ℂ) (hπ j)) m
  refine hC (n + 1) (dN l i) (dN' l i) _ _ (l.ξ i) (l.ξ' i) l.ex (u.c i) Y u₀ (l.anti _) (l.anti _) (l.hw i) (l.hw' i)
    (u.cW i) hs u0 m' fun p q => ?_
  refine ⟨fun g => l.ξ i g p.1 q.1 * l.ξ' i (AutomorphicRepresentationsGL.Loc.cjG g) p.2 q.2, ?_, fun κ hκ => ?_⟩
  · refine AutomorphicRepresentationsGL.Loc.smoothG_mul (UnitaryBaseChange.Wt.Alg.sm (l.hw i).1 _ _) (AutomorphicRepresentationsGL.Loc.smoothG_comp (UnitaryBaseChange.Wt.Alg.sm (l.hw' i).1 p.2 q.2) (θ := AutomorphicRepresentationsGL.Loc.cjG) fun a b => ?_)
    exact ⟨fun x => starRingEnd ℂ (x a b), (Complex.conjCLE.contDiff.comp (by fun_prop)).contDiffOn, fun _ => rfl⟩
  · have : ‖κ.val.det‖ = 1 := by
      have := congrArg (fun M => ‖Matrix.det M‖) (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hκ)
      simp only [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, Matrix.det_one, norm_one] at this
      nlinarith [norm_nonneg κ.val.det]
    rw [u.cW i, this, Real.one_rpow]
    simp only [Complex.ofReal_one, one_smul]
    rfl

set_option maxHeartbeats 800000 in
theorem class_bound (hC : ThetaMeasures.CoBound) (u : GeneralLinearDatum₂ l) {Zs} {Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))}
    (cor : u.d.cor Zs (Pi.twAbs ((l.ex : ℂ) / 2))) (hw : Pi.Wt l.a) {X : SymplecticTransfer.URep (GiN E n)} (o : IsArchComponent u.d.g X Zs) :
    Module.rank ℂ (u.w.RelativeLieCochains (LocalHarmonicAnalysis.ur X)) ≤ 2 ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) * (n + 1)) := by
  have key : ∀ i, ∃ Y, OccursAlongFactor₂ X i Y ∧ Module.rank ℂ ((u.c i).RelativeLieCochains (LocalHarmonicAnalysis.ur Y)) ≤ 2 ^ (n + 1) := fun i => by
    obtain ⟨Y, oY, u₀, u0, φ, hφ⟩ := u.spectralCorrespondence₂.occ _ _ cor X o i
    obtain ⟨b1, b2, bd⟩ := u.spectralCorrespondence₂.inf _ _ cor X o i Y oY u₀ u0 φ hφ
    have hv : ∀ τ, (Pi.twAbs ((l.ex : ℂ) / 2)).inf τ
        = entryMultiset (fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + ((l.ex / 2 : ℝ) : ℂ)) := fun τ => by
      rw [show ((l.ex : ℂ) / 2) = ((l.ex / 2 : ℝ) : ℂ) by push_cast; rfl, ArtinGaloisProofs.HarmonicModuleWeight.inf_twist_abs_ofReal, (hw τ).2, Multiset.map_map]
      rfl
    obtain ⟨h1, h2⟩ := AutomorphicCohomology.purN_proof (n + 1) Y u₀ φ _ _ (l.ex / 2) u0 (l.anti _) (l.anti _) hφ bd (b1.symm.trans (hv _))
      (b2.symm.trans (hv _)) (Nat.succ_pos n)
    exact ⟨Y, oY, place_bound hC u i u0 (fun j => (h1 j).trans (mul_div_cancel₀ _ two_ne_zero)) (h2 ▸ hφ)⟩
  choose Y hY hb using key
  have hfd : ∀ i, FiniteDimensional ℂ ((u.c i).RelativeLieCochains (LocalHarmonicAnalysis.ur (Y i))) := fun i =>
    Module.rank_lt_aleph0_iff.1 ((hb i).trans_lt (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2 ^ (n + 1))))
  obtain ⟨f, hf⟩ := UnitaryBaseChange.Sw.bd_gen u.c X Y hY hfd
  haveI : FiniteDimensional ℂ (u.w.RelativeLieCochains (LocalHarmonicAnalysis.ur X)) := f
  rw [← Module.finrank_eq_rank ℂ]
  have hb' : ∀ i, Module.finrank ℂ ((u.c i).RelativeLieCochains (LocalHarmonicAnalysis.ur (Y i))) ≤ 2 ^ (n + 1) := fun i => by
    haveI := hfd i
    have := hb i
    rw [← Module.finrank_eq_rank ℂ] at this
    exact_mod_cast this
  refine le_trans (Nat.cast_le.2 (hf.trans (Finset.prod_le_prod' fun i _ => hb' i))) (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm, Nat.cast_pow]
  exact congrArg (fun c => ((2 : ℕ) : Cardinal) ^ (c * (n + 1))) (Fintype.card_congr (Equiv.refl _))

end ArtinAllFieldsLemmas.JO3_d11_ClassCo

set_option maxHeartbeats 800000 in
theorem ThetaMeasures.classCo_holds : ThetaMeasures.ClassCo := by
  unfold ThetaMeasures.ClassCo
  intro E _ _ n _ _ wt V _ _ ρ p m S T _ _ a θ Pi v x h M X hX
  exact ArtinAllFieldsLemmas.JO3_d11_ClassCo.class_bound ThetaMeasures.coBound_holds M.u M.cor (by rw [M.la]; exact h.piWt) hX

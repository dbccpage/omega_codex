import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.StandardIdentification
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.MaximalCompactAction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CochainDecomposition.LocalComponent
import Gln.Functoriality.SmallRank.Assembly.CuspForms.DefinitionComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.QuotientComparison
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CochainLevelInvariance
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem mem_isotypic_of_satake_eq_ae {K : Type} [Field K] [NumberField K] {N n : ℕ} (h : N = n + 1) (f : RamanujanSelberg.Form K) (hn : f.n = N)
    (π : AutomorphicRepresentationsGL.Cusp K (Fin (n + 1))) (hsat : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a ∧ RamanujanSelberg.satR π v = a)
    (ψ : RamanujanSelberg.G K N → ℂ) (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan (hn ▸ f.φ)) :
    (fun z => ψ (((ArtinGaloisProofs.StandardAdelicIdentification.cE h _).trans (RamanujanSelberg.AdelicModelIsomorphism.e (K := K) (n := n + 1)).toMulEquiv).symm z)) ∈ π.1 := by
  subst h
  obtain ⟨m, hm, φ, hc⟩ := f
  change m = n + 1 at hn
  subst hn
  obtain ⟨π', hU, hL⟩ := RamanujanSelberg.down K ⟨n + 1, hm, φ, hc⟩
  have hloc : ∀ v a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.satR π' v = a := fun v a h => ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K (n + 1) φ π' v hL).1 a h).2
  have e : π' = π := RamanujanSelberg.CuspFormFaithfulness.uniq π' π hm (by
    filter_upwards [hsat] with v ⟨a, ha, hb⟩
    rw [hloc v a ha, hb])
  subst e
  have key := ArtinGaloisProofs.FormToCuspidalRepresentation.mem_cuspidal_of_mem_spanOfForm (RamanujanSelberg.AdelicModelIsomorphism.e (K := K) (n := n + 1)) RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv hm π' hU φ (by
    filter_upwards [hsat] with v ⟨a, ha, hb⟩
    rw [hb]; exact ha) ψ hψ
  exact key

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)} {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D}
  {tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ} {U : Subgroup (GL (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K))} {i : ℕ}

theorem pi_mem (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N) (hS : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w))
    (ψ : RamanujanSelberg.G D.K D.N → ℂ) (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan (hn ▸ f.φ)) :
    (fun z => ψ ((ArtinGaloisProofs.StandardAdelicIdentification.toAdelicGroup M.hN).symm z)) ∈ M.Pi.1 := by
  refine mem_isotypic_of_satake_eq_ae M.hN f hn M.Pi ?_ ψ hψ
  filter_upwards [M.S0.finite_toSet.eventually_cofinite_notMem] with v hv
  have hv' : v ∉ S := M.hS0 ▸ hv
  exact ⟨A v, hS v hv', ArtinGaloisProofs.IsotypicCochainTensor.pi_sat D M v (fun h => hv (Finset.mem_coe.2 h)) ((hS v hv').1.trans (hn.trans M.hN))⟩

theorem tw_mem (s : ℝ) (φ : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1)) → ℂ) (h : φ ∈ M.Pi.1) :
    (fun z => ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet z) ^ s : ℝ) : ℂ) * φ z) ∈ (M.Pi.twAbs (s : ℂ)).1 := by
  rw [AutomorphicRepresentationsGL.Cusp.twAbs_val]
  refine ⟨φ, h, funext fun z => ?_⟩
  rw [Complex.ofReal_cpow (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le]
  rfl

theorem entry_mem (hι : IsStandardIdentification j M ι) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N) (hS : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w))
    (s : ℝ) (hs : ∀ x, tw x = ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s x) (ω : Alt D V i)
    (hω : ∀ X (ℓ : V →ₗ[ℂ] ℂ), (fun x => ℓ (ω X x)) ∈ ArtinGalois.Aut.SatakeSpan (hn ▸ f.φ))
    (p : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) :
    (fun z => TfQ M ι ev Yf tw i ω (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n z) p) ∈ (M.Pi.twAbs (s : ℂ)).1 := by
  by_cases h : p.1.card = i
  · have key := tw_mem s _ (pi_mem (M := M) f hn hS _
      (hω (fun m => Yf (p.1.orderEmbOfFin h m)) ((LinearMap.proj p.2).comp ev)))
    convert key using 2 with z
    have hz : ι (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n z) = (ArtinGaloisProofs.StandardAdelicIdentification.toAdelicGroup M.hN).symm z := by
      apply (ArtinGaloisProofs.StandardAdelicIdentification.toAdelicGroup M.hN).injective
      rw [MulEquiv.apply_symm_apply, toGA_eq_eH_symm j M ι hι, ContinuousMulEquiv.symm_apply_apply]
    show (if h : p.1.card = i then _ else 0) = _
    rw [dif_pos h, hs, hz]
    simp [ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃]
  · convert (M.Pi.twAbs (s : ℂ)).1.zero_mem with z
    show (if h : p.1.card = i then _ else 0) = _
    rw [dif_neg h]; rfl

theorem pi_le (x : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1)) → ℂ) (hx : x ∈ (M.Pi.twAbs ((M.l.ex : ℂ) / 2)).1) :
    x ∈ LocalHarmonicAnalysis.C2S (SimpleTraceFormula.Gam D.K (M.n + 1) (Real.log 2)) M.u.d.μ M.u.d.D (SimpleTraceFormula.AdelicUnipotentRadicals D.K (M.n + 1)) := by
  haveI := M.u.d.haar
  exact (SimpleTraceFormula.CuspidalSpectrum.of_triv M.u.d.hS (Real.log_pos one_lt_two) (M.u.d.hD _) M.cor.1).1.1 hx

theorem repr_of_mem (f : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ)
    (h : (fun z => f (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n z)) ∈ (M.Pi.twAbs ((M.l.ex : ℂ) / 2)).1) :
    ∃ v ∈ M.Zs, LocallySymmetricDeRham.Repr M.u.d.g v f := by
  refine ⟨EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (M.u.d.hD M.u.d.μ)) ⟨_, pi_le _ h⟩, ?_, ⟨_, pi_le _ h⟩, rfl, fun _ => rfl⟩
  rw [M.cor.2]
  exact Submodule.le_topologicalClosure _ ⟨⟨_, pi_le _ h⟩, h, rfl⟩

end ArtinGaloisProofs.CochainLevelInvariance

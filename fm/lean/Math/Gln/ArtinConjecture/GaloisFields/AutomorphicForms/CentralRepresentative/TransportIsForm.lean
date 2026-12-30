import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.SmoothInvariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CentralOneFormRepresentative
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArtinGaloisProofs.StandardAdelicIdentification ArtinGaloisProofs.DeterminantTwistForms
open scoped ArtinGalois.ArchimedeanStandardDatum Matrix.Norms.Operator Kronecker
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ}
variable (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) {V : Type} [AddCommGroup V] [Module ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)}
  {wt : (D.K →+* ℂ) → Fin D.N → ℤ} {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)} {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D}

theorem chi_triv {G : Type} [Group G] {K : Subgroup G} (L : ArithmeticGroupCohomology.Level ℂ G) (h : L = ArithmeticGroupCohomology.Level.triv ℂ K) (u : L.K) :
    ((L.χ u : ℂˣ) : ℂ) = 1 := by subst h; rfl

theorem finPart_U (hL : Lev D U Uw S) (u : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) :
    ∃ a ∈ U, IsFinPartA D a (iota M (1, u.1)) := by
  refine ⟨adelicFinitePart D (iota M (1, u.1)), (hL.1.1 _).2 fun w => ?_, fun a b => ⟨?_, rfl⟩⟩
  · have hm : AutomorphicCohomology.eN D.K M.n u.1 ∈ (ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodGL fun w => (Uw w).map (ArtinGalois.HarmonicCochainModel.cG M.hN (w.adicCompletion D.K)))).K := by
      rw [← M.hL]; exact u.2
    obtain ⟨h, hh, e⟩ := Subgroup.mem_iInf.1 hm w
    refine ⟨h, hh, ?_⟩
    have e' := congrArg Units.val e
    have k := key_fin M ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n), u.1)
    refine Matrix.ext fun a b => ?_
    have e2 := congrFun (congrFun e' (finCongr M.hN a)) (finCongr M.hN b)
    have k2 := congrArg (fun g : GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) => AutomorphicRepresentationsGL.ev w (g.val (finCongr M.hN a) (finCongr M.hN b))) k
    simp only [ArtinGalois.HarmonicCochainModel.cG, Units.coe_map] at e2 k2
    simp at e2 k2
    exact e2.trans k2.symm
  · funext v
    obtain ⟨v', rfl⟩ : ∃ w : AutomorphicRepresentationsGL.CP D.K, w.1 = v := ⟨⟨v, NumberField.IsTotallyComplex.isComplex v⟩, rfl⟩
    have k := congrArg (fun g : GL (Fin (M.n + 1)) ℂ => g.val (finCongr M.hN a) (finCongr M.hN b)) (key_inf M ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n), u.1) v')
    simp only [ArtinGalois.HarmonicCochainModel.cG, Units.coe_map] at k
    refine (InfinitePlace.Completion.ringEquivComplexOfIsComplex v'.2).injective ?_
    have k2 : RamanujanSelberg.AdelicModelIsomorphism.co v' ((iota M (1, u.1)).val a b) = (1 : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) (finCongr M.hN a) (finCongr M.hN b) := by
      simp at k
      exact k
    refine k2.trans ?_
    rw [Matrix.one_apply]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos (congrArg _ hab)]; exact (map_one _).symm
    · rw [if_neg hab, if_neg fun e => hab ((finCongr M.hN).injective e)]; exact (map_zero _).symm

variable {i : ℕ} {ω : Om D j ρi U i}

theorem lev_c (hL : Lev D U Uw S) (s : ℝ) (u : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    TfQ M (iota M) ev Yf (determinantNormTwist₃ s) i (ω : Alt D V i) (x.1, x.2 * u) =
      ((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ u : ℂ) • TfQ M (iota M) ev Yf (determinantNormTwist₃ s) i (ω : Alt D V i) x := by
  have hc : (((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ u : ℂˣ) : ℂ) = 1 := chi_triv M.L M.hL _
  obtain ⟨a, ha, hh⟩ := finPart_U M hL u
  rw [hc, one_smul]
  have e : iota M (x.1, x.2 * u) = iota M x * iota M (1, u.1) := by rw [← map_mul, Prod.mk_mul_mk, mul_one]
  funext ⟨P, b⟩
  by_cases hP : P.card = i
  swap
  · show dite _ _ _ = dite _ _ _
    rw [dif_neg hP, dif_neg hP]
  rw [TfQ_iota_apply M _ _ _ _ _ hP, TfQ_iota_apply M _ _ _ _ _ hP, twf_eq_detNorm_iota_rpow, twf_eq_detNorm_iota_rpow, e, detNorm_mul, detNorm_eq_one_of_mem_level M hL ha hh, mul_one,
    ω.2.2.2.1 _ a ha _ _ hh]

theorem form (hI : IsStandardIdentification j M (iota M)) (hY : IsBasisVectorTransport j M (iota M) Yf) (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi)
    (hL : Lev D U Uw S) (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) (hb : Function.Bijective ev)
    {χ : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n → ℂ}
    (hχ : ∀ g v, ev (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (iota M (g, 1))) v) = χ g • (M.u.w.W g *ᵥ ev v))
    (hinv : ∀ γ, DifferentialFormsRep D j ρi U i γ ω = ω)
    (hcent : ∀ X x t, ρi (cK D j t) ((ω : Alt D V i) X (x * cA D j t)) = (ω : Alt D V i) X x) :
    AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (TfQ M (iota M) ev Yf (determinantNormTwist₃ (M.l.ex / 2)) i (ω : Alt D V i)) :=
  ⟨⟨fun k hk x => eqK M hI hY hwt hE ha hb hχ _ hk x, fun γ hγ x => inv_c M hwt hE ha hinv hcent γ hγ x,
    fun u x => lev_c M hL _ u x⟩, smooth_c M _⟩

end ArtinGaloisProofs.CentralOneFormRepresentative

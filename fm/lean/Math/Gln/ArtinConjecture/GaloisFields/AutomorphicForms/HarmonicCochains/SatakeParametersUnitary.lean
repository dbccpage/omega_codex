import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.UnconjugatedCoordinate
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.TwistedEntry
import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.UnitaryModel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicEigenvectors.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.ArchimedeanParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.ArchimedeanComponents
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CochainRepresentationModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem comp_mem_sp_of_mem_fin {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {N n : ℕ} (h : N = n + 1)
    (e : RamanujanSelberg.G K N ≃ₜ* RamanujanSelberg.GK K N) (he : RamanujanSelberg.IsAdelicModelComparison e) (φ : RamanujanSelberg.G K N → ℂ) (hsph : ArtinGalois.Aut.Sph φ) (Pi : AutomorphicRepresentationsGL.Cusp K (Fin (n + 1)))
    (hU : Pi.Unitary) (hA : ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ a → a = RamanujanSelberg.satR Pi v)
    (T : RamanujanSelberg.G K N → AutomorphicRepresentationsGL.GA K (Fin (n + 1)))
    (hinf : ∀ g (w : AutomorphicRepresentationsGL.CP K), (T g).1.2 w = ArtinGalois.HarmonicCochainModel.cG h ℂ
      (Matrix.GeneralLinearGroup.map ((InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2).toRingHom.comp (RamanujanSelberg.evI w.1)) g))
    (hfin : ∀ g, (T g).2 = ArtinGalois.HarmonicCochainModel.cG h (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (Matrix.GeneralLinearGroup.map (RingHom.snd _ _) g)) :
    ∀ ψ ∈ Pi.fin, (fun g => ψ (T g)) ∈ ArtinGalois.Aut.SatakeSpan φ := by
  subst h
  intro ψ hψ
  have hT : ∀ g, T g = e g := fun g => by
    obtain ⟨-, h2, h3⟩ := he g
    refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
    · exact absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))
    · rw [hinf, h2]
      exact Units.ext (Matrix.ext fun a b => rfl)
    · rw [hfin, h3]
      exact Units.ext (Matrix.ext fun a b => rfl)
  simp only [hT]
  exact ArtinGaloisProofs.FormToCuspidalRepresentation.mem_spanOfForm_of_mem_finiteVectors e he n.succ_pos Pi hU φ hsph hA ψ hψ

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}

theorem evalRingHom_eq_ringEquivComplex_evI (ι : D.K →+* ℂ) (w : InfinitePlace D.K) (e : InfinitePlace.mk ι = w) (h : w.embedding = ι)
    (hw : w.IsComplex) (x : RamanujanSelberg.Ad D.K) :
    ArtinGalois.HarmonicFormComparison.ext D ι (((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp (RingHom.fst _ _)) x) =
      InfinitePlace.Completion.ringEquivComplexOfIsComplex hw (RamanujanSelberg.evI w x) := by
  subst e
  unfold ArtinGalois.HarmonicFormComparison.ext
  rw [if_pos h]
  rfl

theorem rawH_coE_eq_map_completion (i : AutomorphicRepresentationsGL.CP D.K) (g : RamanujanSelberg.G D.K D.N) :
    ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) g =
      Matrix.GeneralLinearGroup.map ((InfinitePlace.Completion.ringEquivComplexOfIsComplex i.2).toRingHom.comp (RamanujanSelberg.evI i.1)) g :=
  Units.ext (Matrix.ext fun a b => evalRingHom_eq_ringEquivComplex_evI (AutomorphicRepresentationsGL.coE i) i.1 (InfinitePlace.mk_embedding i.1) rfl i.2 _)

theorem card_ev {N : ℕ} {v : RamanujanSelberg.Pl D.K} {s t : Multiset ℂ} (hs : Multiset.card s = N) (ht : Multiset.card t = N)
    (hN : D.N = N) (h : ∀ k ∈ Finset.Icc 1 N, ArtinGalois.CohomologicalHeckeSystems.ev D v k t = UnitaryTraceFormula.ev v N k s) : s = t := by
  refine ArtinGaloisProofs.EigenvalueSatakePieces.multiset_eq_of_card_eq_of_esymm_eq hs ht fun k hk => ?_
  have h1 := h k hk
  unfold ArtinGalois.CohomologicalHeckeSystems.ev UnitaryTraceFormula.ev at h1
  subst hN
  have e : (SymplecticTransfer.qv v : ℂ) ^ (((k * (D.N - k) : ℕ) : ℂ) / 2) = (Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ (k * (D.N - k)) := by
    rw [div_eq_inv_mul, Complex.cpow_mul_nat, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by exact Nat.cast_nonneg _)]
    congr 1
    push_cast
    rw [one_div]
    rfl
  rw [e] at h1
  have hne : (Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ (k * (D.N - k)) ≠ 0 := by
    refine pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 ?_)))
    exact Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
  exact (mul_left_cancel₀ hne h1).symm

theorem form_cast {N : ℕ} (f : RamanujanSelberg.Form D.K) (hn : f.n = N) :
    0 < N ∧ RamanujanSelberg.IsCuspForm (hn ▸ f.φ : RamanujanSelberg.G D.K N → ℂ) ∧ (∀ w a, RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w (hn ▸ f.φ : RamanujanSelberg.G D.K N → ℂ) a) ∧
      (ArtinGalois.Aut.Sph f.φ → ArtinGalois.Aut.Sph (hn ▸ f.φ : RamanujanSelberg.G D.K N → ℂ)) := by
  subst hn
  exact ⟨f.pos, f.cusp, fun _ _ h => h, fun h => h⟩

theorem model_unit (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N) (hSat : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) :
    M.Pi.Unitary ∧ ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v (hn ▸ f.φ) a → a = RamanujanSelberg.satR M.Pi v := by
  obtain ⟨obj574, hc, hSat', -⟩ := form_cast f hn
  replace hSat : ∀ w ∉ S, RamanujanSelberg.Sat w (hn ▸ f.φ : RamanujanSelberg.G D.K D.N → ℂ) (A w) := fun w hw => hSat' w _ (hSat w hw)
  revert hc hSat
  generalize (hn ▸ f.φ : RamanujanSelberg.G D.K D.N → ℂ) = φ
  intro hc hSat
  obtain ⟨π, hU, hL⟩ := RamanujanSelberg.down D.K ⟨D.N, obj574, φ, hc⟩
  have hloc : ∀ v a, RamanujanSelberg.Sat v φ a → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = a := fun v a h =>
    (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds D.K D.N φ π v hL).1 a h
  have key : ∀ v ∉ (M.S0 : Set (RamanujanSelberg.Pl D.K)), AutomorphicTensorProduct.sat (M.Pi.loc v) = A v ∧ RamanujanSelberg.satR π v = A v := fun v hv => by
    have hv' : v ∉ S := M.hS0 ▸ hv
    obtain ⟨hsph, hsat⟩ := hloc v _ (hSat v hv')
    refine ⟨card_ev (v := v) (ArtinGaloisProofs.EigenvalueSatakePieces.card_sat M.Pi v ?_) ?_ M.hN fun k hk => ?_, hsat⟩
    · exact (ArtinGaloisProofs.EigenvalueSatakePieces.loc_ev (Nat.succ_pos _) M.a _ M.hLev M.sph M.eig v (by simpa using hv) 0).1
    · rw [← hsat, ← M.hN]
      exact ArtinGaloisProofs.EigenvalueSatakePieces.card_sat π v hsph
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
      have h3 := (ArtinGaloisProofs.EigenvalueSatakePieces.loc_ev (Nat.succ_pos _) M.a _ M.hLev M.sph M.eig v (by simpa using hv) ⟨k - 1, by omega⟩).2
      unfold ArtinGalois.HarmonicCochainModel.thA at h3
      rw [MvPolynomial.aeval_X] at h3
      simpa [Nat.sub_add_cancel h1] using h3
  have hco : ∀ᶠ v in cofinite, v ∉ (M.S0 : Set (RamanujanSelberg.Pl D.K)) := M.S0.finite_toSet.eventually_cofinite_notMem
  have tr : ∀ (N m : ℕ) (h : N = m) (π : AutomorphicRepresentationsGL.Cusp D.K (Fin N)) (_ : π.Unitary), ∃ π' : AutomorphicRepresentationsGL.Cusp D.K (Fin m),
      π'.Unitary ∧ ∀ v, RamanujanSelberg.satR π' v = RamanujanSelberg.satR π v := by
    rintro N m rfl π hπ
    exact ⟨π, hπ, fun _ => rfl⟩
  obtain ⟨π', hU', hs'⟩ := tr _ _ M.hN π hU
  have e : M.Pi = π' := ArtinGaloisProofs.WeightConventionPairing.same (Nat.succ_pos _) _ _ (hco.mono fun v hv =>
    (key v hv).1.trans ((key v hv).2.symm.trans (hs' v).symm))
  refine ⟨e ▸ hU', hco.mono fun v hv a ha => ?_⟩
  rw [e, hs', (hloc v a ha).2]

theorem comp_eH_symm_mem_sp {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
    (ι : (ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) ≃* RamanujanSelberg.G D.K D.N) (hι : IsStandardIdentification j M ι) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N)
    (hS : ArtinGalois.Aut.Sph f.φ) (hreg : UnitaryTraceFormula.RegAlg f) (hSat : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w))
    (ψ : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1)) → ℂ) (hψ : ψ ∈ M.Pi.fin) :
    (fun g => ψ ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm (ι.symm g))) ∈ ArtinGalois.Aut.SatakeSpan (hn ▸ f.φ) := by
  obtain ⟨e, -, he, -, -⟩ := ArtinGalois.HarmonicFormComparison.piMod_holds D f hn hS hreg
  obtain ⟨hU, hA⟩ := model_unit M f hn hSat
  have hsph : ArtinGalois.Aut.Sph (hn ▸ f.φ : RamanujanSelberg.G D.K D.N → ℂ) := (form_cast f hn).2.2.2 hS
  refine comp_mem_sp_of_mem_fin M.hN e he _ hsph M.Pi hU hA (fun g => (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm (ι.symm g)) (fun g w => ?_) (fun g => ?_) ψ hψ
  · rw [← cG_rawH_eH j M ι hι, rawH_coE_eq_map_completion, ContinuousMulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  · rw [← cG_finP_eH j M ι hι, ContinuousMulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rfl

end ArtinGaloisProofs.CochainRepresentationModel

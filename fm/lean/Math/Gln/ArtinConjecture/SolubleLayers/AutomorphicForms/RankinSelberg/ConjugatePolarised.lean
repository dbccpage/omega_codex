import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.ConjugateFormPolarization
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.ConjugateLocal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Dual
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
noncomputable section
namespace ArtinSoluble.X.A12
open NumberField IsDedekindDomain Matrix ArtinGaloisProofs.F8B_tw
namespace ConjPol
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {n : ℕ}

variable (k) in
abbrev cc : k ≃+* k := (IsCMField.complexConj k).toRingEquiv

lemma conjPl_iff {w w' : RamanujanSelberg.Pl k} : UnitaryTraceFormula.IsConjugatePlace w w' ↔ w' = AutomorphicRepresentationsGL.plE (cc k) w := by
  have e (x y : 𝓞 k) : (y : k) = IsCMField.complexConj k x ↔ x = RingOfIntegers.mapRingEquiv (cc k) y :=
    (eq_comm.trans (Function.Involutive.eq_iff (IsCMField.complexConj_apply_apply k))).trans
      (RingOfIntegers.ext_iff (y := RingOfIntegers.mapRingEquiv (cc k) y)).symm
  simp only [UnitaryTraceFormula.IsConjugatePlace, e]
  exact ⟨fun h => HeightOneSpectrum.ext (Ideal.ext fun y => (h _ y rfl).symm), by rintro rfl _ y rfl; rfl⟩

lemma conjOf_eq (w : RamanujanSelberg.Pl k) : AutomorphicRepresentationsGL.plE (cc k) (ArtinGalois.PW.conjOf w) = w := by
  have h : ∃ w', UnitaryTraceFormula.IsConjugatePlace w w' := ⟨_, conjPl_iff.2 rfl⟩
  rw [ArtinGalois.PW.conjOf, dif_pos h]
  exact (conjPl_iff.1 fun x y e => (h.choose_spec y x (by rw [e, IsCMField.complexConj_apply_apply])).symm).symm

open ArtinGaloisProofs.a12_conj InfinitePlace.Completion in
lemma map_eq {c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k} (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (g : RamanujanSelberg.G k n) : GeneralLinearGroup.map c.toRingHom g = cjM (cc k) g := by
  refine ee.injective (.trans ?_ (ee_cjT_eq_cjG_ee _ g).symm)
  refine Prod.ext (Prod.ext (funext fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2).elim) (funext fun w => ?_)) ?_
  · simp only [AutomorphicRepresentationsGL.cjG, (isE_ee _).2.1]
    have co (w : AutomorphicRepresentationsGL.CP k) : Continuous fun x : InfiniteAdeleRing k => ringEquivComplexOfIsComplex w.2 (x w.1) :=
      (isometry_extensionEmbedding w.1).continuous.comp (continuous_apply w.1)
    have al (w : AutomorphicRepresentationsGL.CP k) (a) : ringEquivComplexOfIsComplex w.2 (algebraMap k (InfiniteAdeleRing k) a w.1) = w.1.embedding a := extensionEmbedding_coe w.1 _
    have e := (InfiniteAdeleRing.denseRange_algebraMap k).equalizer ((co w).comp (tau_cont c hc)) ((AutomorphicRepresentationsGL.tau_cont (cc k) w).comp (co (AutomorphicRepresentationsGL.cpE (cc k) w)))
      (funext fun a => by simp only [Function.comp_apply, tau_alg c hc, al]; exact (AutomorphicRepresentationsGL.complexEmbedding_transport (cc k) w a).symm)
    refine Units.ext (Matrix.ext fun i j => .trans ?_ (congrFun e (g.1 i j).1))
    exact congrArg (fun x : InfiniteAdeleRing k => ringEquivComplexOfIsComplex w.2 (x w.1)) ((congrArg Prod.fst (c_eq c hc (g.1 i j))).trans (add_zero _))
  simp only [AutomorphicRepresentationsGL.cjG, (isE_ee _).2.2]
  have e := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.equalizer (sig_cont c hc) (AutomorphicRepresentationsGL.continuous_finiteAdeleTransport (σ := cc k)) (funext fun a => (sig_alg c hc a).trans (AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap (σ := cc k) a).symm)
  exact Units.ext (Matrix.ext fun i j => ((congrArg Prod.snd (c_eq c hc (g.1 i j))).trans (zero_add _)).trans (congrFun e (g.1 i j).2))

lemma loc {hn} {φ : RamanujanSelberg.G k n → ℂ} {hφ} (P : ArtinGalois.Aut.Polarised ⟨n, hn, φ, hφ⟩) {w σ} (h : ArtinGalois.Aut.Loc w φ σ) :
    ArtinGalois.Aut.Loc (AutomorphicRepresentationsGL.plE (cc k) w) φ (conjIrr (cc k) (dualIrr σ)) := by
  have d := good_dualForm.cu ⟨hφ, P.1⟩
  refine (good_conjugateMap (cc k)).loc d.2 (P.2.2.mono fun v ⟨a, s, t⟩ b h => ?_) hφ.ne (π := dualIrr σ) (lT _ w) (conjugateMap_localEmbedding _ w) (.refl ℂ σ.V) (fun _ _ => (one_smul ℂ _).symm)
    (good_dualForm.loc P.1 (good_dualForm.sat φ) d.1.ne (π := σ) th th_jFin (.refl ℂ σ.V) (fun _ _ => (one_smul ℂ _).symm) h)
  rw [ArtinGaloisProofs.e_tw.sat_unique d.1.ne h (satake_dualForm s)]; exact t _ (conjPl_iff.2 rfl)

lemma isTw {x : LocalCorrespondence.LF} {a b c d : LocalCorrespondence.Irr x n} {χ} : a.Iso b → b.IsDetCharacterTwist χ c → c.Iso d → a.IsDetCharacterTwist χ d :=
  fun ⟨e, h⟩ ⟨f, i⟩ ⟨g, j⟩ => ⟨e ≪≫ₗ f ≪≫ₗ g, by simp [h, i, j]⟩
end ConjPol
open ConjPol

theorem ConjForm_holds : ArtinGalois.BaseChangeLemmaOfInputs.ConjForm := by
  intro k _ _ c n φ hc h φ'
  rw [show φ' = star (mv (cjM (cc k)) 1 φ) from funext fun g => congrArg star ((congrArg φ (map_eq hc g)).trans (mul_one _).symm)]
  exact ⟨ArtinGaloisProofs.e_tw.cusp_star ((good_conjugateMap _).cusp _ h), fun w a s => ArtinGaloisProofs.e_tw.sat_star (v := w) (conjOf_eq w ▸ satake_conjugate (cc k) _ s)⟩

theorem AConjForm_holds : ArtinGalois.BaseChangeLemmaOfInputs.AConjForm := fun _ => ConjForm_holds

theorem APolLoc_holds : ArtinGalois.BaseChangeLemmaOfInputs.APolLoc := by
  intro comp llc _ _ _ k _ _ n hn φ φ' hφ hφ' w w' σ σ' τ τ' χ P P' c s s' t t' un ⟨e, he⟩
  obtain rfl := conjPl_iff.1 c
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  refine ⟨(χ.comp (Units.map (AutomorphicRepresentationsGL.completionTransportEquiv (cc k) w).toMonoidHom))⁻¹, fun z v => inv_eq_one.2 (un _ ((valuation_completionTransport _ w z.1).trans v)), by rintro rfl; exact inv_one,
    isTw (c := conjIrr (cc k) (dualIrr σ')) (((comp a ε r L k _ P.1).1 _).2 _ _ t (loc P s)) ⟨e, fun g y => (he (th (lT _ w g)) y).trans ?_⟩ (((comp a ε r L k _ P'.1).1 _).2 _ _ (loc P' s') t')⟩
  refine congrArg (fun u : ℂˣ => u.1 • e (σ.π (th (lT _ w g)) y)) (.trans (congrArg χ ?_) (map_inv χ _))
  exact (Units.ext (SymplecticTransfer.starGL_det (lT _ w g))).trans ((map_inv GeneralLinearGroup.det (lT _ w g)).trans (congrArg _ (GeneralLinearGroup.map_det _ g)))
end ArtinSoluble.X.A12

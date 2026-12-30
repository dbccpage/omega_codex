import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitIntegrandSplitting.SuperdiagonalSum
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Matrix IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ}
  {Tw : Tower2 k}

def TestFunctionLocalFactor (D : FiniteLocalData g n) (X : RamanujanSelberg.G k (2 * n + 1)) (v' : (places k).V) : ℂ :=
  if h : (places k).split v' then D.Φs v' h (cpt (g.Qs v' h).w X).val else D.Φi v' h (cpt (g.Qi v' h).w X).val

theorem testFunction_eq_finprod_localFactor (D : FiniteLocalData g n) (X : RamanujanSelberg.G k (2 * n + 1)) : D.Φ X = ∏ᶠ v', TestFunctionLocalFactor D X v' := rfl

theorem fin_supp (D : FiniteLocalData g n) (hD : D.IsAdmissibleLocalData₂) (X : RamanujanSelberg.G k (2 * n + 1)) (hX : g.InAdelicSymmetricSpace X) :
    Function.HasFiniteMulSupport (TestFunctionLocalFactor D X) := by
  have hK : ∀ᶠ v' : (places k).V in Filter.cofinite, cpt v'.1 X ∈ RamanujanSelberg.KO v'.1 (2 * n + 1) :=
    (Subtype.val_injective.tendsto_cofinite).eventually (eventually_cpt_mem_KO X)
  have := (hD.1.and hK).mono fun v' hv => hv.1 X hX hv.2
  exact Filter.eventually_cofinite.1 this

theorem translationBySection_congr (S : Sys T Tw n gc g κ O) {X X' : RamanujanSelberg.G k (2 * n + 1)}
    (h : GeneralLinearGroup.map pf X = GeneralLinearGroup.map pf X') : S.Φa X = S.Φa X' := by
  obtain ⟨x, Φ, vv, hΦ, -⟩ := S.arch
  rw [hΦ, hΦ]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  congr 1
  unfold cI
  refine Matrix.ext fun i j => ?_
  have e := congrArg (fun Y : GL (Fin (2 * n + 1)) (InfiniteAdeleRing k) => Y.val i j w) h
  simp only [Matrix.map_apply]
  exact congrArg _ e

theorem FD_congr (D : FiniteLocalData g n) {v : (places k).V} (h : (places k).split v) {X X' : RamanujanSelberg.G k (2 * n + 1)}
    (hA : AgreeOffPlacesAbove g v X X') {v' : (places k).V} (hv : v' ≠ v) : TestFunctionLocalFactor D X v' = TestFunctionLocalFactor D X' v' := by
  have hT := notMem_placesAbove_of_ne g v h hv
  unfold TestFunctionLocalFactor
  split_ifs with h'
  · rw [hA.2 _ (by rw [(g.hs v' h').1]; exact hT)]
  · rw [hA.2 _ (by rw [(g.hi v' h').1]; exact hT)]

def G0 (S : Sys T Tw n gc g κ O) (D : FiniteLocalData g n) (v : (places k).V) (h : (places k).split v)
    (X : RamanujanSelberg.G k (2 * n + 1)) (t : RamanujanSelberg.Ad k) : ℂ :=
  S.Φa X * (∏ᶠ (v' : (places k).V) (_ : v' ≠ v), TestFunctionLocalFactor D X v') *
    (((g.ψ (RemoveTwoComponents (g.Qs v h).w (conjOf (g.Qs v h).w) t))⁻¹ : Circle) : ℂ)

theorem G0_congr (S : Sys T Tw n gc g κ O) (D : FiniteLocalData g n) (v : (places k).V) (h : (places k).split v)
    {X X' : RamanujanSelberg.G k (2 * n + 1)} {t t' : RamanujanSelberg.Ad k} (hA : AgreeOffPlacesAbove g v X X') (ht : t.1 = t'.1)
    (ht2 : ∀ w' ∉ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, t.2 w' = t'.2 w') : G0 S D v h X t = G0 S D v h X' t' := by
  unfold G0
  rw [translationBySection_congr S hA.1, Rm_eq_of_components_eq g v h ht ht2]
  congr 2
  exact finprod_congr fun v' => finprod_congr fun hv => FD_congr D h hA hv

theorem ident (S : Sys T Tw n gc g κ O) (D D2 : FiniteLocalData g n) (hD2 : D2.IsAdmissibleLocalData₂) (v : (places k).V)
    (h : (places k).split v) {r : ℕ} (hr2 : 2 * r ≤ 2 * n + 1)
    (hag : ∀ X v', v' ≠ v → TestFunctionLocalFactor D2 X v' = TestFunctionLocalFactor D X v') (a : RamanujanSelberg.G k r) (b : KernelCoordinateDomain g (2 * n + 1) r) :
    GlobalKernelIntegrand g (2 * n + 1) r (S.Φa * D2.Φ) a b = SplitLocalIntegrand (g.Qs v h) (2 * n + 1) r (D2.Φs v h) (cpt (g.Qs v h).w a)
        (Matrix.GeneralLinearGroup.map (eR g (g.Qs v h).w).toRingHom (cpt (conjOf (g.Qs v h).w) a)) (prS g v h b) *
      G0 S D v h (g.act (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) r).map (algebraMap k (RamanujanSelberg.Ad k))))
        (aH (2 * n + 1) r a * uH g (2 * n + 1) r b)) (sd (uH g (2 * n + 1) r b).val) := by
  have hX : g.InAdelicSymmetricSpace (g.act (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) r : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) k).map
      (algebraMap k (RamanujanSelberg.Ad k)))) (aH (2 * n + 1) r a * uH g (2 * n + 1) r b)) :=
    ArtinGaloisProofs.SliceLevelBound.act_mem_symmetricSpace_of_involutive (cc g) (ArtinGaloisProofs.SliceLevelBound.blockSwapMatrix_mem_symmetricSpace hr2) _
  have hsplit := mul_finprod_cond_ne v (fin_supp D2 hD2 _ hX)
  unfold GlobalKernelIntegrand SplitLocalIntegrand G0
  rw [Pi.mul_apply, testFunction_eq_finprod_localFactor, ← hsplit]
  rw [finprod_congr fun v' => finprod_congr fun hv => hag _ v' hv]
  have hv : TestFunctionLocalFactor D2 (g.act (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) r : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) k).map
      (algebraMap k (RamanujanSelberg.Ad k)))) (aH (2 * n + 1) r a * uH g (2 * n + 1) r b)) v =
      D2.Φs v h ((upperLeftBlockEmbed (2 * n + 1) (cpt (g.Qs v h).w a).val *
        (g.Qs v h).splitLocalYElement (2 * n + 1) r (prS g v h b).1.1 (prS g v h b).1.2)⁻¹ * blockSwapMatrix (2 * n + 1) r *
        (upperLeftBlockEmbed (2 * n + 1) (GeneralLinearGroup.map (eR g (g.Qs v h).w).toRingHom (cpt (conjOf (g.Qs v h).w) a)).val *
          (g.Qs v h).splitLocalYElement (2 * n + 1) r (-(prS g v h b).1.1) (prS g v h b).2)) := by
    unfold TestFunctionLocalFactor; rw [dif_pos h, cpt_x g v h hr2 a b]
  rw [hv, chi_eq, splitLocalCharacter_eq_superdiagSum, splitLocalCharacter_eq_superdiagSum, ← sd_w, ← conj_superdiagSum_adelicUnipotent_snd, ← Circle.coe_inv,
    psi_split g (g.Qs v h).w (sd (uH g (2 * n + 1) r b).val), ← Circle.coe_inv_eq_conj]
  simp only [Circle.coe_mul]
  ring

end
end ArtinGaloisProofs.SplitIntegrandFactorisation

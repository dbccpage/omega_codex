import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.FrobeniusRoots
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.DualOfSum
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.DualWeilDeligne
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.BaseChangeAlongIsomorphism
import Gln.ArtinConjecture.GaloisFields.LFunctions.KatzComparison.WeilDeligneShifts
set_option autoImplicit false
open Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FrobeniusRootsInertiaInvariants
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.a12_b41 (InertiaInvariantFrobeniusRoots RF_eq_of_iso frobenius_RF_eq_of_deg_eq_neg_one RF_eq_charpoly_roots_of_unramified RF_eq_sum_of_isSum dualWeilDeligne₃ isDual_dualWeilDeligne isSum_dual nrm_zero')
open ArtinGaloisProofs.AdmissiblePointExistence (unitaryDetTwist spherical_twist₂ eventually_satake_twist₂)

theorem prod_map_sum {ι : Type} (s : Finset ι) (M : ι → Multiset ℂ) (g : ℂ → ℂ) :
    ((∑ i ∈ s, M i).map g).prod = ∏ i ∈ s, ((M i).map g).prod := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, Multiset.map_add, Multiset.prod_add, ih]

variable {k : DworkFamily.St.Fld} [NumberField k]

theorem tw_sum {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε rr) (t : ℝ) {w : RamanujanSelberg.Pl k} {n : ℕ}
    (σ : LocalCorrespondence.Irr (lf w) n) :
    LocalCorrespondence.WD.IsSum (fun _ : Fin 1 => rr _ n σ) (fun _ => (t : ℂ) * I)
      (rr _ n (ArtinGaloisProofs.F8B_tw.twIrr σ (ArtinGaloisProofs.CuspFormCharacterTwist.cw (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) w)
        (ArtinGaloisProofs.CuspFormCharacterTwist.isOpen_setOf_cw_det_eq_one (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) w n))) := by
  obtain ⟨Y, hY1, hY2⟩ := hr.2.2.tw (lf w) n σ (ArtinGaloisProofs.F8B_tw.twIrr σ _ _) _
    (ArtinGaloisProofs.CuspFormCharacterTwist.continuous_localCharacter₂ (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) w) ⟨LinearEquiv.refl ℂ σ.V, fun g y => rfl⟩
  refine ⟨by simp, fun _ => Y.val, ?_, fun _ => ⟨hY1, fun g => ?_⟩⟩
  · rw [iSup_const]
    exact LinearMap.range_eq_top.2 fun v => ⟨Matrix.mulVec (Y⁻¹).val v, by simp [Matrix.mulVec_mulVec]⟩
  · rw [hY2, normCharacter_localComponent_artin hr.1 t w g]

theorem block_dual [NumberField.IsCMField k] (X2 : ArtinGalois.TopN2.X2) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (hD : ArtinGalois.AutomorphicHeckeAnalysis.DualFrobeniusRoots.DualRootsB)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε rr) (π : ArtinGalois.PW.Form k) (t : ℝ) (g : RamanujanSelberg.Form k)
    (hg : ArtinGalois.Aut.Sph g.φ) (hN : ArtinGalois.Pair.Near g (unitaryDetTwist π.out.1 (-t))) (w : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (lf w) g.n)
    (hL : ArtinGalois.Aut.Loc w g.φ σ) (Φ : (lf w).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (X : ℂ) :
    ((InertiaInvariantFrobeniusRoots (dualWeilDeligne₃ (rr _ _ σ)) Φ).map fun α => 1 - α * X).prod =
      ((ArtinGalois.PW.roots (ArtinGalois.PW.conjugateDualForm π).out.1 (ArtinGalois.PW.conjOf w)).map fun α =>
        1 - α * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ ((t : ℂ) * I) * X).prod := by
  have hf : ArtinGalois.Aut.Sph π.out.1.φ := π.out.2.1
  have hn : g.n = π.out.1.n := near_n g (unitaryDetTwist π.out.1 (-t)) hg (spherical_twist₂ π.out.1 (-t) hf) hN
  obtain ⟨gn, gpos, gφ, gc⟩ := g
  simp only at hn hg hL σ
  subst hn
  obtain ⟨σf, hσf⟩ := ArtinGalois.TopN3.nLocEx2_holds X2 L2 k π.out.1.n π.out.1.φ w π.out.1.cusp hf
  have hτ := ArtinGaloisProofs.CuspFormCharacterTwist.tw_loc (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) π.out.1.cusp hσf
  have hrel : ∀ᶠ u in Filter.cofinite, ∀ b, RamanujanSelberg.Sat u gφ b →
      RamanujanSelberg.Sat u (ArtinGaloisProofs.CuspFormCharacterTwist.tw (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) π.out.1.φ) b := by
    filter_upwards [(hN : ∀ᶠ u in Filter.cofinite, _), hf, eventually_satake_twist₂ π.out.1 (-t),
      ArtinGaloisProofs.CuspFormCharacterTwist.sat_tw (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := k) (-t)) π.out.1.φ] with u hu ⟨b0, hb0⟩ htw hst b hb
    obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif u
    have h1 := htw b0 hb0
    have h2 := hst ϖ hϖ b0 hb0
    have e : b = b0.map fun z => ((RamanujanSelberg.q u : ℝ) : ℂ) ^ (((-t : ℝ) : ℂ) * I) * z :=
      ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero gc.ne hb)
        (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero (unitaryDetTwist π.out.1 (-t)).cusp.ne h1) fun m hm => by
          have := hu m hm
          simp only [ArtinGalois.Pair.cuspFormDatum] at this
          rwa [ArtinGaloisProofs.e_tw.sat_eq gc.ne hb, ArtinGaloisProofs.e_tw.sat_eq (unitaryDetTwist π.out.1 (-t)).cusp.ne h1] at this
    rw [e]
    simp only [cw_normCharacter_uniformizer t u hϖ] at h2
    exact h2
  have hτg := loc_transfer hg hrel hτ
  have hiso := ArtinGaloisProofs.FormLocalComponentsFinite.loc_uniq π.out.1.pos hL hτg
  have hrec := (hr.2.2.inj _ _ _ _).1 hiso
  have hd1 := ArtinGaloisProofs.WeilDeligneUnramifiedShift.dual_iso hrec (isDual_dualWeilDeligne _)
  have hd2 := ArtinGaloisProofs.WeilDeligneUnramifiedShift.dual_unique (isDual_dualWeilDeligne _) hd1
  rw [RF_eq_of_iso hd2, RF_eq_sum_of_isSum (isSum_dual (tw_sum hr t σf)) Φ, Fin.sum_univ_one, Multiset.map_map]
  have H := hD k π w a ε rr hr σf hσf (dualWeilDeligne₃ (rr _ _ σf)) (isDual_dualWeilDeligne _) Φ hΦ
    (((RamanujanSelberg.q w : ℝ) : ℂ) ^ ((t : ℂ) * I) * X)
  rw [detOn_one_sub_frobenius_eq_prod_roots] at H
  have hnr : LocalCorrespondence.LF.nrm (-((t : ℂ) * I)) Φ = ((RamanujanSelberg.q w : ℝ) : ℂ) ^ ((t : ℂ) * I) := by
    have hq : ((RamanujanSelberg.q w : ℝ) : ℂ) = ((lf w).q : ℂ) := by simp [RamanujanSelberg.q, LocalCorrespondence.LF.q]
    rw [hq]
    unfold LocalCorrespondence.LF.nrm
    rw [hΦ]
    congr 1
    push_cast
    ring
  refine Eq.trans ?_ (H.trans ?_)
  · congr 1
    refine Multiset.map_congr rfl fun α _ => ?_
    simp only [Function.comp_apply, hnr]
    ring
  · congr 1
    refine Multiset.map_congr rfl fun α _ => ?_
    ring

section pt
variable [NumberField.IsCMField k] {k' L K : DworkFamily.St.Fld} [NumberField K] [NumberField L] {hS : ArtinGalois.FieldTowers.Setting k k' L K}

theorem clause1 (X2 : ArtinGalois.TopN2.X2) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (hD : ArtinGalois.AutomorphicHeckeAnalysis.DualFrobeniusRoots.DualRootsB)
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {r : ℕ} {c : ArtinGalois.AsaiFamilyMasses.Cf (ArtinGalois.PW.base T) r} {t : Fin c.1 → ℝ}
    {S : RamanujanSelberg.RealIsobaricSum k} (hP : ArtinGalois.AutomorphicHeckeAnalysis.L8.IsPt c t S) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    (w : RamanujanSelberg.Pl k) (σ : LocalCorrespondence.Irr (lf w) r) (hσ : ArtinGalois.Aut.IsobaricHasFiniteParameter rr w S (rr (lf w) r σ))
    (Φ : (lf w).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    (∀ X : ℂ, LocalCorrespondence.detOn (1 - X • (rr (lf w) r σ).ρ Φ) (rr (lf w) r σ).inertiaInvariantsKerMonodromy = ∏ b,
      ((ArtinGalois.PW.roots (c.2.1 b).out.1 w).map fun α => 1 - α * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-(t b * I)) * X).prod) ∧
    ∀ Vd : LocalCorrespondence.WD (lf w) r, (rr (lf w) r σ).IsDual Vd → ∀ X : ℂ, LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy =
      ∏ b, ((ArtinGalois.PW.roots ((ArtinGalois.PW.base T).star (c.2.1 b)).out.1 (ArtinGalois.PW.conjOf w)).map fun α =>
        1 - α * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (t b * I) * X).prod := by
  obtain ⟨U, hU, hsum⟩ := hσ
  obtain ⟨e, he⟩ := near_twist_of_strongMultiplicityOne hP
  have hx : ∀ i, S.x i = 0 := hP.1.1
  have hnr : ∀ i (z : ℂ), LocalCorrespondence.LF.nrm ((S.x i : ℝ) : ℂ) Φ * z = z := fun i z => by
    rw [hx i, Complex.ofReal_zero, nrm_zero', one_mul]
  have hnr' : ∀ i (z : ℂ), LocalCorrespondence.LF.nrm (-((S.x i : ℝ) : ℂ)) Φ * z = z := fun i z => by
    rw [hx i, Complex.ofReal_zero, neg_zero, nrm_zero', one_mul]
  constructor
  · intro X
    rw [detOn_one_sub_frobenius_eq_prod_roots, RF_eq_sum_of_isSum hsum Φ, prod_map_sum]
    refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) (e.prod_comp (fun b =>
      ((ArtinGalois.PW.roots (c.2.1 b).out.1 w).map fun α => 1 - α * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-(t b * I)) * X).prod))
    obtain ⟨σi, hLi, hIi⟩ := hU i
    rw [← RF_eq_of_iso hIi, block X2 L2 hr _ (c.2.1 (e i)).out.2.1 (t (e i)) (S.f i) (hP.1.2 i) (he i) w σi hLi Φ hΦ,
      Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun α _ => ?_
    simp only [Function.comp_apply, hnr]
  · intro Vd hVd X
    have hVi := ArtinGaloisProofs.WeilDeligneUnramifiedShift.dual_unique hVd (isDual_dualWeilDeligne _)
    rw [detOn_one_sub_frobenius_eq_prod_roots, RF_eq_of_iso hVi, RF_eq_sum_of_isSum (isSum_dual hsum) Φ, prod_map_sum]
    refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) (e.prod_comp (fun b =>
      ((ArtinGalois.PW.roots ((ArtinGalois.PW.base T).star (c.2.1 b)).out.1 (ArtinGalois.PW.conjOf w)).map fun α =>
        1 - α * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (t b * I) * X).prod))
    obtain ⟨σi, hLi, hIi⟩ := hU i
    have hd1 := ArtinGaloisProofs.WeilDeligneUnramifiedShift.dual_iso hIi (isDual_dualWeilDeligne _)
    have hd2 := ArtinGaloisProofs.WeilDeligneUnramifiedShift.dual_unique (isDual_dualWeilDeligne _) hd1
    rw [Multiset.map_map, ← RF_eq_of_iso hd2]
    have H := block_dual X2 L2 hD hr (c.2.1 (e i)) (t (e i)) (S.f i) (hP.1.2 i) (he i) w σi hLi Φ hΦ X
    refine Eq.trans ?_ H
    congr 1
    refine Multiset.map_congr rfl fun α _ => ?_
    simp only [Function.comp_apply, hnr']

end pt

end ArtinGaloisProofs.FrobeniusRootsInertiaInvariants

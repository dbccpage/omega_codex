import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepLemmas
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianPlaceComparison.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateComponents.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.SumsTensorsInductions
import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.WeilNormUnderExtension
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinSoluble.X.ConductorStepBounds.Bd
open NumberField Filter Matrix ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGaloisProofs.e_l1c
open LocalCorrespondence (lf WD)
open ArtinGalois.ConverseMainTheoremsReduction (Bdd)

structure ConductorBoundInputs : Prop where
  main : ArtinGalois.LocalGlobalCompatibilityInputs.Main
  base : ArtinGalois.BaseChangeIntermediate.Base
  ops : ArtinGalois.E.Ops
  loc : ArtinGalois.DeligneLocalConstants.Loc
  gam : ArtinGalois.E.FunGam
  sum : ArtinGalois.BaseChangeIntermediate.FunSum
  e22 : ArtinGalois.E.ParameterEqOfGammaFactorEq
  chars : ArtinGalois.AbelianExtensionCharacters.StepChars
  conj : ArtinGalois.AbelianExtensionCharacters.Conj
  wa : ArtinGalois.EL.WDa
  wb : ArtinGalois.EL.WDb
  wc : ArtinGalois.EL.WDc
  rk : ArtinGalois.FamilyRanksAndTraces.Ranks
  l2c : ArtinGalois.BaseChangeIntermediate.L2c

variable {x y : LocalCorrespondence.LF} {n m : ℕ} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

open ArtinGaloisProofs.e_conj Classical in
theorem conj_tr (H : ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.CorrespondenceInputs a ε r) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hG : IsGalois F K) {v : RamanujanSelberg.Pl F} {w w' : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w))
    (e' : LocalCorrespondence.Ext (lf v) (lf w')) (he : e.Over) (he' : e'.Over) {A' : RamanujanSelberg.RealIsobaricSum K} {a0 : Dat F} {X : Fam K} (hS : IsSum A') (hAE : EqAtAlmostAllPlaces (isobaricSumDatum A') (res K a0))
    (hX : OfSum r A' X) (b : Bdd (X.fin w)) : ∃ Y : Fam K, Bdd (Y.fin w') ∧ (X.fin w').tr = (Y.fin w').tr := by
  have hL := H.main.llc
  obtain ⟨s, c, hc, hsur, hYc⟩ := conj_ext hL hG e e' he he'
  have hu : pu s w' = w := @ArtinGaloisProofs.e_r1.under_of_over K K _ _ _ _ (algS s) w w' c hc
  subst hu
  have hone := H.main.one
  choose g hg using fun i => @hone K K _ _ _ _ (algS s) (fr_one s) (A'.f i) (hS.2 i)
  have hex := fun i => (hg i).2 a ε r H.isl
  choose φ θ hφ hres hθ using hex
  have hθ' : ∀ i, OfForm r (g i) (θ i) := fun i => ((H.ops.1 a ε r H.isl K K).2.2.2.2.2 (g i) (θ i)).1 (hθ i)
  have hdd := fun i => @ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.spherical_and_ae_res_of_exactBaseChange_single K K _ _ _ _ (algS s) H.base.dict _ _ (hS.2 i) (hg i)
  have hSph : ∀ i, Sph (g i).φ := fun i => (hdd i).1
  have hdat : ∀ i, ∀ᶠ u in cofinite, ∀ m, 0 < m → cuspFormDatum (g i) u m = cuspFormDatum (A'.f i) (pu s u) m := fun i =>
    (hdd i).2.mono fun u hu m hm => (hu m hm).trans (res_s s _ u m)
  have hAEsum : EqAtAlmostAllPlaces (fun u m => ∑ i, cuspFormDatum (A'.f i) u m) (fun u m => ∑ i, cuspFormDatum (g i) u m) := by
    have h1 := dat_conj hG s A' a0 hAE
    have hall := eventually_all.2 hdat
    filter_upwards [h1, hall] with u h1u hallu m hm
    rw [← ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.isobaricDatum_apply_eq_sum_of_unitary hS.1 u m, ← h1u m hm, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.isobaricDatum_apply_eq_sum_of_unitary hS.1]
    exact Finset.sum_congr rfl fun i _ => (hallu i m hm).symm
  obtain ⟨htrX, -, -⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.sum_form H.isl H.main.comp H.ops.1 hR hS.1 hX φ hφ
  have htr' : ∀ g₀ : (lf w').W, ∑ i, ((φ i).fin w').tr g₀ = ∑ i, ((θ i).fin w').tr g₀ := by
    intro g₀
    let G : RamanujanSelberg.Form K → ℂ := fun f => if h : ∃ ψ, OfForm r f ψ then ((Classical.choose h).fin w').tr g₀ else 0
    have hGf : ∀ f, Sph f.φ → ∀ ψ, OfForm r f ψ → G f = (ψ.fin w').tr g₀ := by
      intro f hf ψ hψ
      have h : ∃ ψ, OfForm r f ψ := ⟨ψ, hψ⟩
      simp only [G, dif_pos h]
      rw [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam_tr H f hf (Classical.choose_spec h) hψ]
    have hGn : ∀ a b : RamanujanSelberg.Form K, Sph a.φ → Sph b.φ → ArtinGalois.Pair.Near a b → G a = G b := by
      intro a b ha hb hab
      obtain ⟨ψ, hψ⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam H a ha
      have hψb := (H.base.nearPar _ _ _ H.isl K a ψ hψ).1 b hb hab
      rw [hGf a ha ψ hψ, hGf b hb ψ hψb]
    have := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.sum_eq_of_ae_eq_of_near_invariant H.base.smo A'.f g hS.2 hSph hAEsum G hGn
    rw [Finset.sum_congr rfl fun i _ => hGf _ (hS.2 i) _ (hφ i),
      Finset.sum_congr rfl fun i _ => hGf _ (hSph i) _ (hθ' i)] at this
    exact this
  let _ := algS s
  obtain ⟨Y, hY⟩ := ((H.ops.1 a ε r H.isl K K).1 X X).2.2.2.2
  refine ⟨Y, bdd_res_fam hL.2.1 hY w' b, funext fun g => ?_⟩
  obtain ⟨k, im, -⟩ := hL.2.1.2.1 _ _ c g
  have tr : ∀ {φ θ : Fam K}, Res φ θ → (θ.fin w').tr g = (φ.fin (pu s w')).tr k := fun ⟨n, h, _⟩ =>
    (ArtinGaloisProofs.e_l2c.tr_of_res c (h w' c hc) im).trans (congrFun (tr_cast n _) k)
  simp only [tr hY, htrX, Finset.sum_apply, htr', tr (hres _)]

def Pure (V : WD x n) : Prop := ∀ t : ℝ, 0 < t → mult V (normQuasiCharacter (t : ℂ)) = 0

theorem Pure.of_res (S : LocalCorrespondence.LocalDataNonempty) {e : LocalCorrespondence.Ext x y} (d : n = m) {V : WD x n} {U : WD y m} (h : WD.IsRes e (d ▸ V : WD x m) U) (p : Pure U) : Pure V := fun t t0 => by
  subst d
  obtain ⟨X, -, h⟩ := h
  have p := p t t0
  simp only [mult_eq, Submodule.finrank_eq_zero, Submodule.eq_bot_iff, mem_eig] at p ⊢
  refine fun v k => eq_zero_of_mulVec_eq_zero X.det_ne_zero (p _ fun g => ?_)
  obtain ⟨w, im, -⟩ := S.2.1 _ _ e g
  rw [mulVec_mulVec, h g w im, ← mulVec_mulVec, k, mulVec_smul]
  exact congrArg (· • _) (ArtinGaloisProofs.InducedConductorBound.nrm_im e im t)

variable (I : ConductorBoundInputs)
include I

theorem bdd_tr {V : WD x n} {U : WD x m} (e : V.tr = U.tr) (b : Bdd U) : Bdd V := by
  obtain ⟨rfl, g, h⟩ := (I.wa x).1 _ _ V U e
  exact bdd_conj g.1 g⁻¹.1 _ _ (fun w => g.eq_mul_inv_iff_mul_eq.2 (h w)) b

theorem Pure.tr {V : WD x n} {U : WD x m} (p : Pure U) (e : V.tr = U.tr) : Pure V := fun t h => (mult_tr I.wa I.wb V U e t).trans (p t h)

theorem ext_ex {w : RamanujanSelberg.Pl K} {v} (h : w.under (𝓞 F) = v) : ∃ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over := h ▸ I.main.llc.2.1.2.2 F K w

theorem Pure.of_ind {H : Fam K} {Z : Fam F} {w : RamanujanSelberg.Pl K} (p : Pure (Z.fin (w.under (𝓞 F)))) (h : Ind H Z) : Pure (H.fin w) := fun t t0 => by
  obtain ⟨k, ⟨E⟩⟩ := @Finite.exists_equiv_fin _ (ArtinGaloisProofs.e_e51.finite_over (F := F) (K := K) (w.under (𝓞 F)))
  choose e he using fun i => ext_ex I (E.symm i).2
  choose c _ hc using fun x => (I.wb x).1 _ (isOpen_normQuasiCharacter_eq_one_or_deg_ne_zero t)
  have := (I.wc _ _ _ _ e _ _ _ (h.1 _ _ E.symm e he)).1 1 (c _) (fun _ => c _) fun i => ArtinGaloisProofs.e_l2c.isRes_one _ _ _ fun _ _ im => by
    rw [hc, hc]; exact (ArtinGaloisProofs.InducedConductorBound.nrm_im _ im t).symm
  simp only [← (I.wb _).2.1 _ _ _ _ (hc _), p t t0] at this
  have := Finset.sum_eq_zero_iff.1 this.symm (E ⟨w, rfl⟩) (by simp)
  rwa [E.symm_apply_apply] at this

theorem res_tr (w : RamanujanSelberg.Pl K) : ∃ j : (lf w).W →* (lf (w.under (𝓞 F))).W, ∀ {φ : Fam F} {θ}, Res φ θ → ∀ g, (θ.fin w).tr g = (φ.fin _).tr (j g) := by
  obtain ⟨e, o⟩ := I.main.llc.2.1.2.2 F K w
  exact ⟨ArtinGaloisProofs.e_l2c.weilGroupExtensionHom e (I.main.llc.2.1.2.1 _ _ e), fun ⟨n, h, _⟩ g =>
    (ArtinGaloisProofs.e_l2c.tr_of_res e (h w e o) (ArtinGaloisProofs.e_l2c.weilGroupExtensionHom_spec e _ g)).trans (congrFun (tr_cast n _) _)⟩

variable (L : LocalCorrespondence.IsLocalLanglandsData a ε r)
include L

theorem square {X Y : Fam F} {v} (s : ArtinGalois.Par.Small X) (e : (Y.fin v).tr = fun w => (X.fin v).tr w * (X.fin v).tr w⁻¹) :
    (Bdd (X.fin v) → Bdd (Y.fin v)) ∧ (Pure (Y.fin v) → Bdd (X.fin v)) := by
  obtain ⟨D, d⟩ := ((I.ops.1 a ε r L F F).1 X X).2.1
  obtain ⟨T, t⟩ := ((I.ops.1 a ε r L F F).1 X D).1
  have e : (Y.fin v).tr = (T.fin v).tr := by rw [e, ArtinGaloisProofs.FunctionalFamilySums.trace_tensor_eq_mul₂ (t.1 v), funext (tr_dual_cast I.rk d.1 (d.2.1 v))]; rfl
  exact ⟨fun b => bdd_tr I e (bounded_tensor_family t v b (bdd_dual_fam d v b)), fun p => bdd_of_mult' I.wa I.wb I.rk d.1 _ _ _ (s.1 v) (d.2.1 v) (t.1 v) (p.tr I e.symm)⟩

open ArtinGaloisProofs.FunctionalFamilySums in
theorem fun_chars {B : RamanujanSelberg.RealIsobaricSum F} {Y ψ η : Fam F} (s : IsSum B) (one : ∀ i, (B.f i).n = 1) (h : OfSum r B ψ) (t : IsTensorFamily₃ Y ψ η) (p : ArtinGalois.Par.Poly Y)
    (f : Functional ε r Y) : Functional ε r η := by
  rintro ζ ⟨χ, c, χ1, hc, t'⟩
  obtain ⟨θ, hθ, dc⟩ := exists_isSumUpToMonodromy_of_ofSum s h
  choose T hT using exists_tensor_family₂ (F := F) L I.ops
  refine functional_equation_of_dc L I.ops (poly_tensor_family L I.ops t' (poly_tensor_family L I.ops t p (poly_sum L I.main I.ops s h)) (poly_form L I.main I.ops hc))
    (dc_tensor_of_dc ((I.ops.2.2.1 F F).2.2.1 _ _ _ _ _ _ t (hT ψ c) t') (isSumUpToMonodromy_self Y) (dc_tensor_of_dc (hT ψ c) dc (isSumUpToMonodromy_self c) fun _ => hT _ _) fun _ => hT _ _) fun ⟨_, i, _⟩ => ?_
  obtain ⟨g, sph, n, e⟩ := (I.base.tw F).1 _ χ (s.2 i) (ofForm_sph hc) χ1
  have o := (I.main.compTw a ε r L F _ g _ _ (hθ i) sph).2 χ c χ1 hc (hT _ _) e
  exact ⟨poly_tensor_family L I.ops (hT _ _) p (poly_form L I.main I.ops o), f _ ⟨g, _, n.trans (one i), o, hT _ _⟩⟩

theorem bdd_iff (ab : IsAbelianGalois F K) {A : RamanujanSelberg.RealIsobaricSum F} {A' : RamanujanSelberg.RealIsobaricSum K} {φ X} (s : IsSum A) (s' : IsSum A') (ae : EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A)))
    (hφ : OfSum r A φ) (hX : OfSum r A' X) (w : RamanujanSelberg.Pl K) : Bdd (φ.fin (w.under (𝓞 F))) ↔ Bdd (X.fin w) := by
  have ex := I.ops.1 a ε r L F K; have keep := I.ops.2.1 a ε r L F K; have S := I.main.llc.2.1
  obtain ⟨u, α, u1, -, ud, hα, -, ind⟩ := I.chars F K ab
  obtain ⟨c, ψ, hc, ic, hψ⟩ := ind.2 a ε r L
  have sα : IsSum ⟨_, α, fun _ => 0⟩ := ⟨fun _ => rfl, fun j => (hα j).1.2.1⟩
  obtain ⟨Y, fY, dY, pY, tY⟩ := y_part I.main I.base I.ops I.sum I.rk L A φ s hφ
  obtain ⟨H, fH, dH, pH, tH⟩ := y_part I.main I.base I.ops I.sum I.rk L A' X s' hX
  obtain ⟨⟨η, hη⟩, -, -, -, R, hR⟩ := ex.1 Y ψ
  obtain ⟨θ, hθ⟩ := (ex.1 φ φ).2.2.2.2
  obtain ⟨Z, iH⟩ := ex.2.1 H
  obtain ⟨T, hT⟩ := ArtinGaloisProofs.FunctionalFamilySums.exists_tensor_family₂ L I.ops R c
  have iT : Ind T η := (I.ops.2.2.1 F K).1 _ _ _ _ _ _ hR hT ic hη
  have tT : ∀ w, (T.fin w).tr = (R.fin w).tr := fun w => (ArtinGaloisProofs.FunctionalFamilySums.trace_tensor_eq_mul₂ (hT.1 w)).trans (funext fun g => by
    rw [Pi.mul_apply, ArtinGaloisProofs.e_l2c.triv_char I.main (ArtinGalois.EL.rankOneReduction_holds I.main I.base.nearPar I.base.hk I.base.tw) L u c u1 ud hc, mul_one])
  have near : ArtinGalois.Par.Near Z η := by
    have d := ((I.main.comp a ε r L K A' s'.2).2 X hX).2.1
    have d' := (keep.2.1 φ θ hθ).2.2.2 _ ((I.main.comp a ε r L F A s.2).2 φ hφ).2.1
    have e := ((I.ops.2.1 a ε r L K K).2.2.2.2.2 _ _ _ _ d d').2 ⟨ArtinGaloisProofs.e_e51.n_eq_of_dat I.main _ _ _ _ d d' ae, ae⟩
    obtain ⟨b, hb⟩ := ((I.ops.1 a ε r L K K).1 H H).2.2.2.1
    have d := (keep.1 _ _ iH).2.2.2 b hb
    have d' := (keep.1 _ _ iT).2.2.2 b (by
      filter_upwards [e, hb] with w e h g m dg pos
      obtain ⟨j, tr⟩ := res_tr (F := F) I w
      simp only [← h g m dg pos, tT, tH, e, tr hR, tr hθ, tY, map_inv])
    exact (keep.2.2.2.2.2 _ _ _ _ d d').2 ⟨ArtinGaloisProofs.e_e51.n_eq_of_dat I.main _ _ _ _ d d' (ArtinGaloisProofs.e_l2c.ae_refl _), ArtinGaloisProofs.e_l2c.ae_refl _⟩
  have eq := fun t : ℝ => ((I.e22 a ε r L F Z η near ((keep.1 _ _ iH).2.1 dH) ((keep.2.2.1 _ _ _ hη).1 dY ((I.main.comp a ε r L F _ sα.2).2 ψ hψ).2.2.1)
    (I.gam a ε r L F Z η near (ArtinGaloisProofs.FunctionalFamilySums.fun_ind L I.main I.ops fH pH iH) (fun_chars I L sα (fun j => (hα j).1.1) hψ hη pY fY)
      ((keep.1 _ _ iH).2.2.1 pH))).1 (w.under (𝓞 F))).2.1 _ (isOpen_ker_normQuasiCharacter t)
  have sY := fun v => square I L (I.main.small a ε r L F A φ s hφ) (tY v)
  have sH := fun w => square I L (I.main.small a ε r L K A' X s' hX) (tH w)
  obtain ⟨e, o⟩ := S.2.2 F K w
  refine ⟨fun b => (sH w).2 (.of_ind I (fun t h => (eq t).trans (mult_ind_zero S I.wc T η iT _ (fun u k => ?_) t h)) iH), fun b =>
    (sY _).2 (.of_res S hR.1 (hR.2.1 w e o) (.tr I (.of_ind I (fun t h => (eq t).symm.trans (mult_ind_zero S I.wc H Z iH _ (fun u k => ?_) t h)) iT) (tT w).symm))⟩
  · exact bdd_tr I (tT u) (bdd_res_fam S hR u ((sY _).1 (by rwa [k])))
  obtain ⟨e', o'⟩ := ext_ex I k
  obtain ⟨_, b, t⟩ := conj_tr ⟨I.main, I.base, I.ops, L⟩ I.rk inferInstance e e' o o' s' ae hX b
  exact (sH u).1 (bdd_tr I t b)

omit L in
theorem stepBd : ArtinGalois.BoundedStepLemmas.StepBd := fun _ _ _ L _ _ _ _ _ _ _ _ g p _ _ _ _ => bdd_iff I L (ArtinGaloisProofs.e_l2c.abel_of_prime g p)

end ArtinSoluble.X.ConductorStepBounds.Bd

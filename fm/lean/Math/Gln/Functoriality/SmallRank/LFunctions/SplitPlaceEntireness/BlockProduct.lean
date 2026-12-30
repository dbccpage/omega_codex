import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.LFunctions.SplitPlaceEntireness.DoubleSeries
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.SplitTorusCharacter
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Main
section
open NumberField Filter Matrix MeasureTheory
open scoped Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SplitPlaceEntireness
open AutomorphicRepresentationsGL WeilDeligneTheory UnitaryLift.LPolynomialDegreeBound
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red (du th rv rπ)
open Polynomial
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg (Xs lR GG mN QuotientZetaIntegral Cv)
open SymplecticTransfer.E2 (nd)
set_option backward.isDefEq.respectTransparency false
variable {x : Pt} {ψ : AddChar x.K Circle} {N n : ℕ}
theorem tw_zero {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Rp (GLv ι x.v)) : σ.tw 0 = σ :=
  congrArg (Rp.mk σ.Y) (MonoidHom.ext fun g => by simp)
theorem localFactor_reindex {ι ι' κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (e : κ ≃ ι) (e' : κ' ≃ ι') {a : Rp (GLv ι x.v)} {b : Rp (GLv ι' x.v)} {P}
    (h : IsReindexedLPolynomial a b ψ P) : IsReindexedLPolynomial (reidx e a) (reidx e' b) ψ P :=
  (lPolynomial_reindex_iff ((Fintype.equivFin _).symm.trans e) ((Fintype.equivFin _).symm.trans e')).2 h
def Sig (𝔣 : SymplecticTransfer.Fam n x.v) (z : 𝔣.Z) : Rp (GG n x.v) := parabolicProduct 𝔣.β fun j => (AutomorphicComparison.squareIntegrableRep (𝔣.δ j)).tw (z j)
theorem goodBlocks_sq (G : GoodPsi x ψ) (𝔣 : SymplecticTransfer.Fam n x.v) : HasIrreducibleGenericBlocks (fun j => AutomorphicComparison.squareIntegrableRep (𝔣.δ j)) ψ := fun j =>
  ⟨AutomorphicComparison.sq_good _, gen_sq G _⟩
theorem goodBlocks_tw (G : GoodPsi x ψ) (𝔣 : SymplecticTransfer.Fam n x.v) (z : 𝔣.Z) : HasIrreducibleGenericBlocks (fun j => (AutomorphicComparison.squareIntegrableRep (𝔣.δ j)).tw (z j)) ψ := fun j =>
  ⟨Lc.good_tw (AutomorphicComparison.sq_good _) _, gen_tw _ (gen_sq G _)⟩
theorem tempered_twist_squareIntegrableRep (𝔣 : SymplecticTransfer.Fam n x.v) (z : 𝔣.Z) (i) : SatisfiesTemperedBound ((AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (z i)) (z i).re := by
  have : Nonempty (𝔣.β.B i) := Fintype.card_pos_iff.1 (card_B i)
  simpa using (tempered_squareIntegrableRep (𝔣.δ i)).tw (z i)
theorem dual_localFactor_eq_prod_blocks (G : GoodPsi x ψ) (hN : 0 < N) (hn : 0 < n) {ρ : Rp (GG N x.v)} (g : ρ.Good) (w : AutomorphicRepresentationsGL.Generic ρ ψ) {θ}
    (hF : UnitaryLift.FamBd ρ θ) (𝔣 : SymplecticTransfer.Fam n x.v) (z : 𝔣.Z) (hz : ∀ j, (z j).re = 0) (l : Fin 𝔣.β.r → SymplecticTransfer.LF)
    (hl : ∀ j, UnitaryLift.IsRankinSelbergLocalFactor ρ ψ (𝔣.δ j) (l j)) :
    ∃ Pd, WhittakerTypeLFactors.LL (th ρ) (th (Sig 𝔣 z)) ψ Pd ∧ ∀ s, evq x.v Pd s = ∏ j, evq x.v (l j).Pd (s - z j) := by
  obtain ⟨𝔤, s, sa, -, -, iso⟩ := hF
  have Δg := goodBlocks_tw G 𝔤 fun i => s i
  have πg := goodBlocks_tw G 𝔣 z
  obtain ⟨P, Pd, ε, L⟩ := WhittakerTypeLFactors.exists_LE hN hn (wt_good G.1 G.2 g w) (πg.wt G)
  obtain ⟨Λ, S⟩ := πg.wt G
  have lPd := (lPolynomial_of_lEpsilonFactors G.1 G.2 g.1 S.a.1 L).2
  refine ⟨Pd, lPd, fun t => ?_⟩
  have i1 := fam_iso 𝔤 s iso
  have c1 := fun χ => (unitaryFlagCoordinates_eq_of_iso (good_th g) (rIso_th_of_rIso i1) χ).trans (whittakerModel_induced_reverse χ)
  have sa' : Antitone fun i : Fin 𝔤.β.r => -s i.rev := fun i j e => neg_le_neg (sa (Fin.rev_le_rev.2 e))
  have TΔ : ∀ i, SatisfiesTemperedBound (rπ (fun i => (AutomorphicComparison.squareIntegrableRep (𝔤.δ i)).tw (s i)) i) (-s i.rev) := fun i => by
    exact (tempered_twist_squareIntegrableRep 𝔤 (fun i => s i) i.rev).du.rx _
  choose Q Qd q qd using exists_isReindexedLPolynomial_and_dual G Δg (goodBlocks_sq G 𝔣)
  have e := inducedLFactorMultiplicative_of_gamma j31 G _ N n (rv 𝔤.β) (rv 𝔣.β) _ _ (fun i => -s i.rev) (fun _ => 0) (fun k j => Ld.sh x.v (0 + -z j.rev) (Qd k.rev j.rev)) Pd rfl hN hn
    Δg.rv πg.rv sa' antitone_const TΔ (fun j => by
      have := (tempered_twist_squareIntegrableRep 𝔣 z j.rev).du.rx (Red.rf 𝔣.β j)
      rwa [hz, neg_zero] at this)
    (fun k j => localFactor_reindex _ _ (by
      have := (qd k.rev j.rev).tw G (Red.good_dual₂ (Δg _).1) (Red.good_dual₂ (AutomorphicComparison.sq_good _)) 0 (-z j.rev)
      rwa [tw_zero, ← Red.du_tw_eq_tw_neg] at this)) ((LL_congr_of_Wh_eq c1 whittakerModel_induced_reverse).1 lPd)
  have e' : ∀ j, (l j).Pd = ∏ k : Fin 𝔤.β.r, Qd k.rev j := fun j => by
    have hm := card_B j
    have g' : (reindexToFin (AutomorphicComparison.squareIntegrableRep (𝔣.δ j))).Good := Lc.good_reidx _ (AutomorphicComparison.sq_good _)
    have : Nonempty (𝔣.β.B j) := Fintype.card_pos_iff.1 hm
    have π1g : HasIrreducibleGenericBlocks (fun j' => reidx (Ld.e1 hm j') (reindexToFin (AutomorphicComparison.squareIntegrableRep (𝔣.δ j)))) ψ := fun _ =>
      ⟨Lc.good_reidx _ g', generic_fin_reindex _ (.refl _) (by rw [reindex_refl_rep]; exact gen_sq G _)⟩
    have o1 := Ld.one_iso hm g'
    have go := AutomorphicRepresentationsGL.CM.good_iso o1 g'
    have := inducedLFactorMultiplicative_of_gamma j31 G _ N _ (rv 𝔤.β) (rv (Ld.β1 hm)) _ _ (fun i => -s i.rev) (fun _ => -0) (fun k _ => Qd k.rev j) _ rfl hN hm
      Δg.rv π1g.rv sa' antitone_const TΔ (fun _ => (((tempered_squareIntegrableRep _).rx _).rx _).du.rx _)
      (fun k j' => localFactor_reindex _ _ (by
        have := localFactor_reindex (.refl _) ((Ld.e1 hm j'.rev).trans (Fintype.equivFin _).symm) (qd k.rev j)
        exact this))
      ((LL_congr_of_Wh_eq c1 fun χ => (unitaryFlagCoordinates_eq_of_iso (good_th go) (rIso_th_of_rIso o1) χ).symm.trans (whittakerModel_induced_reverse χ)).1
        (lPolynomial_of_lEpsilonFactors G.1 G.2 g.1 g'.1 (hl j)).2)
    rw [this]
    exact Finset.prod_congr rfl fun k _ => Fin.prod_univ_one _
  simp only [e', e, evq, eval_prod]
  rw [Finset.prod_comm, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
  refine (Ld.evalQPowNeg_shift _ _ _).trans ?_
  simp [evq, sub_eq_add_neg]
theorem jp (G : GoodPsi x ψ) (hN : n < N) (hn : 0 < n) {ρ : Rp (GG N x.v)} (g : ρ.Good) (w : AutomorphicRepresentationsGL.Generic ρ ψ) {θ}
    (hF : UnitaryLift.FamBd ρ θ) (𝔣 : SymplecticTransfer.Fam n x.v) (z : 𝔣.Z) (hz : ∀ j, (z j).re = 0) (l : Fin 𝔣.β.r → SymplecticTransfer.LF)
    (hl : ∀ j, UnitaryLift.IsRankinSelbergLocalFactor ρ ψ (𝔣.δ j) (l j)) {A} (hA : A ∈ Wh (th ρ) ψ⁻¹) {B} (hB : B ∈ 𝔣.FamilyWhittakerModel ψ z) :
    (fun h => A (MirabolicRankinSelberg.emb hN.le h) * B (SymplecticTransfer.dSign n _ * SymplecticTransfer.starGL h)) ∈
      EntireIntegralFunctions (((N : ℂ) + n) / 2 - n) fun s => ∏ j, evq x.v (l j).Pd (s - z j) := by
  obtain ⟨Pd, L, e⟩ := dual_localFactor_eq_prod_blocks G (hn.trans hN) hn g w hF 𝔣 z hz l hl
  induction hB using Submodule.span_induction with
  | zero => convert Submodule.zero_mem _ using 1; funext h; simp
  | add a b _ _ h h' => convert add_mem h h' using 1; funext h; simp [mul_add]
  | smul r a _ h => convert Submodule.smul_mem _ r h using 1; funext h; simp [mul_left_comm]
  | mem B hB =>
  obtain ⟨Λ, a, ξ, hξ, rfl⟩ := hB
  have E := Lc.induced_twist_zero_eq (fun i => AutomorphicComparison.squareIntegrableRep (𝔣.δ i)) z
  have b1 : (fun g => Λ (SymplecticTransfer.rt g ξ)) ∈ Wh (Sig 𝔣 z) ψ :=
    ⟨Λ ∘ₗ Submodule.subtype _, fun u hu y => a u hu y.1 (E.le y.2), ⟨ξ, E.ge hξ⟩, rfl⟩
  have b2 : (fun h => Λ (SymplecticTransfer.rt (SymplecticTransfer.dSign n _ * SymplecticTransfer.starGL h) ξ)) ∈ Wh (th (Sig 𝔣 z)) ψ⁻¹⁻¹ := by
    obtain ⟨Λ', a', y, e'⟩ := whittakerModel_signDiagonal_mem_inv b1
    exact ⟨Λ', Ld.whittakerFunctional_transposeInverse_iff.2 a', y, funext fun h => congrFun e' _⟩
  obtain ⟨_, S⟩ := (wt_good G.1 G.2 g w).th.flip
  obtain ⟨_, S'⟩ := ((goodBlocks_tw G 𝔣 z).wt G).th.flip.flip
  have L' := LL_inv_character_iff.2 L
  rw [WhittakerTypeLFactors.LL, min_eq_right hN.le, ← setOf_PsiJ_eq_FK_of_lt S.c S.c1 S.a.1 hN] at L'
  obtain ⟨q, lq, x0, hq⟩ := L'.2.1 _ ⟨_, hA, _, b2, rfl⟩
  rw [rankinSelbergIntegral_zero_eq_zetaIntegral _ hN.le] at hq
  have cv : Cv fun h => A (MirabolicRankinSelberg.emb hN.le h) * Λ (SymplecticTransfer.rt (SymplecticTransfer.dSign n _ * SymplecticTransfer.starGL h) ξ) := by
    obtain ⟨y, rfl⟩ := S.wh.1 hA
    obtain ⟨y', e'⟩ := S'.wh.1 b2
    have := convergent_f0 S S' hN (y, y')
    unfold MirabolicRankinSelberg.f0 at this
    rwa [← e'] at this
  refine ⟨cv.1, q, (LocalFactorsTheory.laurentEntire _ _ (SymplecticTransfer.one_lt_residueCard₇ _) lq).1,
    ((cv.int _).and ((cv.rt (((N : ℂ) + n) / 2 - n)).and (MirabolicRankinSelberg.ev_lR.2 ⟨x0, hq⟩))).mono fun s ⟨a, b, c⟩ => ⟨a, ?_⟩⟩
  rw [← b, c]; exact congrArg _ (e s).symm
end UnitaryWhittaker.SplitPlaceEntireness
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SplitPlaceEntireness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG)
open AutomorphicRepresentationsGL.Red (th)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
open Classical in
def jw (w : Ov v) : GG n w.1 →* LocalSiegelLevi n v := (glE _ v).symm.toMonoidHom.comp
  ((MonoidHom.mulSingle (fun u : Ov v => GL (Fin n) (Fv E u.1)) (cO w)).comp (GeneralLinearGroup.map (cW w)))
theorem gw_glE_symm_apply (x : ∀ u : Ov v, GL (Fin n) (Fv E u.1)) (u) : gw u ((glE (Fin n) v).symm x) = x u :=
  congrFun ((glE (Fin n) v).apply_symm_apply x) u
open Classical in
theorem gw_cO_jw_eq_map (w : Ov v) (h : GG n w.1) : gw (cO w) (jw w h) = GeneralLinearGroup.map (cW w) h :=
  (gw_glE_symm_apply _ _).trans (Pi.mulSingle_eq_same (M := fun u : Ov v => GL (Fin n) (Fv E u.1)) _ _)
open Classical in
theorem gw_jw_eq_one_of_split (hs : Split v) (w : Ov v) (h : GG n w.1) : gw w (jw w h) = 1 :=
  (gw_glE_symm_apply _ _).trans (Pi.mulSingle_eq_of_ne (M := fun u : Ov v => GL (Fin n) (Fv E u.1)) ((split_iff' w).1 hs).symm _)
theorem component_starInvolution (w : Ov v) (a : LocalSiegelLevi n v) : gw w (stU a) = starGL (GeneralLinearGroup.map (cW' w) (gw (cO w) a)) :=
  Units.ext rfl
theorem gw_cO_stU_eq_starGL (w : Ov v) (a : LocalSiegelLevi n v) : gw (cO w) (stU a) = starGL (GeneralLinearGroup.map (cW w) (gw w a)) :=
  Units.ext (Matrix.ext fun i j => evalAt_conjPlace_star_eq_completionConj w _)
theorem gw_dSign₂ (w : Ov v) : gw w (dSign n _) = dSign n _ := Units.ext (Matrix.ext fun i j => by
  simp only [placeComponent_val_apply, dSign, diagonalGL_val, diagonal_apply]; split_ifs <;> simp)
theorem map_cc (w : Ov v) (h : GG n w.1) :
    GeneralLinearGroup.map (cW' w) (GeneralLinearGroup.map (cW w) h) = h :=
  Units.ext (Matrix.ext fun i j => completionConj_leftInverse w _)
theorem tensor_dual_apply (hs : Split v) (w : Ov v) (B : ∀ u : Ov v, GG n u.1 → ℂ) (a : LocalSiegelLevi n v) : dualWhittakerFunction₂ (tensorOverPlaces B) a =
    B w (dSign n _ * starGL (GeneralLinearGroup.map (cW' w) (gw (cO w) a))) *
    B (cO w) (dSign n _ * starGL (GeneralLinearGroup.map (cW w) (gw w a))) := by
  rw [dualWhittakerFunction₂, tensorOverPlaces, prod_placesOver_of_split hs w, map_mul, map_mul, gw_dSign₂, gw_dSign₂, gw_cO_stU_eq_starGL, component_starInvolution]
theorem toGL_j (hs : Split v) (w : Ov v) (h : GG n w.1) :
    toGL w (mG (jw w h)) = starGL (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (by omega) h) := Units.ext (Matrix.ext fun a b => by
  obtain ⟨a, rfl⟩ := (ixE n).surjective a
  obtain ⟨b, rfl⟩ := (ixE n).surjective b
  have e1 : ∀ i j, evO w ((jw w h).val i j) = (1 : Matrix _ _ _) i j := fun i j => by
    rw [← placeComponent_val_apply, gw_jw_eq_one_of_split hs]; rfl
  have e2 : ∀ i j, evO w (star (((jw w h)⁻¹).val i j)) = (h⁻¹).val i j := fun i j => by
    rw [evalAt_star_eq_completionConjInv, ← placeComponent_val_apply, ← map_inv, gw_cO_jw_eq_map]; exact completionConj_leftInverse w _
  rw [toGL_apply_indexEquiv, starGL_val, ← map_inv, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, ← indexEquiv_swap_eq_rev₂, ← indexEquiv_swap_eq_rev₂, mat_oddLevi]
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> (try have := a.2) <;> (try have := b.2) <;>
    simp only [sw, ixE, Sum.map, Sum.elim_inl, Sum.elim_inr, Function.comp, Sum.swap, id, Equiv.coe_fn_mk,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, conjTranspose_apply, e1, e2,
      one_apply, Fin.ext_iff, Matrix.zero_apply, map_zero, map_one, if_true] <;>
    split_ifs <;> first | rfl | omega)
theorem whA (h : IsUnramifiedAdditiveDatum ψ) (hs : Split v) (w : Ov v) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hW : IsUnitaryWhittakerModel ψ 𝒲)
    {W} (hm : W ∈ 𝒲) {ρ} (hI : IsIsomorphicViaPlace w 𝒲 ρ) :
    ∃ A ∈ AutomorphicRepresentationsGL.Wh (th ρ) (ψ w)⁻¹, ∀ g, A (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (by omega) g) = W (mG (jw w g)) := by
  obtain ⟨T, Ti, Tr, Te⟩ := hI
  have Tm : ∀ y, T y ∈ 𝒲 := fun y => Tr ▸ LinearMap.mem_range_self T y
  obtain ⟨y, rfl⟩ : W ∈ LinearMap.range T := Tr ▸ hm
  have Te' : ∀ γ y, T (ρ.π γ y) = rt ((splitPlaceGLEquiv hs w).symm γ) (T y) := fun γ y => by
    rw [← Te, toGL_symm]
  set D := dg (SplitTorusWhittaker.dS n (Fv E w.1)) with hDd
  set D' : LocalOddUnitary n v := (splitPlaceGLEquiv hs w).symm D with hD'
  let Λ : ρ.Y →ₗ[ℂ] ℂ := LinearMap.proj D' ∘ₗ T
  have hΛ : LocalHarmonicAnalysis.MirabolicRankinSelberg.IsWhittakerFunctionalGL ρ.π (ψ w)⁻¹ Λ := fun u hu ξ => by
    show T (ρ.π u ξ) D' = _
    have xN : D' * (splitPlaceGLEquiv hs w).symm u * D'⁻¹ ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) := (unitriangular_toGL_iff_mem_borelRadical w).1 (by
      rw [map_mul, map_mul, map_inv, toGL_symm, toGL_symm]; exact hu.conj_diagonalGL _)
    have e := hW.2.1 _ (Tm ξ) _ xN D'
    rw [inv_mul_cancel_right] at e
    rw [Te', rt, e, semilocalChar_whittakerArg_of_split h hs w xN, map_mul, map_mul, map_inv, toGL_symm, toGL_symm, SplitTorusWhittaker.sup_conj,
      AddChar.inv_apply, AddChar.map_neg_eq_inv, Circle.coe_inv]
    rfl
  obtain ⟨Λ', a', y', e'⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerModel_signDiagonal_mem_inv (ρ := ρ) ⟨Λ, hΛ, ρ.π (D * dSign _ _)⁻¹ y, rfl⟩
  rw [inv_inv] at a'
  refine ⟨_, ⟨Λ', AutomorphicRepresentationsGL.Ld.whittakerFunctional_transposeInverse_iff.2 a', y', rfl⟩, fun g => (congrFun e' _).symm.trans ?_⟩
  show T (ρ.π (dSign _ _ * starGL (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (by omega) g)) (ρ.π (D * dSign _ _)⁻¹ y)) D' = _
  rw [Te', Te', rt, rt]
  refine congrArg (T y) (toGL_inj w ?_)
  rw [map_mul, map_mul, toGL_symm, toGL_symm, toGL_symm, toGL_j hs, ← mul_assoc D, hDd, dSign, ← diagonalGL_mul₂]
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [diagonalGL_conj_val, starGL_val, ← map_inv, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  split_ifs with c
  · have k : ∀ a : Fin (2 * n + 1), (a.rev : ℕ) < n → (SplitTorusWhittaker.dS n (Fv E w.1) * (fun i : Fin (2 * n + 1) =>
        (-1 : (Fv E w.1)ˣ) ^ ((i : ℕ) + 1)) : Fin (2 * n + 1) → (Fv E w.1)ˣ) a = (-1) ^ (n + 1) := fun a ha => by
      rw [Fin.val_rev] at ha
      obtain ⟨m, hm⟩ : ∃ m, (a : ℕ) = n + m := ⟨a - n, by omega⟩
      simp only [Pi.mul_apply, SplitTorusWhittaker.dS, hm, ← pow_add]
      rw [show n + m - n + (n + m + 1) = 2 * m + (n + 1) by omega, pow_add, pow_mul]; simp
    rw [k a c.2, k b c.1, mul_right_comm, Units.mul_inv, one_mul]
  · rw [one_apply]; split_ifs with c'
    · rw [Fin.rev_injective c', mul_one, Units.mul_inv]
    · simp
theorem key (h : IsUnramifiedAdditiveDatum ψ) (hs : Split v) (w : Ov v) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hW : IsUnitaryWhittakerModel ψ 𝒲) {ρ} (hI : IsIsomorphicViaPlace w 𝒲 ρ)
    {𝔉 : FamilyOverPlaces n v} {y : ZZ 𝔉} {U : Submodule ℂ (GG n w.1 → ℂ)}
    (H : ∀ A ∈ AutomorphicRepresentationsGL.Wh (th ρ) (ψ w)⁻¹, ∀ B ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w),
      (fun g => A (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (by omega) g) * B (dSign n _ * starGL g)) ∈ U)
    {W} (hm : W ∈ 𝒲) {F} (hF : F ∈ WhittakerModelOverPlaces 𝔉 ψ true y) : (fun g => W (mG (jw w g)) * F (jw w g)) ∈ U := by
  obtain ⟨A, hA, e⟩ := whA h hs w hW hm hI
  obtain ⟨F, hF', rfl⟩ := mem_dualFunctionSpace_iff.1 hF
  clear hF
  rename' hF' => hF
  induction hF using Submodule.span_induction with
  | zero => exact (congrArg (· ∈ U) (funext fun g => mul_zero _)).mpr U.zero_mem
  | add a b _ _ h h' => exact (congrArg (· ∈ U) (funext fun g => mul_add _ _ _)).mpr (add_mem h h')
  | smul r a _ h => exact (congrArg (· ∈ U) (funext fun g => mul_left_comm _ _ _)).mpr (U.smul_mem r h)
  | mem B hB =>
  obtain ⟨B, hB, rfl⟩ := hB
  refine (congrArg (· ∈ U) (funext fun g => ?_)).mpr (U.smul_mem (B (cO w) (dSign n _)) (H A hA _ (hB w)))
  rw [tensor_dual_apply hs w, gw_cO_jw_eq_map, gw_jw_eq_one_of_split hs, map_cc, map_one, starGL_one, mul_one, ← e]
  simp only [Pi.smul_apply, smul_eq_mul]; ring
end UnitaryWhittaker.SplitPlaceEntireness
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SplitPlaceEntireness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer hiding mH
open UnitaryLift
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG lR)
open SymplecticTransfer.E2 (nd)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
open Classical in
def mk (w : Ov v) (ν ν' : Fin n → ℤ) : LocalCocharacter n v := Function.update (fun _ => ν') (cO w) ν
theorem mk_c (w : Ov v) (ν ν' : Fin n → ℤ) : mk w ν ν' (cO w) = ν := by simp [mk]
theorem mk_w (hs : Split v) (w : Ov v) (ν ν' : Fin n → ℤ) : mk w ν ν' w = ν' := by
  simp [mk, ((split_iff' w).1 hs).symm]
theorem mu_ext (w : Ov v) {μ μ' : LocalCocharacter n v} (h : μ w = μ' w) (h' : μ (cO w) = μ' (cO w)) : μ = μ' := funext fun u => by
  rcases placeOver_eq_or_eq_conj w u with rfl | rfl <;> assumption
theorem mk_swap (hs : Split v) (w : Ov v) (ν ν' : Fin n → ℤ) : mk (cO w) ν' ν = mk w ν ν' :=
  mu_ext w (by have := mk_c (cO w) ν' ν; rw [conjPlaceOver_conjPlaceOver] at this; rw [this, mk_w hs]) (by rw [mk_w hs, mk_c])
def mkE (hs : Split v) (w : Ov v) : (Fin n → ℤ) × (Fin n → ℤ) ≃ LocalCocharacter n v :=
  ⟨fun p => mk w p.1 p.2, fun μ => (μ (cO w), μ w), fun p => by simp [mk_c, mk_w hs],
    fun μ => mu_ext w (mk_w hs ..) (mk_c ..)⟩
theorem fr_F (hs : Split v) (w : Ov v) {𝔉 : FamilyOverPlaces n v} {y : ZZ 𝔉} {F} (hF : F ∈ WhittakerModelOverPlaces 𝔉 ψ true y) :
    (fun ν ν' => F (tA (mk w ν ν'))) ∈ FiniteRankFunctions := by
  obtain ⟨F, hF', rfl⟩ := mem_dualFunctionSpace_iff.1 hF
  clear hF
  rename' hF' => hF
  induction hF using Submodule.span_induction with
  | zero => exact FiniteRankFunctions.zero_mem
  | add a b _ _ h h' => exact add_mem h h'
  | smul r a _ h => exact FiniteRankFunctions.smul_mem r h
  | mem B hB =>
  obtain ⟨B, hB, rfl⟩ := hB
  simp only [tensor_dual_apply hs w, placeComponent_tA, mk_c, mk_w hs]
  exact FiniteRankFunctions.pure _ _
theorem fr_mat {A B : Type} {D : ℕ} (l u : Fin D → ℂ) (X : A → Matrix (Fin D) (Fin D) ℂ)
    (Y : B → Matrix (Fin D) (Fin D) ℂ) :
    (fun a b => l ⬝ᵥ (X a * Y b) *ᵥ u) ∈ FiniteRankFunctions ∧ (fun a b => l ⬝ᵥ (Y b * X a) *ᵥ u) ∈ FiniteRankFunctions := by
  simp only [← mulVec_mulVec, dotProduct_mulVec l]
  refine ⟨FiniteRankFunctions.sum fun j => FiniteRankFunctions.pure _ _, ?_⟩
  simp only [dotProduct_comm (l ᵥ* _)]
  exact FiniteRankFunctions.sum fun j => FiniteRankFunctions.pure _ _
theorem fr_W (hs : Split v) (w : Ov v) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hG : StMatG ψ 𝒲) (h1 : IsUnitaryWhittakerModel ψ 𝒲) {θ}
    (h2 : OddUnitaryExponentBound 𝒲 θ) {W} (hW : W ∈ 𝒲) (k : EvenUnitaryIntegralPoints n v) : (fun ν ν' => W (emb (mH (tA (mk w ν ν')) * k.1))) ∈ FiniteRankFunctions := by
  classical
  obtain ⟨⟨c, hc⟩, -⟩ := hG θ h1 h2 W hW
  obtain ⟨D, U, l, u, -, -, H⟩ := hc c le_rfl
  let M : Ov v → (Fin n → ℤ) → Matrix (Fin D) (Fin D) ℂ := fun t ν =>
    if h : ∃ a, ν = cumulativeExponent c a then (List.ofFn fun i => U t i ^ h.choose i).prod else 0
  have e : ∀ μ : LocalCocharacter n v, W (emb (mH (tA μ) * k.1)) =
      l ⬝ᵥ ((Finset.univ : Finset (Ov v)).toList.map fun t => M t (μ t)).prod *ᵥ u k := fun μ => by
    by_cases h : ∀ t, ∃ a, μ t = cumulativeExponent c a
    · have : μ = cumulativeCocharacter c fun t => (h t).choose := funext fun t => (h t).choose_spec
      refine (congrArg (fun μ : LocalCocharacter n v => W (emb (mH (tA μ) * k.1))) this).trans (((H k).1 _).trans ?_)
      simp only [matrixPowerProduct, M, dif_pos (h _)]
    · obtain ⟨t, ht⟩ := not_forall.1 h
      rw [(H k).2 μ fun a ha => ht ⟨a t, congrFun ha t⟩,
        List.prod_eq_zero (List.mem_map.2 ⟨t, by simp, dif_neg ht⟩)]
      simp
  have p : (Finset.univ : Finset (Ov v)).toList.Perm [w, cO w] :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by simp [((split_iff' w).1 hs).symm])).2 fun t => by
      simpa using placeOver_eq_or_eq_conj w t
  simp only [e]
  rcases List.perm_pair.1 p with p | p <;> simp only [p, List.map, List.prod_cons, List.prod_nil, mul_one, mk_c, mk_w hs]
  · exact (fr_mat _ _ _ _).2
  · exact (fr_mat _ _ _ _).1
theorem map_K (w : Ov v) (ν : Fin n → ℤ) :
    (GeneralLinearGroup.map (cW w) (tμ n w.1 ν))⁻¹ * tμ n (cO w).1 ν ∈ IntegralGLSubgroup (cO w).1 (Fin n) := by
  have : GeneralLinearGroup.map (cW w) (tμ n w.1 ν) = dg fun i => Units.map (cW w).toMonoidHom (unif w.1 ^ ν i) :=
    Units.ext (Matrix.ext fun i j => by
      simp only [tμ, diagonalGL_val, GeneralLinearGroup.map_apply, diagonal_apply]; split_ifs
      · rfl
      · exact map_zero _)
  rw [this, tμ, ← diagonalGL_inv₃, ← diagonalGL_mul₂, diagonal_mem_integralGL_iff]
  intro i
  have e : ‖(Units.map (cW w).toMonoidHom (unif w.1 ^ ν i)).val‖ = ‖(unif (cO w).1 ^ ν i).val‖ := by
    rw [norm_unif_zpow, residueCard_conjPlaceOver, ← norm_unif_zpow]; exact norm_completionConj w _
  rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, e]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (Units.ne_zero _))
theorem placeEmbedding_mem_maximalCompact (hs : Split v) (w : Ov v) {k : GG n w.1} (hk : k ∈ IntegralGLSubgroup w.1 (Fin n)) : jw w k ∈ SemilocalIntegralGL (Fin n) v :=
  mem_semilocalIntegralGL_iff.2 fun u => by
    rcases placeOver_eq_or_eq_conj w u with rfl | rfl
    · rw [gw_jw_eq_one_of_split hs]; exact one_mem _
    · rw [gw_cO_jw_eq_map]
      exact mem_integralGLSubgroup.2 ⟨fun i j => (norm_completionConj w _).trans_le ((mem_integralGLSubgroup.1 hk).1 i j),
        fun i j => (norm_completionConj w _).trans_le ((mem_integralGLSubgroup.1 hk).2 i j)⟩
theorem GL_ext_of_conjugate_places (w : Ov v) {a b : LocalSiegelLevi n v} (h : gw w a = gw w b) (h' : gw (cO w) a = gw (cO w) b) : a = b :=
  semilocalGL_ext fun u => by rcases placeOver_eq_or_eq_conj w u with rfl | rfl <;> assumption
def InverseBorelModulus (v : V E) (ν : Fin n → ℤ) : ℂ := ((δnh (chosenPlaceAbove₂ v).1 ν ^ 2)⁻¹ : ℝ)
def TorusDeterminantPower (v : V E) (c s : ℂ) (ν : Fin n → ℤ) : ℂ := nd (s - c) (tμ n (chosenPlaceAbove₂ v).1 ν)
theorem row (hs : Split v) (w : Ov v) {I : LocalSiegelLevi n v → ℂ} (hK : ∀ a, ∀ k ∈ SemilocalIntegralGL (Fin n) v, I (a * k) = I a) {c P}
    (H : ∀ a, (fun g => I (jw w g * a)) ∈ EntireIntegralFunctions c P) (ν') : (fun ν => InverseBorelModulus v ν * I (tA (mk w ν ν'))) ∈ EntireSeriesSequences (TorusDeterminantPower v c) P := by
  have cm : ∀ g, jw w g * tA (mk w 0 ν') = tA (mk w 0 ν') * jw w g := fun g =>
    GL_ext_of_conjugate_places w (by rw [map_mul, map_mul, gw_jw_eq_one_of_split hs, one_mul, mul_one]) (by rw [map_mul, map_mul, placeComponent_tA, mk_c, tμ_zero, one_mul, mul_one])
  have := EntireIntegralFunctions.gs (H (tA (mk w 0 ν'))) fun g k hk => by
    rw [map_mul, mul_assoc, cm k, ← mul_assoc, hK _ _ (placeEmbedding_mem_maximalCompact hs w hk)]
  convert this using 2 with s ν
  · funext t μ; rw [TorusDeterminantPower, nd, nd, norm_det_tμ, norm_det_tμ, qv_placeOver_eq_qE, qv_placeOver_eq_qE]
  · congr 1
    · simp only [InverseBorelModulus, δnh, qv_placeOver_eq_qE]
    · rw [← hK (jw _ _ * _) ((jw w (tμ n w.1 s) * tA (mk w 0 ν'))⁻¹ * tA (mk w s ν')) (mem_semilocalIntegralGL_iff.2 fun u => ?_), mul_inv_cancel_left]
      rcases placeOver_eq_or_eq_conj w u with rfl | rfl
      · rw [map_mul, map_inv, map_mul, gw_jw_eq_one_of_split hs, placeComponent_tA, placeComponent_tA, mk_w hs, mk_w hs, one_mul, inv_mul_cancel]; exact one_mem _
      · rw [map_mul, map_inv, map_mul, gw_cO_jw_eq_map, placeComponent_tA, placeComponent_tA, mk_c, mk_c, tμ_zero, mul_one]; exact map_K w s
theorem cexp (q : ℝ) (h : 0 < q) (r : ℝ) (z : ℂ) : ((q ^ r : ℝ) : ℂ) ^ z = Complex.exp (Real.log q * r * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos h r).ne'),
    ← Complex.ofReal_log (Real.rpow_pos_of_pos h r).le, Real.log_rpow h]
  push_cast; ring_nf
theorem wt1 (ν : Fin n → ℤ) (s : ℂ) : InverseBorelModulus v ν * TorusDeterminantPower v ((((2 * n + 1 : ℕ) : ℂ) + n) / 2 - n) (1 / 2 - s) ν =
    Complex.exp (Real.log (residueCardAbove v) * (LocalZetaIntegralConvergence.ex1 ν + s * ∑ i, (ν i : ℂ))) := by
  have q := residueCardAbove_pos₂ v
  rw [InverseBorelModulus, TorusDeterminantPower, nd, norm_det_tμ, LocalHarmonicAnalysis.MirabolicRankinSelberg.auxiliarySquare, qv_placeOver_eq_qE, ← _root_.zpow_neg, ← Real.rpow_intCast, ← Real.rpow_intCast,
    cexp _ q, ← Complex.cpow_one (Complex.ofReal _), cexp _ q, ← Complex.exp_add]
  congr 1
  have : (LocalZetaIntegralConvergence.ex1 ν : ℂ) = ∑ i : Fin n, ((n : ℂ) - 1 - 2 * (i : ℕ)) * ν i + n / 2 * ∑ i, (ν i : ℂ) := by
    rw [LocalZetaIntegralConvergence.ex1, Finset.mul_sum, ← Finset.sum_add_distrib]; push_cast
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; push_cast; ring
theorem wt (hs : Split v) (w : Ov v) (ν ν' : Fin n → ℤ) (s : ℂ) {c} (hc : c = (((2 * n + 1 : ℕ) : ℂ) + n) / 2 - n) :
    (δHi (mk w ν ν') * (abA (tA (mk w ν ν')) : ℂ) ^ ((0 : ℂ) + n / 2)) * (abA (tA (mk w ν ν')) : ℂ) ^ (-1 * s) =
      (InverseBorelModulus v ν * TorusDeterminantPower v c (1 / 2 - s) ν) * (InverseBorelModulus v ν' * TorusDeterminantPower v c (1 / 2 - s) ν') := by
  have q := residueCardAbove_pos₂ v
  rw [hc, wt1, wt1, ← LocalZetaIntegralConvergence.kc, absDet_torusElement, ← Real.rpow_intCast, cexp _ q, ← Complex.cpow_one (Complex.ofReal _), cexp _ q,
    ← Complex.exp_add, ← Complex.exp_add, LocalZetaIntegralConvergence.ex, sum_placesOver_of_split hs w, sum_placesOver_of_split hs w, mk_c, mk_w hs]
  congr 1; push_cast; ring
end UnitaryWhittaker.SplitPlaceEntireness
end
end

import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.FamilyProperties
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.ArchimedeanCharacters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Traces
set_option autoImplicit false
open Matrix NumberField NumberField.InfinitePlace Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_comp
open ArtinGalois.Par ArtinGaloisProofs.HeckeCharacterOfForm

variable {F : Type} [Field F] [NumberField F] {r : LocalCorrespondence.Rec}

theorem dim_shift {k : ℕ} (P : Fin k → RealParameter₄) (t : Fin k → ℝ) (d : Fin k → ℕ)
    (h : ∀ i, ((P i).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = d i) :
    ((∑ i, (P i).map fun c => (c.1, c.2 + t i)).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = ∑ i, d i := by
  have e := map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun c : SymmetricPowerDeduction.RI × ℝ => SymmetricPowerDeduction.RI.dim c.1))
    (fun i => (P i).map fun c => (c.1, c.2 + t i)) Finset.univ
  refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
  show (((P i).map fun c => (c.1, c.2 + t i)).map fun c : SymmetricPowerDeduction.RI × ℝ => SymmetricPowerDeduction.RI.dim c.1).sum = d i
  rw [Multiset.map_map, ← h i]
  rfl

theorem sum_ex (hop : WeilDeligneDictionary.Operations) (S : RamanujanSelberg.RealIsobaricSum F) (θ : Fin S.r → Fam F) (hθ : ∀ i, OfForm r (S.f i) (θ i)) :
    ∃ φ, OfSum r S φ := by
  choose U hU using fun v => (hop (LocalCorrespondence.lf v)).1 (Fin S.r) (fun i => (θ i).n) (fun i => (θ i).fin v)
    (fun i => (S.x i : ℂ))
  have hs : ∀ v, LocalCorrespondence.WD.IsSum (fun i => (θ i).fin v) (fun i => (S.x i : ℂ)) (U v) := fun v =>
    (hU v (U v)).2 (iso_refl _)
  refine ⟨{ n := ∑ i, (θ i).n
            fin := U
            re := fun w hw => ∑ i, ((θ i).re w hw).map fun c => (c.1, c.2 + S.x i)
            co := fun w hw => ∑ i, ((θ i).co w hw).map fun c => (c.1, c.2 + (S.x i : ℂ))
            dimR := fun w hw => dim_shift _ _ _ fun i => (θ i).dimR w hw
            dimC := fun w hw => by
              rw [Multiset.card_sum]
              exact Finset.sum_congr rfl fun i _ => (Multiset.card_map _ _).trans ((θ i).dimC w hw)
            unr := (eventually_all.2 fun i => (θ i).unr).mono fun v hv => sum_unr (hs v) hv },
    θ, hθ, hs, fun _ _ => rfl, fun _ _ => rfl⟩

theorem nonempty_finite_place : Nonempty (RamanujanSelberg.Pl F) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField F)⟩⟩

theorem sum_rank {S : RamanujanSelberg.RealIsobaricSum F} {φ : Fam F} (h : OfSum r S φ) : φ.n = S.rank := by
  obtain ⟨θ, hθ, hs, -, -⟩ := h
  obtain ⟨v⟩ := nonempty_finite_place (F := F)
  rw [(hs v).1]
  exact Finset.sum_congr rfl fun i _ => (hθ i).1.symm

theorem sum_iso_gen (hop : WeilDeligneDictionary.Operations) {x : LocalCorrespondence.LF} {k : ℕ} {d d' : Fin k → ℕ} (hd : ∀ i, d i = d' i)
    {V : ∀ i, LocalCorrespondence.WD x (d i)} {V' : ∀ i, LocalCorrespondence.WD x (d' i)} {s : Fin k → ℂ}
    (hi : ∀ i, (hd i ▸ V i : LocalCorrespondence.WD x (d' i)).Iso (V' i)) {N M : ℕ} (hN : N = M) {U : LocalCorrespondence.WD x N} {U' : LocalCorrespondence.WD x M}
    (h : LocalCorrespondence.WD.IsSum V s U) (h' : LocalCorrespondence.WD.IsSum V' s U') : (hN ▸ U : LocalCorrespondence.WD x M).Iso U' := by
  obtain rfl : d = d' := funext hd
  subst hN
  obtain rfl := h.1
  obtain ⟨U0, hU0⟩ := (hop x).1 (Fin k) d V s
  exact iso_trans (iso_symm ((hU0 U).1 h)) ((hU0 U').1 (sum_iso hi h'))

theorem sum_unique (hw : AutomorphicRepresentation.WellDefined r) (hfl : AutomorphicRepresentation.FormLink) (hmo : AutomorphicRepresentation.MultOne) (hbr : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison)
    (hop : WeilDeligneDictionary.Operations) {S : RamanujanSelberg.RealIsobaricSum F} {φ φ' : Fam F} (h : OfSum r S φ) (h' : OfSum r S φ') :
    InfEq φ φ' ∧ ∃ hn : φ.n = φ'.n, ∀ v, (hn ▸ φ.fin v : LocalCorrespondence.WD (LocalCorrespondence.lf v) φ'.n).Iso (φ'.fin v) := by
  have hn : φ.n = φ'.n := (sum_rank h).trans (sum_rank h').symm
  obtain ⟨θ, hθ, hs, hre, hco⟩ := h
  obtain ⟨θ', hθ', hs', hre', hco'⟩ := h'
  have hi := fun i => theta_unique hw hfl hmo hbr (hθ i) (hθ' i)
  refine ⟨⟨funext fun w => funext fun h => ?_, funext fun w => funext fun h => ?_⟩, hn, fun v => ?_⟩
  · rw [hre w h, hre' w h]
    exact Finset.sum_congr rfl fun i _ => by rw [(hi i).1.1]
  · rw [hco w h, hco' w h]
    exact Finset.sum_congr rfl fun i _ => by rw [(hi i).1.2]
  · exact sum_iso_gen hop (fun i => (hi i).2.1) (fun i => (hi i).2.2 v) hn (hs v) (hs' v)

theorem sum_dat (hfl : AutomorphicRepresentation.FormLink) (hmo : AutomorphicRepresentation.MultOne) (hsat : AutomorphicRepresentation.SatLink) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hΦ : ∀ v : RamanujanSelberg.Pl F, ∃ Φ : (LocalCorrespondence.lf v).W, LocalCorrespondence.LF.deg Φ = -1) {S : RamanujanSelberg.RealIsobaricSum F}
    (hS : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ) {φ : Fam F} (h : OfSum r S φ) : HasDat φ (ArtinGalois.Pair.isobaricSumDatum S) := by
  obtain ⟨θ, hθ, hs, -, -⟩ := h
  refine (eventually_all.2 fun i => tr_form hfl hmo hsat hL hΦ (hS i) (hθ i)).mono fun v hv w m hw _ => ?_
  rw [(ArtinGaloisProofs.e_ranks.tr_sum (hs v)).2, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, hv i w m hw, nrm_frob _ hw, mul_comm]
  congr 1
  show _ = (((((LocalCorrespondence.lf v).q : ℕ) : ℝ) ^ (-(S.x i * m)) : ℝ) : ℂ)
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  rfl

theorem detOK_of_ofSum (hw : AutomorphicRepresentation.WellDefined r) (hfl : AutomorphicRepresentation.FormLink) (hmo : AutomorphicRepresentation.MultOne) (hsat : AutomorphicRepresentation.SatLink)
    (hex : AutomorphicRepresentation.Examples) (hbr : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison) (hop : WeilDeligneDictionary.Operations) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {S : RamanujanSelberg.RealIsobaricSum F} (hS : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ) {φ : Fam F} (h : OfSum r S φ) : HasAutomorphicDeterminant r φ := by
  obtain ⟨θ, hθ, hs, hre, hco⟩ := h
  choose π hπ using fun i => ex_rep hfl (S.f i) (hS i)
  choose χ hk hχ using fun i => cc_exists hfl (hπ i).1 (hπ i).2.1
  have hd := fun i => det_form hfl hmo hbr hL (hθ i) (hπ i) (hχ i)
  have happ : ∀ z, ((∏ i, χ i) z : ℂ) = ∏ i, ((χ i z : Circle) : ℂ) := fun z => by
    rw [MonoidHom.finsetProd_apply]
    exact map_prod Circle.coeHom _ _
  have hK : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ (∏ i, χ i) := by
    refine ⟨?_, fun y => ?_⟩
    · rw [show (⇑(∏ i, χ i)) = fun z => ∏ i, χ i z from funext fun z => MonoidHom.finsetProd_apply _ _ _]
      exact continuous_finsetProd _ fun i _ => (hk i).1
    · rw [MonoidHom.finsetProd_apply]
      exact Finset.prod_eq_one fun i _ => (hk i).2 y
  obtain ⟨g, πg, hg1, hgs, hπg, hχg⟩ := char_rep hex _ hK
  obtain ⟨η, hη⟩ := ex_theta hw hfl hsat hL hbr hπg
  have hdg := det_form hfl hmo hbr hL hη hπg hχg
  have hn1 : η.n = 1 := hη.1.symm.trans hg1
  let y : ℝ := ∑ i, ((θ i).n : ℝ) * S.x i
  let S' : RamanujanSelberg.RealIsobaricSum F := { r := 1, f := fun _ => g, x := fun _ => y }
  obtain ⟨ω, hω⟩ := sum_ex hop S' (fun _ => η) (fun _ => hη)
  obtain ⟨θ', hθ', hs', hre', hco'⟩ := hω
  have hd' := fun i => det_form hfl hmo hbr hL (hθ' i) hπg hχg
  have hn' : ∀ i : Fin 1, (θ' i).n = 1 := fun i => (hθ' i).1.symm.trans hg1
  have hy : ((y : ℝ) : ℂ) = ∑ i, ((θ i).n : ℂ) * (S.x i : ℂ) := by simp only [y]; push_cast; rfl
  refine ⟨S', ω, (Fin.sum_univ_one _).trans hg1, ⟨θ', hθ', hs', hre', hco'⟩, fun v w => ?_, fun w h => ?_, fun w h => ?_⟩
  · rw [sum_det (hs v), sum_det (hs' v), Fin.prod_univ_one,
      show LocalCorrespondence.LF.nrm ((S'.x 0 : ℝ) : ℂ) w ^ (θ' 0).n = LocalCorrespondence.LF.nrm ((S'.x 0 : ℝ) : ℂ) w by rw [hn', pow_one],
      (hd' 0).1 v w, happ,
      Finset.prod_mul_distrib]
    congr 1
    · simp only [nrm_pow]
      rw [nrm_sum, ← hy]
    · exact Finset.prod_congr rfl fun i _ => (hd i).1 v w
  · have e : detReal ((θ' 0).re w h) = (∏ i, (detReal ((θ i).re w h)).1, ∑ i, (detReal ((θ i).re w h)).2) := by
      refine CR_injective_of_forall_ne_zero fun t ht => ?_
      rw [← prod_realUnitsCharacter _ (fun i => detReal ((θ i).re w h)) ht]
      refine ((hd' 0).2.1 w h (Units.mk0 t ht)).symm.trans ?_
      rw [happ]
      exact Finset.prod_congr rfl fun i _ => (hd i).2.1 w h (Units.mk0 t ht)
    rw [hre w h, hre' w h, Fin.sum_univ_one, detR_shift, (θ' 0).dimR w h, hn', detR_sum, e]
    simp only [detR_shift, (θ _).dimR w h, Finset.sum_add_distrib]
    rw [← hy]
    simp [S']
  · have e : detComplex ((θ' 0).co w h) = ∑ i, detComplex ((θ i).co w h) := by
      refine complexCharacter_parameter_injective fun t ht => ?_
      rw [← prod_complexCharacter₃ _ (fun i => detComplex ((θ i).co w h)) ht]
      refine ((hd' 0).2.2 w h (Units.mk0 t ht)).symm.trans ?_
      rw [happ]
      exact Finset.prod_congr rfl fun i _ => (hd i).2.2 w h (Units.mk0 t ht)
    have es : detComplex (φ.co w h) = ∑ i, detComplex (((θ i).co w h).map fun c => (c.1, c.2 + (S.x i : ℂ))) := by
      rw [hco w h]
      exact map_sum Multiset.sumAddMonoidHom _ _
    rw [es, hco' w h, Fin.sum_univ_one, detC_shift, (θ' 0).dimC w h, hn', e]
    simp only [detC_shift, (θ _).dimC w h]
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    simp only [Prod.snd_sum, Finset.sum_add_distrib]
    rw [← hy]
    simp [S']

end ArtinGaloisProofs.e_comp

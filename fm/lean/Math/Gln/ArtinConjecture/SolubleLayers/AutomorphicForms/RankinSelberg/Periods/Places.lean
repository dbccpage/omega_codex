import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Statement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.KirillovProducts
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.SplitInertPlaces
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open ArtinSoluble.X.A12.Norm (above)
open ArtinGaloisProofs.a12_as (ch ch_injective₃ ch_surjective plOv_ch_eq_pair_conjOf)
variable {k : Fld} [NumberField k] [IsCMField k]

theorem mem_below {Sg : Finset (places k).V} {v : RamanujanSelberg.Pl (maximalRealSubfield k)} {w} (h : w ∈ AutomorphicRepresentationsGL.placesOver₃ k v) :
    v ∈ below Sg ↔ w ∈ above Sg := by
  rw [below, above, Finset.mem_image, Finset.mem_biUnion]
  refine exists_congr fun u => and_congr_right' ?_
  rw [_root_.CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq] at h
  rw [← plOv_ch_eq_pair_conjOf, _root_.CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq, h]; exact eq_comm

theorem split_or_inert₂ (g : GlobalChoices k) (v : RamanujanSelberg.Pl (maximalRealSubfield k)) : _root_.CMBaseChange.Spl k v ∨ _root_.CMBaseChange.Ine k v := by
  obtain ⟨v, rfl⟩ := ch_surjective v
  have s := _root_.CMBaseChange.sum_ramificationIdx_mul_inertiaDeg_placesOver (L := k) (ch v)
  rw [Algebra.IsQuadraticExtension.finrank_eq_two, plOv_ch_eq_pair_conjOf] at s
  have key (w : AutomorphicRepresentationsGL.placesOver₃ k (ch v)) {d} (h : (ch v).asIdeal.ramificationIdx' w.1.asIdeal = 1 ∧ (ch v).asIdeal.inertiaDeg' w.1.asIdeal = d) :
      SymplecticTransfer.qv w.1 = SymplecticTransfer.qv (ch v) ^ d ∧ ∀ x, ‖_root_.CMBaseChange.lcm w x‖ = ‖x‖ ^ d := h.2 ▸ ⟨_root_.CMBaseChange.qv_eq_pow_inertiaDeg w, _root_.CMBaseChange.nrm_f w h.1⟩
  by_cases h : (places k).split v
  · have pos (w) (hw : w ∈ AutomorphicRepresentationsGL.placesOver₃ k (ch v)) : 0 < (ch v).asIdeal.ramificationIdx' w.asIdeal * (ch v).asIdeal.inertiaDeg' w.asIdeal :=
      have : w.asIdeal.LiesOver (ch v).asIdeal := ⟨(AutomorphicRepresentationsGL.mem_placesOver_iff₃.1 hw).symm⟩
      Nat.mul_pos (Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ (ch v).ne_bot)) (_root_.CMBaseChange.f_pos ⟨w, hw⟩)
    simp only [ArtinGaloisProofs.a12_as.mem_placesOver_ch_iff, forall_eq_or_imp, forall_eq] at pos
    rw [Finset.sum_pair (Ne.symm h)] at s
    refine .inl ⟨by rw [plOv_ch_eq_pair_conjOf, Finset.card_pair (Ne.symm h)], fun w => ?_⟩
    simpa only [pow_one] using key w (mul_eq_one.1 (by rcases (ArtinGaloisProofs.a12_as.mem_placesOver_ch_iff v _).1 w.2 with e | e <;> rw [e] <;> omega))
  · have c : conjOf v.1 = v.1 := not_not.1 h
    rw [c, Finset.pair_eq_singleton, Finset.sum_singleton] at s
    have q : SymplecticTransfer.qv (g.Qi v h).w = SymplecticTransfer.qv (g.Qi v h).v ^ 2 := by unfold SymplecticTransfer.qv; exact_mod_cast (g.Qi v h).inert
    rw [← WeilDeligneDictionary.WeilDeligneExtensionRestriction.under_eq _ (g.Qi v h).hover, (g.hi v h).1] at q
    have f : (ch v).asIdeal.inertiaDeg' v.1.asIdeal = 2 := (pow_right_strictMono₀ (SymplecticTransfer.one_lt_residueCard₇ (ch v))).injective
      ((_root_.CMBaseChange.qv_eq_pow_inertiaDeg ⟨v.1, (ArtinGaloisProofs.a12_as.mem_placesOver_ch_iff v _).2 (.inl rfl)⟩).symm.trans q)
    refine .inr ⟨by simp [plOv_ch_eq_pair_conjOf, c], fun w => key w ?_⟩
    rw [((ArtinGaloisProofs.a12_as.mem_placesOver_ch_iff v _).1 w.2).elim id (·.trans c)]
    rw [f] at s; omega

namespace PlaceComparison₂
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {m : ℕ} {v : RamanujanSelberg.Pl K}

def fac (W : ∀ w : RamanujanSelberg.Pl L, GL (Fin m) (w.adicCompletion L) → ℂ) (x : GL (Fin m) (v.adicCompletion K)) (w : RamanujanSelberg.Pl L) : ℂ :=
  if h : w ∈ AutomorphicRepresentationsGL.placesOver₃ L v then W w (Matrix.GeneralLinearGroup.map (_root_.CMBaseChange.lcm ⟨w, h⟩) x) else 1

theorem rs_eq_prod_places_above (W) (x : GL (Fin m) (v.adicCompletion K)) : rs W v x = ∏ w ∈ AutomorphicRepresentationsGL.placesOver₃ L v, fac W x w := by
  rw [← Finset.prod_coe_sort]; exact Finset.prod_congr rfl fun w _ => by rw [fac, dif_pos w.2]

theorem fac_eq (W) (x : GL (Fin m) (v.adicCompletion K)) {w} (h : w ∈ AutomorphicRepresentationsGL.placesOver₃ L v) (f : v.adicCompletion K →+* w.adicCompletion L)
    (c : Continuous f) (e : ∀ a : K, f (algebraMap K _ a) = algebraMap L _ (algebraMap K L a)) : fac W x w = W w (Matrix.GeneralLinearGroup.map f x) := by
  have ex := (AutomorphicRepresentationsGL.exists_completion_hom_of_mem_plOv h).choose_spec
  rw [fac, dif_pos h, show _root_.CMBaseChange.lcm ⟨w, h⟩ = f from
    DFunLike.coe_injective ((v.denseRange_algebraMap K).equalizer ex.1 c (funext fun a => (ex.2 a).trans (e a).symm))]

theorem zeta_eq {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (m : ℕ) : ∃ c : ℂ, ∀ (F : x.G (m + 1) → ℂ) (f : x.G m → ℂ),
    (∀ h, F (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb m.le_succ h) = f h) → Per.zeta (v := x.v) F 1 = c * LocalCorrespondence.iwasawaIntegral₂ D f := by
  obtain ⟨c, c0, h⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property x D m
  refine ⟨c⁻¹, fun F f e => ?_⟩
  rw [h, inv_mul_cancel_left₀ c0]
  obtain rfl := funext e
  simp [Per.zeta, LocalHarmonicAnalysis.MirabolicRankinSelberg.QuotientZetaIntegral, SymplecticTransfer.E2.nd]

theorem ev_eq {x y : LocalCorrespondence.LF} (f : y.K →+* x.K) (W : x.G (m + 1) → ℂ) (h : y.G m) :
    W (Matrix.GeneralLinearGroup.map f (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb m.le_succ h)) = LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 (Matrix.GeneralLinearGroup.map f h).val) := by
  rw [Norm.d1_eq, LocalCorrespondence.LocalFunctionalEquation.ev_val, Norm.map_emb]

theorem one (g : GlobalChoices k) (n : ℕ) (v : (places k).V) :
    ∃ c : ℂ, ∀ W : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ, Per.zeta (rs W (ch v)) 1 = c * locPer g v W := by
  have p := plOv_ch_eq_pair_conjOf v
  by_cases s : (places k).split v
  · have u : ch v = (g.Qs v s).v := by rw [← WeilDeligneDictionary.WeilDeligneExtensionRestriction.under_eq _ (g.Qs v s).hover, (g.hs v s).1]; rfl
    simp only [locPer, dif_pos s]
    rw [u, ← (g.hs v s).1] at p
    rw [u]
    have ne : (g.Qs v s).w ≠ conjOf (g.Qs v s).w := by rw [(g.hs v s).1]; exact Ne.symm s
    generalize g.Qs v s = Q at p ne
    obtain ⟨e, he, t⟩ := Norm.exists_local_conjugation Q.w
    have ec (x : k) : e (algebraMap k _ x) = algebraMap k _ (IsCMField.complexConj k x) := by
      obtain ⟨H, he⟩ := Option.dite_none_right_eq_some.1 he
      exact Option.some.inj he ▸ H.choose_spec.2 x
    have r (W) (x : GL (Fin (2 * n + 1)) (Q.v.adicCompletion _)) : rs W Q.v x =
        W Q.w (Matrix.GeneralLinearGroup.map Q.e.f x) * ConjugateWhittakerFunction Q.w W (Matrix.GeneralLinearGroup.map Q.e.f x) := by
      rw [rs_eq_prod_places_above, p, Finset.prod_pair ne]
      refine congrArg₂ _ (fac_eq W x (by simp [p]) Q.e.f Q.e.cont Q.hover) ?_
      simp only [ConjugateWhittakerFunction, he]
      exact fac_eq W x (by simp [p]) (e.symm.toRingHom.comp Q.e.f) ((AddMonoidHomClass.isometry_of_norm _ t.symm.nrm).continuous.comp Q.e.cont)
        fun a => e.symm_apply_eq.2 (by rw [ec, AlgEquiv.commutes]; exact Q.hover a)
    exact (zeta_eq Q.Dy (2 * n)).imp fun c H W => H _ _ fun h => (r W _).trans (congrArg₂ _ (ev_eq Q.e.f (W Q.w) h) (ev_eq Q.e.f (ConjugateWhittakerFunction Q.w W) h))
  · have u : ch v = (g.Qi v s).v := by rw [← WeilDeligneDictionary.WeilDeligneExtensionRestriction.under_eq _ (g.Qi v s).hover, (g.hi v s).1]; rfl
    simp only [locPer, dif_neg s]
    rw [u, not_not.1 s, Finset.pair_eq_singleton, ← (g.hi v s).1] at p
    rw [u]
    generalize g.Qi v s = Q at p
    have r (W) (x : GL (Fin (2 * n + 1)) (Q.v.adicCompletion _)) : rs W Q.v x = W Q.w (Matrix.GeneralLinearGroup.map Q.e.f x) := by
      rw [rs_eq_prod_places_above, p, Finset.prod_singleton]
      exact fac_eq W x (by simp [p]) Q.e.f Q.e.cont Q.hover
    exact (zeta_eq Q.Dy (2 * n)).imp fun c H W => H _ _ fun h => (r W _).trans (ev_eq Q.e.f (W Q.w) h)
end PlaceComparison₂

theorem prod_locPer (g : GlobalChoices k) (n : ℕ) (Sg : Finset (places k).V) :
    ∃ c : ℂ, ∀ W : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ,
      ∏ v ∈ below Sg, Per.zeta (rs W v) 1 = c * ∏ v ∈ Sg, locPer g v W := by
  choose c h using PlaceComparison₂.one g n
  exact ⟨∏ v ∈ Sg, c v, fun W => (Finset.prod_image ch_injective₃.injOn).trans (by simp only [h, Finset.prod_mul_distrib])⟩

end ArtinSoluble.X.A12.Per

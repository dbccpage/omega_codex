import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.ArchimedeanIdeles
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.WeilDegree
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.InfinitePlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalNorm
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.BijectiveInduction
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_norm
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.EL
open LocalCorrespondence (lf WD)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]



theorem extension_norm_eq_local_norm {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) (y : (lf w).K) :
    e.nm y = AutomorphicRepresentationsGL.nmL v w y := by
  rw [AutomorphicRepresentationsGL.localNorm_eq (f := e.f) ⟨e.cont, fun a => he a⟩]
  rfl

theorem mem_places_over_of_extension {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) : w ∈ AutomorphicRepresentationsGL.placesOver₃ K v := by
  have h := ArtinGaloisProofs.e_r1.under_of_over e he
  subst h
  exact AutomorphicRepresentationsGL.mem_placesOver_iff₃.2 rfl


theorem isRes1 {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {n m : ℕ} (h : n = m) (hn : n = 1) (V : WD x n) (U : WD y m)
    (hd : ∀ w' w, e.Im w' w → (U.ρ w').det = (V.ρ w).det) : WD.IsRes e (h ▸ V) U := by
  subst h; subst hn
  refine ⟨1, ?_, fun w' w hi => ?_⟩
  · rw [ArtinGaloisProofs.e_r1.monodromy_rank_one_eq_zero U, ArtinGaloisProofs.e_r1.monodromy_rank_one_eq_zero V]; simp
  · simp only [Units.val_one, Matrix.mul_one, Matrix.one_mul]
    exact ArtinGaloisProofs.e_r1.matrix_fin_one_eq_of_det_eq₂ (hd w' w hi)

theorem loc_artin_map_eq_det (hOne : CompOne) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {E : Type} [Field E]
    [NumberField E] (χ : RamanujanSelberg.Form E) (hn : χ.n = 1) (c : Fam E) (hc : OfForm r χ c) (v : RamanujanSelberg.Pl E) (w : (lf v).W) :
    loc χ v (a (lf v) w) = ((c.fin v).ρ w).det := by
  have h := (hOne a ε r hL E χ c hn hc).1 v w 1
  rw [one_mul] at h
  unfold loc
  rw [h, mul_div_assoc, div_self (ArtinGaloisProofs.e_r1.rank_one_form_apply_one_ne_zero χ hn), mul_one]

theorem resFin (hOne : CompOne) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hN : LocalCorrespondence.Natural a ε r)
    {χ : RamanujanSelberg.Form F} {g : RamanujanSelberg.Form K} (hn : χ.n = 1) (hB : IsCharacterBaseChange χ g) {c : Fam F} (hc : OfForm r χ c) {cs : Fin 1 → Fam K}
    (hc' : OfForm r g (cs 0)) {θ : Fam K}
    (hs : ∀ w, WD.IsSum (fun i => (cs i).fin w) (fun i => (((single g).x i : ℝ) : ℂ)) (θ.fin w))
    (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)) (he : e.Over) (w' : (lf w).W) (w₀ : (lf (w.under (𝓞 F))).W)
    (hi : e.Im w' w₀) : ((θ.fin w).ρ w').det = ((c.fin (w.under (𝓞 F))).ρ w₀).det := by
  rw [ArtinGaloisProofs.e_r1.det_eq_of_isSum_single (fun i => (cs i).fin w) (fun i => (((single g).x i : ℝ) : ℂ)) (by simp [single]) (θ.fin w) (hs w) w',
    ← loc_artin_map_eq_det hOne hL g hB.n (cs 0) hc' w w', hB.fin _ w (mem_places_over_of_extension e he), ← loc_artin_map_eq_det hOne hL χ hn c hc _ w₀]
  congr 1
  refine Units.ext ?_
  rw [Units.coe_map, ← extension_norm_eq_local_norm e he, (hN _ _ e).1 w' w₀ hi]


theorem exact_r (hComp : Comp) (hOne : CompOne) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (hN : LocalCorrespondence.Natural a ε r) {χ : RamanujanSelberg.Form F} (hn : χ.n = 1) (hχ : Sph χ.φ) {g : RamanujanSelberg.Form K} (hB : IsCharacterBaseChange χ g) :
    ∃ (φ : Fam F) (θ : Fam K), OfForm r χ φ ∧ Res φ θ ∧ OfSum r (single g) θ ∧ HasDat θ (cuspFormDatum g) ∧
      HasDat φ (cuspFormDatum χ) := by
  obtain ⟨φS, hφS⟩ := (hComp a ε r hL F (single χ) fun _ => hχ).1
  obtain ⟨θ, hθ⟩ := (hComp a ε r hL K (single g) fun _ => hB.sph).1
  obtain ⟨hθn, hθd, -⟩ := (hComp a ε r hL K (single g) fun _ => hB.sph).2 θ hθ
  obtain ⟨hφn, hφd, -⟩ := (hComp a ε r hL F (single χ) fun _ => hχ).2 φS hφS
  obtain ⟨cs, hcs, hsum, -, -⟩ := hφS
  obtain ⟨cs', hcs', hsum', hre', hco'⟩ := id hθ
  let i0 : Fin (single χ).r := ⟨0, Nat.one_pos⟩
  have hcn : (cs i0).n = 1 := (hcs i0).1.symm.trans hn
  have hθ1 : θ.n = 1 := hθn.trans (by simp [single, RamanujanSelberg.RealIsobaricSum.rank, hB.n]; rfl)
  refine ⟨cs i0, θ, hcs i0, ⟨hcn.trans hθ1.symm, fun w e he => isRes1 e _ hcn _ _ fun w' w₀ hi =>
    resFin hOne hL hN hn hB (hcs i0) (cs := cs') (hcs' ⟨0, Nat.one_pos⟩) hsum' w e he w' w₀ hi,
    resInf hOne hL hn hB (hcs i0) (cs := cs') (hcs' ⟨0, Nat.one_pos⟩) hre' hco'⟩,
    hθ, ArtinGaloisProofs.e_r1.isobaric_data_single g ▸ hθd, ?_⟩
  have hφ1 : φS.n = 1 := hφn.trans (by simp [single, RamanujanSelberg.RealIsobaricSum.rank, hn]; rfl)
  rw [← ArtinGaloisProofs.e_r1.isobaric_data_single χ]
  filter_upwards [hφd] with v hv w m hd hm
  rw [← hv w m hd hm, ← ArtinGaloisProofs.e_e53.chrTr hcn, ← ArtinGaloisProofs.e_e53.chrTr hφ1, ArtinGaloisProofs.e_e53.chrApp, ArtinGaloisProofs.e_e53.chrApp,
    ArtinGaloisProofs.e_r1.det_eq_of_isSum_single (fun i => (cs i).fin v) (fun i => (((single χ).x i : ℝ) : ℂ)) (by simp [single]) (φS.fin v) (hsum v) w]
  rfl

theorem q_pow (w : RamanujanSelberg.Pl K) : (lf w).q = (lf (w.under (𝓞 F))).q ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  have := w.isMaximal
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  exact (Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal).symm

theorem ae_eq_restrict_data_of_restriction (hs : LocalCorrespondence.LocalDataNonempty) {χ : RamanujanSelberg.Form F} {g : RamanujanSelberg.Form K} {φ : Fam F} {θ : Fam K} (hres : Res φ θ)
    (hθd : HasDat θ (cuspFormDatum g)) (hφd : HasDat φ (cuspFormDatum χ)) : EqAtAlmostAllPlaces (cuspFormDatum g) (res K (cuspFormDatum χ)) := by
  filter_upwards [ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := K) hφd, hθd] with w h1 h2 m hm
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.e_e53.phi hs (lf w)
  have hd : LocalCorrespondence.LF.deg (Φ ^ m) = -(m : ℤ) := by rw [ArtinGaloisProofs.e_e53.dgPow, hΦ]; ring
  obtain ⟨e, he⟩ := ArtinGaloisProofs.e_e53.exOver (K := K) hs (v := w.under (𝓞 F)) rfl
  obtain ⟨w₀, hi, -⟩ := hs.2.1 _ _ e (Φ ^ m)
  have hd0 : LocalCorrespondence.LF.deg w₀ = -((w.asIdeal.inertiaDeg (𝓞 F) * m : ℕ) : ℤ) := by
    rw [imDegF e (ArtinGaloisProofs.e_e53.two_le_q _) (q_pow w) hi, hd]; push_cast; ring
  have hf := ArtinGaloisProofs.WeakTransferDataEquality.deg_pos (F := F) w
  rw [← h2 _ m hd hm, (ArtinGaloisProofs.e_e53.famRes hres).2 _ w e rfl he _ w₀ hi, h1 w₀ _ hd0 (Nat.mul_pos hf hm)]
  rfl

theorem normChar (hComp : Comp) (hOne : CompOne) (hk : HeckeCharacterRankOneForm) (hLLC : LocalCorrespondence.LLC) : NormChar := by
  intro F K _ _ _ _ _ χ hn hχ
  obtain ⟨g, hB⟩ := exists_baseChange_of_rank_one (K := K) hk χ hn
  have hN : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → LocalCorrespondence.Natural a ε r := fun a ε r hL => (hLLC.2.2.2.2.2.2 a ε r hL).2
  refine ⟨g, ?_, fun a ε r hL => ?_⟩
  · have hS : IsSum (single g) := ⟨fun _ => rfl, fun _ => hB.sph⟩
    refine ((ArtinGalois.Pair.weakTransferIffDataEq_holds F K).2.1 χ (single g) hχ hS).2 ?_
    rw [ArtinGaloisProofs.e_r1.isobaric_data_single]
    obtain ⟨a, ε, r, hL⟩ := hLLC.2.2.1
    obtain ⟨φ, θ, -, hres, -, hθd, hφd⟩ := exact_r hComp hOne hL (hN a ε r hL) hn hχ hB
    exact ae_eq_restrict_data_of_restriction hLLC.2.1 hres hθd hφd
  · obtain ⟨φ, θ, h1, h2, h3, -⟩ := exact_r hComp hOne hL (hN a ε r hL) hn hχ hB
    exact ⟨φ, θ, h1, h2, h3⟩

end ArtinGaloisProofs.e_norm

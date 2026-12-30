import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.SelbergRealPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Computation
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.Main
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
namespace ModerateCuspFormSmoothing
variable {K : Type} [Field K] [NumberField K] {φ φ' : AdelicGLTwo₄ K → ℂ}
theorem fix_cv_of_fix {ν : Measure (ArchimedeanGL₃ K 2)} {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ} {U : Subgroup (GF K 2)} (h : RankinSelbergTheory.Fix U φ) :
    RankinSelbergTheory.Fix U (cv ν a φ) := fun u hu g => by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have e : g * (((1 : ArchimedeanGL₃ K 2), u) : AdelicGLTwo₄ K) * (x, 1) = g * (x, 1) * (1, u) := by simp [mul_assoc]
  show a (rI x) * φ (g * (1, u) * (x, 1)) = a (rI x) * φ (g * (x, 1))
  rw [e, h u hu]
theorem setup (hD : DecM) (hC : ConvM) (hB : Bump) (hI : SmoothingInheritsProperties) (h : IsAdelicModerateCuspForm φ) :
    ∃ φ', IsAdelicCuspFormGLTwo φ' ∧ SmoothingInvariance φ φ' ∧ (∀ w, InheritsInvariantEigenvalues (jR w) φ φ') ∧ (∀ w, InheritsInvariantEigenvalues (jC w) φ φ') ∧
      ∀ U, RankinSelbergTheory.Fix U φ → RankinSelbergTheory.Fix U φ' := by
  obtain ⟨ν, a, h1, h2, h3, h4⟩ := hB K φ h.cont h.ne
  obtain ⟨c1, c2, c3⟩ := hC K φ ν a h h1 h2 h3
  obtain ⟨C, hC'⟩ := hD K _ c1 c2 c3
  obtain ⟨i1, i2⟩ := hI K φ ν a h.cont h1 h2 c2
  exact ⟨cv ν a φ, ⟨c1.cont, c1.inv, fun z => (c1.cen z).imp fun c h => h.2, ⟨C, hC'⟩, c1.cusp, c1.ne⟩,
    h4, i1, i2, fun U => fix_cv_of_fix⟩
theorem fixed_of_smoothingInvariance (h : SmoothingInvariance φ φ') (v : Pl K) {k : GLv (Fin 2) v} (hk : ∀ g, φ (g * finitePlaceEmbeddingGL v k) = φ g) :
    ∀ g, φ' (g * finitePlaceEmbeddingGL v k) = φ' g := fun g => by
  have hk' : rt (finitePlaceEmbeddingGL v k) φ = φ := funext hk
  have := congrFun (h.fin v Bool (fun b => if b then 1 else -1) (fun b => if b then k else 1) (by simp [hk'])) g
  simp [rt, add_neg_eq_zero] at this
  exact this
theorem eigen_of_smoothingInvariance (h : SmoothingInvariance φ φ') (v : Pl K) {κ : Type} [Fintype κ] (g : κ → GLv (Fin 2) v) (a : ℂ)
    (hg : ∀ x, ∑ i, φ (x * finitePlaceEmbeddingGL v (g i)) = a * φ x) : ∀ x, ∑ i, φ' (x * finitePlaceEmbeddingGL v (g i)) = a * φ' x := fun x => by
  have := congrFun (h.fin v (Option κ) (fun o => o.elim (-a) fun _ => 1) (fun o => o.elim 1 g) (by
    funext x
    simp [Fintype.sum_option, rt, hg x, Finset.sum_apply])) x
  simp [Fintype.sum_option, rt, Finset.sum_apply] at this
  linear_combination this
def st (v : Pl K) (φ : AdelicGLTwo₄ K → ℂ) : Subgroup (GLv (Fin 2) v) where
  carrier := {k | ∀ g, φ (g * finitePlaceEmbeddingGL v k) = φ g}
  one_mem' := fun g => by simp
  mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
  inv_mem' := fun {a} ha g => by
    have := ha (g * finitePlaceEmbeddingGL v a⁻¹)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    exact this.symm
theorem st_open (v : Pl K) {U : Subgroup (GF K 2)} (hU : IsOpen (U : Set (GF K 2))) (h : RankinSelbergTheory.Fix U φ) :
    IsOpen {k | ∀ g, φ (g * finitePlaceEmbeddingGL v k) = φ g} := by
  let f : GLv (Fin 2) v →* GF K 2 := (MonoidHom.snd _ _).comp (finitePlaceEmbeddingGL v)
  have hf : Continuous f := continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)
  exact Subgroup.isOpen_mono (H₁ := U.comap f) (H₂ := st v φ) (fun k hk g => h _ hk g) (hU.preimage hf)
section
variable {K : Type} [Field K] [NumberField K] {e : G K ≃ₜ* AdelicGLTwo₄ K}
theorem ramanujanMod_of_smoothing (hD : DecM) (hC : ConvM) (hB : Bump) (hI : SmoothingInheritsProperties) (cm : ∀ φ : G K → ℂ, IsCuspMod φ → IsAdelicModerateCuspForm (RealPlaceSelbergFunctional.pb e φ))
    (hj : ∀ v k, e (jFin v k) = finitePlaceEmbeddingGL v k) (hA : RamA K) : RamanujanMod K := by
  have key : ∀ (φ : G K → ℂ) v k g, RealPlaceSelbergFunctional.pb e φ (g * finitePlaceEmbeddingGL v k) = φ (e.symm g * jFin v k) := fun φ v k g => by
    show φ (e.symm (g * finitePlaceEmbeddingGL v k)) = _
    rw [map_mul, ← hj v k, e.symm_apply_apply]
  intro φ v ϖ a hφ hv hk hT
  obtain ⟨hc, hu, -, ⟨hf, hr⟩, hK⟩ := locF K v
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hr' := hr
  obtain ⟨φ', hb, hi, -, -, -⟩ := setup hD hC hB hI (cm φ hφ)
  have h := (hA φ' v _ _ ϖ a hb hr' ((hu ϖ).2.2 hv)).1 ?_ ?_
  · rwa [hc _ _ hr'] at h
  · intro k hk'
    obtain ⟨k', rfl⟩ := (hK k).1 hk'
    exact fixed_of_smoothingInvariance hi v fun g => by rw [key]; exact hk k' _
  · intro g
    have := eigen_of_smoothingInvariance hi v (κ := Option (𝓞 K ⧸ v.asIdeal))
      (fun o => o.elim (diag 1 ϖ) fun i => n (algebraMap (𝓞 K) _ i.out) * diag ϖ 1) a (fun x => by
        have h := hT (e.symm x)
        simp only [heckeT, heckeU, finsum_eq_sum_of_fintype] at h
        simp only [Fintype.sum_option, Option.elim, key]
        rw [add_comm]
        exact h) g
    simpa [Fintype.sum_option, add_comm] using this
theorem ramanujanAllMod_of_smoothing (hD : DecM) (hC : ConvM) (hB : Bump) (hI : SmoothingInheritsProperties) (cm : ∀ φ : G K → ℂ, IsCuspMod φ → IsAdelicModerateCuspForm (RealPlaceSelbergFunctional.pb e φ))
    (hj : ∀ v k, e (jFin v k) = finitePlaceEmbeddingGL v k) (hA : RamA K) : RamanujanAllMod K := by
  have key : ∀ (φ : G K → ℂ) v k g, RealPlaceSelbergFunctional.pb e φ (g * finitePlaceEmbeddingGL v k) = φ (e.symm g * jFin v k) := fun φ v k g => by
    show φ (e.symm (g * finitePlaceEmbeddingGL v k)) = _
    rw [map_mul, ← hj v k, e.symm_apply_apply]
  intro φ v ϖ a hφ hv hn hU
  obtain ⟨hc, hu, hx, ⟨hf, hr⟩, -⟩ := locF K v
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hr' := hr
  have hcm := cm φ hφ
  obtain ⟨φ', hb, hi, -, -, hfix⟩ := setup hD hC hB hI hcm
  obtain ⟨U, hUo, hUf⟩ := hcm.lev
  have h := (hA φ' v _ _ ϖ a hb hr' ((hu ϖ).2.2 hv)).2 (st_open v hUo (hfix U hUf)) ?_ ?_
  · rwa [hc _ _ hr'] at h
  · intro x hx'
    exact fixed_of_smoothingInvariance hi v fun g => by rw [key]; exact hn ⟨x, ((hx x).1).1 hx'⟩ _
  · exact eigen_of_smoothingInvariance hi v _ a fun g => by
      have h := hU (e.symm g)
      simp only [heckeU, finsum_eq_sum_of_fintype] at h
      simp only [key]
      exact h
theorem selbergRealMod_of_selbergRealAdelic (hD : DecM) (hC : ConvM) (hB : Bump) (hI : SmoothingInheritsProperties) (cm : ∀ φ : G K → ℂ, IsCuspMod φ → IsAdelicModerateCuspForm (RealPlaceSelbergFunctional.pb e φ))
    (hR : ∀ (w : RP K) h, e (jInf w.1 (ringEquivRealOfIsReal w.2) h) = jR w h) (hs : SelbergRealAdelic K) : SelbergRealMod K := by
  intro φ w hw m lam j hφ hsm hwt hl
  have hj' : ∀ h, e (j h) = jR ⟨w, hw⟩ h := hR ⟨w, hw⟩
  obtain ⟨φ', hb, hi, hdr, -, -⟩ := setup hD hC hB hI (cm φ hφ)
  obtain ⟨ι, _, c, X, Y, hAd, hCas, -⟩ := realCasimir_invariantTensor
  obtain ⟨s2, ev⟩ := hdr ⟨w, hw⟩ ι c X Y lam hAd (RealPlaceSelbergFunctional.contDiffTwoAlong_pullback hj' hsm) (fun g => by
    rw [← hCas, RealPlaceSelbergFunctional.casimir_pullback (RealPlaceSelbergFunctional.lie_pullback hj'), hl]; rfl)
  refine hs φ' ⟨w, hw⟩ m lam hb s2 (fun θ g => ?_) (fun g => by rw [hCas]; exact ev g)
  exact hi.kR ⟨w, hw⟩ (ex !![0, 1; -1, 0] θ) (AutomorphicRepresentationsGL.CM.rot_mem θ) _ (fun g => by rw [RealPlaceSelbergFunctional.pullback_mul_embedding hj', hwt]; rfl) g
theorem selberg_complex_moderate_growth (hD : DecM) (hC : ConvM) (hB : Bump) (hI : SmoothingInheritsProperties) (cm : ∀ φ : G K → ℂ, IsCuspMod φ → IsAdelicModerateCuspForm (RealPlaceSelbergFunctional.pb e φ))
    (hX : ∀ (w : CP K) h, e (jInf w.1 (ringEquivComplexOfIsComplex w.2) h) = jC w h) (hs : SelbergComplexAdelic K) : SelbergComplexMod K := by
  intro φ w hw lam j hφ hsm hl
  have hj' : ∀ h, e (j h) = jC ⟨w, hw⟩ h := hX ⟨w, hw⟩
  have hcm := cm φ hφ
  obtain ⟨φ', hb, hi, -, hdc, -⟩ := setup hD hC hB hI hcm
  obtain ⟨ι, _, c, c', X, Y, hA, hA', hCas, -⟩ := complexCasimir_invariantTensor GT.calc
  have hs1 := RealPlaceSelbergFunctional.contDiffTwoAlong_pullback hj' hsm
  have d1 := (hCas (AdelicGLTwo₄ K) (jC ⟨w, hw⟩) _ hs1).1
  obtain ⟨s2, ev⟩ := hdc ⟨w, hw⟩ ι c X Y lam hA hs1 (fun g => by
    rw [← d1, RealPlaceSelbergFunctional.casimir_pullback (RealPlaceSelbergFunctional.lieHol_pullback hj'), hl]; rfl)
  have d2 := (hCas (AdelicGLTwo₄ K) (jC ⟨w, hw⟩) _ s2).1
  obtain ⟨k, t, h1, h2, h3⟩ := hs φ' ⟨w, hw⟩ hb s2
  refine ⟨k, t, ?_, fun g => ?_, fun hk => h2 fun κ hκ g => ?_⟩
  · have := h3 1 0 lam (fun g => by rw [d2, one_mul, zero_mul, add_zero]; exact ev g)
    simpa using this
  · obtain ⟨z, hz⟩ := RealPlaceSelbergFunctional.exists_jC_neg_one_eq_scA ⟨w, hw⟩
    obtain ⟨cc, -, hcc⟩ := hcm.cen z
    have hx : ∀ g, RealPlaceSelbergFunctional.pb e φ (g * jC ⟨w, hw⟩ (-1 : G2 ℂ)) = cc * RealPlaceSelbergFunctional.pb e φ g := fun g => by
      rw [RealPlaceSelbergFunctional.complexPlace_neg_one_comm, hz, hcc]
    have hx' := hi.kC ⟨w, hw⟩ (-1) RealPlaceSelbergFunctional.neg_one_mem cc hx
    obtain ⟨g0, hg0⟩ : ∃ g, φ' g ≠ 0 := by
      by_contra hn
      exact hb.ne (funext fun g => by_contra fun h => hn ⟨g, h⟩)
    have hcc' : cc = (-1) ^ k := mul_right_cancel₀ hg0 ((hx' g0).symm.trans (h1 g0))
    have := hx (e g)
    rw [RealPlaceSelbergFunctional.pullback_mul_embedding hj', RealPlaceSelbergFunctional.pb, e.symm_apply_apply, hcc'] at this
    exact this
  · have := hi.kC ⟨w, hw⟩ κ (RealPlaceSelbergFunctional.mem_maximalCompact_of_specialUnitary hκ) 1 (fun g => by
      rw [one_mul, RealPlaceSelbergFunctional.pullback_mul_embedding hj']; exact hk κ hκ _) g
    simpa using this
end
end ModerateCuspFormSmoothing
open ModerateCuspFormSmoothing in
theorem endM : ModerateGrowthRamanujanOfAdelic := by
  intro hD hC hB hI hM K _ _
  obtain ⟨e, hE⟩ := isoA K
  obtain ⟨-, hj, hR, hX, -⟩ := isoB K e hE
  have cm : ∀ φ : G K → ℂ, IsCuspMod φ → IsAdelicModerateCuspForm (RealPlaceSelbergFunctional.pb e φ) := fun φ hφ => hM K e φ hE hφ
  exact ⟨fun hA => ⟨ramanujanMod_of_smoothing hD hC hB hI cm hj hA, ramanujanAllMod_of_smoothing hD hC hB hI cm hj hA⟩, selbergRealMod_of_selbergRealAdelic hD hC hB hI cm hR, selberg_complex_moderate_growth hD hC hB hI cm hX⟩
end GT

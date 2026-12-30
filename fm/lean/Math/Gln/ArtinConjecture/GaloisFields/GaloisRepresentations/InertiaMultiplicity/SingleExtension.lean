import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.TwistedCharacterProduct
set_option autoImplicit false
open scoped Classical
open Matrix NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.Aut ArtinGalois.E ArtinGalois.BaseChangeIntermediate
variable {K K' E : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Field E] [NumberField E] {r : LocalCorrespondence.Rec}

def InducedMultiplicityAtPlaces (r : LocalCorrespondence.Rec) (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] : Prop :=
  ∀ (l : RamanujanSelberg.Pl ℚ) (σ : RamanujanSelberg.Form K) (P : RamanujanSelberg.RealIsobaricSum ℚ) (PE : RamanujanSelberg.RealIsobaricSum E) (φ : Fam K) (φ₀ : Fam ℚ) (φ₁ X : Fam E), HasTowerBaseChanges σ →
  (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) = l → w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ Abel (φ.fin w)) → OfForm r σ φ →
  WeakInd σ P → IsSum PE → EqAtAlmostAllPlaces (isobaricSumDatum PE) (res E (isobaricSumDatum P)) → ArtinGalois.Par.Ind φ φ₀ → Res φ₀ φ₁ → OfSum r PE X →
  ∀ u : RamanujanSelberg.Pl E, u.under (𝓞 ℚ) = l → ∀ μ, IsOpen {w | μ w = 1} → mult (X.fin u) μ = mult (φ₁.fin u) μ

theorem isobaricDatum_apply_of_unitary {S : RamanujanSelberg.RealIsobaricSum E} (hu : S.Unitary) (v : RamanujanSelberg.Pl E) (m : ℕ) : isobaricSumDatum S v m = ∑ i, cuspFormDatum (S.f i) v m := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hu i]

theorem hasDatum_of_ae_eq {φ : Fam E} {a b : Dat E} (h : HasDat φ a) (e : EqAtAlmostAllPlaces a b) : HasDat φ b := by
  filter_upwards [h, e] with v h1 h2 w m hd hm
  rw [h1 w m hd hm, h2 m hm]

theorem openMul {x : LocalCorrespondence.LF} {μ ν : x.W →* ℂˣ} (h1 : IsOpen {w | μ w = 1}) (h2 : IsOpen {w | ν w = 1}) :
    IsOpen {w | (μ * ν) w = 1} := by
  have := Subgroup.isOpen_mono (H₁ := μ.ker ⊓ ν.ker) (H₂ := (μ * ν).ker) (fun w hw => by
    simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hw ⊢
    simp [hw.1, hw.2]) (by convert h1.inter h2 using 1; ext w; simp)
  convert this using 1; ext w; simp

theorem mult_eq_of_twisted_trace_eq {x : LocalCorrespondence.LF} {n m : ℕ} {Φ : x.W} (hΦ : deg Φ = -1) (V : WD x n) (U : WD x m) (μ ν : x.W →* ℂˣ)
    (h1 : IsOpen {w | μ w = 1}) (h2 : IsOpen {w | ν w = 1}) (h : ∀ w, (μ w : ℂ)⁻¹ * V.tr w = (ν w : ℂ)⁻¹ * U.tr w) :
    mult V μ = mult U ν := by
  have hl := (lin hΦ (ι := Bool) (n := fun b => cond b n m) (fun b => match b with | true => V | false => U)
    (fun b => cond b μ ν) (by intro b; cases b <;> assumption) (fun b => cond b 1 (-1))).2 fun w => by
      simp [Fintype.sum_bool, h w]
  simp [Fintype.sum_bool] at hl
  exact_mod_cast (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hl) : (mult V μ : ℂ) = mult U ν)

variable (hm : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (ho : Ops) (hL : ∃ a ε, LocalCorrespondence.IsLocalLanglandsData a ε r)
include hm hB ho hL

theorem pullBack (hbc : HasWeakBaseChangeFromRat E) (P : RamanujanSelberg.RealIsobaricSum ℚ) (hP : IsSum P) :
    ∃ PE : RamanujanSelberg.RealIsobaricSum E, IsSum PE ∧ EqAtAlmostAllPlaces (isobaricSumDatum PE) (res E (isobaricSumDatum P)) := by
  choose S hS using fun i => hbc (P.f i) (hP.2 i)
  obtain ⟨-, h2, -, h4⟩ := hB.dict ℚ E
  have hs := fun i => h4 (P.f i) (S i) (hS i)
  let e := (finSigmaFinEquiv (n := fun i => (S i).r)).symm
  let PE : RamanujanSelberg.RealIsobaricSum E := ⟨∑ i, (S i).r, fun j => (S (e j).1).f (e j).2, fun _ => 0⟩
  have hu : PE.Unitary := fun _ => rfl
  refine ⟨PE, ⟨hu, fun j => (hs _).2 _⟩, ?_⟩
  have hae : ∀ᶠ v in cofinite, ∀ i, ∀ m, 0 < m → isobaricSumDatum (S i) v m = res E (cuspFormDatum (P.f i)) v m :=
    eventually_all.2 fun i => (h2 (P.f i) (S i) (hP.2 i) (hs i)).1 (hS i)
  filter_upwards [hae] with v hv m hm'
  rw [isobaricDatum_apply_of_unitary hu]
  show _ = isobaricSumDatum P _ _
  rw [isobaricDatum_apply_of_unitary hP.1]
  show ∑ j, cuspFormDatum ((S (e j).1).f (e j).2) v m = _
  rw [e.sum_comp fun p => cuspFormDatum ((S p.1).f p.2) v m, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← isobaricDatum_apply_of_unitary (hs i).1]
  exact hv i m hm'

theorem formTr {f : RamanujanSelberg.Form E} (hf : Sph f.φ) {φ ψ : Fam E} (h1 : OfForm r f φ) (h2 : OfForm r f ψ) (v : RamanujanSelberg.Pl E) (w) :
    (φ.fin v).tr w = (ψ.fin v).tr w := by
  obtain ⟨a, ε, hl⟩ := hL
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ho.1 a ε r hl E E
  obtain ⟨i1, i2, i3⟩ := (((hm.comp a ε r hl E) (ArtinGalois.Par.single f) fun _ => hf).2 φ ((e6 f φ).2 h1)).2.2.2 ψ ((e6 f ψ).2 h2)
  exact tr_eq_of_ssEq ((e3 φ ψ φ φ).2.2 ⟨i1, i2, i3⟩).2.1 v w

theorem mult_eq_mult_twist_at_single_extension (h51 : InducedMultiplicityAtPlaces r K' E) (hbc : HasWeakBaseChangeFromRat E) {g : RamanujanSelberg.Form K'} (hg : Sph g.φ) (htow : HasTowerBaseChanges g) {P : RamanujanSelberg.RealIsobaricSum ℚ}
    (hP : WeakInd g P) {η' : Fam K'} (hη' : OfForm r g η') {φ₀ : Fam ℚ} (hi : ArtinGalois.Par.Ind η' φ₀) {D : Dat ℚ}
    (hD : HasDat φ₀ D) {φ₁ : Fam E} (hr : Res φ₀ φ₁) {χ : RamanujanSelberg.Form E} (hχ : Sph χ.φ) (hn : χ.n = 1) {c : Fam E}
    (hc : OfForm r χ c) :
    ∃ (S : RamanujanSelberg.RealIsobaricSum E) (X : Fam E), IsSum S ∧ OfSum r S X ∧ EqAtAlmostAllPlaces (isobaricSumDatum S * cuspFormDatum χ) (res E D) ∧
      ∀ u : RamanujanSelberg.Pl E, (∀ w : RamanujanSelberg.Pl K', w.under (𝓞 ℚ) = u.under (𝓞 ℚ) → w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ Abel (η'.fin w)) →
        ∀ μ : (lf u).W →* ℂˣ, IsOpen {w | μ w = 1} → mult (X.fin u) μ = mult (φ₁.fin u) (μ * chr (c.fin u)) := by
  obtain ⟨h1, -, h3, -⟩ := hB.dict ℚ K'
  have hPs := h3 g P hP
  obtain ⟨PE, hPE, hPd⟩ := pullBack hm hB ho hL hbc P hPs
  obtain ⟨χd, ĉ, hd, hd1, hdu, hdo, hinv⟩ := dualPair hm ho hL hB.tw hχ hn hc
  have hc1 : c.n = 1 := (formDat hm ho hL hχ hc).1.symm.trans hn
  obtain ⟨hĉ1, hĉ⟩ := famDual hc1 hdu
  obtain ⟨a, ε, hl⟩ := hL
  obtain ⟨Y, hY⟩ := (hm.comp a ε r hl E PE hPE.2).1
  obtain ⟨θ, hθ, hθs, hθi⟩ := id hY
  choose h η hh hhn hhd hη hho using fun j => mulChar hm ho hB ⟨a, ε, hl⟩ (hPE.2 j) hd hd1 (hθ j) hdo
  let S : RamanujanSelberg.RealIsobaricSum E := ⟨PE.r, h, fun _ => 0⟩
  have hS : IsSum S := ⟨fun _ => rfl, hh⟩
  obtain ⟨X, hX⟩ := (hm.comp a ε r hl E S hh).1
  obtain ⟨θ', hθ', hθs', hθi'⟩ := id hX
  refine ⟨S, X, hS, hX, ?_, fun u hu μ hμ => ?_⟩
  · have hd' : EqAtAlmostAllPlaces (isobaricSumDatum P) D := ae_eq_of_hasDatum hm.llc.2.1 (hasDatum_of_ae_eq (((ho.2.1 a ε r hl ℚ K').1 η' φ₀ hi).2.2.2 _
      (formDat hm ho ⟨a, ε, hl⟩ hg hη').2) (by
        filter_upwards [(h1 g P hg hPs).1 hP] with v hv m hm' using (hv m hm').symm)) hD
    have e1 : EqAtAlmostAllPlaces (res E (isobaricSumDatum P)) (res E D) := ae_eq_of_hasDatum hm.llc.2.1
      (((ho.2.1 a ε r hl ℚ E).2.1 φ₀ φ₁ hr).2.2.2 _ (hasDatum_of_ae_eq hD (by
        filter_upwards [hd'] with v hv m hm' using (hv m hm').symm)))
      (((ho.2.1 a ε r hl ℚ E).2.1 φ₀ φ₁ hr).2.2.2 _ hD)
    filter_upwards [hPd, e1, hinv, eventually_all.2 hhd] with v v1 v2 v3 v4 m hm'
    rw [Pi.mul_apply, Pi.mul_apply, isobaricDatum_apply_of_unitary (show S.Unitary from fun _ => rfl), ← v2 m hm', ← v1 m hm', isobaricDatum_apply_of_unitary hPE.1,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h5 := v3 m hm'
    simp only [Pi.mul_apply, Pi.one_apply] at h5
    show cuspFormDatum (h j) v m * _ = _
    rw [v4 j m hm', Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_comm (cuspFormDatum χd v m), h5, mul_one]
  · obtain ⟨Φ, hΦ⟩ := phi hm.llc.2.1 (lf u)
    rw [← h51 (u.under (𝓞 ℚ)) g P PE η' φ₀ φ₁ Y htow hu hη' hP hPE hPd hi hr hY u rfl _ (openMul hμ (chrOpen (c.fin u)))]
    refine mult_eq_of_twisted_trace_eq hΦ _ _ _ _ hμ (openMul hμ (chrOpen (c.fin u))) fun w => ?_
    rw [sumTr (hθs u) w, sumTr (hθs' u) w, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [formTr hm hB ho ⟨a, ε, hl⟩ (hh j) (hθ' j) (hho j) u w, family_tr_eq_chr_mul_of_ten hĉ1 (hη j) u w, hĉ]
    simp [hPE.1 j, S]
    ring

end ArtinGaloisProofs.e_e53

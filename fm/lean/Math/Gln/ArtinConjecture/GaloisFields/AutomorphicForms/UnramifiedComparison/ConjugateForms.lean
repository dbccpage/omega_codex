import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.CuspFormCombinations
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.UnramifiedWeilDeligne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.GaloisActionOnPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnramifiedTensorGaloisPlaces
open ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open ArtinGalois.Aut (Sph)
open LocalCorrespondence (lf)

theorem isobaricDatum_single_apply {F : Type} [Field F] [NumberField F] (g : RamanujanSelberg.Form F) (v : RamanujanSelberg.Pl F) (m : ℕ) :
    isobaricSumDatum (single g) v m = cuspFormDatum g v m := by
  rw [isobaricDatum_apply_eq_sum_of_unitary (S := single g) fun _ => rfl]
  exact Fin.sum_univ_one fun _ : Fin 1 => cuspFormDatum g v m

theorem spherical_and_ae_res_of_exactBaseChange_single {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hd : ArtinGalois.Pair.WeakTransferIffDataEq) {f : RamanujanSelberg.Form F} {g : RamanujanSelberg.Form K} (hf : Sph f.φ) (h : ExB f (single g)) :
    Sph g.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (res K (cuspFormDatum f)) := by
  have hS := (hd F K).2.2.2 f _ h.1
  refine ⟨hS.2 ⟨0, Nat.one_pos⟩, ?_⟩
  exact (((hd F K).2.1 f _ hf hS).1 h.1).mono fun v hv m hm => (isobaricDatum_single_apply g v m).symm.trans (hv m hm)

section galois
variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem isPowerSumDatum_comp_ratGaloisPlace (γ : M ≃ₐ[ℚ] M) {a : Dat M} {n : ℕ} (h : IsPowerSumDatum a n) : IsPowerSumDatum (fun w m => a (gpl γ w) m) n := eventually_cofinite_ratGaloisPlace γ h

omit [IsGalois ℚ M] in
theorem iso_form {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hs : Function.Surjective (algebraMap F K)) (h1 : ArtinGalois.LocalGlobalCompatibilityInputs.One) (hd : ArtinGalois.Pair.WeakTransferIffDataEq) (u : RamanujanSelberg.Pl K → RamanujanSelberg.Pl F)
    (hu : ∀ w (a : 𝓞 F) (b : 𝓞 K), (b : K) = algebraMap F K a → (a ∈ (u w).asIdeal ↔ b ∈ w.asIdeal))
    (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : ∃ g : RamanujanSelberg.Form K, Sph g.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum g) fun w m => cuspFormDatum f (u w) m := by
  have hr : Module.finrank F K = 1 :=
    (((AlgEquiv.ofBijective (Algebra.ofId F K) ⟨(algebraMap F K).injective, hs⟩).toLinearEquiv.finrank_eq).symm.trans
      (Module.finrank_self F))
  obtain ⟨g, hg⟩ := h1 F K hr f hf
  obtain ⟨hg1, hg2⟩ := spherical_and_ae_res_of_exactBaseChange_single hd hf hg
  refine ⟨g, hg1, hg2.mono fun w hw m hm => (hw m hm).trans ?_⟩
  have he : w.under (𝓞 F) = u w :=
    HeightOneSpectrum.ext (Ideal.ext fun a => (hu w a (algebraMap (𝓞 F) (𝓞 K) a) rfl).symm)
  have h := ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) (w.under (𝓞 F))
  rw [hr] at h
  have h' : w.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F w ≤ 1 :=
    (Finset.single_le_sum (f := fun x : RamanujanSelberg.Pl K => x.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F x)
      (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset _).2 (show w ∈ {x : RamanujanSelberg.Pl K | x.under (𝓞 F) = w.under (𝓞 F)} from rfl))).trans h.le
  have h2 : 0 < w.asIdeal.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos _ _
  have hfd : ArtinGaloisProofs.e_adj.fd F w = 1 := le_antisymm ((Nat.le_mul_of_pos_left _ h2).trans h') (ArtinGaloisProofs.e_adj.fd_pos w)
  show cuspFormDatum f (w.under (𝓞 F)) (ArtinGaloisProofs.e_adj.fd F w * m) = _
  rw [he, hfd, one_mul]

theorem conj_form (h1 : ArtinGalois.LocalGlobalCompatibilityInputs.One) (hd : ArtinGalois.Pair.WeakTransferIffDataEq) (γ : M ≃ₐ[ℚ] M) (f : RamanujanSelberg.Form M) (hf : Sph f.φ) :
    ∃ g : RamanujanSelberg.Form M, Sph g.φ ∧ g.n = f.n ∧ EqAtAlmostAllPlaces (cuspFormDatum g) fun w m => cuspFormDatum f (gpl γ w) m := by
  obtain ⟨g, hg, e⟩ := @iso_form M M _ _ _ _ (((γ⁻¹ : M ≃ₐ[ℚ] M) : M →+* M).toAlgebra) (γ⁻¹).surjective h1 hd (gpl γ)
    (fun w a b hb => by
      show a ∈ γ • w.asIdeal ↔ _
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, show γ⁻¹ • a = b from RingOfIntegers.ext hb.symm]) f hf
  exact ⟨g, hg, rk_unique (rk_ae e (rk_form g hg)) (isPowerSumDatum_comp_ratGaloisPlace γ (rk_form f hf)), e⟩

variable {K : Type} [Field K] [NumberField K] [Algebra K M]

theorem norm_form (hn : ArtinGalois.LocalGlobalCompatibilityInputs.NormChar) (hd : ArtinGalois.Pair.WeakTransferIffDataEq) (χ : RamanujanSelberg.Form K) (h1 : χ.n = 1) (hs : Sph χ.φ) :
    ∃ g : RamanujanSelberg.Form M, g.n = 1 ∧ Sph g.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (res M (cuspFormDatum χ)) := by
  obtain ⟨g, hg⟩ := hn K M χ h1 hs
  obtain ⟨hg1, hg2⟩ := spherical_and_ae_res_of_exactBaseChange_single hd hs hg
  refine ⟨g, rk_unique (rk_ae hg2 (rk_form g hg1)) ?_, hg1, hg2⟩
  refine (ArtinGaloisProofs.WeakTransferDataEquality.under_ae (rk_form χ hs)).mono fun w ⟨R, hR, hR0, e⟩ => ?_
  refine ⟨R.map (· ^ w.asIdeal.inertiaDeg (𝓞 K)), by rw [Multiset.card_map, hR, h1], fun h => ?_, fun m hm => ?_⟩
  · obtain ⟨y, hy, ey⟩ := Multiset.mem_map.1 h
    exact hR0 (eq_zero_of_pow_eq_zero ey ▸ hy)
  · simp only [res]
    rw [e _ (Nat.mul_pos (Ideal.inertiaDeg_pos _ _) hm)]
    simp [ps, Multiset.map_map, pow_mul]

theorem fix_card : (Finset.univ.filter fun γ : M ≃ₐ[ℚ] M => ∀ a : K, γ (algebraMap K M a) = algebraMap K M a).card =
    Module.finrank K M := by
  haveI : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine (Finset.card_bij (fun (σ : M ≃ₐ[K] M) _ => σ.restrictScalars ℚ) (fun σ _ => by simp) (fun a _ b _ h =>
    AlgEquiv.ext fun x => by simpa using DFunLike.congr_fun h x) fun γ hγ => ?_).symm
  exact ⟨AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) (by simpa using hγ), Finset.mem_univ _, AlgEquiv.ext fun _ => rfl⟩

end galois

structure CorrespondenceInputs (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) : Prop where
  main : Main
  base : ArtinGalois.BaseChangeIntermediate.Base
  ops : Ops
  isl : LocalCorrespondence.IsLocalLanglandsData a ε r

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : CorrespondenceInputs a ε r)
variable {F : Type} [Field F] [NumberField F]
include H

theorem fam (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : ∃ φ, OfForm r f φ := by
  obtain ⟨φ, hφ⟩ := (H.main.comp a ε r H.isl F (single f) fun _ => hf).1
  exact ⟨φ, ((H.ops.1 a ε r H.isl F F).2.2.2.2.2 f φ).1 hφ⟩

theorem fam_tr (f : RamanujanSelberg.Form F) (hf : Sph f.φ) {φ ψ : Fam F} (h : OfForm r f φ) (h' : OfForm r f ψ) (v : RamanujanSelberg.Pl F) :
    (φ.fin v).tr = (ψ.fin v).tr := by
  have e := (H.ops.1 a ε r H.isl F F).2.2.2.2.2 f
  obtain ⟨-, hn, hi⟩ := ((H.main.comp a ε r H.isl F (single f) fun _ => hf).2 φ ((e φ).2 h)).2.2.2 ψ ((e ψ).2 h')
  obtain ⟨n, fin, re, co, dR, dC, unr⟩ := φ
  obtain ⟨n', fin', re', co', dR', dC', unr'⟩ := ψ
  dsimp only at hn hi
  subst hn
  exact (tr_iso (hi v)).symm

theorem form_n {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) : φ.n = f.n := h.1.symm

theorem fam_unr {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) (v : RamanujanSelberg.Pl F) :
    (φ.fin v).Unr ↔ ArtinGalois.Aut.Unr v f.φ := (H.base.nearPar a ε r H.isl F f φ h).2.2.1 v

theorem unr_near {f g : RamanujanSelberg.Form F} (hf : Sph f.φ) (hg : Sph g.φ) (hn : Near f g) (v : RamanujanSelberg.Pl F) :
    ArtinGalois.Aut.Unr v f.φ ↔ ArtinGalois.Aut.Unr v g.φ := by
  obtain ⟨φ, hφ⟩ := fam H f hf
  have hφ' := (H.base.nearPar a ε r H.isl F f φ hφ).1 g hg hn
  rw [← fam_unr H hφ, ← fam_unr H hφ']

theorem unr_ev (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : ∀ᶠ v in cofinite, ArtinGalois.Aut.Unr v f.φ := by
  obtain ⟨φ, hφ⟩ := fam H f hf
  exact φ.unr.mono fun v hv => (fam_unr H hφ v).1 hv

theorem twist_unr {f χ g : RamanujanSelberg.Form F} (hf : Sph f.φ) (hχ : Sph χ.φ) (h1 : χ.n = 1) (hg : Sph g.φ)
    (h : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ)) {v : RamanujanSelberg.Pl F} (hv : ArtinGalois.Aut.Unr v f.φ) :
    ArtinGalois.Aut.Unr v g.φ ↔ ArtinGalois.Aut.Unr v χ.φ := by
  obtain ⟨φ, hφ⟩ := fam H f hf
  obtain ⟨c, hc⟩ := fam H χ hχ
  obtain ⟨η, hη⟩ := ((H.ops.1 a ε r H.isl F F).1 φ c).1
  have hgη := (H.main.compTw a ε r H.isl F f g φ η hφ hg).2 χ c h1 hc hη h
  rw [← fam_unr H hgη, ← fam_unr H hc]
  have hcn : c.n = 1 := (form_n H hc).trans h1
  have ht := hη.1 v
  obtain ⟨n', fin', re', co', dR', dC', unr'⟩ := c
  dsimp only at hcn
  subst hcn
  exact tensor_unramified_iff_character_unramified (form_n H hφ ▸ f.pos) ht ((fam_unr H hφ v).2 hv)

theorem twist_swap {f χ g : RamanujanSelberg.Form F} (hf : Sph f.φ) (hχ : Sph χ.φ) (h1 : χ.n = 1) (hg : Sph g.φ)
    (h : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ)) {v : RamanujanSelberg.Pl F} (hv : ArtinGalois.Aut.Unr v χ.φ) :
    ArtinGalois.Aut.Unr v g.φ ↔ ArtinGalois.Aut.Unr v f.φ := by
  obtain ⟨φ, hφ⟩ := fam H f hf
  obtain ⟨c, hc⟩ := fam H χ hχ
  obtain ⟨η, hη⟩ := ((H.ops.1 a ε r H.isl F F).1 φ c).1
  have hgη := (H.main.compTw a ε r H.isl F f g φ η hφ hg).2 χ c h1 hc hη h
  rw [← fam_unr H hgη, ← fam_unr H hφ]
  have hcn : c.n = 1 := (form_n H hc).trans h1
  have ht := hη.1 v
  have hcv := (fam_unr H hc v).2 hv
  obtain ⟨n', fin', re', co', dR', dC', unr'⟩ := c
  dsimp only at hcn
  subst hcn
  exact tensor_unramified_iff_of_character_unramified (form_n H hφ ▸ f.pos) ht hcv

omit H in
def trAt (r : LocalCorrespondence.Rec) (f : RamanujanSelberg.Form F) (v : RamanujanSelberg.Pl F) (w : (lf v).W) : ℂ :=
  if h : ∃ φ, OfForm r f φ then (h.choose.fin v).tr w else 0

theorem trAt_eq {f : RamanujanSelberg.Form F} (hf : Sph f.φ) {φ : Fam F} (h : OfForm r f φ) (v : RamanujanSelberg.Pl F) (w : (lf v).W) :
    trAt r f v w = (φ.fin v).tr w := by
  have hx : ∃ φ, OfForm r f φ := ⟨φ, h⟩
  rw [trAt, dif_pos hx, fam_tr H f hf hx.choose_spec h v]

theorem trAt_near {f g : RamanujanSelberg.Form F} (hf : Sph f.φ) (hg : Sph g.φ) (hn : Near f g) (v : RamanujanSelberg.Pl F) (w : (lf v).W) :
    trAt r f v w = trAt r g v w := by
  obtain ⟨φ, hφ⟩ := fam H f hf
  rw [trAt_eq H hf hφ, trAt_eq H hg ((H.base.nearPar a ε r H.isl F f φ hφ).1 g hg hn)]

theorem trAt_sat {f : RamanujanSelberg.Form F} (hf : Sph f.φ) {v : RamanujanSelberg.Pl F} {b : Multiset ℂ} (hb : RamanujanSelberg.Sat v f.φ b) {Φ : (lf v).W}
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) (m : ℕ) : trAt r f v (Φ ^ m) = cuspFormDatum f v m := by
  obtain ⟨φ, hφ⟩ := fam H f hf
  obtain ⟨hu, hr⟩ := (H.base.nearPar a ε r H.isl F f φ hφ).2.1 v b hb
  obtain ⟨R, -, -, hRt, -, hRr⟩ := eigs hu.2 hΦ
  rw [trAt_eq H hf hφ, cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f hb, ← hr Φ hΦ, hRr]
  exact hRt m

end ArtinGaloisProofs.UnramifiedTensorGaloisPlaces

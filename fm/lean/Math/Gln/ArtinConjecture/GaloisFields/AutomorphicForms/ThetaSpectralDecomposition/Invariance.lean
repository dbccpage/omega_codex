import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.DoubleCosetFinite
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open NumberField IsDedekindDomain

variable {k : Type} [Field k] [NumberField k]

omit [NumberField k] in
theorem inf_big (w : InfinitePlace k) (M : ℝ) : ∃ x : k, M < ‖algebraMap k w.Completion x‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt M
  refine ⟨(m : k), ?_⟩
  have hi := InfinitePlace.Completion.isometry_extensionEmbedding w
  rw [← hi.norm_map_of_map_zero (map_zero _), map_natCast, map_natCast, Complex.norm_natCast]
  exact hm

theorem fin_big (v : HeightOneSpectrum (𝓞 k)) (M : ℝ) : ∃ x : k, M < ‖algebraMap k (v.adicCompletion k) x‖ := by
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  set a := algebraMap k (v.adicCompletion k) (π : k)
  have hr1 : ‖a‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := k) v π).2 hπ
  have hr0 : 0 < ‖a‖ := norm_pos_iff.2 ((map_ne_zero _).2 (by exact_mod_cast hπ0))
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt M ((one_lt_inv₀ hr0).2 hr1)
  refine ⟨((π : k))⁻¹ ^ j, ?_⟩
  rw [map_pow, map_inv₀, norm_pow, norm_inv]
  exact hj

theorem comp_zero {E : Type} [NormedField E] (f : RamanujanSelberg.Ad k → E) (hf : Continuous f) (e : k → E)
    (hmul : ∀ l y, f (algebraMap k (RamanujanSelberg.Ad k) l * y) = e l * f y) (he : ∀ M : ℝ, ∃ l, M < ‖e l‖)
    (H : Set (RamanujanSelberg.Ad k)) (hH : IsCompact H) (hs : ∀ (l : k), ∀ y ∈ H, algebraMap k (RamanujanSelberg.Ad k) l * y ∈ H)
    (y : RamanujanSelberg.Ad k) (hy : y ∈ H) : f y = 0 := by
  obtain ⟨B, hB⟩ := hH.exists_bound_of_continuousOn hf.continuousOn
  by_contra h0
  have hp : 0 < ‖f y‖ := norm_pos_iff.2 h0
  obtain ⟨l, hl⟩ := he (B / ‖f y‖)
  have h1 := hB _ (hs l y hy)
  rw [hmul, norm_mul] at h1
  rw [div_lt_iff₀ hp] at hl
  linarith

theorem eq_zero_of_isCompact_of_scalar_stable (H : Set (RamanujanSelberg.Ad k)) (hH : IsCompact H)
    (hs : ∀ (l : k), ∀ y ∈ H, algebraMap k (RamanujanSelberg.Ad k) l * y ∈ H) (y : RamanujanSelberg.Ad k) (hy : y ∈ H) : y = 0 := by
  refine Prod.ext ?_ ?_
  · funext w
    exact comp_zero (fun a : RamanujanSelberg.Ad k => a.1 w) ((continuous_apply w).comp continuous_fst)
      (algebraMap k w.Completion) (fun l y => rfl) (inf_big w) H hH hs y hy
  · apply RestrictedProduct.ext
    intro v
    exact comp_zero (fun a : RamanujanSelberg.Ad k => a.2 v) ((RestrictedProduct.continuous_eval v).comp continuous_snd)
      (algebraMap k (v.adicCompletion k)) (fun l y => rfl) (fin_big v) H hH hs y hy

theorem cc [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (a : RamanujanSelberg.Ad k) : c (c a) = a := by
  set d : RamanujanSelberg.Ad k → RamanujanSelberg.Ad k := fun a => c (c a) - a with hd_def
  have hd : Continuous d := ((hc.1.comp hc.1).sub continuous_id)
  have hk : ∀ l : k, c (c (algebraMap k (RamanujanSelberg.Ad k) l)) = algebraMap k (RamanujanSelberg.Ad k) l := by
    intro l
    rw [hc.2, hc.2, IsCMField.complexConj_apply_apply]
  have hadd : ∀ a b, d (a + b) = d a + d b := by
    intro a b
    simp only [hd_def, map_add]
    abel
  have hdk : ∀ l, d (algebraMap k (RamanujanSelberg.Ad k) l) = 0 := by
    intro l
    simp only [hd_def, hk, sub_self]
  have hlin : ∀ l a, d (algebraMap k (RamanujanSelberg.Ad k) l * a) = algebraMap k (RamanujanSelberg.Ad k) l * d a := by
    intro l a
    simp only [hd_def, map_mul, hk]
    ring
  obtain ⟨C, hC, hDC⟩ := GT.San.D0_compact (K := k)
  have hrange : ∀ a, d a ∈ d '' C := by
    intro a
    obtain ⟨l, hl⟩ := GT.San.exists_rep a
    refine ⟨_, hDC hl, ?_⟩
    rw [hadd, hdk, zero_add]
  have hH : IsCompact (d '' C) := hC.image hd
  have hs : ∀ (l : k), ∀ y ∈ d '' C, algebraMap k (RamanujanSelberg.Ad k) l * y ∈ d '' C := by
    rintro l _ ⟨x, -, rfl⟩
    rw [← hlin]
    exact hrange _
  have h0 := eq_zero_of_isCompact_of_scalar_stable (d '' C) hH hs (d a) (hrange a)
  exact sub_eq_zero.1 h0

theorem inv : ArtinGaloisProofs.ThetaSpectralExpansion.Inv := by
  intro k _ _ g N x
  ext i j
  simp only [ArtinGalois.SliceCentralCharacter.GlobalChoices.bar, Matrix.GeneralLinearGroup.map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  exact cc g.c g.hc _

theorem reduced (hA : ArtinGaloisProofs.ThetaSpectralExpansion.ThetaHeckeWordExpansion) (hD : ArtinGaloisProofs.ThetaSpectralExpansion.TranslatedThetaFiniteDecomposition) : ArtinGalois.BaseChangeLemmaOfInputs.GSpecN :=
  ArtinGaloisProofs.ThetaSpectralExpansion.assembleFin inv hA hkFin hD

end ArtinGaloisProofs.ThetaSpectralExpansion

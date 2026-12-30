import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.TermwiseHeckeAction
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open NumberField IsDedekindDomain

variable {k : Type} [Field k] [NumberField k]

omit [NumberField k] in
theorem compl_preconn (w : InfinitePlace k) : IsPreconnected (Set.univ : Set w.Completion) := by
  by_cases hw : w.IsReal
  · let e := (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).toHomeomorph.symm
    have := (isPreconnected_univ (α := ℝ)).image e e.continuous.continuousOn
    rwa [Set.image_univ_of_surjective e.surjective] at this
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
    let e := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc).toHomeomorph.symm
    have := (isPreconnected_univ (α := ℂ)).image e e.continuous.continuousOn
    rwa [Set.image_univ_of_surjective e.surjective] at this

theorem inf_preconn : IsPreconnected (Set.univ : Set (InfiniteAdeleRing k)) := by
  have h := isPreconnected_univ_pi (s := fun w : InfinitePlace k => (Set.univ : Set w.Completion)) compl_preconn
  rw [Set.pi_univ] at h
  exact h

theorem fin_pt (T : Set (FiniteAdeleRing (𝓞 k) k)) (hT : IsPreconnected T) (h0 : (0 : FiniteAdeleRing (𝓞 k) k) ∈ T)
    (x : FiniteAdeleRing (𝓞 k) k) (hx : x ∈ T) : x = 0 := by
  apply RestrictedProduct.ext
  intro v
  by_contra hne
  have hp : 0 < ‖x v‖ := norm_pos_iff.2 hne
  let U : Set (FiniteAdeleRing (𝓞 k) k) := (fun y => y v) ⁻¹' Metric.ball 0 ‖x v‖
  have hU : IsClopen U := (IsUltrametricDist.isClopen_ball 0 ‖x v‖).preimage
    (RestrictedProduct.continuous_eval v)
  have h0U : (0 : FiniteAdeleRing (𝓞 k) k) ∈ U := by
    change (0 : v.adicCompletion k) ∈ Metric.ball 0 ‖x v‖
    rw [Metric.mem_ball, dist_self]
    exact hp
  have h2 : dist (x v) 0 < ‖x v‖ := hT.subset_isClopen hU ⟨0, h0, h0U⟩ hx
  rw [dist_zero_right] at h2
  exact lt_irrefl _ h2

theorem conj_fst_eq_zero [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) (f : RamanujanSelberg.Ad k) (hf : f.1 = 0) :
    (c f).1 = 0 := by
  let ι : InfiniteAdeleRing k → RamanujanSelberg.Ad k := fun x => (show RamanujanSelberg.Ad k from (x, 0))
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  have hmul : ∀ p q : RamanujanSelberg.Ad k, (p * q).1 = p.1 * q.1 ∧ (p * q).2 = p.2 * q.2 := fun p q => ⟨rfl, rfl⟩
  have hS : IsPreconnected (c '' Set.range ι) := by
    rw [← Set.image_univ]
    exact (inf_preconn.image ι hι.continuousOn).image c hc.1.continuousOn
  have h0 : (0 : RamanujanSelberg.Ad k) ∈ c '' Set.range ι := ⟨0, ⟨0, rfl⟩, map_zero c⟩
  have hsnd : ∀ a ∈ c '' Set.range ι, a.2 = 0 := fun a ha =>
    fin_pt (Prod.snd '' (c '' Set.range ι)) (hS.image _ continuous_snd.continuousOn) ⟨0, h0, rfl⟩ a.2 ⟨a, ha, rfl⟩
  have hJ : ∀ a ∈ c '' Set.range ι, a ∈ Set.range ι := fun a ha => ⟨a.1, Prod.ext rfl (hsnd a ha).symm⟩
  have hcc := cc c hc
  have hJ' : ∀ j ∈ Set.range ι, c j ∈ Set.range ι := fun j hj => hJ _ ⟨j, hj, rfl⟩
  have hunit : ∀ j ∈ Set.range ι, j * ι 1 = j := by
    rintro _ ⟨x, rfl⟩
    exact Prod.ext (mul_one x) (mul_zero _)
  have he : c (ι 1) = ι 1 := by
    have h1 : ι 1 * c (ι 1) = ι 1 := by
      calc ι 1 * c (ι 1) = c (c (ι 1)) * c (ι 1) := by rw [hcc]
        _ = c (c (ι 1) * ι 1) := (map_mul c _ _).symm
        _ = c (c (ι 1)) := by rw [hunit _ (hJ' _ ⟨1, rfl⟩)]
        _ = ι 1 := hcc _
    obtain ⟨α, hα⟩ := hJ' _ ⟨1, rfl⟩
    rw [← hα] at h1 ⊢
    exact (Prod.ext (one_mul α) (mul_zero _)).symm.trans h1
  have hfe : f * ι 1 = 0 := Prod.ext (by rw [(hmul _ _).1, hf, zero_mul]; rfl) (mul_zero _)
  have h3 : c f * ι 1 = 0 := by rw [← he, ← map_mul, hfe, map_zero]
  have h4 := congrArg Prod.fst h3
  rw [(hmul _ _).1] at h4
  have h5 : (c f).1 * 1 = 0 := h4
  simpa using h5

theorem thR : ArtinGaloisProofs.ThetaSpectralExpansion.ThR := by
  intro k _ _ g N u hu a b
  have hadd : ∀ p q : RamanujanSelberg.Ad k, (p + q).1 = p.1 + q.1 := fun p q => rfl
  have hsub : ∀ p q : RamanujanSelberg.Ad k, (p - q).1 = p.1 - q.1 := fun p q => rfl
  set f := u.val a b - (if a = b then 1 else 0) with hfdef
  have hf : f.1 = 0 := by
    rw [hfdef, hsub, hu a b]
    split_ifs
    · exact sub_self (1 : InfiniteAdeleRing k)
    · exact sub_self (0 : InfiniteAdeleRing k)
  have e : u.val a b = (if a = b then 1 else 0) + f := by rw [hfdef]; ring
  show (g.c (u.val a b)).1 = _
  rw [e, map_add, hadd, conj_fst_eq_zero g.c g.hc f hf, add_zero]
  split_ifs
  · rw [map_one]; rfl
  · rw [map_zero]; rfl

theorem reducedD (hC : ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThC) (hD : ArtinGaloisProofs.ThetaSpectralExpansion.TranslatedThetaFiniteDecomposition) : ArtinGalois.BaseChangeLemmaOfInputs.SpectralSideOfCentralCharacter := fun _ _ => reducedC thR hC hD

end ArtinGaloisProofs.ThetaSpectralExpansion

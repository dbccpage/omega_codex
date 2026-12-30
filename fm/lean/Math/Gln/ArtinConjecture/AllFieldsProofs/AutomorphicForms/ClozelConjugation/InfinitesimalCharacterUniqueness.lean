import Gln.ArtinConjecture.AllFieldsProofs.Statements.MainTheorem.Defs
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.CuspidalTwists
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ClozelRationality.Clozel
set_option autoImplicit false
open scoped NumberField Classical
open NumberField IsDedekindDomain Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
noncomputable section
namespace ArtinAllFieldsLemmas.ClozelConjugationNormTwist
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem abs_det_eq_idele_norm_det (e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e) (g : RamanujanSelberg.G K n) :
    AutomorphicRepresentation.adelicAbs (GeneralLinearGroup.det g).val = AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (e g)) := by
  have hR : ∀ w : AutomorphicRepresentationsGL.RP K, |((AutomorphicRepresentationsGL.adelicDet (e g)).1.1 w : ℝ)| = ‖(GeneralLinearGroup.det g).val.1 w.1‖ := fun w => by
    show |((GeneralLinearGroup.det ((e g).1.1 w) : ℝˣ) : ℝ)| = _
    rw [(he g).1 w, Matrix.GeneralLinearGroup.map_det, ← Real.norm_eq_abs]
    exact (AddMonoidHomClass.isometry_iff_norm _).1 (isometry_extensionEmbeddingOfIsReal w.2) _
  have hC : ∀ w : AutomorphicRepresentationsGL.CP K, ‖((AutomorphicRepresentationsGL.adelicDet (e g)).1.2 w : ℂ)‖ = ‖(GeneralLinearGroup.det g).val.1 w.1‖ := fun w => by
    show ‖((GeneralLinearGroup.det ((e g).1.2 w) : ℂˣ) : ℂ)‖ = _
    rw [(he g).2.1 w, Matrix.GeneralLinearGroup.map_det]
    exact (AddMonoidHomClass.isometry_iff_norm _).1 (isometry_extensionEmbedding w.1) _
  have hF : ∀ v, ‖AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.adelicDet (e g)).2.val‖ = ‖(GeneralLinearGroup.det g).val.2 v‖ := fun v => by
    show ‖AutomorphicRepresentationsGL.ev v (GeneralLinearGroup.det (e g).2).val‖ = _
    exact congrArg (fun x => ‖AutomorphicRepresentationsGL.ev v x‖) (((congrArg (fun x => (GeneralLinearGroup.det x).val) (he g).2.2)).trans
      (congrArg Units.val (Matrix.GeneralLinearGroup.map_det _ _)))
  simp only [AutomorphicRepresentation.adelicAbs, AutomorphicRepresentationsGL.abI, hR, hC, hF]
  congr 1
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K => IsReal w)]
  congr 1
  · refine Finset.prod_equiv (Equiv.refl _) ?_ ?_
    · exact fun w => iff_of_true (@Finset.mem_univ _ (_) _) (@Finset.mem_univ _ (_) _)
    · intro w _
      simp [mult, w.2]
      rfl
  · exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun w => (not_isReal_iff_isComplex).symm).symm _ _
      fun w => by simp [mult, w.2]; rfl

theorem twist_e (e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e) (s : ℂ) (ψ : RamanujanSelberg.GK K n → ℂ) :
    ArtinAllFieldsProofs.Top.twist s (fun g => ψ (e g)) = fun g => AutomorphicRepresentationsGL.mulFn (fun h => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet h) : ℂ) ^ s) ψ (e g) := by
  funext g
  show (AutomorphicRepresentation.adelicAbs (GeneralLinearGroup.det g).val : ℂ) ^ s * ψ (e g) = _
  rw [abs_det_eq_idele_norm_det e he]
  rfl

theorem mem_fin_twAbs (P : AutomorphicRepresentationsGL.Cusp K (Fin n)) (s : ℂ) {ψ : RamanujanSelberg.GK K n → ℂ} (hψ : ψ ∈ P.fin) :
    AutomorphicRepresentationsGL.mulFn (fun h => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet h) : ℂ) ^ s) ψ ∈ (P.twAbs s).fin := by
  refine ⟨by rw [AutomorphicRepresentationsGL.Cusp.twAbs_val]; exact ⟨ψ, hψ.1, rfl⟩, ?_⟩
  have fin : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k ψ) '' (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n : Set _))) := hψ.2
  show FiniteDimensional ℂ (Submodule.span ℂ _)
  have e : (fun k => SymplecticTransfer.rt k (AutomorphicRepresentationsGL.mulFn (fun h => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet h) : ℂ) ^ s) ψ)) '' (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n : Set _) =
      AutomorphicRepresentationsGL.mulFn (fun h => (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet h) : ℂ) ^ s) '' ((fun k => SymplecticTransfer.rt k ψ) '' (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n : Set _)) := by
    rw [Set.image_image]
    refine Set.image_congr fun k hk => funext fun g => ?_
    have k1 : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet k) = 1 := (AutomorphicRepresentationsGL.mem_normOneSubgroup).1 (AutomorphicRepresentationsGL.Loc.KA_le_G1 AutomorphicRepresentationsGL.heckeAbs hk)
    show (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (g * k)) : ℂ) ^ s * ψ (g * k) = (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet g) : ℂ) ^ s * ψ (g * k)
    rw [AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃, k1, mul_one]
  rw [e, ← Submodule.map_span]
  infer_instance

theorem inf_twist {K : DworkFamily.St.Fld} [NumberField K] (e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e) (P : AutomorphicRepresentationsGL.Cusp K (Fin n)) (s : ℝ)
    {ψ : RamanujanSelberg.GK K n → ℂ} (hψ : ψ ∈ P.fin) (τ : K →+* ℂ) :
    RamanujanSelberg.HasInfinitesimalCharacter τ (ArtinAllFieldsProofs.Top.twist (s : ℂ) (fun g => ψ (e g))) ((P.inf τ).map (· + (s : ℂ))) := by
  rw [twist_e e he, ← NormFunctor.InfinitesimalCharacterTwist.inf_tw]
  exact (RamanujanSelberg.infE RamanujanSelberg.isoB K n e _ τ _ he).2 (RamanujanSelberg.fin_inf K n _ _ (mem_fin_twAbs P s hψ) τ)

theorem infAt_uniq {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] {j : GL (Fin n) 𝕜 →* H} {φ : H → ℂ}
    {l l' : Multiset ℂ} (h : RamanujanSelberg.InfAt j φ l) (h' : RamanujanSelberg.InfAt j φ l') {g : H} (hg : φ g ≠ 0) : l = l' := by
  have e : ((l.map fun x => -x).map fun x => Polynomial.X - Polynomial.C x).prod =
      ((l'.map fun x => -x).map fun x => Polynomial.X - Polynomial.C x).prod := by
    refine Polynomial.funext fun u => ?_
    have := mul_right_cancel₀ hg ((h.2.2 u g).symm.trans (h'.2.2 u g))
    simpa [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def] using this
  have := congrArg Polynomial.roots e
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
  exact Multiset.map_injective neg_injective this

theorem inf_uniq {τ : K →+* ℂ} {φ : RamanujanSelberg.G K n → ℂ} {l l' : Multiset ℂ} (H : RamanujanSelberg.HasInfinitesimalCharacter τ φ l) (H' : RamanujanSelberg.HasInfinitesimalCharacter τ φ l')
    (h0 : φ ≠ 0) : l = l' := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  by_cases h : (InfinitePlace.mk τ).IsReal
  · exact infAt_uniq (H.1 (ringEquivRealOfIsReal h)) (H'.1 _) hg
  obtain ⟨E, cE, hE⟩ : ∃ E : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous E ∧
      ∀ x : K, E (algebraMap K _ x) = τ x := by
    have c := not_isReal_iff_isComplex.1 h
    have k : Continuous (ringEquivComplexOfIsComplex c) := (isometry_extensionEmbedding _).continuous
    have v (y : K) : ringEquivComplexOfIsComplex c (algebraMap K _ y) = (InfinitePlace.mk τ).embedding y :=
      extensionEmbedding_coe _ _
    generalize ringEquivComplexOfIsComplex c = E at k v
    obtain h | h := embedding_mk_eq τ <;> simp only [h] at v
    exacts [⟨E, k, v⟩, ⟨E.trans starRingAut, k.star, fun y => (congrArg star (v y)).trans (star_star _)⟩]
  exact infAt_uniq (H.2 E cE hE) (H'.2 E cE hE) hg

end ArtinAllFieldsLemmas.ClozelConjugationNormTwist

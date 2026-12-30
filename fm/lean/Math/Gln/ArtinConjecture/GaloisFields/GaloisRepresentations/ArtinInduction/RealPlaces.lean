import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.RealPlacesAbove
set_option autoImplicit false
open DworkFamily.St NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinInductionFamilies
def SgH : Multiset (SymmetricPowerDeduction.RI × ℝ) →+ ℂ := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom sg)
theorem SgH_apply (M : Multiset (SymmetricPowerDeduction.RI × ℝ)) : SgH M = RealParameterSignSum M := rfl
section
variable {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {A' : ArtinGalois.Par.Fam K} {θ : ArtinGalois.Par.Fam F}
theorem re_val (hρ : ArtinGalois.Aut.ArtinRep K ρ) (hA' : ArtinGalois.Par.OfArtin K ρ A') {c : AbsGaloisRat} {j : Qb →+* ℂ}
    (hj : ∀ z, j (c z) = star (j z)) {t : AbsGaloisRat} (htc : t⁻¹ * c * t ∈ Gal K) (hr : (InfinitePlace.mk (sig (K := K) j t)).IsReal) :
    A'.re _ hr = (ρ (t⁻¹ * c * t)).val.charpoly.roots.map fz ∧ RealParameterSignSum (A'.re _ hr) = (ρ (t⁻¹ * c * t)).val.trace := by
  have e : A'.re _ hr = (ρ (t⁻¹ * c * t)).val.charpoly.roots.map fz :=
    hA'.2.2.1 _ hr (t⁻¹ * c * t) (j.comp (t : Qb ≃ₐ[ℚ] Qb).toRingEquiv.toRingHom) htc (fun z => by
      show j (t ((t⁻¹ * c * t) z)) = star (j (t z))
      rw [show t ((t⁻¹ * c * t) z) = c (t z) by simp [AlgEquiv.mul_apply], hj]) rfl
  refine ⟨e, ?_⟩
  rw [e, Sg_charpoly_roots_eq_trace]
  have hsq : (t⁻¹ * c * t) * (t⁻¹ * c * t) = 1 := by
    have := c_sq hj
    calc (t⁻¹ * c * t) * (t⁻¹ * c * t) = t⁻¹ * (c * c) * t := by group
      _ = 1 := by rw [this]; group
  rw [← Units.val_mul, ← hρ.1 _ htc _ htc, hsq, rho_one hρ, Units.val_one]
theorem re_main (hρ : ArtinGalois.Aut.ArtinRep K ρ) (hA' : ArtinGalois.Par.OfArtin K ρ A') (hI : letI := ArtinGalois.Top.alg h; ArtinGalois.Par.Ind A' θ)
    {T : Finset AbsGaloisRat} (hT : Tr (Gal K) (Gal F) T) (w : InfinitePlace F) (hw : w.IsReal) (c : AbsGaloisRat) (j : Qb →+* ℂ)
    (hj : ∀ z, j (c z) = star (j z)) (hwj : w = InfinitePlace.mk (j.comp (algebraMap F Qb))) :
    (∀ x ∈ θ.re w hw, x = ap ∨ x = am) ∧
      RealParameterSignSum (θ.re w hw) = ∑ t ∈ T, if t⁻¹ * c * t ∈ Gal K then (ρ (t⁻¹ * c * t)).val.trace else 0 := by
  letI := ArtinGalois.Top.alg h
  rw [hI.2.1 w hw]
  constructor
  · intro x hx
    obtain ⟨⟨w', hw'⟩, _, hx⟩ := Multiset.mem_sum.1 hx
    split_ifs at hx with hr
    · obtain ⟨t, _, htc, e⟩ := real_above h hT hj w' hr (hw'.trans hwj)
      subst e
      rw [(re_val hρ hA' hj htc hr).1] at hx
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hx
      exact fz_eq_ap_or_am z
    · rw [hA'.2.2.2, weilInductionComplexReal_rep, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · left; rfl
      · right; rfl
  · rw [← SgH_apply, map_sum]
    simp only [SgH_apply]
    set G : InfinitePlace K → ℂ := fun w' => if hr : w'.IsReal then RealParameterSignSum (A'.re w' hr) else 0 with hGdef
    have hG : ∀ w' : {w' : InfinitePlace K // w'.comap (algebraMap F K) = w},
        RealParameterSignSum (if hr : w'.1.IsReal then A'.re w'.1 hr
          else AutomorphicRepresentationsGL.weilInductionComplexReal (A'.co w'.1 (InfinitePlace.not_isReal_iff_isComplex.1 hr))) = G w'.1 := by
      intro w'
      by_cases hr : w'.1.IsReal
      · rw [dif_pos hr, hGdef]; dsimp only; rw [dif_pos hr]
      · rw [dif_neg hr, hGdef]; dsimp only; rw [dif_neg hr, hA'.2.2.2, weilInductionComplexReal_rep, Sg_replicate_add_replicate, sub_self]
    rw [Finset.sum_congr rfl (fun w' _ => hG w')]
    rw [← Finset.sum_subtype (Finset.univ.filter fun w' : InfinitePlace K => w'.comap (algebraMap F K) = w) (by simp) G]
    rw [← Finset.sum_filter]
    have hval : ∀ t ∈ T.filter (fun t => t⁻¹ * c * t ∈ Gal K),
        ∃ hr : (InfinitePlace.mk (sig (K := K) j t)).IsReal, G (InfinitePlace.mk (sig (K := K) j t)) = (ρ (t⁻¹ * c * t)).val.trace := by
      intro t ht
      rw [Finset.mem_filter] at ht
      have hr : (InfinitePlace.mk (sig (K := K) j t)).IsReal := InfinitePlace.isReal_mk_iff.2 (sig_real hj ht.2)
      exact ⟨hr, by rw [hGdef]; dsimp only; rw [dif_pos hr]; exact (re_val hρ hA' hj ht.2 hr).2⟩
    symm
    refine Finset.sum_bij_ne_zero (fun t _ _ => InfinitePlace.mk (sig (K := K) j t)) ?_ ?_ ?_ ?_
    · intro t ht _
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, (mk_comap h (hT.1 t ht.1)).trans hwj.symm⟩
    · intro t₁ h₁ _ t₂ h₂ _ e
      rw [Finset.mem_filter] at h₁ h₂
      have e' : sig (K := K) j t₁ = sig (K := K) j t₂ := by
        rcases InfinitePlace.mk_eq_iff.1 e with e | e
        · exact e
        · rw [(ComplexEmbedding.isReal_iff).1 (sig_real hj h₁.2)] at e; exact e
      apply tr_uniq hT h₁.1 h₂.1
      refine mem_gal.2 fun y => ?_
      have : t₁ y = t₂ y := j.injective (congrArg (fun σ : K →+* ℂ => σ y) e')
      simp only [AlgEquiv.mul_apply, ← this]
      exact AlgEquiv.symm_apply_apply _ _
    · intro b hb hG0
      rw [Finset.mem_filter] at hb
      have hr : b.IsReal := by
        by_contra hr; apply hG0; rw [hGdef]; dsimp only; rw [dif_neg hr]
      obtain ⟨t, ht, htc, rfl⟩ := real_above h hT hj b hr (hb.2.trans hwj)
      have htm : t ∈ T.filter (fun t => t⁻¹ * c * t ∈ Gal K) := Finset.mem_filter.2 ⟨ht, htc⟩
      obtain ⟨_, hv⟩ := hval t htm
      exact ⟨t, htm, by rw [← hv]; exact hG0, rfl⟩
    · intro t ht _
      obtain ⟨_, hv⟩ := hval t ht
      exact hv.symm
end
end ArtinGaloisProofs.ArtinInductionFamilies

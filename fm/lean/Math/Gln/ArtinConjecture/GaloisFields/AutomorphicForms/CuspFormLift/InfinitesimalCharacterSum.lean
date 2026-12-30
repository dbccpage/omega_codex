import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.WeightZero
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.ComplexParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical
namespace ArtinGaloisProofs.ArchimedeanRealPart

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ}

theorem re_real (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hu : π.Unitary) (τ : k →+* ℂ)
    (hr : (InfinitePlace.mk τ).IsReal) : ((π.inf τ).sum).re = 0 := by
  obtain ⟨ω, hω⟩ := π.exists_cc
  obtain ⟨e, t, x, hx⟩ := AutomorphicRepresentationsGL.char_real _ (ω.re_cont ⟨_, hr⟩)
  have P := ω.parR_cusp LocalCoefficients.locInf ⟨_, hr⟩ e t x hx
  have I := CyclicBaseChange.A.UnitaryCuspFormDual.inf_cc hω τ
  have J : ω.cusp.inf τ = {(x : ℂ) + t * Complex.I} := by
    simp only [AutomorphicRepresentationsGL.Cusp.inf, dif_pos hr, P]
    simp [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.restrictRealParameterToComplex]
  rw [J] at I
  have hs : (π.inf τ).sum = x + t * Complex.I := (Multiset.singleton_inj.1 I).symm
  rw [hs]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  have n1 := AutomorphicTensorProduct.ComplexGammaQuotient.cc_norm π hu hω (((MonoidHom.inl _ _).comp ((MonoidHom.inl _ _).comp
    (MonoidHom.mulSingle (fun _ => ℝˣ) (⟨_, hr⟩ : AutomorphicRepresentationsGL.RP k)))) (Units.mk0 2 two_ne_zero))
  have n2 : ‖((ω.re ⟨_, hr⟩ (Units.mk0 2 two_ne_zero) : ℂˣ) : ℂ)‖ = 1 := n1
  rw [hx] at n2
  have e2 : AutomorphicRepresentationsGL.chR e.toNat ((x : ℂ) + t * Complex.I) ((Units.mk0 (2 : ℝ) two_ne_zero : ℝˣ) : ℝ) =
      (((2 : ℝ) : ℂ)) ^ ((x : ℂ) + t * Complex.I) := by
    simp [AutomorphicRepresentationsGL.chR]
  rw [e2, Complex.norm_cpow_eq_rpow_re_of_pos two_pos] at n2
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at n2
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) h).ne n2
  · exact (Real.one_lt_rpow (by norm_num) h).ne' n2

theorem infinitesimalCharacter_of_isComplex (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (v : InfinitePlace k) (hv : v.IsComplex) (τ : k →+* ℂ)
    (h : InfinitePlace.mk τ = v) :
    π.inf τ = if τ = v.embedding then AutomorphicRepresentationsGL.pz (π.parC ⟨v, hv⟩) else AutomorphicRepresentationsGL.antiholomorphicExponents (π.parC ⟨v, hv⟩) := by
  subst h
  have hr : ¬ (InfinitePlace.mk τ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hv
  simp only [AutomorphicRepresentationsGL.Cusp.inf, dif_neg hr]

theorem pair (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hu : π.Unitary) (w : AutomorphicRepresentationsGL.CP k) :
    ((AutomorphicRepresentationsGL.pz (π.parC w)).sum + (AutomorphicRepresentationsGL.antiholomorphicExponents (π.parC w)).sum).re = 0 := by
  rw [CyclicBaseChange.A.UnitaryCuspFormDual.holomorphicExponents_sum, CyclicBaseChange.A.UnitaryCuspFormDual.antiholomorphicExponents_sum]
  have r := CMBaseChange.ArchimedeanSeparation.re_sum LocalCoefficients.locInf π hu w
  have d : (((π.parC w).map fun x : ℤ × ℂ => x.2).sum).re = ((π.parC w).map fun x => x.2.re).sum := by
    rw [show (fun x : ℤ × ℂ => x.2.re) = Complex.reAddGroupHom ∘ (fun x : ℤ × ℂ => x.2) from rfl,
      ← Multiset.map_map, ← map_multiset_sum]
    rfl
  simp only [Complex.add_re, Complex.sub_re]
  linarith

theorem main (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hu : π.Unitary) : (∑ τ : k →+* ℂ, (π.inf τ).sum).re = 0 := by
  let g : (k →+* ℂ) → ℝ := fun τ => ((π.inf τ).sum).re
  have key : ∀ τ, g τ + g (ComplexEmbedding.conjugate τ) = 0 := fun τ => by
    by_cases hr : (InfinitePlace.mk τ).IsReal
    · have hc : ComplexEmbedding.conjugate τ = τ :=
        ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 hr)
      show ((π.inf τ).sum).re + ((π.inf (ComplexEmbedding.conjugate τ)).sum).re = 0
      rw [hc, re_real π hu τ hr, add_zero]
    · have hv : (InfinitePlace.mk τ).IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hr
      have hm := InfinitePlace.mk_conjugate_eq τ
      have hne : ComplexEmbedding.conjugate τ ≠ τ := fun h =>
        hr (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 h))
      have a1 := infinitesimalCharacter_of_isComplex π _ hv τ rfl
      have a2 := infinitesimalCharacter_of_isComplex π _ hv _ hm
      show ((π.inf τ).sum).re + ((π.inf (ComplexEmbedding.conjugate τ)).sum).re = 0
      by_cases he : τ = (InfinitePlace.mk τ).embedding
      · have he' : ¬ ComplexEmbedding.conjugate τ = (InfinitePlace.mk τ).embedding := fun h =>
          hne (h.trans he.symm)
        rw [a1, a2, if_pos he, if_neg he', ← Complex.add_re]
        exact pair π hu _
      · have he' : ComplexEmbedding.conjugate τ = (InfinitePlace.mk τ).embedding := by
          rcases InfinitePlace.embedding_mk_eq τ with h | h
          · exact absurd h.symm he
          · exact h.symm
        rw [a1, a2, if_neg he, if_pos he', ← Complex.add_re, add_comm]
        exact pair π hu _
  let c : Equiv.Perm (k →+* ℂ) := Function.Involutive.toPerm (ComplexEmbedding.conjugate (K := k))
    (fun τ => RingHom.ext fun x => by simp only [ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj])
  have hs : ∑ τ, g (c τ) = ∑ τ, g τ := Equiv.sum_comp c g
  have h0 : ∑ τ, (g τ + g (c τ)) = 0 := Finset.sum_eq_zero fun τ _ => by
    show g τ + g (ComplexEmbedding.conjugate τ) = 0
    exact key τ
  rw [Finset.sum_add_distrib, hs] at h0
  rw [Complex.re_sum]
  show ∑ τ, g τ = 0
  linarith

end ArtinGaloisProofs.ArchimedeanRealPart

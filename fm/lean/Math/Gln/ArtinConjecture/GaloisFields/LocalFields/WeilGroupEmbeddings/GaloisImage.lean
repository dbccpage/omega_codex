import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.Statement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.WeilFrobenius
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalDegreeSumOverPlaces
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine)
open DworkFamily.M.SpectralNormValuationRing
open ArtinGaloisProofs.F10_two (sp prime)

section
variable {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F}

theorem image_mem_inertia_of_deg_eq_zero {i : Qb →+* (LocalCorrespondence.lf v).Kb} (hi : RegularReciprocity.St.Over v i) {w : (LocalCorrespondence.lf v).W} (hw : LocalCorrespondence.LF.deg w = 0) {g : AbsGaloisRat}
    (hg : RegularReciprocity.St.IsWeilGroupImage i w g) : g ∈ Ine (prime i) := by
  intro z
  have hv := ArtinGaloisProofs.F10_two.prime_under i hi
  obtain ⟨m, hm, hz⟩ := ArtinGaloisProofs.F10_two.exists_pow (ArtinGaloisProofs.UnramifiedSplitting.prime_max hi) hv z
  set Q := (LocalCorrespondence.lf v).q ^ m with hQ
  have hq1 : 1 < (LocalCorrespondence.lf v).q := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hQ1 : 1 < Q := Nat.one_lt_pow hm.ne' hq1
  let f : Polynomial (LocalCorrespondence.lf v).Kb := Polynomial.X ^ Q - Polynomial.X
  have hf : f.Monic := (Polynomial.monic_X_pow Q).sub_of_left (by
    rw [Polynomial.degree_X_pow, Polynomial.degree_X]; exact_mod_cast hQ1)
  have he : f.eval (i z) = (f.roots.map fun ζ => i z - ζ).prod := by
    conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots_of_monic hf]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have hsmall : sp (f.eval (i z)) < 1 := by
    have h1 : sp (i ((z : Qb) ^ (LocalCorrespondence.lf v).q ^ m - (z : Qb))) < 1 := hz
    simpa [f, hQ] using h1
  rw [he] at hsmall
  have : ∃ ζ ∈ f.roots, sp (i z - ζ) < 1 := by
    by_contra hc
    push Not at hc
    revert hsmall hc
    generalize f.roots = M
    induction M using Multiset.induction with
    | empty => simp [sp, spectralNorm_one]
    | cons a M ih =>
      intro h1 h2
      rw [Multiset.map_cons, Multiset.prod_cons, sp, show spectralNorm _ _ (_ * _) = _ from extensionSpectralNorm_mul _ _] at h1
      refine ih ?_ (fun x hx => h2 x (Multiset.mem_cons_of_mem hx))
      have := h2 a (Multiset.mem_cons_self _ _)
      nlinarith [extensionSpectralNorm_nonneg (𝕂 := (LocalCorrespondence.lf v).K) (Multiset.map (fun ζ => i z - ζ) M).prod]
  obtain ⟨ζ, hζ, hn⟩ := this
  have hζ' : ζ ^ Q = ζ := by
    have := (Polynomial.mem_roots hf.ne_zero).1 hζ
    simpa [f, sub_eq_zero] using this
  obtain ⟨k, hk, hact⟩ := ArtinGaloisProofs.F10_two.act_mu w m hm
  rw [hw, Int.cast_zero, ZMod.natCast_eq_zero_iff] at hk
  obtain ⟨t, rfl⟩ := hk
  have hper : ∀ t : ℕ, ζ ^ (LocalCorrespondence.lf v).q ^ (m * t) = ζ := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [show m * (t + 1) = m + m * t by ring, pow_add, pow_mul, hζ', ih]
  have hfix : w.1.1 ζ = ζ := (hact ζ hζ').trans (hper t)
  show sp (i (g (z : Qb) - (z : Qb))) < 1
  rw [map_sub, hg,
    show w.1.1 (i z) - i z = w.1.1 (i z - ζ) - (i z - ζ) by
      rw [map_sub, hfix]; ring]
  refine (extensionSpectralNorm_sub_le_max _ _).trans_lt (max_lt ?_ hn)
  show spectralNorm _ _ (w.1.1 (i z - ζ)) < 1
  rw [← spectralNorm_eq_of_equiv w.1.1]
  exact hn

end

theorem deg_sum {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (v : RamanujanSelberg.Pl F) :
    {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}.Finite ∧
      ∀ e : ∀ w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w.1), (∀ w, (e w).Over) →
        ∑ᶠ w, (e w).deg = Module.finrank F K := by
  have hbot : v.asIdeal ≠ ⊥ := v.ne_bot
  haveI := v.isMaximal
  let E : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} ≃ v.asIdeal.primesOver (𝓞 K) :=
    { toFun := fun w => ⟨w.1.asIdeal, w.1.isPrime,
        ⟨(congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal w.2).symm⟩⟩
      invFun := fun q => ⟨⟨q.1, q.2.1, fun hq => hbot (by
        rw [q.2.2.over, hq, Ideal.under, Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K))])⟩, by
        ext1; exact q.2.2.over.symm⟩
      left_inv := fun w => rfl
      right_inv := fun q => rfl }
  haveI : Finite (v.asIdeal.primesOver (𝓞 K)) := (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).to_subtype
  haveI hfi : Finite {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := Finite.of_equiv _ E.symm
  refine ⟨Set.finite_coe_iff.1 hfi, fun e he => ?_⟩
  letI : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := Fintype.ofFinite _
  letI : Fintype (v.asIdeal.primesOver (𝓞 K)) := Fintype.ofFinite _
  have hdeg : ∀ w, (e w).deg = w.1.asIdeal.ramificationIdx (𝓞 F) * w.1.asIdeal.inertiaDeg (𝓞 F) := by
    rintro ⟨w, hw⟩
    have h := he ⟨w, hw⟩
    generalize e ⟨w, hw⟩ = d at h ⊢
    subst hw
    exact ((ArtinGalois.AbelianUnramifiedComparison.nDeg_holds RegularReciprocity.LocalGlobal₂.locSan.1 F K w).2 d h).1
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun w _ => hdeg w,
    ← Equiv.sum_comp E.symm (fun w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} =>
      w.1.asIdeal.ramificationIdx (𝓞 F) * w.1.asIdeal.inertiaDeg (𝓞 F)),
    IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 K)]
  rfl

end ArtinGaloisProofs.LocalDegreeSumOverPlaces

theorem ArtinGalois.Fam.LocalInductionOfCharacter.wGal_holds : ArtinGalois.Fam.LocalInductionOfCharacter.WGal := by
  unfold ArtinGalois.Fam.LocalInductionOfCharacter.WGal
  intro K _ v
  refine ⟨(RegularReciprocity.LocalGlobal₂.locSan.2 K v).2.1, fun i hi => ⟨fun w => ?_, ArtinGaloisProofs.F10_two.prime i,
    ⟨ArtinGaloisProofs.UnramifiedSplitting.prime_max hi, ArtinGaloisProofs.F10_two.prime_under i hi⟩,
    fun w g hw hg => ArtinGaloisProofs.LocalDegreeSumOverPlaces.image_mem_inertia_of_deg_eq_zero hi hw hg⟩⟩
  obtain ⟨g, hg, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi w
  exact ⟨g, hg⟩

theorem ArtinGalois.Fam.LocalInductionOfCharacter.lDeg_holds : ArtinGalois.Fam.LocalInductionOfCharacter.PlacesAboveLocalDegrees := by
  unfold ArtinGalois.Fam.LocalInductionOfCharacter.PlacesAboveLocalDegrees
  intro K L _ _ h
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro _ v
  exact ArtinGaloisProofs.LocalDegreeSumOverPlaces.deg_sum (F := K) (K := L) v

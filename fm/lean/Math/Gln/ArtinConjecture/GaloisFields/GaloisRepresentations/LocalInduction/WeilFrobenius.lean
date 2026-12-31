import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.UnramifiedSplitting
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.InducedRepresentation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.EmbeddingsAndInertia
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.EmbeddingRange
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnramifiedSplitting
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine IsFrob Rep qN)
open DworkFamily.M.SpectralNormValuationRing
open ArtinGaloisProofs.F10_two (sp prime)
open ArtinGalois.Fam

section
variable {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F}

theorem gal_img {i : Qb →+* (LocalCorrespondence.lf v).Kb} (hi : RegularReciprocity.St.Over v i) {w : (LocalCorrespondence.lf v).W} {g : AbsGaloisRat}
    (h : RegularReciprocity.St.IsWeilGroupImage i w g) : g ∈ Gal F := by
  rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  apply i.injective
  rw [h y]
  have e := hi ⟨y, hy⟩
  simp only at e
  rw [e]
  exact w.1.1.commutes _

theorem sub_pow_lt {a ζ : (LocalCorrespondence.lf v).Kb} (ha : sp a ≤ 1) (h : sp (a - ζ) < 1) : ∀ k : ℕ, sp (a ^ k - ζ ^ k) < 1
  | 0 => by simp [sp, spectralNorm_zero]
  | k + 1 => by
    have hz : sp ζ ≤ 1 := by
      rw [show ζ = a - (a - ζ) by ring]
      exact (extensionSpectralNorm_sub_le_max _ _).trans (max_le ha h.le)
    have hp : ∀ j : ℕ, sp (ζ ^ j) ≤ 1 := fun j => by
      induction j with
      | zero => simp [sp, spectralNorm_one]
      | succ j ih =>
        rw [pow_succ, sp, show spectralNorm _ _ (ζ ^ j * ζ) = _ from extensionSpectralNorm_mul _ _]
        exact mul_le_one₀ ih (extensionSpectralNorm_nonneg _) hz
    rw [show a ^ (k + 1) - ζ ^ (k + 1) = a * (a ^ k - ζ ^ k) + (a - ζ) * ζ ^ k by ring]
    refine (extensionSpectralNorm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [extensionSpectralNorm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right ha (extensionSpectralNorm_nonneg _) (sub_pow_lt ha h k)
    · rw [extensionSpectralNorm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (extensionSpectralNorm_nonneg _) h (hp k)

theorem prime_max {i : Qb →+* (LocalCorrespondence.lf v).Kb} (hi : RegularReciprocity.St.Over v i) : (prime i).IsMaximal := by
  haveI := ArtinGaloisProofs.F10_two.prime_isPrime i
  refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 F) (prime i) ?_
  show ((prime i).under (𝓞 F)).IsMaximal
  rw [ArtinGaloisProofs.F10_two.prime_under i hi]
  exact v.isMaximal

theorem img_frob {i : Qb →+* (LocalCorrespondence.lf v).Kb} (hi : RegularReciprocity.St.Over v i) {w : (LocalCorrespondence.lf v).W} (hw : LocalCorrespondence.LF.deg w = 1) {g : AbsGaloisRat}
    (hg : RegularReciprocity.St.IsWeilGroupImage i w g) : IsFrob F (prime i) g := by
  refine ⟨gal_img hi hg, fun z => ?_⟩
  have hv := ArtinGaloisProofs.F10_two.prime_under i hi
  have hq : qN F (prime i) = (LocalCorrespondence.lf v).q := by
    show Nat.card _ = Ideal.absNorm v.asIdeal
    rw [hv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [hq]
  obtain ⟨m, hm, hz⟩ := ArtinGaloisProofs.F10_two.exists_pow (prime_max hi) hv z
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
  rw [hw, Int.cast_one] at hk
  have hper : ∀ t r : ℕ, ζ ^ (LocalCorrespondence.lf v).q ^ (r + m * t) = ζ ^ (LocalCorrespondence.lf v).q ^ r := fun t r => by
    induction t with
    | zero => simp
    | succ t ih => rw [show r + m * (t + 1) = m + (r + m * t) by ring, pow_add, pow_mul, hζ', ih]
  have hmod : k % m = 1 % m := (ZMod.natCast_eq_natCast_iff' k 1 m).1 (by rw [hk, Nat.cast_one])
  have hfix : w.1.1 ζ = ζ ^ (LocalCorrespondence.lf v).q := by
    rw [hact ζ hζ', ← Nat.mod_add_div k m, hper, hmod]
    conv_rhs => rw [← pow_one (LocalCorrespondence.lf v).q, ← Nat.mod_add_div 1 m, hper]
  show sp (i (g (z : Qb) - (z : Qb) ^ (LocalCorrespondence.lf v).q)) < 1
  rw [map_sub, map_pow, hg,
    show w.1.1 (i z) - i z ^ (LocalCorrespondence.lf v).q = w.1.1 (i z - ζ) - (i z ^ (LocalCorrespondence.lf v).q - ζ ^ (LocalCorrespondence.lf v).q) by
      rw [map_sub, hfix]; ring]
  refine (extensionSpectralNorm_sub_le_max _ _).trans_lt (max_lt ?_ (sub_pow_lt (ArtinGaloisProofs.F10_two.sp_integer_le_one i z) hn _))
  show spectralNorm _ _ (w.1.1 (i z - ζ)) < 1
  rw [← spectralNorm_eq_of_equiv w.1.1]
  exact hn

theorem img_inv' {i : Qb →+* (LocalCorrespondence.lf v).Kb} {w : (LocalCorrespondence.lf v).W} {g : AbsGaloisRat} (h : RegularReciprocity.St.IsWeilGroupImage i w g) :
    RegularReciprocity.St.IsWeilGroupImage i w⁻¹ g⁻¹ := fun z => by
  apply w.1.1.injective
  show w.1.1 (i (g⁻¹ z)) = w.1.1 (w.1.1⁻¹ (i z))
  rw [← h (g⁻¹ z)]
  simp

end

theorem frobInv : ArtinGalois.Fam.InductionLocalCompatibility.FrobInv := by
  intro B D A η hη K _ hK v hp i hi Φ g hΦ hg P f hP hf
  have hle : Gal K ≤ Gal D.kF := fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx y (ArtinGaloisProofs.DescendedBaseChange.mid_le A hK hy)
  have hpP : (B.p : Zb) ∉ P := fun h => by
    have : (B.p : 𝓞 K) ∈ P.under (𝓞 K) := by simpa using h
    rw [hP.2] at this
    exact hp this
  have hw : LocalCorrespondence.LF.deg Φ⁻¹ = 1 := by
    have : LocalCorrespondence.LF.deg Φ⁻¹ = -LocalCorrespondence.LF.deg Φ := by simp [LocalCorrespondence.LF.deg]
    rw [this, hΦ]; rfl
  have hgf : IsFrob K (prime i) g⁻¹ := img_frob hi hw (img_inv' hg)
  obtain ⟨s, hs, hsP⟩ := ArtinGalois.Fam.LocalArtinImage.galTrans_holds K inferInstance (prime i) P (prime_max hi) hP.1
    ((ArtinGaloisProofs.F10_two.prime_under i hi).trans hP.2.symm)
  have hc : IsFrob K P (s * g⁻¹ * s⁻¹) := by
    have := EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj hs hgf
    rw [hsP] at this
    exact this
  haveI := hP.1
  have hu : (s * g⁻¹ * s⁻¹) * f⁻¹ ∈ Ine P ⊓ Gal D.kF := by
    refine ⟨fun x => ?_, hle (mul_mem hc.1 (inv_mem hf.1))⟩
    have h1 := hc.2 (f⁻¹ • x)
    have h2 := hf.2 (f⁻¹ • x)
    rw [smul_inv_smul] at h2
    have h3 := P.sub_mem h1 h2
    rw [sub_sub_sub_cancel_right] at h3
    rw [mul_smul]
    exact h3
  have hsk := hle hs
  have hgk : g ∈ Gal D.kF := by simpa using hle (inv_mem hgf.1)
  have h1 := ArtinGaloisProofs.DescendedBaseChange.ir_eq_one_of_mem_inertia A hη hpP hu
  rw [ArtinGaloisProofs.DescendedBaseChange.inducedRep_mul A hη (mul_mem (mul_mem hsk (inv_mem hgk)) (inv_mem hsk)) (hle (inv_mem hf.1))] at h1
  have h2 : ArtinGaloisProofs.DescendedBaseChange.ir A η f⁻¹ =
      ArtinGaloisProofs.DescendedBaseChange.ir A η s * ArtinGaloisProofs.DescendedBaseChange.ir A η g * ArtinGaloisProofs.DescendedBaseChange.ir A η s⁻¹ := by
    rw [← ArtinGaloisProofs.DescendedBaseChange.inducedRep_mul A hη hsk hgk, ← ArtinGaloisProofs.DescendedBaseChange.inducedRep_mul A hη (mul_mem hsk hgk) (inv_mem hsk),
      eq_inv_of_mul_eq_one_right h1]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← ArtinGaloisProofs.DescendedBaseChange.inducedRep_mul A hη (mul_mem (mul_mem hsk (inv_mem hgk)) (inv_mem hsk))
      (mul_mem (mul_mem hsk hgk) (inv_mem hsk)),
      show s * g⁻¹ * s⁻¹ * (s * g * s⁻¹) = 1 by group, ArtinGaloisProofs.DescendedBaseChange.inducedRep_one A hη]
  have h3 : ArtinGaloisProofs.DescendedBaseChange.ir A η s⁻¹ = (ArtinGaloisProofs.DescendedBaseChange.ir A η s)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← ArtinGaloisProofs.DescendedBaseChange.inducedRep_mul A hη hsk (inv_mem hsk), mul_inv_cancel,
      ArtinGaloisProofs.DescendedBaseChange.inducedRep_one A hη])
  show (ArtinGaloisProofs.DescendedBaseChange.ir A η f⁻¹).val.charpoly = (ArtinGaloisProofs.DescendedBaseChange.ir A η g).val.charpoly
  rw [h2, h3, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

end ArtinGaloisProofs.UnramifiedSplitting

theorem ArtinGalois.Fam.InductionLocalCompatibility.wkInd_holds : ArtinGalois.Fam.InductionLocalCompatibility.WeakInductionComparison := ArtinGaloisProofs.UnramifiedSplitting.wkInd
theorem ArtinGalois.Fam.InductionLocalCompatibility.unrSplit_holds : ArtinGalois.Fam.InductionLocalCompatibility.UnrSplit := ArtinGaloisProofs.UnramifiedSplitting.unrSplit
theorem ArtinGalois.Fam.InductionLocalCompatibility.frobInv_holds : ArtinGalois.Fam.InductionLocalCompatibility.FrobInv := ArtinGaloisProofs.UnramifiedSplitting.frobInv

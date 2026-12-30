import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n : ℕ}

lemma conj_mem {F L : Fld} (c : CM F L) {s g : G} (hs : s ∈ Gal F) (hs' : s ∉ Gal L) (hg : g ∈ Gal L) :
    s * g * s⁻¹ ∈ Gal L := by
  refine c.two _ (mul_mem hs (Gal_anti c.le hg)) _ (inv_mem hs) (fun h => hs' ?_) (fun h => hs' (inv_mem_iff.1 h))
  have := mul_mem h (inv_mem hg)
  rwa [mul_inv_cancel_right] at this

theorem cmp_iso {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {R₀ R : Rep n (Ol l)} (c : CM (kp K) K) (h : Cmp π ι R₀)
    (r₀ : IsRep (Gal K) R₀) (r : IsRep (Gal K) R) (i : Iso (Gal K) (gen R₀) (gen R)) : Cmp π ι R := by
  obtain ⟨X, hX⟩ := i
  have tr : ∀ g ∈ Gal K, (gen R g).val.trace = (gen R₀ g).val.trace := fun g hg => by
    rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul]
  obtain ⟨pol, loc⟩ := h
  refine ⟨fun s hs hs' g hg => ?_, fun P hP o => ?_⟩
  · rw [tr _ (conj_mem c hs hs' hg), tr _ (inv_mem hg)]; exact pol s hs hs' g hg
  obtain ⟨h1, h2⟩ := loc P hP o
  refine ⟨fun nl => ⟨fun sp => ?_, fun Xs ps => ?_⟩, fun il w sp => ?_⟩
  · obtain ⟨u, f⟩ := (h1 nl).1 sp
    refine ⟨fun g hg => gen_inj ?_, fun φ hφ => ?_⟩
    · have := hX g hg.2
      rw [show gen R₀ g = 1 from by simpa [gen] using congrArg (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))) (u g hg), mul_one, mul_inv_cancel] at this
      simpa [gen] using this
    · rw [hX _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
      exact f φ hφ
  · obtain ⟨χ, Y, e1, e2⟩ := (h1 nl).2 Xs ps
    refine ⟨χ, Y * X⁻¹, e1, fun g hg => ?_⟩
    rw [hX g hg.2, show Y * X⁻¹ * (X * gen R₀ g * X⁻¹) * (Y * X⁻¹)⁻¹ = Y * gen R₀ g * Y⁻¹ by group]
    exact e2 g hg
  · exact PolarisedDeformation.th3.box_iso ⟨inferInstance, hP, il⟩ (r₀.mono inf_le_right) (r.mono inf_le_right)
      ⟨X, fun g hg => hX g hg.2⟩ (h2 il w sp)

theorem cmp (hG : PolarisedDeformation.GaloisRepresentationAtSplitPlace) {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (h : IsAttachedIntegerExponent π ι e R)
    (P₁ : Ideal Zb) (rg : Rg π) (wl : WeightZeroOrSplitOverEll l π) (he : e = hf n) (sp : Spl K P₁) (sc : IsSupercuspidalAt₂ π P₁) (nl : (l : Zb) ∉ P₁)
    (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) : Cmp π ι R := by
  subst he
  obtain ⟨R₀, a₀, s₀, c₀⟩ := hG l n K ι π P₁ rg wl sp sc nl
  obtain ⟨r, -, f⟩ := isAttachedIntegerExponent_iff.1 h
  obtain ⟨r₀, -, f₀⟩ := isAttachedIntegerExponent_iff.1 a₀
  exact cmp_iso rg.fd.1 c₀ r₀ r
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev cheb n l K ι (gen R₀) (gen R) _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r₀) (AutomorphicRepresentationsGL.isRep_genericFibre r) s₀ ss f₀ f)

end PolarisedDeformation.ka

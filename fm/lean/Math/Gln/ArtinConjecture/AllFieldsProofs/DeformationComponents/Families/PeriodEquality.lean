import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.CrystallineWeight
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Line
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Passage
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Factor
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FamilyPeriods.TwistedFamily
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FamilyPeriods.PeriodBaseChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem deformationFamily_period_eq : ST.periodEquationsVanish (p := p) := by
  intro C 𝒦 _ h𝒦 I _ E ϖ hϖ B w ρ z hS δ hδ u i hi
  obtain ⟨hfd, hKC, hconj, hU⟩ := hϖ
  let := ArtinAllFieldsProofs.TwistedFamilyCongruence.familyRingPadicIntAlgebra B
  have hz : ∀ j, algebraMap (ArtinAllFields.EF.EveryFieldAutomorphy.IntegerSubring₂ E) B.R ϖ ∣ z u j - 1 := fun j => ArtinAllFieldsProofs.TwistedFamilyCongruence.dvd_of_piM (hS.hz u j)
  have hrp := ArtinAllFieldsProofs.TwistedFamilyCongruence.twistedDualFamily_padically_continuous hU (hS.lift u) (hS.hrep u) (hδ u i).1
    (ArtinAllFieldsProofs.TwistedFamilyCongruence.delta_dvd h𝒦 hU (hδ u i) (hz i))
  obtain ⟨T, hT, hTh⟩ := PeriodModule.perClM p B.R E (ArtinAllFieldsProofs.TwistedFamilyCongruence.oB B) (Fin C.N) 𝒦.fixingSubgroup (trTw (ρ u) (δ u i))
    (C.h 0 - C.h (Fin.last (2 * C.b))).toNat (fun _ => 0) (ArtinAllFieldsProofs.TwistedFamilyCongruence.coef B) hconj hrp
  refine ⟨T, fun b hb t ht => ?_, fun b₀ hord hdiag hT₀ => ?_⟩
  ·
    obtain ⟨w', hw', hdvd, hine, hcr⟩ := hb
    obtain ⟨A, _, _, y, j, E', _, π, r, -, -, -, -, -, hπ, -, -⟩ := deformationFamily_factor (p := p) E B b ℂ_[p]
      ((algebraMap (PadicAlgCl p) ℂ_[p]).comp b.f) (fun a => congrArg (fun q : PadicAlgCl p => (q : ℂ_[p])) (b.lin a)) (fun a => by
        rw [show ((algebraMap (PadicAlgCl p) ℂ_[p]).comp b.f) a - algebraMap ℂ_[p] ℂ_[p] (b.f a) = 0 from sub_self _]
        exact IsNilpotent.zero)
    have := IntermediateField.finiteDimensional_sup E E'
    let x : B.R →ₐ[ℤ_[p]] PadicHodge.OE (E ⊔ E') :=
      { toRingHom := b.f.codRestrict (PadicHodge.OE (E ⊔ E')) fun a =>
          ⟨(le_sup_right : E' ≤ E ⊔ E') (hπ a ▸ (π (y a)).2.1), b.le a⟩
        commutes' := fun n => Subtype.ext (b.lin _) }
    have hxo : x.comp (ArtinAllFieldsProofs.TwistedFamilyCongruence.oB B) = PadicHodge.inc le_sup_left := AlgHom.ext fun a => Subtype.ext (b.lin _)
    have hc : ∀ k, ‖b.f (z u k)‖ = 1 := fun k => by
      have hu : IsUnit (z u k) := by
        by_contra hn
        exact (IsLocalRing.maximalIdeal.isMaximal B.R).ne_top ((Ideal.eq_top_iff_one _).2 (by
          simpa using sub_mem ((IsLocalRing.mem_maximalIdeal _).2 hn) (piM_le_maximalIdeal ϖ B (hS.hz u k))))
      obtain ⟨v, hv⟩ := hu
      have h1 : b.f v * b.f (v⁻¹ : B.Rˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      have h2 := congrArg norm h1
      rw [norm_mul, norm_one, hv] at h2
      exact le_antisymm (b.le _) (by nlinarith [b.le (v⁻¹ : B.Rˣ), norm_nonneg (b.f (z u k))])
    obtain ⟨P, hP, hP0⟩ := atCrystallinePoint (p := p) C 𝒦 h𝒦 (E ⊔ E') (fun a ha γ => (le_sup_left : E ≤ E ⊔ E') (hconj a ha γ))
      w' hdvd hine (fun s => (ρ u s).map x) (fun k => b.f (z u k)) hc ((hS.lift u).pt b) (hcr u).1 (hcr u).2 i hi
      (x.toRingHom.toMonoidHom.comp (δ u i)) ⟨b.cont (hδ u i).1, (hδ u i).2.1 b, (hδ u i).2.2 b⟩
    have h0 : x t = 0 := (hT _ le_sup_left x inferInstance hxo).1
      ⟨P, by rw [ArtinAllFieldsProofs.TwistedFamilyCongruence.twistedDualFamily_baseChange]; exact ArtinAllFieldsProofs.TwistedFamilyCongruence.per_zero _ hP, hP0⟩ t ht
    exact congrArg Subtype.val h0
  ·
    intro S _ _ _ _ f hlin hnil hfT
    obtain ⟨A, _, _, y, j, E', _, π, r, hA, hj, hjy, -, hjn, hπ, hπ0, hr⟩ := deformationFamily_factor (p := p) E B b₀ S f hlin hnil
    have := IntermediateField.finiteDimensional_sup E E'
    have hy : ∀ a, j (y a) = f a := fun a => RingHom.congr_fun hjy a
    let yA : B.R →ₐ[ℤ_[p]] A :=
      { toRingHom := y, commutes' := fun n => hj <| (hy _).trans <| (hlin _).trans <| (hjn n).symm }
    let π' : A →ₐ[ℤ_[p]] PadicHodge.OE (E ⊔ E') := (PadicHodge.inc (le_sup_right : E' ≤ E ⊔ E')).comp π
    have hπ' : ∀ a, ((π' (y a)) : PadicAlgCl p) = b₀.f a := hπ
    have hxo : (π'.comp yA).comp (ArtinAllFieldsProofs.TwistedFamilyCongruence.oB B) = PadicHodge.inc le_sup_left :=
      AlgHom.ext fun a => Subtype.ext ((hπ' _).trans (b₀.lin _))
    have hyT : ∀ s ∈ T, yA s = 0 := fun s hs => hj ((hy s).trans ((hfT s hs).trans (map_zero j).symm))
    have hper := (hT _ le_sup_left (π'.comp yA) inferInstance hxo).2 fun s hs => by
      rw [AlgHom.comp_apply, hyT s hs, map_zero]
    have hV : (fun s => ((ρ u s).map (π'.comp yA : B.R →+* PadicHodge.OE (E ⊔ E'))).map (PadicHodge.OE (E ⊔ E')).val) =
        pt (ρ u) b₀ := funext fun s => Matrix.ext fun a c => hπ' _
    obtain ⟨Z, hZ, hZ0⟩ := hTh A yA _ le_sup_left π' hA inferInstance hxo
      (fun c h => hπ0 c (Subtype.ext (congrArg Subtype.val h :))) hyT hper (fun P P' hP hP' => by
        rw [ArtinAllFieldsProofs.TwistedFamilyCongruence.twistedDualFamily_baseChange] at hP hP'
        exact deformationFamily_line (p := p) C 𝒦 h𝒦 _ (fun a ha γ => (le_sup_left : E ≤ E ⊔ E') (hconj a ha γ)) _ (hV ▸ hord) i _
          (fun s => Subtype.ext <| (hπ' _).trans <| (hdiag s).trans (hπ' (ρ u s i i)).symm) _ P P'
          (ArtinAllFieldsProofs.TwistedFamilyCongruence.per_zero _ hP) (ArtinAllFieldsProofs.TwistedFamilyCongruence.per_zero _ hP'))
    have := tb_pass (p := p) C.B.odd 𝒦 A hA (PeriodModule.bcR (yA : B.R →+* A) (trTw (ρ u) (δ u i))) E
      (yA.comp (ArtinAllFieldsProofs.TwistedFamilyCongruence.oB B)) _ Z hZ S j (fun a => (hy _).trans (hlin _)) _ π' r hr hZ0
    convert this using 2 with s
    refine Matrix.ext fun a c => ?_
    simp [PeriodModule.bcR, trTw, ← hy]
    rfl

end ArtinAllFieldsProofs.CrystallinePath

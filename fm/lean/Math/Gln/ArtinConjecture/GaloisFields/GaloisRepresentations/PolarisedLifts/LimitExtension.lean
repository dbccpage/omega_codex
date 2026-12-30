import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.GermHypotheses
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.LimitLift
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Projectors.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.CharpolyPowers

set_option autoImplicit false

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton Filter IsLocalRing
open scoped Classical Pointwise

noncomputable section

namespace ArtinGaloisProofs.PolarizedExtensionReduction

theorem map_sq_cases {δ : Qb} (hδ : ∃ d : ℚ, δ ^ 2 = algebraMap ℚ Qb d) (g : G) : g δ = δ ∨ g δ = -δ := by
  obtain ⟨d, hd⟩ := hδ
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hd, AlgEquiv.commutes])

theorem chi_mul {δ : Qb} (hδ : ∃ d : ℚ, δ ^ 2 = algebraMap ℚ Qb d) (a b : G) :
    chi δ (a * b) = chi δ a * chi δ b := by
  by_cases h0 : δ = -δ
  · have hg : ∀ g : G, g δ = δ := fun g => (map_sq_cases hδ g).elim id fun h => h.trans h0.symm
    simp [chi, hg]
  · rcases map_sq_cases hδ a with ha | ha <;> rcases map_sq_cases hδ b with hb | hb <;>
      simp [chi, AlgEquiv.mul_apply, ha, hb, Ne.symm h0]

theorem ultralimitSign_mul_of_sq_rat {δ : Qb} (hδ : ∃ d : ℚ, δ ^ 2 = algebraMap ℚ Qb d) (a b : ℕ → G) :
    ultralimitQuadraticCharacter δ (a * b) = ultralimitQuadraticCharacter δ a * ultralimitQuadraticCharacter δ b := by
  obtain ⟨n, h1, h2, h3⟩ := ((ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi δ (a * b)).and
    ((ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi δ a).and (ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi δ b))).exists
  rw [h1, h2, h3]
  exact chi_mul hδ _ _

theorem mem_gal_iff_chi_eq_one {δ : Qb} {F : Fld} {g : G} : g ∈ Gal (kF δ F) ↔ g ∈ Gal F ∧ chi δ g = 1 := by
  rw [ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff]
  by_cases h : g δ = δ <;> simp [chi, h]

theorem mem_GU_kF_of_chiU_eq_one {δ : Qb} {F : Fld} {g : ℕ → G} (h : g ∈ EventuallyGaloisSequences F) (h1 : ultralimitQuadraticCharacter δ g = 1) : g ∈ EventuallyGaloisSequences (kF δ F) := by
  filter_upwards [h, ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi δ g] with n hn hc
  exact mem_gal_iff_chi_eq_one.2 ⟨hn, hc ▸ h1⟩

theorem mem_GU_and_chiU_eq_one_of_mem_GU_kF {δ : Qb} {F : Fld} {g : ℕ → G} (h : g ∈ EventuallyGaloisSequences (kF δ F)) : g ∈ EventuallyGaloisSequences F ∧ ultralimitQuadraticCharacter δ g = 1 := by
  refine ⟨h.mono fun n hn => (mem_gal_iff_chi_eq_one.1 hn).1, ?_⟩
  obtain ⟨n, hn, hc⟩ := (h.and (ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi δ g)).exists
  rw [hc, (mem_gal_iff_chi_eq_one.1 hn).2]

section jac

variable {R : Type} [CommRing R] [IsLocalRing R]

theorem mem_max_of_quot {I : Ideal R} (hI : I ≠ ⊤) {a : R}
    (h : Ideal.Quotient.mk I a ∈ Ring.jacobson (R ⧸ I)) : a ∈ maximalIdeal R := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at h
  exact (mem_maximalIdeal a).2 fun hu => (mem_maximalIdeal _).1 h (hu.map _)

theorem mk_mem_jac (I : Ideal R) {a : R} (h : a ∈ maximalIdeal R) :
    Ideal.Quotient.mk I a ∈ Ring.jacobson (R ⧸ I) :=
  ArtinGaloisProofs.UltralimitLink.jac_map _ Ideal.Quotient.mk_surjective (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal])

theorem quot_jac {R' : Type} [CommRing R'] [IsLocalRing R'] (g : R →+* R')
    (hg : ∀ x ∈ maximalIdeal R, g x ∈ maximalIdeal R') {I : Ideal R} {I' : Ideal R'} (hI : I ≤ I'.comap g)
    {x : R ⧸ I} (hx : x ∈ Ring.jacobson (R ⧸ I)) : Ideal.quotientMap I' g hI x ∈ Ring.jacobson (R' ⧸ I') := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.quotientMap_mk]
  by_cases h : I = ⊤
  · have ha : g a ∈ I' := hI (h ▸ Submodule.mem_top)
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact Ideal.zero_mem _
  · exact mk_mem_jac _ (hg a (mem_max_of_quot h hx))

end jac

variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem limLift_ext (S : NewtonLiftingData p) (F : Fld) (hF : S.F = F) (hδ : ∃ d : ℚ, S.δ ^ 2 = algebraMap ℚ Qb d)
    (Q : ℕ → FrobeniusTameData ι) (A₀ B : CompleteNoetherianLocalAlgebra S.E) (g : A₀.R →+* B.R) (hg : ∀ x ∈ maximalIdeal A₀.R, g x ∈ maximalIdeal B.R)
    (ρ₀ : (ℕ → G) → GL (Fin p) A₀.R) (h : ArtinGalois.BImp.IsContinuousLimitLift S Q ρ₀)
    (c : G) (hc : c ∈ Gal F) (hcc : c * c = 1) (hcδ : chi S.δ c = -1) (hcs : c S.s = S.s)
    (hI : ∀ P : Ideal Zb, P.IsMaximal → ∀ γ ∈ Ine P ⊓ Gal F, γ S.δ = S.δ)
    (X : GL (Fin p) B.R) (hX : X * inverseTranspose₆ X = 1) (hX1 : Cong (maximalIdeal B.R) X.val 1)
    (hconj : ∀ a ∈ EventuallyGaloisSequences (kF S.δ F), Matrix.GeneralLinearGroup.map g (ρ₀ ((fun _ => c) * a * fun _ => c))
      = X * inverseTranspose₆ (Matrix.GeneralLinearGroup.map g (ρ₀ a)) * X⁻¹) :
    LimLift p S.δ S.s F Q (ext (ultralimitQuadraticCharacter S.δ) (fun _ => c) (fun a => Matrix.GeneralLinearGroup.map g (ρ₀ a)) X) := by
  subst hF
  have hcU : (fun _ => c : ℕ → G) ∈ EventuallyGaloisSequences S.F := Filter.Eventually.of_forall fun _ => hc
  have hcUδ : ultralimitQuadraticCharacter S.δ (fun _ : ℕ => c) = -1 := by
    obtain ⟨n, hn⟩ := (ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi S.δ (fun _ : ℕ => c)).exists
    rw [hn, hcδ]
  refine ⟨GHom_ext_of_conj (fun a _ b _ => ultralimitSign_mul_of_sq_rat hδ a b) hcU hcUδ (funext fun _ => hcc) ?_ hX
    (fun a ha h1 => hconj a (mem_GU_kF_of_chiU_eq_one ha h1)), fun j => ?_⟩
  · intro a ha b hb h1 h2
    simp only [h.hom a (mem_GU_kF_of_chiU_eq_one ha h1) b (mem_GU_kF_of_chiU_eq_one hb h2), map_mul]
  obtain ⟨σ, hσ, heq⟩ := h.lev j
  have hjac : Ring.jacobson A₀.R = maximalIdeal A₀.R := IsLocalRing.ringJacobson_eq_maximalIdeal _
  have hjac' : Ring.jacobson B.R = maximalIdeal B.R := IsLocalRing.ringJacobson_eq_maximalIdeal _
  have hJ : Ring.jacobson A₀.R ^ j ≤ (Ring.jacobson B.R ^ j).comap g := by
    refine le_trans (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.1 ?_) j) (Ideal.le_comap_pow g j)
    rw [hjac, hjac', Ideal.map_le_iff_le_comap]
    exact hg
  let q := Ideal.quotientMap (Ring.jacobson B.R ^ j) g hJ
  have hqj : ∀ x ∈ Ring.jacobson (A₀.R ⧸ Ring.jacobson A₀.R ^ j), q x ∈ Ring.jacobson _ :=
    fun x hx => quot_jac g hg hJ hx
  let X' := Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ring.jacobson B.R ^ j)) X
  let τ : ℕ → Rep p (B.R ⧸ Ring.jacobson B.R ^ j) := fun n a =>
    ext (chi S.δ) c (fun b => Matrix.GeneralLinearGroup.map q (σ n b)) X' a
  have hpush : ∀ x : GL (Fin p) A₀.R, Matrix.GeneralLinearGroup.map q
      (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk _) x) =
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ring.jacobson B.R ^ j)) (Matrix.GeneralLinearGroup.map g x) :=
    fun x => Units.ext (Matrix.ext fun i l => Ideal.quotientMap_mk (f := g) (H := hJ) (x := x.val i l))
  have hnorm : ∀ a : G, a ∈ Gal (kF S.δ S.F) → c * a * c ∈ Gal (kF S.δ S.F) := fun a ha => by
    have := mem_gal_iff_chi_eq_one.1 ha
    refine mem_gal_iff_chi_eq_one.2 ⟨mul_mem (mul_mem hc this.1) hc, ?_⟩
    rw [chi_mul hδ, chi_mul hδ, hcδ, this.2]
    simp
  have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a ∈ Gal (kF S.δ S.F),
      Matrix.GeneralLinearGroup.map q (σ n (c * a * c)) =
        X' * inverseTranspose₆ (Matrix.GeneralLinearGroup.map q (σ n a)) * X'⁻¹ := by
    by_contra hne
    have hne' := Ultrafilter.eventually_not.2 hne
    let bad : ℕ → G := fun n => if hh : ∃ a ∈ Gal (kF S.δ S.F), ¬ (Matrix.GeneralLinearGroup.map q (σ n (c * a * c)) =
        X' * inverseTranspose₆ (Matrix.GeneralLinearGroup.map q (σ n a)) * X'⁻¹) then hh.choose else 1
    have hb : bad ∈ EventuallyGaloisSequences (kF S.δ S.F) := Filter.Eventually.of_forall fun n => by
      simp only [bad]
      split_ifs with hh
      · exact hh.choose_spec.1
      · exact one_mem _
    have hb' : (fun _ => c) * bad * (fun _ => c) ∈ EventuallyGaloisSequences (kF S.δ S.F) :=
      Filter.Eventually.mono hb fun n hn => hnorm _ hn
    obtain ⟨n, hn, e1, e2⟩ := (hne'.and ((heq _ hb).and (heq _ hb'))).exists
    have hh : ∃ a ∈ Gal (kF S.δ S.F), ¬ (Matrix.GeneralLinearGroup.map q (σ n (c * a * c)) =
        X' * inverseTranspose₆ (Matrix.GeneralLinearGroup.map q (σ n a)) * X'⁻¹) := by
      by_contra h0
      push Not at h0
      exact hn h0
    have hbn : bad n = hh.choose := dif_pos hh
    apply hh.choose_spec.2
    have e := congrArg (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ring.jacobson B.R ^ j))) (hconj bad hb)
    rw [← hpush, e2, map_mul, map_mul, map_inv, ArtinGaloisProofs.PolarisedRepresentationExtension.map_invTranspose₃, ← hpush, e1] at e
    rw [← hbn]
    exact e
  refine ⟨τ, ?_, fun a ha => ?_⟩
  · filter_upwards [hσ, hev] with n hn hconjn
    obtain ⟨⟨hhom, hcont, hred⟩, hunr⟩ := hn
    refine ⟨⟨GHom_ext_of_conj (fun a _ b _ => chi_mul hδ a b) hc hcδ hcc ?_ ?_
      (fun a ha h1 => hconjn a (mem_gal_iff_chi_eq_one.2 ⟨ha, h1⟩)), fun k => ?_, fun a ha => ?_⟩, fun P hP hS a ha => ?_⟩
    · intro a ha b hb h1 h2
      rw [hhom a (mem_gal_iff_chi_eq_one.2 ⟨ha, h1⟩) b (mem_gal_iff_chi_eq_one.2 ⟨hb, h2⟩), h1, map_mul]
      simp [th]
    · show X' * inverseTranspose₆ X' = 1
      rw [← ArtinGaloisProofs.PolarisedRepresentationExtension.map_invTranspose₃, ← map_mul, hX, map_one]
    · obtain ⟨U, hU, hU'⟩ := hcont k
      have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({S.δ} : Set Qb)) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral S.δ)
      refine ⟨U ∩ (IntermediateField.adjoin ℚ ({S.δ} : Set Qb)).fixingSubgroup, inter_mem hU
        ((IntermediateField.fixingSubgroup_isOpen _).mem_nhds (one_mem _)), fun a ha haF i l => ?_⟩
      have hδa : a S.δ = S.δ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 ha.2 _
        (IntermediateField.mem_adjoin_simple_self ℚ _)
      have hm := Ideal.mem_map_of_mem q (hU' a ha.1 (ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.2 ⟨haF, hδa⟩) i l)
      rw [Ideal.map_pow] at hm
      have hle : (Ring.jacobson (A₀.R ⧸ Ring.jacobson A₀.R ^ j)).map q
          ≤ Ring.jacobson (B.R ⧸ Ring.jacobson B.R ^ j) :=
        Ideal.map_le_iff_le_comap.2 fun x hx => hqj x hx
      have hm' := Ideal.pow_right_mono hle k hm
      have e : ((τ n a).val - 1) i l = q (((σ n a).val - 1) i l) := by
        simp [τ, ext, chi, hδa, Matrix.one_apply, apply_ite q]
      rw [e]; exact hm'
    · have hsgq : ∀ b ∈ Gal (kF S.δ S.F), Cong (Ring.jacobson (B.R ⧸ Ring.jacobson B.R ^ j))
          (Matrix.GeneralLinearGroup.map q (σ n b)).val (sg p _ (chi S.s b)) := fun b hb i l => by
        have := hqj _ (hred b hb i l)
        rw [map_sub, ← Matrix.map_apply (f := q) (M := sg p _ _), ArtinGaloisProofs.UltralimitLink.signMatrix_map_eq] at this
        exact this
      by_cases h1 : chi S.δ a = 1
      · simpa [τ, ext, h1] using hsgq a (mem_gal_iff_chi_eq_one.2 ⟨ha, h1⟩)
      · have h1' : chi S.δ a = -1 := (Int.units_eq_one_or _).resolve_left h1
        have hb : a * c ∈ Gal (kF S.δ S.F) :=
          mem_gal_iff_chi_eq_one.2 ⟨mul_mem ha hc, by rw [chi_mul hδ, h1', hcδ]; simp⟩
        have hs : chi S.s (a * c) = chi S.s a := by simp [chi, AlgEquiv.mul_apply, hcs]
        intro i l
        have h2 := hsgq _ hb
        rw [hs] at h2
        rw [← Ideal.Quotient.eq, ← Matrix.map_apply (f := Ideal.Quotient.mk _), ← Matrix.map_apply
          (f := Ideal.Quotient.mk _) (M := sg p _ _)]
        refine congrFun (congrFun ?_ i) l
        have e2 : ((Matrix.GeneralLinearGroup.map q (σ n (a * c))).val).map
            (Ideal.Quotient.mk (Ring.jacobson (B.R ⧸ Ring.jacobson B.R ^ j))) = (sg p _ (chi S.s a)).map _ :=
          Matrix.ext fun i l => Ideal.Quotient.eq.2 (h2 i l)
        have e3 : X'.val.map (Ideal.Quotient.mk (Ring.jacobson (B.R ⧸ Ring.jacobson B.R ^ j))) = 1 :=
          Matrix.ext fun i l => by
            have h3 := mk_mem_jac (Ring.jacobson B.R ^ j) (hX1 i l)
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero] at h3
            simpa [X', Matrix.one_apply, apply_ite] using h3
        simp only [τ, ext, if_neg h1, Units.val_mul, Matrix.map_mul, e2, e3, mul_one]
        rfl
    · have hδa := hI P hP a ha
      have hk : a ∈ Gal (kF S.δ S.F) := ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.2 ⟨ha.2, hδa⟩
      refine ⟨?_, hδa⟩
      simp [τ, ext, (mem_gal_iff_chi_eq_one.1 hk).2, (hunr P hP hS a ⟨ha.1, hk⟩).1]
  · by_cases h1 : ultralimitQuadraticCharacter S.δ a = 1
    · filter_upwards [heq a (mem_GU_kF_of_chiU_eq_one ha h1), ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi S.δ a] with n hn hc'
      rw [hc'] at h1
      simp only [τ, ext, h1, if_true]
      rw [if_pos (hc'.trans h1), ← hpush, hn]
    · have h1' : ultralimitQuadraticCharacter S.δ a = -1 := (Int.units_eq_one_or _).resolve_left h1
      have hb : a * (fun _ => c) ∈ EventuallyGaloisSequences (kF S.δ S.F) :=
        mem_GU_kF_of_chiU_eq_one (mul_mem ha hcU) (by rw [ultralimitSign_mul_of_sq_rat hδ, h1', hcUδ]; simp)
      filter_upwards [heq _ hb, ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi S.δ a] with n hn hc'
      have h2 : ¬ chi S.δ (a n) = 1 := hc' ▸ h1
      simp only [τ, ext, if_neg h2, if_neg h1]
      rw [map_mul, ← hpush, hn]
      rfl

end ArtinGaloisProofs.PolarizedExtensionReduction

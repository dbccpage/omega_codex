import Gln.ArtinConjecture.GaloisFields.Statements.Germs.GermData
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.GermPolarization

theorem fix_adjoin (h : G) (δ : DworkFamily.St.Qb) (hδ : h δ = δ) :
    ∀ x ∈ IntermediateField.adjoin ℚ ({δ} : Set DworkFamily.St.Qb), h x = x := by
  intro x hx
  refine IntermediateField.adjoin_induction ℚ (p := fun x _ => h x = x) ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact hδ
  · intro y; exact h.commutes y
  · intro y z _ _ hy hz; rw [map_add, hy, hz]
  · intro y _ hy; rw [map_inv₀, hy]
  · intro y z _ _ hy hz; rw [map_mul, hy, hz]

theorem cc_sq {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  refine AlgEquiv.ext fun z => φ.injective ?_
  rw [AlgEquiv.mul_apply, hφ, hφ, star_star, AlgEquiv.one_apply]

theorem sq_spec (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ DworkFamily.St.Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ DworkFamily.St.Qb a) two_pos)

theorem cc_moves {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {q : ℚ} (hq : 0 < q) :
    c (ArtinGalois.Data.sq (-q)) ≠ ArtinGalois.Data.sq (-q) := by
  intro h
  obtain ⟨φ, hφ⟩ := hc
  have h1 : star (φ (ArtinGalois.Data.sq (-q))) = φ (ArtinGalois.Data.sq (-q)) := by rw [← hφ, h]
  have h2 : φ (ArtinGalois.Data.sq (-q)) ^ 2 = ((-q : ℚ) : ℂ) := by
    rw [← map_pow, sq_spec, eq_ratCast, map_ratCast]
  have him := congrArg Complex.im h1
  have hre := congrArg Complex.re h2
  simp [sq] at him hre
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h0 : (φ (ArtinGalois.Data.sq (-q))).im = 0 := by linarith
  rw [h0] at hre
  nlinarith [mul_self_nonneg (φ (ArtinGalois.Data.sq (-q))).re]

theorem map_sqrt_eq_or_eq_neg {c : DworkFamily.St.AbsGaloisRat} (a : ℚ) : c (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ c (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, sq_spec, AlgEquiv.commutes]

end ArtinGaloisProofs.GermPolarization

namespace ArtinGaloisProofs.GermPolarization
variable (U : ArtinGalois.JG.At)

theorem hF : U.Gr.D.F = U.S.F := U.hGr.trans U.hAt.F.symm

theorem hE : U.B.E = IntermediateField.adjoin ℚ ({U.S.δ} : Set DworkFamily.St.Qb) := by
  rw [U.Δ.base.2.2.2.2, U.hAt.δ]; rfl

def FixesFieldAndDelta (h : G) : Prop := (∀ x ∈ U.S.F, h x = x) ∧ h U.S.δ = U.S.δ

theorem of_gal {h : G} (hh : h ∈ Gal (kF U.S.δ U.S.F)) : FixesFieldAndDelta U h := by
  have hh' := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh
  exact ⟨fun x hx => hh' x (le_sup_left (b := IntermediateField.adjoin ℚ ({U.S.δ} : Set DworkFamily.St.Qb)) hx),
    hh' _ (le_sup_right (a := U.S.F) (IntermediateField.subset_adjoin ℚ _ rfl))⟩

theorem q1_pos : (0 : ℚ) < (U.Δ.d2.q1 : ℚ) := by exact_mod_cast U.Δ.d2.prime.1.pos

theorem cF {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : ∀ x ∈ U.S.F, c x = x := fun x hx =>
  U.Gr.isOmega₂.2.2.1 c hc x (U.Gr.isOmega₂.1 (by rw [hF U]; exact hx))

theorem fx_conj_of_isCC {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {h : G} (hh : FixesFieldAndDelta U h) : FixesFieldAndDelta U (c * h * c) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [AlgEquiv.mul_apply]; rw [cF U hc x hx, hh.1 x hx, cF U hc x hx]
  · have h2 := hh.2
    simp only [AlgEquiv.mul_apply]
    rw [U.hAt.δ] at h2 ⊢
    rcases map_sqrt_eq_or_eq_neg (c := c) (-(U.Δ.d2.q1 : ℚ)) with e | e <;> rw [e]
    · rw [h2, e]
    · rw [map_neg, h2, map_neg, e, neg_neg]

theorem ofSeq_mem_kF (s : ℕ → ArtinSoluble.GQ) (hs : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), FixesFieldAndDelta U (s n)) :
    ArtinSoluble.ofSeq U.B.p s ∈ U.M.S.kF := by
  have := U.Gr.D.nF
  show ArtinSoluble.ofSeq U.B.p s ∈ U.M.S.F ⊓ U.M.S.E.E
  rw [OpenSubgroup.mem_inf, U.M.fits.F, U.M.fits.E, ArtinSoluble.toAbsGaloisRat_ofSeq]
  constructor
  · refine (IntermediateField.fixingSubgroup_isClosed U.Gr.D.F).mem_of_tendsto (ArtinSoluble.tendsto_ultralimit s) ?_
    filter_upwards [hs] with n hn
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hn.1 x (by rw [← hF U]; exact hx)
  · refine (IntermediateField.fixingSubgroup_isClosed U.B.E).mem_of_tendsto (ArtinSoluble.tendsto_ultralimit s) ?_
    filter_upwards [hs] with n hn
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    rw [hE U] at hx
    exact fix_adjoin _ _ hn.2 x hx

theorem gam_F {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : ArtinSoluble.ofSeq U.B.p (fun _ => c) ∈ U.M.S.F := by
  rw [U.M.fits.F]
  change ArtinSoluble.toAbsoluteGalois U.B.p (ArtinSoluble.ofAbsGaloisRat U.B.p c) ∈ _
  rw [ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => U.Gr.isOmega₂.2.2.1 c hc x (U.Gr.isOmega₂.1 hx)

theorem gam_E {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : ArtinSoluble.ofSeq U.B.p (fun _ => c) ∉ U.M.S.E.E := by
  rw [U.M.fits.E]
  change ArtinSoluble.toAbsoluteGalois U.B.p (ArtinSoluble.ofAbsGaloisRat U.B.p c) ∉ _
  rw [ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat]
  intro hm
  have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hm U.S.δ
    (by rw [hE U]; exact IntermediateField.subset_adjoin ℚ _ rfl)
  rw [U.hAt.δ] at h1
  exact cc_moves hc (q1_pos U) h1

theorem gam_sq {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) :
    ArtinSoluble.ofSeq U.B.p (fun _ => c) * ArtinSoluble.ofSeq U.B.p (fun _ => c) = 1 := by
  rw [← map_mul]
  have : ((fun _ => c) * fun _ => c : ℕ → ArtinSoluble.GQ) = 1 := funext fun _ => cc_sq hc
  rw [this, map_one]

theorem conj_seq {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (g : ℕ → ArtinSoluble.GQ) :
    ArtinSoluble.ofSeq U.B.p ((fun _ => c) * g * fun _ => c) =
      ArtinSoluble.ofSeq U.B.p (fun _ => c) * ArtinSoluble.ofSeq U.B.p g * (ArtinSoluble.ofSeq U.B.p (fun _ => c))⁻¹ := by
  rw [map_mul, map_mul, inv_eq_of_mul_eq_one_right (gam_sq U hc)]

theorem ofSeq_mem_kF_of_mem_GU {g : ℕ → G} (hg : g ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F)) : ArtinSoluble.ofSeq U.B.p g ∈ U.M.S.kF :=
  ofSeq_mem_kF U g (Filter.Eventually.mono hg fun _ hn => of_gal U hn)

theorem ofSeq_conj_mem_kF_of_mem_GU {c : DworkFamily.St.AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {g : ℕ → G} (hg : g ∈ EventuallyGaloisSequences (kF U.S.δ U.S.F)) :
    ArtinSoluble.ofSeq U.B.p ((fun _ => c) * g * fun _ => c) ∈ U.M.S.kF :=
  ofSeq_mem_kF U _ (Filter.Eventually.mono hg fun _ hn => fx_conj_of_isCC U hc (of_gal U hn))

end ArtinGaloisProofs.GermPolarization

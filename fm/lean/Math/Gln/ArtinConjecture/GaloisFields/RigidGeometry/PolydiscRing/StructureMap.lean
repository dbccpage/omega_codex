import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.Existence
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {d : ℕ}

theorem lift_of_range {A B : CompleteNoetherianLocalAlgebra E} (ιA : A.R →+* MvPowerSeries (Fin d) E)
    (ιB : B.R →+* MvPowerSeries (Fin d) E) (hB : Function.Injective ιB)
    (hlA : ∀ o : OE E, ιA (algebraMap _ _ o) = C (toE E o))
    (hlB : ∀ o : OE E, ιB (algebraMap _ _ o) = C (toE E o))
    (h : ∀ a, ιA a ∈ ιB.range) : ∃ f : A.R →ₐ[OE E] B.R, ∀ a, ιB (f a) = ιA a := by
  let e : B.R ≃+* ιB.range := RingEquiv.ofBijective ιB.rangeRestrict
    ⟨fun x y hxy => hB (congrArg Subtype.val hxy), ιB.rangeRestrict_surjective⟩
  let g : A.R →+* ιB.range := ιA.codRestrict ιB.range h
  let f : A.R →+* B.R := e.symm.toRingHom.comp g
  have hf : ∀ a, ιB (f a) = ιA a := fun a => congrArg Subtype.val (e.apply_symm_apply (g a))
  exact ⟨{ f with commutes' := fun o => hB ((hf _).trans ((hlA o).trans (hlB o).symm)) }, hf⟩

theorem iso_of_pt {t : ℕ} {A B : CompleteNoetherianLocalAlgebra E} {ιA : A.R →+* MvPowerSeries (Fin d) E}
    {ιB : B.R →+* MvPowerSeries (Fin d) E} (hA : ArtinGalois.DeformationLinkStatements.IsPt E d t A ιA) (hB : ArtinGalois.DeformationLinkStatements.IsPt E d t B ιB) :
    ∃ (f : A.R →ₐ[OE E] B.R) (g : B.R →ₐ[OE E] A.R), (∀ a, ιB (f a) = ιA a) ∧
      (∀ b, ιA (g b) = ιB b) ∧ (∀ a, g (f a) = a) ∧ ∀ b, f (g b) = b := by
  obtain ⟨f, hf⟩ := lift_of_range ιA ιB hB.inj (fun o => hA.lin o) (fun o => hB.lin o)
    fun a => (hB.rng _).2 ((hA.rng _).1 ⟨a, rfl⟩)
  obtain ⟨g, hg⟩ := lift_of_range ιB ιA hA.inj (fun o => hB.lin o) (fun o => hA.lin o)
    fun b => (hA.rng _).2 ((hB.rng _).1 ⟨b, rfl⟩)
  exact ⟨f, g, hf, hg, fun a => hA.inj ((hg _).trans (hf a)), fun b => hB.inj ((hf _).trans (hg b))⟩

theorem j_ex {t : ℕ} {A₀ A : CompleteNoetherianLocalAlgebra E} {ι₀ : A₀.R →+* MvPowerSeries (Fin d) E}
    {ι : A.R →+* MvPowerSeries (Fin d) E} (h₀ : ArtinGalois.DeformationLinkStatements.IsPt E d 0 A₀ ι₀) (h : ArtinGalois.DeformationLinkStatements.IsPt E d t A ι) :
    ∃ j : A₀.R →ₐ[OE E] A.R, ∀ a, ι (j a) = ι₀ a := by
  refine lift_of_range ι₀ ι h.inj (fun o => h₀.lin o) (fun o => h.lin o) fun a => (h.rng _).2 fun b => ?_
  have h1 := (h₀.rng _).1 ⟨a, rfl⟩ b
  simp only [Nat.div_zero, Finset.sum_const_zero, pow_zero, mul_one] at h1
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) norm_l.le)).trans h1

end ArtinGaloisProofs.PointPowerSeriesRing

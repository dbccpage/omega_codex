import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSlices
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem inertFactor_ne_zero {G : Glob F k} (Q : QL G) (c : Fin 3 → kˣ) (j : ℤ) (lam : ℂ) (hl : lam ≠ 0)
    (ωP : Q.x.Kˣ →* ℂˣ) (s : ℂ) : Q.inertProportionalityFactor c j lam ωP s ≠ 0 := by
  unfold QL.inertProportionalityFactor
  have hn : ∀ i, ((‖algebraMap k Q.x.K (c i)‖ : ℝ) : ℂ) ≠ 0 := fun i => by
    have : algebraMap k Q.x.K (c i) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap k Q.x.K).injective]; exact (c i).ne_zero
    exact_mod_cast (norm_ne_zero_iff.2 this)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (Units.ne_zero _)) (zpow_ne_zero _ hl)
  · exact Complex.cpow_ne_zero_iff.2 (Or.inl (hn 0)) 
  · exact Complex.cpow_ne_zero_iff.2 (Or.inl (hn 1))

theorem lam_ne {G : Glob F k} (Q : QL G) {a : LocalCorrespondence.ArtinMapFamily} {εf : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a εf rr)
    {lam : ℂ} (h : Q.Lam εf lam) : lam ≠ 0 := by
  obtain ⟨D', U, V, -, -, -, -, rfl⟩ := h
  exact div_ne_zero (hL.2.1.ne Q.y Q.Dy 2 U) (hL.2.1.ne Q.x D' 1 V)

end ArtinGaloisProofs.LocalDataUniqueness

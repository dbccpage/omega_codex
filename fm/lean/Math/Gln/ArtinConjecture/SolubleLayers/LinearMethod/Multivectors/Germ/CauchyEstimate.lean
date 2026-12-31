import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Rings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.CauchyEstimateDVR
namespace ArtinSoluble.L.Multivectors.Germ
variable {p : ℕ} [Fact p.Prime] {C : Fam.Coef p} {r : ℕ} {Λ : Type} [CommRing Λ] [IsDomain Λ]

structure IsCover (wt : MvPowerSeries (Fin r) C.WW →+* Λ) (P : Set (Λ →+* Ultra ℂ_[p])) : Prop where
  finite : wt.Finite
  inj : Function.Injective wt
  fibre : ∃ h : Λ, h ≠ 0 ∧ ∀ x : Λ →+* Ultra ℂ_[p], (∀ w, x (wt (.C w)) = w.1) → (∀ i, ∃ n : ℕ, x (wt (1 + .X i)) ^ p ^ n = 1) → x h ≠ 0 → x ∈ P

variable {wt : MvPowerSeries (Fin r) C.WW →+* Λ} {P : Set (Λ →+* Ultra ℂ_[p])} (h : IsCover wt P)
include h

theorem IsCover.sharp : ∃ c : ℕ, ∀ (k : ℕ) (a : Λ), (∀ x ∈ P, ‖x a‖ ≤ (p : ℝ)⁻¹ ^ (k + c)) → (p : Λ) ^ k ∣ a := by
  let _ := NormedAlgebra.restrictScalars (PadicAlgCl p) ℂ_[p] (Ultra ℂ_[p])
  have := ArtinReesTrace.sharp (i := C.WW.subtype) Subtype.val_injective (fun w => C.exists_dv_WW.choose_spec.le _ w.2) h.finite h.inj h.fibre fun _ _ => C.ultralimitRing_dvd_iff.2
  rwa [← map_natCast (algebraMap (PadicAlgCl p) (Ultra ℂ_[p])), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p] at this

theorem IsCover.cauchy {A : Type} [NormedCommRing A] [NormedAlgebra (Ultra ℂ_[p]) A] (ι : Λ →+* A)
    (lin : ∀ w, ι (wt (.C w)) = algebraMap _ A w.1) (nil : ∀ i, IsNilpotent (ι (wt (.X i)))) :
    ∃ K : ℝ, ∀ (g : Λ →₀ Ultra ℂ_[p]) (M : ℝ), (∀ x ∈ P, ‖g.sum fun a c => c * x a‖ ≤ M) → ‖g.sum fun a c => c • ι a‖ ≤ K * M :=
  letI := NormedAlgebra.restrictScalars (PadicAlgCl p) ℂ_[p] (Ultra ℂ_[p])
  ArtinReesTrace.cauchy (i := C.WW.subtype) Subtype.val_injective (fun w => C.exists_dv_WW.choose_spec.le _ w.2) h.finite h.inj h.fibre ι lin nil

end ArtinSoluble.L.Multivectors.Germ

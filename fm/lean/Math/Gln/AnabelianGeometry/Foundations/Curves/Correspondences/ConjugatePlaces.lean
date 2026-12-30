import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.SpecialisationOfRelations
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.DivisorOfProduct
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace AutomorphismExtensionDivisor
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {Ω F F' K L : Type} [Field Ω] [Field F] [Field F'] [Field K] [Field L] [Algebra Ω F] [Algebra F K] [Algebra Ω K]
  [IsScalarTower Ω F K] [Algebra Ω F'] [Algebra K L] [Algebra F' L]
theorem ext_aut [Algebra.IsAlgebraic F K]
    (hX3 : ∀ (s : F' ≃+* F') (g : K ≃+* K), (∀ c, ∃ c', s (algebraMap Ω F' c) = algebraMap Ω F' c' ∧ g (algebraMap Ω K c) = algebraMap Ω K c') →
      (∀ c', ∃ c, g (algebraMap Ω K c) = algebraMap Ω K c') →
      ∃ s' : ConstantPreservingAut₃ K L, ArtinSchreierPicard.OnK s' g ∧ ∀ z, s'.σ (algebraMap F' L z) = algebraMap F' L (s z))
    (σ : K →ₐ[F] K) : ∃ s' : ConstantPreservingAut₃ K L, (∀ c, s'.σ (algebraMap K L c) = algebraMap K L (σ c)) ∧
      ∀ z, s'.σ (algebraMap F' L z) = algebraMap F' L z := by
  let g : K ≃+* K := (AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ)).toRingEquiv
  have hg : ∀ c, g c = σ c := fun _ => rfl
  have hσΩ : ∀ c : Ω, σ (algebraMap Ω K c) = algebraMap Ω K c := fun c => by
    rw [IsScalarTower.algebraMap_apply Ω F K, σ.commutes]
  obtain ⟨s', hs', hz⟩ := hX3 (RingEquiv.refl F') g (fun c => ⟨c, rfl, by rw [hg, hσΩ]⟩) (fun c' => ⟨c', by rw [hg, hσΩ]⟩)
  exact ⟨s', fun c => hs' c, fun z => hz z⟩
theorem fix_f (s' : ConstantPreservingAut₃ K L) (σ : K →ₐ[F] K) (hs : ∀ c, s'.σ (algebraMap K L c) = algebraMap K L (σ c))
    (hz : ∀ z, s'.σ (algebraMap F' L z) = algebraMap F' L z) {m : ℕ} (a : Fin m → F) (g : Fin m → F') :
    s'.σ (∑ q, algebraMap F K (a q) • algebraMap F' L (g q)) = ∑ q, algebraMap F K (a q) • algebraMap F' L (g q) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Algebra.smul_def, map_mul, hs, hz, σ.commutes]
theorem div_fix [IsAlgClosed K] (hL : IsFunField K L) (s' : ConstantPreservingAut₃ K L) {f : L} {D : HDiv K L} (hD : IsDivOf K L f D)
    (hf : s'.σ f = f) (R : HPlace K L) : D (HPlace.push s' R) = D R := by
  have h1 := PadicSections.G.Mv.isDivOf_aut_push₂ s' hD
  rw [hf] at h1
  have h2 : HDiv.push s' D = D := @DivisorConstantReduction.div_uniq K L _ _ _ _ hL _ _ _ h1 hD
  rw [← HDiv.push_apply s' D R, h2]
theorem val_push (s' : ConstantPreservingAut₃ K L) (σ : K →ₐ[F] K) (hs : ∀ c, s'.σ (algebraMap K L c) = algebraMap K L (σ c))
    (hz : ∀ z, s'.σ (algebraMap F' L z) = algebraMap F' L z) (R : HPlace K L) {z : F'} {a : K}
    (h : Val R (algebraMap F' L z) a) : Val (HPlace.push s' R) (algebraMap F' L z) (σ a) := by
  show (HPlace.push s' R).1.valuation _ < 1
  have e1 : s'.σ.symm (algebraMap F' L z - algebraMap K L (σ a)) = algebraMap F' L z - algebraMap K L a := by
    apply s'.σ.injective
    rw [RingEquiv.apply_symm_apply, map_sub, hz, hs]
  have := (HPlace.push_lt_iff s' R (algebraMap F' L z - algebraMap K L (σ a)) 1).2 (by
    rw [e1, map_one, map_one]; exact h)
  rwa [map_one] at this
end AutomorphismExtensionDivisor
end PadicSections.G.LocalCurveModels

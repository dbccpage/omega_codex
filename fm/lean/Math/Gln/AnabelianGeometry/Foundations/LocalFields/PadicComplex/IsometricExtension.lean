import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.AlgebraicClosureIsometry
noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory

theorem G0_D_ext {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] ℂ_[l])
    (f : K →ₐ[ℚ_[l]] ℂ_[l]) (hK : Algebra.IsAlgebraic ℚ_[l] K) :
    ∃ ψ : PadicAlgCl l →ₐ[ℚ_[l]] PadicAlgCl l, ∀ (y : PadicAlgCl l)
      (hy : algebraMap (PadicAlgCl l) ℂ_[l] y ∈ K),
      algebraMap (PadicAlgCl l) ℂ_[l] (ψ y) = f ⟨_, hy⟩ := by
  set ι := padicAlgClToCompletion l with hιdef
  let K₀ := K.comap ι
  have hint : ∀ a : K, IsIntegral ℚ_[l] (f a) := fun a =>
    ((hK.isAlgebraic a).isIntegral).map f
  have hR : ∀ a : K, f a ∈ ι.range := fun a => by
    obtain ⟨y, hy⟩ := G0_C_range _ (hint a)
    exact ⟨y, hy⟩
  let e : PadicAlgCl l ≃ₐ[ℚ_[l]] ι.range := AlgEquiv.ofInjectiveField ι
  have he : ∀ z : ι.range, ι (e.symm z) = z := fun z => by
    have : (e (e.symm z) : ℂ_[l]) = z := by rw [e.apply_symm_apply]
    rw [← this]; rfl
  let fR : K →ₐ[ℚ_[l]] ι.range := f.codRestrict ι.range hR
  let inc : K₀ →ₐ[ℚ_[l]] K :=
    (ι.comp K₀.val).codRestrict K.toSubalgebra (fun y => y.2)
  let f₀ : K₀ →ₐ[ℚ_[l]] PadicAlgCl l := e.symm.toAlgHom.comp (fR.comp inc)
  obtain ⟨ψ, hψ⟩ := IntermediateField.exists_algHom_of_splits
    (fun s => ⟨(Algebra.IsAlgebraic.isAlgebraic s).isIntegral, IsAlgClosed.splits _⟩) f₀
  refine ⟨ψ, fun y hy => ?_⟩
  have h1 : ψ y = f₀ ⟨y, hy⟩ := by
    rw [← hψ]; rfl
  rw [← padicAlgClToCompletion_apply, h1]
  exact he _

theorem exists_isometric_aut_extending {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] ℂ_[l])
    (f : K →ₐ[ℚ_[l]] ℂ_[l]) (hK : Algebra.IsAlgebraic ℚ_[l] K) :
    ∃ σ : Au l, Iso σ ∧ ∀ a : K, σ a = f a := by
  obtain ⟨ψ, hψ⟩ := G0_D_ext K f hK
  have hb : Function.Bijective ψ := Algebra.IsAlgebraic.algHom_bijective ψ
  let ψe : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l := AlgEquiv.ofBijective ψ hb
  have hi : Isometry ψe := AddMonoidHomClass.isometry_of_norm ψe (fun y => padicAlgCl_norm_algHom ψ y)
  have hi' : Isometry ψe.symm := AddMonoidHomClass.isometry_of_norm ψe.symm (fun y => by
    have := padicAlgCl_norm_algHom ψ (ψe.symm y)
    have e2 : ψ (ψe.symm y) = y := ψe.apply_symm_apply y
    rw [e2] at this; exact this.symm)
  let σ : Au l := UniformSpace.Completion.mapRingEquiv ψe.toRingEquiv hi.continuous hi'.continuous
  have hσ : ∀ z, σ z = UniformSpace.Completion.map ψe z := fun z => rfl
  refine ⟨σ, ?_, ?_⟩
  · intro z
    have hI : Isometry (UniformSpace.Completion.map ψe) := hi.completion_map
    have := hI.dist_eq z 0
    have h0 : UniformSpace.Completion.map ψe 0 = 0 := by rw [← hσ]; exact map_zero σ
    rw [h0, dist_zero_right, dist_zero_right] at this
    rw [hσ]; exact this
  · intro a
    obtain ⟨y, hy⟩ := G0_C_range (a : ℂ_[l]) (((hK.isAlgebraic a).isIntegral).map K.val)
    have hy' : algebraMap (PadicAlgCl l) ℂ_[l] y ∈ K := hy ▸ a.2
    have h2 := hψ y hy'
    have ha : (⟨_, hy'⟩ : K) = a := Subtype.ext hy
    rw [ha] at h2
    rw [← h2, ← hy, hσ]
    exact UniformSpace.Completion.map_coe hi.uniformContinuous y

end PadicSections.G.SectionDatumSenTheory

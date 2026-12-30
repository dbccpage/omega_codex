import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.GaussNormSemilinear
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.IsometryExtension

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MvPolynomial

theorem exists_isometric_extension_closure {CC CC' : Type} [NormedField CC] [NormedField CC'] [CompleteSpace CC']
    (K L : Subfield CC) (hKL : (L : Set CC) = closure (K : Set CC)) (φ : K →+* CC')
    (hφ : ∀ a : K, ‖φ a‖ = ‖(a : CC)‖) :
    ∃ ψ : L →+* CC', (∀ a : L, ‖ψ a‖ = ‖(a : CC)‖) ∧ ∀ (a : K) (h : (a : CC) ∈ L), ψ ⟨a, h⟩ = φ a := by
  have hle : K ≤ L := fun x hx => by
    change x ∈ (L : Set CC); rw [hKL]; exact subset_closure hx
  let i : K →+* L := Subfield.inclusion hle
  have hi : Isometry i := AddMonoidHomClass.isometry_of_norm i fun a => rfl
  have ue : IsUniformInducing i := hi.isUniformInducing
  have dr : DenseRange i := by
    refine Metric.denseRange_iff.2 fun x r hr => ?_
    have hx : (x : CC) ∈ closure (K : Set CC) := by rw [← hKL]; exact x.2
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx r hr
    exact ⟨⟨y, hy⟩, by rw [Subtype.dist_eq]; exact hd⟩
  have u0 : UniformContinuous φ := (AddMonoidHomClass.isometry_of_norm φ hφ).uniformContinuous
  let σ0 : L →+* CC' := IsDenseInducing.extendRingHom ue dr u0
  have e0 : ∀ a : K, σ0 (i a) = φ a := fun a => (ue.isDenseInducing dr).extend_eq u0.continuous a
  have c0 : Continuous σ0 := (uniformContinuous_uniformly_extend ue dr u0).continuous
  refine ⟨σ0, fun c => ?_, fun a h => e0 a⟩
  refine DenseRange.induction_on dr c (isClosed_eq (continuous_norm.comp c0) continuous_norm) ?_
  intro a
  rw [e0, hφ]
  rfl

variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_gaussNorm_eq_zero {n : ℕ} (P : MvPolynomial (Fin n) ℂ_[p]) (h : coeffSupNormCp P = 0) : P = 0 := by
  ext m
  have : ‖P.coeff m‖ ≤ coeffSupNormCp P := le_ciSup (bddAbove_range_norm_coeff_cp P) m
  rw [h] at this
  simpa using norm_le_zero_iff.1 this

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings

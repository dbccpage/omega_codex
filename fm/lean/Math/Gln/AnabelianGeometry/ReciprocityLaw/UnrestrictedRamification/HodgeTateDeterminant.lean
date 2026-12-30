import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateRepresentations
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.WeightUnique

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open Filter Topology Matrix Weights

variable {L : Type} [Field L] [NumberField L] {p a b : ℕ} [Fact p.Prime]
  {δ : GaloisGroup L →ₜ* ℚ_[p]}

theorem HasHodgeTateWeight.exists_period {κ : AlgebraicClosure L →+* PadicAlgCl p}
    (h : HasHodgeTateWeight δ ((algebraMap _ _).comp κ) a) :
    ∃ z : ℂ_[p], z ≠ 0 ∧ ∀ᶠ g : DeRham.LocalGroup p in 𝓝 1, ∀ σ : GaloisGroup L,
      (∀ x, κ (σ x) = g (κ x)) → δ σ • DeRham.act g z = DeRham.cyclotomic g ^ a • z := by
  obtain ⟨z, hz, U, hU, h⟩ := h
  obtain ⟨T, hT, hTU⟩ := (mem_nhds_subtype _ _ _).1
    ((continuous_restriction κ).tendsto' 1 1 (map_one _) hU)
  refine ⟨z, hz, mem_of_superset hT fun g hg σ hσ => ?_⟩
  let s : decomposition κ := ⟨g, (mem_decomposition κ).2 fun x => by rw [← hσ, σ.commutes]⟩
  let t : Semilinear.decompositionGroup ((algebraMap _ ℂ_[p]).comp κ) :=
    ⟨(σ, UniformSpace.Completion.mapRingEquiv g.toRingEquiv (Embedding.isometry_algEquiv g).continuous
      (Embedding.isometry_algEquiv g.symm).continuous), UniformSpace.Completion.continuous_map,
      fun y => (DeRham.act_coe g (κ y)).trans (congrArg _ (hσ y).symm)⟩
  have hσU : σ ∈ U := (restriction_eq_iff κ (s := s)).2 hσ ▸ hTU (a := s) hg
  rw [Algebra.smul_def, Algebra.smul_def, map_pow, DeRham.cyclotomic,
    ← Embedding.cyclotomicCharacter_eq κ (σ := σ.toRingEquiv) (s := g.toRingEquiv) hσ]
  exact h (a := t) hσU

section
variable {N : ℕ} {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]} {ι : AlgebraicClosure L →+* ℂ_[p]}
omit [NumberField L]

theorem hasHodgeTateWeight_sum (b : Module.Basis (Fin N) ℂ_[p] (Fin N → ℂ_[p])) (w : Fin N → ℕ)
    (hb : ∀ i (g : Semilinear.decompositionGroup ι),
      matrixOver ρ ℂ_[p] g.1.1 *ᵥ (g.1.2 ∘ b i) = Semilinear.cyclotomic p g.1.1 ^ w i • b i) :
    HasHodgeTateWeight (determinant ρ) ι (∑ i, w i) := by
  let A : Matrix (Fin N) (Fin N) ℂ_[p] := of fun j i => b i j
  have hA : IsUnit A := linearIndependent_cols_iff_isUnit.1 b.linearIndependent
  refine ⟨A.det, (A.isUnit_iff_isUnit_det.1 hA).ne_zero, .of_forall fun g => ?_⟩
  have : matrixOver ρ ℂ_[p] g.1.1 * A.map g.1.2 =
      A * diagonal fun i => Semilinear.cyclotomic p g.1.1 ^ w i := by
    ext j i
    rw [mul_diagonal, mul_comm (A j i)]
    exact congrFun (hb i g) j
  rw [← Finset.prod_pow_eq_pow_sum, ← det_diagonal, mul_comm _ A.det, ← det_mul, ← this, det_mul,
    g.1.2.map_det, determinant_apply, RingHom.map_det]
  rfl

theorem hasHodgeTateWeight_zero (h : hodgeTatePart ρ ι 0 = ⊤) :
    HasHodgeTateWeight (determinant ρ) ι 0 := by
  obtain ⟨b, _, -, hb⟩ := Parts.exists_basis (fun _ => _) ((sup_idem _).trans h)
  simpa using hasHodgeTateWeight_sum (ι := ι) b (fun _ => 0) fun i g => (hb i).2 _ _ g.2.1 g.2.2

end

theorem determinantWeight : DeterminantWeight := by
  intro L _ _ p N _ ρ ι h
  obtain ⟨b, w, -, hb⟩ := Parts.exists_basis (fun w => {x | ∀ (σ : GaloisGroup L)
    (s : ℂ_[p] ≃+* ℂ_[p]), Continuous s → (∀ y, s (ι y) = ι (σ y)) →
      matrixOver ρ ℂ_[p] σ *ᵥ (s ∘ x) = Semilinear.cyclotomic p σ ^ w • x}) h
  have hne (i) {k} (hk : hodgeTatePart ρ ι k = ⊥) : w i ≠ k := by
    rintro rfl
    exact b.ne_zero i (Submodule.span_eq_bot.1 hk _ (hb i).2)
  have key := hasHodgeTateWeight_sum (ι := ι) b w fun i g => (hb i).2 _ _ g.2.1 g.2.2
  refine ⟨∑ i, w i, fun a => ⟨fun h => h.unique key, fun h => h ▸ key⟩, fun h => ?_, fun h => ?_⟩
  · exact Finset.sum_eq_zero fun i _ => Nat.lt_one_iff.1 ((hb i).1.lt_of_ne (hne i h))
  · simp [fun i => (hb i).1.antisymm (Nat.one_le_iff_ne_zero.2 (hne i h))]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong

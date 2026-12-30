import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Additivity
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Shapiro

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Lefschetz

open Function MonoidAlgebra

section GroupRing

variable {R Δ : Type} [CommRing R] [Group Δ] (σ : Δ ≃* Δ) (z : Δ)

def augmentation : R[Δ] →ₐ[R] R := lift R R Δ 1

@[simp]
theorem augmentation_single (δ : Δ) (a : R) : augmentation (single δ a) = a := by simp [augmentation]

@[simp]
theorem augmentation_domCongr (a : R[Δ]) : augmentation (domCongr R R σ a) = augmentation a := by
  induction a using induction_linear <;> simp [*]

def twistedMul (a : R[Δ]) : Module.End R R[Δ] :=
  (domCongr R R σ.symm).toLinearMap ∘ₗ LinearMap.mulRight R (single z 1) ∘ₗ LinearMap.mulLeft R a

theorem twistedMul_apply (a m : R[Δ]) :
    twistedMul σ z a m = domCongr R R σ.symm (a * m * single z 1) := rfl

theorem coeff_twistedMul (a m : R[Δ]) (δ : Δ) :
    (twistedMul σ z a m).coeff δ = (a * m).coeff (σ δ * z⁻¹) := by
  rw [twistedMul_apply, coeff_domCongr]
  simp

variable [Fintype Δ]

theorem trace_twistedMul (a : R[Δ]) :
    LinearMap.trace R _ (twistedMul σ z a) = ∑ δ, a.coeff (σ δ * z⁻¹ * δ⁻¹) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R (basis Δ R)]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply, basis_apply]
  exact (coeff_twistedMul σ z a _ δ).trans (by simp)

theorem card_dvd_sum_twistedConj (C : Subgroup Δ) (hC : ∀ c ∈ C, σ c = c) (a : Δ → R) :
    (Nat.card C : R) ∣ ∑ δ, a (σ δ * δ⁻¹) := by
  classical
  obtain ⟨S, hS, -⟩ := C.exists_isComplement_left 1
  rw [← Bijective.sum_comp hS, Fintype.sum_prod_type]
  refine Finset.dvd_sum fun s _ => ?_
  simp [hC, mul_assoc]

end GroupRing

variable {p : ℕ} [Fact p.Prime] {Δ ι E : Type} [Group Δ] [Fintype ι] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {P N : Subgroup E} {φ : P →* Δ}

variable (φ) in
structure IsFoxRow (x : ι → P) (r : ι → (PadicAlgCl p)[Δ]) : Prop where
  injective : Injective fun (c : cocycles p φ) i => c.1 (x i)
  sum_eq_zero_iff : ∀ v : ι → (PadicAlgCl p)[Δ],
    ∑ i, r i * v i = 0 ↔ ∃ c : cocycles p φ, (fun i => c.1 (x i)) = v
  augmentation_eq_zero_iff : ∀ m, augmentation m = 0 ↔ ∃ v : ι → (PadicAlgCl p)[Δ], ∑ i, r i * v i = m

theorem lefschetz_formula [Fintype Δ] [P.Normal] [N.Normal] (h : IsDeckGroup N φ) {x : ι → P}
    {r : ι → (PadicAlgCl p)[Δ]} (hr : IsFoxRow φ x r) (e : E) (σ : Δ ≃* Δ)
    (hσ : ∀ y, φ (MulAut.conjNormal e y) = σ (φ y)) (A : Matrix ι ι (PadicAlgCl p)[Δ])
    (hA : ∀ (c : cocycles p φ) i, c.1 (MulAut.conjNormal e (x i)) = ∑ j, A i j * c.1 (x j))
    (u : (PadicAlgCl p)[Δ]) (hu : ∀ j, ∑ i, domCongr (PadicAlgCl p) _ σ (r i) * A i j = u * r j) (z : P) :
    1 - homologyTrace p N (z * e) + augmentation u =
      ∑ δ, (1 - A.trace + u).coeff (σ δ * (φ z)⁻¹ * δ⁻¹) := by
  let θ := twistedMul (R := PadicAlgCl p) σ (φ z)
  let F : Module.End (PadicAlgCl p) (cocycles p φ) :=
    (LinearMap.pi fun y => θ 1 ∘ₗ LinearMap.proj (MulAut.conjNormal e y)).restrict fun c hc =>
      ⟨fun δ => ((hc.1 (σ δ * (φ z)⁻¹)).comp (Continuous.subtype_mk
          (by fun_prop : Continuous fun y : P => e * y * e⁻¹) fun y => (MulAut.conjNormal e y).2)).congr
          fun y => ((coeff_twistedMul ..).trans (by rw [one_mul]; rfl)).symm,
        fun y y' => by simp [θ, twistedMul_apply, hc.2, hσ, add_mul, mul_assoc]⟩
  have hF (c y) : (F c).1 y = θ 1 (c.1 (MulAut.conjNormal e y)) := rfl
  let values : cocycles p φ →ₗ[PadicAlgCl p] ι → (PadicAlgCl p)[Δ] :=
    LinearMap.funLeft _ _ x ∘ₗ (cocycles p φ).subtype
  have hvalues (c) : values c = fun i => c.1 (x i) := rfl
  have := Module.Finite.of_injective values hr.injective
  have h₁ := trace_add_eq_add_of_exact (constants_injective p)
    (exact_constants_coboundary p h.isLocallyConstant h.surjective) (h.exact_coboundary_shapiro p)
    (h.shapiro_surjective p) 1 (θ 1) F (firstCohomologyMap p N (z * e))
    (fun a => by ext; simp [θ, coeff_twistedMul])
    (fun m => Subtype.ext (funext fun y => by
      simp [hF, θ, twistedMul_apply, hσ, sub_mul, mul_assoc]))
    (fun c => Subtype.ext (funext fun n => by
      rw [h.shapiro_apply p, hF, coeff_twistedMul, map_one, one_mul, one_mul,
        ← coeff_cocycle_conj c z (by rw [hσ, h.map_inclusion, map_one])]
      exact congrArg (fun y => (c.1 y).coeff 1) (Subtype.ext (by simp [mul_assoc]))))
  have h₂ := trace_add_eq_add_of_exact (i := values)
    (f := ∑ i, LinearMap.mulLeft _ (r i) ∘ₗ LinearMap.proj i) (q := augmentation.toLinearMap)
    hr.injective (fun v => by simpa [hvalues] using hr.sum_eq_zero_iff v)
    (fun m => by simpa using hr.augmentation_eq_zero_iff m) (fun a => ⟨single 1 a, by simp⟩)
    F (LinearMap.pi fun i => ∑ j, θ (A i j) ∘ₗ LinearMap.proj j) (θ u) (augmentation u • 1)
    (fun c => funext fun i => by simp [hvalues, hF, hA, θ, twistedMul_apply])
    (fun v => (domCongr (PadicAlgCl p) _ σ).injective (by
      have hθ (a m) : domCongr (PadicAlgCl p) _ σ (θ a m) = a * m * single (φ z) 1 :=
        (domCongr _ _ σ).apply_symm_apply _
      simpa [hθ, Finset.mul_sum, ← mul_assoc, ← hu, Finset.sum_mul] using Finset.sum_comm))
    (fun m => by simp [θ, twistedMul_apply])
  simp only [trace_pi, θ, trace_twistedMul, map_smul, LinearMap.trace_one, Module.finrank_self,
    Nat.cast_one, smul_eq_mul] at h₁ h₂
  rw [Finset.sum_comm] at h₂
  rw [homologyTrace, dite_eq_left ‹N.Normal›]
  simp only [coeff_add, coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, Matrix.trace, Matrix.diag,
    coeff_sum, Finsupp.finsetSum_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination h₁ - h₂

end MainClauses.AnabelianReciprocity.Tower.Lefschetz

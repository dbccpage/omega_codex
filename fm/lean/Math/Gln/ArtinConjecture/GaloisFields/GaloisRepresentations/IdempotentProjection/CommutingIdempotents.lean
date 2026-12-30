import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.IdempotentProjection.IntegralScalars
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Matrix
open IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGaloisProofs.B3proj
noncomputable section
namespace ArtinGaloisProofs.NewtonIdempotentProjection
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]

def ioH (A : Type) [CommRing A] [Algebra E A] : OE E →+* A where
  toFun := io A
  map_one' := integralScalar_one
  map_mul' := integralScalar_mul
  map_zero' := scalarInclusion_zero
  map_add' := integralScalar_add

section res
variable (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* A) (hf : ∀ o : OE E, f (algebraMap (OE E) A₀.R o) = io A o)
  (hres : ∀ a : A, ∃ e : E, a - algebraMap E A e ∈ maximalIdeal A)
include hf hres

theorem exists_res (x : A₀.R) : ∃ o : OE E, f x - io A o ∈ maximalIdeal A := by
  obtain ⟨e, he⟩ := hres (f x)
  exact ⟨⟨(e : Ql p), mem_coefficientRing_iff.2 ⟨e.2, integral A₀ f hf x e he⟩⟩, he⟩

def gr (x : A₀.R) : OE E := (exists_res A₀ f hf hres x).choose

theorem gr_spec (x : A₀.R) : f x - io A (gr A₀ f hf hres x) ∈ maximalIdeal A :=
  (exists_res A₀ f hf hres x).choose_spec

theorem gr_unique {x : A₀.R} {o : OE E} (h : f x - io A o ∈ maximalIdeal A) : gr A₀ f hf hres x = o := by
  apply eq_of_scalarInclusion_sub_mem_maximalIdeal (A := A)
  have := sub_mem h (gr_spec A₀ f hf hres x)
  have e : io A (gr A₀ f hf hres x) - io A o = (f x - io A o) - (f x - io A (gr A₀ f hf hres x)) := by ring
  rw [e]; exact this

def residueRingHom₂ : A₀.R →+* OE E where
  toFun := gr A₀ f hf hres
  map_one' := gr_unique A₀ f hf hres (by rw [map_one, integralScalar_one, sub_self]; exact zero_mem _)
  map_mul' x y := gr_unique A₀ f hf hres (by
    rw [map_mul, integralScalar_mul]
    have e : f x * f y - io A (gr A₀ f hf hres x) * io A (gr A₀ f hf hres y) =
        (f x - io A (gr A₀ f hf hres x)) * f y + io A (gr A₀ f hf hres x) * (f y - io A (gr A₀ f hf hres y)) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ (gr_spec A₀ f hf hres x)) (Ideal.mul_mem_left _ _ (gr_spec A₀ f hf hres y)))
  map_zero' := gr_unique A₀ f hf hres (by rw [map_zero, scalarInclusion_zero, sub_self]; exact zero_mem _)
  map_add' x y := gr_unique A₀ f hf hres (by
    rw [map_add, integralScalar_add]
    have e : f x + f y - (io A (gr A₀ f hf hres x) + io A (gr A₀ f hf hres y)) =
        (f x - io A (gr A₀ f hf hres x)) + (f y - io A (gr A₀ f hf hres y)) := by ring
    rw [e]; exact add_mem (gr_spec A₀ f hf hres x) (gr_spec A₀ f hf hres y))

theorem residueRingHom_mem_maximalIdeal {x : A₀.R} (hx : x ∈ maximalIdeal A₀.R) : residueRingHom₂ A₀ f hf hres x ∈ maximalIdeal (OE E) :=
  mem_lam.2 (small A₀ f hf x hx ⟨_, (gr A₀ f hf hres x).2.1⟩ (gr_spec A₀ f hf hres x))

end res

def HasMatrixResidue {n : ℕ} (Z : Matrix (Fin n) (Fin n) A) (Z₁ : Matrix (Fin n) (Fin n) (OE E)) : Prop :=
  ∀ a b, Z a b - io A (Z₁ a b) ∈ maximalIdeal A

theorem hasMatrixResidue_mul {n : ℕ} {Z W : Matrix (Fin n) (Fin n) A} {Z₁ W₁ : Matrix (Fin n) (Fin n) (OE E)}
    (h1 : HasMatrixResidue Z Z₁) (h2 : HasMatrixResidue W W₁) : HasMatrixResidue (Z * W) (Z₁ * W₁) := fun a b => by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have : io A (∑ c, Z₁ a c * W₁ c b) = ∑ c, io A (Z₁ a c) * io A (W₁ c b) := by
    change (ioH A) _ = ∑ c, (ioH A) (Z₁ a c) * (ioH A) (W₁ c b)
    rw [map_sum]; simp only [map_mul]
  rw [this, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun c _ => ?_
  have e : Z a c * W c b - io A (Z₁ a c) * io A (W₁ c b) =
      (Z a c - io A (Z₁ a c)) * W c b + io A (Z₁ a c) * (W c b - io A (W₁ c b)) := by ring
  rw [e]; exact add_mem (Ideal.mul_mem_right _ _ (h1 a c)) (Ideal.mul_mem_left _ _ (h2 c b))

theorem Rs_right_unique {n : ℕ} {Z : Matrix (Fin n) (Fin n) A} {Z₁ Z₂ : Matrix (Fin n) (Fin n) (OE E)}
    (h1 : HasMatrixResidue Z Z₁) (h2 : HasMatrixResidue Z Z₂) : Z₁ = Z₂ := by
  refine Matrix.ext fun a b => ?_
  apply eq_of_scalarInclusion_sub_mem_maximalIdeal (A := A)
  have e : io A (Z₁ a b) - io A (Z₂ a b) = (Z a b - io A (Z₂ a b)) - (Z a b - io A (Z₁ a b)) := by ring
  rw [e]; exact sub_mem (h2 a b) (h1 a b)

theorem idem_eq {n : ℕ} [IsNoetherianRing A] {P F : Matrix (Fin n) (Fin n) A} (hP : P * P = P) (hF : F * F = F)
    (hc : F * P = P * F) (hD : EntriesInIdealPow (Ring.jacobson A) 1 (P - F)) : P = F := by
  have hPFP : P * F * P = P * F := by rw [mul_assoc, hc, ← mul_assoc, hP]
  have hPFF : P * F * F = P * F := by rw [mul_assoc, hF]
  have h2 : (P - F) * (P - F) = P + F - 2 • (P * F) := by
    rw [sub_mul, mul_sub, mul_sub, hP, hF, hc]; abel
  have h3 : (P - F) * (P - F) * (P - F) = P - F := by
    rw [h2, sub_mul, add_mul, mul_sub, mul_sub, hP, hF, hc, smul_mul_assoc, mul_sub, hPFP, hPFF, sub_self, smul_zero]
    abel
  have h0 : P - F = 0 := van fun k hk => by
    rcases k with _ | k
    · exact hD
    · rw [← h3]; exact ((hk.mul hk).mul hk).mono (by omega)
  exact sub_eq_zero.mp h0

end ArtinGaloisProofs.NewtonIdempotentProjection

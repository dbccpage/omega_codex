import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.IdempotentProjection.ProjectionPolynomial
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Matrix
open IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGaloisProofs.B3proj
noncomputable section
namespace ArtinGaloisProofs.NewtonIdempotentProjection
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]

def io (A : Type) [CommRing A] [Algebra E A] (o : OE E) : A := algebraMap E A ⟨(o : Ql p), o.2.1⟩

omit [IsLocalRing A] in
theorem integralScalar_add (o o' : OE E) : io A (o + o') = io A o + io A o' := by
  unfold io; rw [← map_add]; congr 1
omit [IsLocalRing A] in
theorem integralScalar_mul (o o' : OE E) : io A (o * o') = io A o * io A o' := by
  unfold io; rw [← map_mul]; congr 1
omit [IsLocalRing A] in
theorem integralScalar_sub (o o' : OE E) : io A (o - o') = io A o - io A o' := by
  unfold io; rw [← map_sub]; congr 1
omit [IsLocalRing A] in
theorem integralScalar_one : io A (1 : OE E) = 1 := by unfold io; rw [← map_one (algebraMap E A)]; congr 1
omit [IsLocalRing A] in
theorem scalarInclusion_zero : io A (0 : OE E) = 0 := by unfold io; rw [← map_zero (algebraMap E A)]; congr 1
omit [IsLocalRing A] in
theorem io_map_natCast (k : ℕ) : io A (k : OE E) = k := by unfold io; rw [← map_natCast (algebraMap E A)]; congr 1

theorem alg_eq_zero {e : E} (h : algebraMap E A e ∈ maximalIdeal A) : e = 0 := by
  by_contra he
  exact (mem_maximalIdeal _).mp h ((isUnit_iff_ne_zero.mpr he).map _)

theorem eq_of_scalarInclusion_sub_mem_maximalIdeal {o o' : OE E} (h : io A o - io A o' ∈ maximalIdeal A) : o = o' := by
  rw [← integralScalar_sub] at h
  have := alg_eq_zero (A := A) h
  have h2 : ((o - o' : OE E) : Ql p) = 0 := congrArg Subtype.val this
  exact Subtype.ext (sub_eq_zero.mp (by simpa using h2))

theorem integral (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* A) (hf : ∀ o : OE E, f (algebraMap (OE E) A₀.R o) = io A o)
    (x : A₀.R) (e : E) (he : f x - algebraMap E A e ∈ maximalIdeal A) : ‖(e : Ql p)‖ ≤ 1 := by
  by_contra h
  push Not at h
  have hne : (e : Ql p) ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
  have hu1 : ‖((e : Ql p))⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  let o : OE E := ⟨((e : Ql p))⁻¹, mem_coefficientRing_iff.2 ⟨inv_mem e.2, hu1.le⟩⟩
  have hm : algebraMap (OE E) A₀.R o ∈ maximalIdeal A₀.R := A₀.lam o hu1
  have hy : IsUnit (1 - algebraMap (OE E) A₀.R o * x) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (Ideal.mul_mem_right _ _ hm)
  have hfy := hy.map f
  have hoe : io A o * algebraMap E A e = 1 := by
    unfold io; rw [← map_mul, ← map_one (algebraMap E A)]; congr 1
    exact Subtype.ext (by simp [o, hne])
  have hmem : f (1 - algebraMap (OE E) A₀.R o * x) ∈ maximalIdeal A := by
    have : f (1 - algebraMap (OE E) A₀.R o * x) = -(io A o * (f x - algebraMap E A e)) := by
      rw [map_sub, map_one, map_mul, hf, mul_sub, hoe]; ring
    rw [this]; exact neg_mem (Ideal.mul_mem_left _ _ he)
  exact (mem_maximalIdeal _).mp hmem hfy

theorem small (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* A) (hf : ∀ o : OE E, f (algebraMap (OE E) A₀.R o) = io A o)
    (x : A₀.R) (hx : x ∈ maximalIdeal A₀.R) (e : E) (he : f x - algebraMap E A e ∈ maximalIdeal A) :
    ‖(e : Ql p)‖ < 1 := by
  by_contra h
  push Not at h
  have hle := integral A₀ f hf x e he
  let o : OE E := ⟨(e : Ql p), mem_coefficientRing_iff.2 ⟨e.2, hle⟩⟩
  have ho : IsUnit o := unit_iff.2 (by simp [o]; linarith)
  have hao : IsUnit (algebraMap (OE E) A₀.R o) := ho.map _
  have hxu : IsUnit (x - algebraMap (OE E) A₀.R o) := by
    by_contra hn
    have h1 : x - algebraMap (OE E) A₀.R o ∈ maximalIdeal A₀.R := hn
    have h2 : algebraMap (OE E) A₀.R o ∈ maximalIdeal A₀.R := by
      have := sub_mem hx h1; simpa using this
    exact (mem_maximalIdeal _).mp h2 hao
  have hm : f (x - algebraMap (OE E) A₀.R o) ∈ maximalIdeal A := by
    rw [map_sub, hf]
    have : io A o = algebraMap E A e := rfl
    rw [this]; exact he
  exact (mem_maximalIdeal _).mp hm (hxu.map f)

end ArtinGaloisProofs.NewtonIdempotentProjection

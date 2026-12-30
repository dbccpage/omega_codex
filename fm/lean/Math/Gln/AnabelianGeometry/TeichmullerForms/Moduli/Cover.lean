import Gln.AnabelianGeometry.TeichmullerForms.Moduli.SeriesBasic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial

@[ext] structure Cover (G : Type) [Group G] (n : ℕ) (A : Type) [CommRing A] where
  ring : Subalgebra A (Series G n A)
  coord_mem : coord ∈ ring
  smul_mem : ∀ (γ : G), ∀ w ∈ ring, γ • w ∈ ring
  exists_projection : ∃ (ρ : Series G n A →ₗ[A] Series G n A) (m : ℤ),
    LinearMap.IsProj ring.toSubmodule ρ ∧ (∀ f ∈ degreeLE G n A (-1), ρ f = 0) ∧
      ∀ f, f - ρ f ∈ degreeLE G n A m

namespace Cover
variable {G G' : Type} [Group G] [Group G'] [Fintype G] [Fintype G'] {n : ℕ} {A B : Type} [CommRing A]
  [CommRing B]

omit [Fintype G] in
theorem adjoin_image_eq_span (W : Cover G n A) (φ : A →+* B) :
    (Algebra.adjoin B (Series.map φ '' (W.ring : Set (Series G n A)))).toSubmodule =
      .span B (Series.map φ '' (W.ring : Set (Series G n A))) := by
  rw [Algebra.adjoin_eq_span]
  exact congrArg (fun M : Submonoid (Series G n B) => Submodule.span B (M : Set (Series G n B)))
    (W.ring.toSubmonoid.map (Series.map φ)).closure_eq

omit [Fintype G] in
theorem poly_mem (W : Cover G n A) (p : A[X]) : poly p ∈ W.ring :=
  Algebra.adjoin_singleton_le W.coord_mem (aeval_mem_adjoin_singleton A coord)

def map (W : Cover G n A) (φ : A →+* B) : Cover G n B where
  ring := Algebra.adjoin B (Series.map φ '' W.ring)
  coord_mem := Algebra.subset_adjoin ⟨_, W.coord_mem, map_coord φ⟩
  smul_mem γ f hf := by
    refine (Subalgebra.mem_comap _ (MulSemiringAction.toAlgHom B (Series G n B) γ) f).1 (Algebra.adjoin_le ?_ hf)
    rintro _ ⟨w, hw, rfl⟩
    exact Algebra.subset_adjoin ⟨_, W.smul_mem γ w hw, rfl⟩
  exists_projection := by
    obtain ⟨ρ, m, h1, h2, h3⟩ := W.exists_projection
    obtain ⟨ρ', h1', h2', -, h3'⟩ := exists_isProj_map h1 h2 φ
    exact ⟨ρ', m, W.adjoin_image_eq_span φ ▸ h1', h2', h3' m h3⟩

def IsQuotient (W : Cover G n A) (π : G' →* G) (W' : Cover G' n A) : Prop :=
  Function.Surjective π ∧ W.ring = W'.ring.comap (Series.comap π)

variable (W : Cover G n A)

instance instMulSemiringActionSubtypeSeriesMemSubalgebraRing : MulSemiringAction G W.ring where
  smul γ w := ⟨γ • w.1, W.smul_mem γ _ w.2⟩
  one_smul w := Subtype.ext (one_smul G w.1)
  mul_smul γ γ' w := Subtype.ext (mul_smul γ γ' w.1)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

instance instSMulCommClassSubtypeSeriesMemSubalgebraRing : SMulCommClass G A W.ring := ⟨fun _ _ _ => rfl⟩

def fractions : Subalgebra A (Series G n A) where
  carrier := {f | ∃ p : A[X], p.Monic ∧ poly p * f ∈ W.ring}
  mul_mem' := fun ⟨p, hp, hf⟩ ⟨q, hq, hh⟩ => ⟨p * q, hp.mul hq, by
    rw [map_mul, mul_mul_mul_comm]; exact mul_mem hf hh⟩
  add_mem' := fun ⟨p, hp, hf⟩ ⟨q, hq, hh⟩ => ⟨p * q, hp.mul hq, by
    convert add_mem (mul_mem (W.poly_mem q) hf) (mul_mem (W.poly_mem p) hh) using 1
    rw [map_mul]; ring⟩
  algebraMap_mem' a := ⟨1, monic_one, by simp⟩

instance instMulSemiringActionSubtypeSeriesMemSubalgebraFractions : MulSemiringAction G W.fractions where
  smul γ w := ⟨γ • w.1, Exists.imp (fun p h => ⟨h.1, by
    simpa only [smul_mul', smul_poly] using W.smul_mem γ _ h.2⟩) w.2⟩
  one_smul w := Subtype.ext (one_smul G w.1)
  mul_smul γ γ' w := Subtype.ext (mul_smul γ γ' w.1)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

instance instSMulCommClassSubtypeSeriesMemSubalgebraFractions : SMulCommClass G A W.fractions := ⟨fun _ _ _ => rfl⟩

def dualizing : Submodule A (Series G n A) where
  carrier := {h | ∀ w ∈ W.ring, residue (h * w) = 0}
  zero_mem' := by simp
  add_mem' hf hh w hw := by simp [add_mul, hf w hw, hh w hw]
  smul_mem' a f hf w hw := by simp [hf w hw]

def differentials (m : ℕ) : Submodule A (Series G n A) := W.dualizing ^ m ⊓ degreeLE G n A (-2 * m)

def quadratic : Submodule A (Series G n A) := W.differentials 2 ⊓ invariants G n A

structure IsAdmissible (Δ : A[X]) : Prop where
  monic : Δ.Monic
  exists_generator : ∃ h ∈ W.dualizing, h ∈ invariants G n A ∧ (∀ p, poly p * h ∈ W.ring ↔ Δ ∣ p) ∧
    (∀ w ∈ W.ring, w ∈ invariants G n A → ∃ p, (w - poly p) * h ∈ W.ring) ∧
    ∀ f ∈ W.dualizing, ∃ w ∈ W.ring, f - w * h ∈ W.ring

structure IsStable (g : ℕ) (Δ : A[X]) : Prop extends W.IsAdmissible Δ where
  natDegree : Δ.natDegree + 2 = 2 * g + 2 * n
  nodal : Ideal.span {Δ, Δ.derivative, Δ.derivative.derivative} = ⊤
  pos : 0 < n
  connected : ∀ (K : Type) [Field K] (t : A →+* K), (W.map t).ring.toSubmodule ⊓ degreeLE G n K 0 = 1
  nonspecial : ∀ (K : Type) [Field K] (t : A →+* K),
    (W.map t).dualizing ⊓ invariants G n K ⊓ degreeLE G n K (-3) = ⊥
  vectorField : ∀ (K : Type) [Field K] (t : A →+* K), ∀ ξ ∈ degreeLE G n K 2,
    (∀ w ∈ (W.map t).ring, ξ * deriv w ∈ (W.map t).ring) → ξ = 0

def IsSmooth (g : ℕ) : Prop := ∃ Δ : A[X], W.IsStable g Δ ∧ Δ.Separable

def Lifts (t : A →+* B) (δ : A →+ B) (ξ : Series G n B) : Prop :=
  ∀ w ∈ W.ring, mapCoeff δ w + ξ * deriv (Series.map t w) ∈ (W.map t).ring

def IsUniversal (k : Type) [Field k] [Algebra k A] : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (I : Ideal R), I ^ 2 = ⊥ →
    ∀ (W' : Cover G n R) (φ : A →ₐ[k] R ⧸ I), W.map (φ : A →+* R ⧸ I) = W'.map (Ideal.Quotient.mk I) →
      ∃! ψ : A →ₐ[k] R, (Ideal.Quotient.mkₐ k I).comp ψ = φ ∧ W.map (ψ : A →+* R) = W'

end Cover
end MainClauses.AnabelianReciprocity.Forms.Moduli

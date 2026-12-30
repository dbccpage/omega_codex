import Mathlib
namespace ResidualImage
open Matrix

abbrev Mat (m : ℕ) (k : Type) := Matrix (Fin m) (Fin m) k

section Defs
variable {k : Type} [Field k] {m : ℕ}

def ad (H : Subgroup (GL (Fin m) k)) : Representation k H (Mat m k) where
  toFun g := LinearMap.mulLeft k (g.1 : Mat m k) ∘ₗ LinearMap.mulRight k ((g.1⁻¹ : GL (Fin m) k) : Mat m k)
  map_one' := by ext1 x; simp
  map_mul' g h := by ext1 x; simp [mul_assoc]

def scalars (m : ℕ) (k : Type) [Field k] : Submodule k (Mat m k) := k ∙ (1 : Mat m k)

theorem scalars_le (H : Subgroup (GL (Fin m) k)) (g : H) :
    scalars m k ≤ (scalars m k).comap (ad H g) := by
  rw [scalars, Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
  have : ad H g 1 = 1 := by simp [ad]
  rw [this]; exact Submodule.mem_span_singleton_self _

def adModScalars (H : Subgroup (GL (Fin m) k)) : Representation k H (Mat m k ⧸ scalars m k) :=
  (ad H).quotient (scalars m k) (scalars_le H)

def IsEigenProj (σ e : Mat m k) (α : k) : Prop :=
  e * e = e ∧ e * σ = σ * e ∧ ∀ v, e *ᵥ v = v ↔ σ *ᵥ v = α • v

def TraceCond (H : Subgroup (GL (Fin m) k)) : Prop :=
  ∀ W : Subrepresentation (ad H), IsAtom W →
    ∃ σ ∈ H, Module.End.IsSemisimple (toLin' (σ : Mat m k)) ∧
      ∃ α, Module.End.HasEigenvalue (toLin' (σ : Mat m k)) α ∧
        ∃ e, IsEigenProj (σ : Mat m k) e α ∧ ∃ w ∈ W.toSubmodule, trace (e * w) ≠ 0

def Adequate (H : Subgroup (GL (Fin m) k)) : Prop :=
  Finite H ∧ Subsingleton (groupCohomology.H1 (Rep.trivial k H k)) ∧
    Subsingleton (groupCohomology.H1 (Rep.of (adModScalars H))) ∧ TraceCond H

def SemisimpleSpan (H : Subgroup (GL (Fin m) k)) : Prop :=
  Submodule.span k {x : Mat m k | ∃ σ ∈ H, (σ : Mat m k) = x ∧
    Module.End.IsSemisimple (toLin' x)} = ⊤

def FixedSpecialLinearGroup (m : ℕ) (φ : k →+* k) : Subgroup (GL (Fin m) k) where
  carrier := {g | det (g : Mat m k) = 1 ∧ (g : Mat m k).map φ = g}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by simp [ha, hb], by rw [Units.val_mul, Matrix.map_mul, ha', hb']⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨by simp [ha], ?_⟩
    have h : ((a⁻¹ : GL (Fin m) k) : Mat m k).map φ * (a : Mat m k) = 1 := by
      conv_lhs => rw [← ha', ← Matrix.map_mul]
      simp
    exact Units.eq_inv_of_mul_eq_one_right h

def TwistedSpecialUnitaryGroup (φ : k →+* k) (J : Mat m k) : Subgroup (GL (Fin m) k) where
  carrier := {g | det (g : Mat m k) = 1 ∧ ((g : Mat m k).map φ)ᵀ * J * g = J}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simp [ha, hb], ?_⟩
    rw [Units.val_mul, Matrix.map_mul, transpose_mul]
    calc _ = ((b : Mat m k).map φ)ᵀ * (((a : Mat m k).map φ)ᵀ * J * a) * b := by
          simp only [mul_assoc]
      _ = J := by rw [ha', hb']
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨by simp [ha], ?_⟩
    have h : (a : Mat m k).map φ * ((a⁻¹ : GL (Fin m) k) : Mat m k).map φ = 1 := by
      rw [← Matrix.map_mul]; simp
    calc _ = (((a⁻¹ : GL (Fin m) k) : Mat m k).map φ)ᵀ * (((a : Mat m k).map φ)ᵀ * J * a) *
          ((a⁻¹ : GL (Fin m) k) : Mat m k) := by rw [ha']
      _ = ((a : Mat m k).map φ * ((a⁻¹ : GL (Fin m) k) : Mat m k).map φ)ᵀ * J *
          ((a : Mat m k) * ((a⁻¹ : GL (Fin m) k) : Mat m k)) := by
          rw [transpose_mul]; simp only [mul_assoc]
      _ = J := by rw [h]; simp

def antidiagonalOnes (m : ℕ) (k : Type) [Field k] : Mat m k := of fun i j => if j = i.rev then 1 else 0

def H0 (su : Bool) (m : ℕ) (φ : k →+* k) : Subgroup (GL (Fin m) k) :=
  if su then TwistedSpecialUnitaryGroup φ (antidiagonalOnes m k) else FixedSpecialLinearGroup m φ

def IsDiagonalElement (g : GL (Fin m) k) : Prop := ∀ i j, i ≠ j → (g : Mat m k) i j = 0
def IsUpperUnitriangularElement (g : GL (Fin m) k) : Prop :=
  (∀ i j, j < i → (g : Mat m k) i j = 0) ∧ ∀ i, (g : Mat m k) i i = 1

def root (a b : Fin m) : Fin m → ℤ := Pi.single a 1 - Pi.single b 1
def weightInvolution (su : Bool) (x : Fin m → ℤ) : Fin m → ℤ := if su then fun i => - x i.rev else x
end Defs

structure Setting (ℓ f m : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] : Prop where
  hm : 3 ≤ m
  hq : 23 ≤ ℓ ^ f
  emb : Nonempty (GaloisField ℓ (2 * f) →+* k)

def AdequacyOfSpecialLinearOrUnitary : Prop :=
  ∀ (ℓ f m : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [CharP k ℓ], Setting ℓ f m k →
  ∀ G : Subgroup (GL (Fin m) k),
    (G = FixedSpecialLinearGroup m (iterateFrobenius k ℓ f) ∨ G = TwistedSpecialUnitaryGroup (iterateFrobenius k ℓ f) 1 ∨
      G = TwistedSpecialUnitaryGroup (iterateFrobenius k ℓ f) (antidiagonalOnes m k)) →
  ∀ (P : GL (Fin m) k) (H : Subgroup (GL (Fin m) k)), Finite H →
    G.map (MulAut.conj P).toMonoidHom ≤ H →
    ¬ ℓ ∣ (G.map (MulAut.conj P).toMonoidHom).relIndex H →
    Adequate H ∧ SemisimpleSpan H

def SpanSuffices : Prop :=
  ∀ (m : ℕ) (k : Type) [Field k] (H : Subgroup (GL (Fin m) k)),
    (∀ σ ∈ H, (charpoly (σ : Mat m k)).Splits) → SemisimpleSpan H → TraceCond H

def RootCongruenceForcesZero : Prop :=
  ∀ (m q p : ℕ) (su : Bool) (a b c d : Fin m) (x : Fin m → ℤ) (n : ℤ), 3 ≤ m → 23 ≤ q →
    1 ≤ p → 2 * p ≤ q → a ≠ b →
    (p : ℤ) • root a b - root c d = (q : ℤ) • weightInvolution su x - x + (fun _ => n) →
    (∃ r : ℤ, x = fun _ => r) ∧ p = 1 ∧ c = a ∧ d = b

def FiniteTorusCharacters : Prop :=
  ∀ (ℓ f m : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [CharP k ℓ], Setting ℓ f m k →
  ∀ (su : Bool) (n : Fin m → ℤ),
    (∀ t ∈ H0 su m (iterateFrobenius k ℓ f), IsDiagonalElement t → ∏ i, (t : Mat m k) i i ^ n i = 1) ↔
    ∃ (x : Fin m → ℤ) (c : ℤ), n = ((ℓ ^ f : ℕ) : ℤ) • weightInvolution su x - x + (fun _ => c)

def UnipotentIndexCoprime : Prop :=
  ∀ (ℓ f m : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [CharP k ℓ], Setting ℓ f m k →
  ∀ (su : Bool) (U : Subgroup (GL (Fin m) k)),
    (∀ g, g ∈ U ↔ g ∈ H0 su m (iterateFrobenius k ℓ f) ∧ IsUpperUnitriangularElement g) →
    Finite (H0 su m (iterateFrobenius k ℓ f)) ∧ ¬ ℓ ∣ U.relIndex (H0 su m (iterateFrobenius k ℓ f))

def FrattiniUnipotentHomFactorsSuperdiagonal : Prop :=
  ∀ (ℓ f m : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [CharP k ℓ], Setting ℓ f m k →
  ∀ (su : Bool) (U : Subgroup (GL (Fin m) k)),
    (∀ g, g ∈ U ↔ g ∈ H0 su m (iterateFrobenius k ℓ f) ∧ IsUpperUnitriangularElement g) →
  ∀ ψ : U → k, (∀ u v, ψ (u * v) = ψ u + ψ v) →
  ∀ u : U, (∀ i j : Fin m, (j : ℕ) = i + 1 → (u.1 : Mat m k) i j = 0) → ψ u = 0

def TorusEquivariantUnipotentHom : Prop :=
  ∀ (ℓ f m : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [CharP k ℓ], Setting ℓ f m k →
  ∀ (su : Bool) (U : Subgroup (GL (Fin m) k)),
    (∀ g, g ∈ U ↔ g ∈ H0 su m (iterateFrobenius k ℓ f) ∧ IsUpperUnitriangularElement g) →
  ∀ (c d : Fin m) (ψ : U → k), (∀ u v, ψ (u * v) = ψ u + ψ v) →
    (∀ t ∈ H0 su m (iterateFrobenius k ℓ f), IsDiagonalElement t → ∀ u v : U, v.1 = t * u.1 * t⁻¹ →
      ψ v = (t : Mat m k) c c / (t : Mat m k) d d * ψ u) →
    ∃ lam : k, ∀ u : U, ψ u = if (d : ℕ) = c + 1 then lam * (u.1 : Mat m k) c d else 0

def InvariantCocycleDimBound : Prop :=
  ∀ (ℓ f m : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [CharP k ℓ], Setting ℓ f m k →
  ∀ (su : Bool) (U : Subgroup (GL (Fin m) k)),
    (∀ g, g ∈ U ↔ g ∈ H0 su m (iterateFrobenius k ℓ f) ∧ IsUpperUnitriangularElement g) →
  ∀ Z : Submodule k (U → Mat m k ⧸ scalars m k),
    (∀ c, c ∈ Z ↔ (∀ u v, c (u * v) = adModScalars U u (c v) + c u) ∧
      ∀ t : H0 su m (iterateFrobenius k ℓ f), IsDiagonalElement t.1 → ∀ u v : U, v.1 = t.1 * u.1 * t.1⁻¹ →
        c v = adModScalars _ t (c u)) →
    Module.rank k Z ≤ (m - 1 : ℕ)

theorem setting_nonempty : Setting 2 5 4 (GaloisField 2 (2 * 5)) ∧ Setting 3 3 3 (GaloisField 3 (2 * 3)) :=
  ⟨⟨by norm_num, by norm_num, ⟨RingHom.id _⟩⟩, ⟨by norm_num, by norm_num, ⟨RingHom.id _⟩⟩⟩

end ResidualImage

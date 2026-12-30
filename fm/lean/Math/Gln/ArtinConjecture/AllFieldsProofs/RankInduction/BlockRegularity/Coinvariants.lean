import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockRegularity.LiftCorrection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DecompositionCharacterLifts
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Function ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {EE : ImagQuad p} {F : Fld EE} {v : F.Prime} {N : ℕ} {A : Type} [CommRing A] {V : Ideal A} {Z : Supp N}

theorem ptors_of {M : Type} [AddCommGroup M] [Module A M] {n : ℕ} (h : (p : A) ^ n = 0) : IsTorsionKilledByPow p M :=
  ⟨n, fun a => by rw [← Nat.cast_smul_eq_nsmul A (p ^ n) a, Nat.cast_pow, h, zero_smul]⟩

theorem pmul_eq_hom_smul {M : Type} [AddCommGroup M] [Module A M] (h : IsTorsionKilledByPow p M) (f : ℤ_[p] →+* A) (a : ℤ_[p]) (m : M) : pmul a m = f a • m := by
  letI : Module ℤ_[p] M := Module.compHom M f
  exact pmul_eq_smul h a m

theorem rel_mem (L : Lift v Z V) (V2 : ∀ a ∈ V, ∀ b ∈ V, a * b = 0) (hp : IsTorsionKilledByPow p (supportedIdealMatrices V Z.T)) (f : ℤ_[p] →+* A)
    (Q : Ideal A) (hQ : ∀ q ∈ Q, ∀ a ∈ V, q * a = 0) (ord : Fin N → ℕ) (hord : ∀ i, ord i < N) (inj : Injective ord)
    (tri : ∀ g a i, ord i < ord a → L.s g a i ∈ Q) (z : A)
    (hz : ∀ i k, Z.T i k → ∃ (g : Dec v) (c : A), L.s g i i * L.s g⁻¹ k k - f (eps p g.1.1 : ℤ_[p]ˣ) - c ∈ Q ∧ c ∣ z)
    (m : supportedIdealMatrices V Z.T) :
    z ^ (2 * N) • m ∈ Submodule.span A {x | ∃ (g : Dec v) (m' : supportedIdealMatrices V Z.T), x = L.ad V2 g m' - pmul ((eps p g.1.1 : ℤ_[p]ˣ) : ℤ_[p]) m'} := by
  classical
  let W := Submodule.span A {x | ∃ (g : Dec v) (m' : supportedIdealMatrices V Z.T), x = L.ad V2 g m' - pmul ((eps p g.1.1 : ℤ_[p]ˣ) : ℤ_[p]) m'}
  let R (i k : Fin N) : ℕ := ord k + (N - ord i)
  suffices H : ∀ (d : ℕ) (X : supportedIdealMatrices V Z.T), (∀ i k, R i k + d < 2 * N → X.1 i k = 0) → z ^ d • X ∈ W from
    H (2 * N) m fun i k h => absurd h (by omega)
  intro d
  induction d with
  | zero =>
    intro X hX
    rw [show X = 0 from Subtype.ext (Matrix.ext fun i k => hX i k (by simp only [R]; have := hord i; have := hord k; omega)), smul_zero]
    exact zero_mem _
  | succ d ih =>
    intro X hX
    let sg (ik : Fin N × Fin N) : supportedIdealMatrices V Z.T := ⟨Matrix.single ik.1 ik.2 (X.1 ik.1 ik.2), fun a b => by
      rw [Matrix.single_apply]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e; exact X.2 _ _
      · exact ⟨V.zero_mem, fun _ => rfl⟩⟩
    have dec : X = ∑ ik, sg ik := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Fintype.sum_prod_type]
      exact Matrix.matrix_eq_sum_single X.1
    rw [dec, Finset.smul_sum]
    refine Submodule.sum_mem _ fun ⟨i, k⟩ _ => ?_
    by_cases x0 : X.1 i k = 0
    · rw [show sg (i, k) = 0 from Subtype.ext (by simp [sg, x0]), smul_zero]; exact zero_mem _
    have r0 : ¬ R i k + (d + 1) < 2 * N := fun h => x0 (hX i k h)
    obtain ⟨g, c, hc, ⟨e, rfl⟩⟩ := hz i k (by by_contra t; exact x0 ((X.2 i k).2 t))
    let Y := sg (i, k)
    have hY : L.ad V2 g Y - pmul ((eps p g.1.1 : ℤ_[p]ˣ) : ℤ_[p]) Y ∈ W := Submodule.subset_span ⟨g, Y, rfl⟩
    rw [pmul_eq_hom_smul hp f] at hY
    let Z' : supportedIdealMatrices V Z.T := L.ad V2 g Y - f (eps p g.1.1 : ℤ_[p]ˣ) • Y - c • Y
    have hZ : ∀ a b, R a b + d < 2 * N → Z'.1 a b = 0 := fun a b hab => by
      have v0 := (X.2 i k).1
      simp only [Z', Y, Submodule.coe_sub, Submodule.coe_smul, Lift.ad_apply, sg, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [show (L.s g * Matrix.single i k (X.1 i k) * L.s g⁻¹) a b = L.s g a i * X.1 i k * L.s g⁻¹ k b by
        simp [Matrix.mul_apply, Matrix.single_apply, Finset.sum_mul, mul_assoc, ite_and]]
      by_cases e : a = i ∧ b = k
      · obtain ⟨rfl, rfl⟩ := e
        rw [Matrix.single_apply, if_pos ⟨rfl, rfl⟩]
        linear_combination hQ _ hc _ v0
      · rw [Matrix.single_apply, if_neg (fun h => e ⟨h.1.symm, h.2.symm⟩), mul_zero, mul_zero, sub_zero, sub_zero]
        have : ord i < ord a ∨ ord b < ord k := by
          simp only [R] at hab r0
          have := hord a; have := hord i
          by_contra q
          obtain ⟨q1, q2⟩ := not_or.1 q
          exact e ⟨inj (by omega), inj (by omega)⟩
        rcases this with q | q
        · rw [hQ _ (tri g a i q) _ v0, zero_mul]
        · rw [mul_assoc, mul_comm (X.1 i k), hQ _ (tri g⁻¹ k b q) _ v0, mul_zero]
    have h1 := ih Z' hZ
    have h2 : (c * e) ^ d • (c • Y) ∈ W := by
      rw [show c • Y = L.ad V2 g Y - f (eps p g.1.1 : ℤ_[p]ˣ) • Y - Z' by simp [Z'], smul_sub]
      exact sub_mem (W.smul_mem _ hY) h1
    rw [show (c * e) ^ (d + 1) • Y = e • ((c * e) ^ d • (c • Y)) by rw [smul_smul, smul_smul]; congr 1; ring]
    exact W.smul_mem _ h2

end ArtinAllFieldsProofs.DecompositionCharacterLifts

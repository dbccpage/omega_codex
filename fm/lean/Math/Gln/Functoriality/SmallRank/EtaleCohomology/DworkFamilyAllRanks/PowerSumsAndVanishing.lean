import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.LefschetzFormula
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.ProjectiveHypersurfaces
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
section

namespace DworkFamily.DworkGeometryAllRanks.PowerSumVandermonde

theorem sum_map_eq_count {K : Type} [Field K] [DecidableEq K] (S : Finset K) (A : Multiset K)
    (h : A.toFinset ⊆ S) (g : K → K) : (A.map g).sum = ∑ x ∈ S, (A.count x : K) * g x := by
  rw [Finset.sum_multiset_map_count]
  calc _ = ∑ x ∈ A.toFinset, (A.count x : K) * g x :=
        Finset.sum_congr rfl (fun x _ => by rw [nsmul_eq_mul])
    _ = _ := Finset.sum_subset h (fun x _ hx => by
        rw [Multiset.count_eq_zero_of_notMem (by simpa using hx)]; simp)

theorem eq_of_power_sums {K : Type} [Field K] [CharZero K] (A B : Multiset K)
    (h : ∀ r : ℕ, 1 ≤ r → (A.map (· ^ r)).sum = (B.map (· ^ r)).sum)
    (hA : ∀ x ∈ A, x ≠ 0) (hB : ∀ x ∈ B, x ≠ 0) : A = B := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset K, S = (A + B).toFinset := ⟨_, rfl⟩
  have hSA : A.toFinset ⊆ S := fun x hx => by
    simp only [hS, Multiset.mem_toFinset, Multiset.mem_add] at hx ⊢; exact Or.inl hx
  have hSB : B.toFinset ⊆ S := fun x hx => by
    simp only [hS, Multiset.mem_toFinset, Multiset.mem_add] at hx ⊢; exact Or.inr hx
  have key : ∀ r : ℕ, ∑ x ∈ S, ((A.count x : K) - (B.count x : K)) * x ^ (r + 1) = 0 := fun r => by
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib, ← sum_map_eq_count S A hSA, ← sum_map_eq_count S B hSB,
      h (r + 1) (by omega), sub_self]
  let e := S.equivFin
  let f : Fin S.card → K := fun i => (e.symm i : K)
  let v : Fin S.card → K := fun i => ((A.count (f i) : K) - (B.count (f i) : K)) * f i
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hv : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf (fun i => by
    have h1 := key i
    rw [← Finset.sum_coe_sort S] at h1
    rw [← Equiv.sum_comp e.symm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [v, f]
    ring)
  refine Multiset.ext.2 (fun x => ?_)
  by_cases hx : x ∈ S
  · have hi : f (e ⟨x, hx⟩) = x := by simp [f]
    have h0 := congrFun hv (e ⟨x, hx⟩)
    simp only [v, Pi.zero_apply, hi] at h0
    have hx0 : x ≠ 0 := by
      simp only [hS, Multiset.mem_toFinset, Multiset.mem_add] at hx
      exact hx.elim (hA x) (hB x)
    have h2 := (mul_eq_zero.1 h0).resolve_right hx0
    exact_mod_cast sub_eq_zero.1 h2
  · have h1 : x ∉ A := fun h' => hx (hSA (by simpa using h'))
    have h2 : x ∉ B := fun h' => hx (hSB (by simpa using h'))
    rw [Multiset.count_eq_zero_of_notMem h1, Multiset.count_eq_zero_of_notMem h2]

theorem power_sum_bind {K : Type} [Field K] (A B : Multiset K) (r : ℕ) :
    (((A.bind fun x => B.map (x * ·))).map (· ^ r)).sum = (A.map (· ^ r)).sum * (B.map (· ^ r)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
      Multiset.sum_cons, ih, add_mul, Multiset.map_map]
    congr 1
    simp [mul_pow, Multiset.sum_map_mul_left]

theorem card_bind_mul {K : Type} [Field K] (A B : Multiset K) :
    Multiset.card (A.bind fun x => B.map (x * ·)) = Multiset.card A * Multiset.card B := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_bind, ih, add_mul, add_comm]

theorem card_of_power_sum_mul {K : Type} [Field K] [CharZero K] (A B : Multiset K)
    (hA : ∀ x ∈ A, x ≠ 0) (hB : ∀ x ∈ B, x ≠ 0) (γ : K) (hγ : γ ≠ 0)
    (h : ∀ r : ℕ, 1 ≤ r → (A.map (· ^ r)).sum * (B.map (· ^ r)).sum = γ ^ r) :
    Multiset.card A = 1 ∧ Multiset.card B = 1 := by
  have hC : (A.bind fun x => B.map (x * ·)) = {γ} := by
    refine eq_of_power_sums _ _ (fun r hr => ?_) (fun z hz => ?_) (fun z hz => ?_)
    · rw [power_sum_bind, h r hr]; simp
    · obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      exact mul_ne_zero (hA x hx) (hB y hy)
    · rw [Multiset.mem_singleton.1 hz]; exact hγ
  have hc : Multiset.card A * Multiset.card B = 1 := by
    rw [← card_bind_mul, hC]; simp
  exact ⟨Nat.dvd_one.1 (Dvd.intro _ hc), Nat.dvd_one.1 (Dvd.intro_left _ hc)⟩

end DworkFamily.DworkGeometryAllRanks.PowerSumVandermonde
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace T
def DiagonalAutTrivialOffMiddle : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [FiniteDimensional ℚ k]
  (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)) (v : UnitarySimilitudeShimura.Over k w) (M m : ℕ)
  (a : Fin (M + 1) → UnitarySimilitudeShimura.LocalizedIntegers w) (X : UnitarySimilitudeShimura.SmallScheme₃) (i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)) (α : X ⟶ X) (j₀ : Fin (M + 1))
  (ζ : (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ), 2 ≤ M → 0 < m → IsUnit (m : UnitarySimilitudeShimura.LocalizedIntegers w) → (∀ k, IsUnit (a k)) → (l : Zb) ∉ v.P →
  Hyp M (fermatDiagonalForm M m a) i → ζ ^ m = 1 →
  (∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) b (φ : .of (UnitarySimilitudeShimura.LocalizedIntegers w) ⟶ B), IsHomogeneousCoords (g ≫ i) b →
    g ≫ i ≫ ProjSpace.π _ M = Spec.map φ →
    IsHomogeneousCoords (g ≫ α ≫ i) (fun k => φ.hom ((Function.update (fun _ => (1 : (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ)) j₀ ζ k : UnitarySimilitudeShimura.LocalizedIntegers w)) * b k)) →
  ∀ (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M) (r : ℕ), r ≠ M - 1 →
    (EtaleCohomologyTheory.W l).pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α hα) r = LinearMap.id
def FermatJacobiSumProperties : Prop := ∀ (m s : ℕ) (a : Fin s → ZMod m) (P : Ideal Zb) (Q : ℕ), 0 < m → 2 ≤ s → P.IsMaximal →
  (m : Zb) ∉ P → (∃ p r : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧ 0 < r ∧ Q = p ^ r) → Q ≡ 1 [MOD m] → ∑ i, a i = 0 →
  ((∀ i, a i ≠ 0) → DworkFamily.fermatJacobiTwistedCount m s a P Q * DworkFamily.fermatJacobiTwistedCount m s (-a) P Q = (Q : Qb) ^ (s - 2) ∧ DworkFamily.fermatJacobiTwistedCount m s a P Q ≠ 0) ∧
  ((∃ i, a i = 0) → (∃ i, a i ≠ 0) → DworkFamily.fermatJacobiTwistedCount m s a P Q = 0)
def PowerSumsDetermineMultiset₃ : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : Multiset K),
  ((∀ r : ℕ, 1 ≤ r → (A.map (· ^ r)).sum = (B.map (· ^ r)).sum) → (∀ x ∈ A, x ≠ 0) → (∀ x ∈ B, x ≠ 0) → A = B) ∧
  ∀ γ : K, γ ≠ 0 → (∀ r : ℕ, 1 ≤ r → (A.map (· ^ r)).sum * (B.map (· ^ r)).sum = γ ^ r) →
    A.card = 1 ∧ B.card = 1
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra

instance muFin (m : ℕ) [NeZero m] : Fintype (rootsOfUnity m Qb) := Fintype.ofFinite _

def chi {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) {m M : ℕ} (a : Fin (M + 1) → ZMod m)
    (ξ : Fin (M + 1) → rootsOfUnity m Qb) : Ql l :=
  ∏ i, j (((ξ i : Qbˣ) : Qb)) ^ (a i).val

structure FermatCohomologyData₂ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (m M : ℕ) [NeZero m] where
  V : Type
  [addCommGroup₂ : AddCommGroup V]
  [mod : Module ℚ_[l] V]
  fin : Module.Finite ℚ_[l] V
  ρ : (Fin (M + 1) → rootsOfUnity m Qb) →* Module.End ℚ_[l] V
  gal : G →* Module.End ℚ_[l] V
  gal_ρ : ∀ (g : G) (ξ ξ' : Fin (M + 1) → rootsOfUnity m Qb),
    (∀ i, g ((ξ i : Qbˣ) : Qb) = ((ξ' i : Qbˣ) : Qb)) → gal g * ρ ξ = ρ ξ' * gal g
  cont : ∀ (x : V) (u : Module.Dual ℚ_[l] V), ContinuousOn (fun g => u (gal g x)) (Gal (cyc m))
  unr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (m : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal (cyc m), gal g = 1
  tr : ∀ (a : Fin (M + 1) → ZMod m) (P : Ideal Zb) (φ : G) (r : ℕ), P.IsMaximal → (l : Zb) ∉ P → (m : Zb) ∉ P →
    IsFrob (cyc m) P φ → 1 ≤ r → (∃ i, a i ≠ 0) → ∑ i, a i = 0 →
    (-1) ^ (M - 1) * ∑ ξ, chi j a ξ *
        algebraMap ℚ_[l] (Ql l) (LinearMap.trace ℚ_[l] V (ρ ξ * gal (φ⁻¹ ^ r))) =
      (m : Ql l) ^ (M + 1) * j (DworkFamily.fermatJacobiTwistedCount m (M + 1) a P (GaloisComparison.qq (cyc m) P ^ r))
  b : V →ₗ[ℚ_[l]] V →ₗ[ℚ_[l]] ℚ_[l]
  b_nondegenerate : ∀ x, (∀ y, b x y = 0) → x = 0
  b_ρ : ∀ ξ x y, b (ρ ξ x) (ρ ξ y) = b x y
  b_gal : ∀ (g : G) x y, eps l g ^ (M - 1) * algebraMap ℚ_[l] (Ql l) (b (gal g x) (gal g y)) =
    algebraMap ℚ_[l] (Ql l) (b x y)
  cris : ∀ (P : Ideal Zb) (r : Rep 1 (Ol l)), P.IsMaximal → (l : Zb) ∈ P → IsRep (loc (cyc m) P) r →
    UnitarySimilitudeShimura.SubQ (loc (cyc m) P) (fun g => gal g) (gen r) → TameTaylorWilesSystems.Box 1 (M - 1) (cyc m) P r

attribute [instance] FermatCohomologyData₂.addCommGroup₂ FermatCohomologyData₂.mod

def Eff {R R' : Type} [CommRing R] [CommRing R'] {M : ℕ} {X X' : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M))
    (i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)) (ψ : R' →+* R) (ξ : Fin (M + 1) → R) (α : X ⟶ X') : Prop :=
  α ≫ i' ≫ ProjSpace.π R' M = i ≫ ProjSpace.π R M ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ ∧
  ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) a (φ : .of R ⟶ B), IsHomogeneousCoords (g ≫ i) a →
    g ≫ i ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ α ≫ i') (fun k => φ.hom (ξ k) * a k)

def gr {k : Fld} {w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)} {X : UnitarySimilitudeShimura.SmallScheme₃}
    (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (α : X ⟶ X) (h : α ≫ f = f) : UnitarySimilitudeShimura.IntegralCorrespondence f where
  C := X
  g := f
  c₁ := α
  c₂ := 𝟙 X
  h₁ := h
  h₂ := Category.id_comp f
  fin := inferInstance
  fe := by
    have e : UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (𝟙 X) (Category.id_comp f) = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [UnitarySimilitudeShimura.bcMap]
    rw [e]
    exact ⟨inferInstance, inferInstance⟩

namespace T
def JacobiCharsOfFermatCohomology : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l),
  (∀ (m M : ℕ) [NeZero m], ¬ l ∣ m → 1 ≤ M → Nonempty (FermatCohomologyData₂ l j m M)) → Nonempty (DworkFamily.Jac l j)
def FermatPointLifting₂ : Prop := ∀ (k : Fld) [FiniteDimensional ℚ k]
  (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)) (v : UnitarySimilitudeShimura.Over k w) (M m : ℕ)
  (X : UnitarySimilitudeShimura.SmallScheme₃) (i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)), 1 ≤ M → 0 < m → (m : Zb) ∉ v.P →
  Hyp M (fermatDiagonalForm M m (fun _ => 1)) i →
  ∃ s : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes → UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w), ∀ z, v.Red (s z) z
def LefschetzNumberAffineCountAllRanks : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [FiniteDimensional ℚ k]
  (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)) (v : UnitarySimilitudeShimura.Over k w) (M m : ℕ)
  (X : UnitarySimilitudeShimura.SmallScheme₃) (i : X ⟶ Proj (HomogeneousGrading₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M)) (ξ : Fin (M + 1) → (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ) (η : Fin (M + 1) → Zb) (α : X ⟶ X)
  (hα : α ≫ i ≫ ProjSpace.π _ M = i ≫ ProjSpace.π _ M)
  (s : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) v.toRes → UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π _ M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (r Q : ℕ),
  1 ≤ M → 0 < m → (m : Zb) ∉ v.P → Hyp M (fermatDiagonalForm M m (fun _ => 1)) i →
  Eff i i (RingHom.id _) (fun k => (ξ k : UnitarySimilitudeShimura.LocalizedIntegers w)) α → (∀ k, (η k : Qb) * UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k) = 1) →
  (∀ k, η k ^ m = 1) → (∀ z, v.Red (s z) z) → 1 ≤ r → Q = Nat.card (NumberField.RingOfIntegers k ⧸ w.asIdeal) ^ r →
  Q ≡ 1 [MOD m] →
  (∑ᶠ z, (((gr _ α hα).cnt v (s z) (fun z' => v.Fr r z' z) : ℕ) : ℚ_[l])) * ((Q : ℚ_[l]) - 1) =
    (Nat.card {x : Fin (M + 1) → Zb ⧸ v.P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
      ∀ i, x i ^ Q = Ideal.Quotient.mk v.P (η i) * x i} : ℚ_[l])
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatCohomologyPairing
variable {R R' R'' A : Type} [CommRing R] [CommRing R'] [CommRing R''] [CommRing A] {M : ℕ}
  {X X' X'' T : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)} {i'' : X'' ⟶ Proj (HomogeneousGrading₂ R'' M)}

theorem Eff.uniq [Mono i'] {ψ : R' →+* R} {ξ : Fin (M + 1) → R} {α β : X ⟶ X'}
    (h : Eff i i' ψ ξ α) (h' : Eff i i' ψ ξ β) : α = β := by
  refine ext_loc _ _ fun x => ?_
  obtain ⟨B, g, a, h1, h2, h3⟩ := HypersurfaceAutomorphismAnyRank.nb i x
  refine ⟨_, g, h1, h2, ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ i ≫ ProjSpace.π R M)
  have c := h.2 B g a φ h3 hφ.symm
  have c' := h'.2 B g a φ h3 hφ.symm
  have e : (g ≫ α ≫ i') ≫ ProjSpace.π R' M = (g ≫ β ≫ i') ≫ ProjSpace.π R' M := by
    simp only [Category.assoc, h.1, h'.1]
  have := IsHomogeneousCoords.uniq c c' e
  rw [← cancel_mono i']
  simpa only [Category.assoc] using this

theorem Eff.comp {ψ : R' →+* R} {ξ : Fin (M + 1) → R} {α : X ⟶ X'} {ψ' : R'' →+* R'} {ξ' : Fin (M + 1) → R'}
    {β : X' ⟶ X''} (h : Eff i i' ψ ξ α) (h' : Eff i' i'' ψ' ξ' β) :
    Eff i i'' (ψ.comp ψ') (fun k => ξ k * ψ (ξ' k)) (α ≫ β) := by
  refine ⟨?_, fun B g a φ c e => ?_⟩
  · simp only [Category.assoc]
    rw [h'.1, reassoc_of% h.1]
    simp only [UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  · have c1 := h.2 B g a φ c e
    have e1 : (g ≫ α) ≫ i' ≫ ProjSpace.π R' M = Spec.map (CommRingCat.ofHom ψ ≫ φ) := by
      rw [Category.assoc, h.1, ← Category.assoc g, ← Category.assoc, Category.assoc g, e, Spec.map_comp]
    have c2 := h'.2 B (g ≫ α) _ (CommRingCat.ofHom ψ ≫ φ) (by simpa only [Category.assoc] using c1) e1
    have : (fun k => φ.hom (ξ k * ψ (ξ' k)) * a k) =
        fun k => (CommRingCat.ofHom ψ ≫ φ).hom (ξ' k) * (φ.hom (ξ k) * a k) := by
      funext k
      simp only [map_mul, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
      ring
    rw [this]
    simpa only [Category.assoc] using c2

theorem Eff.id' : Eff i i (RingHom.id R) (fun _ => 1) (𝟙 X) := by
  refine ⟨?_, fun B g a φ c e => ?_⟩
  · have : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id R) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]
    rw [this]; simp
  · simpa using c

theorem eff_aut {F : MvPolynomial (Fin (M + 1)) R} (h : Hyp M F i) (ξ : Fin (M + 1) → Rˣ) (v : Rˣ)
    (hv : ∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B),
      eval₂Hom φ (fun k => φ (ξ k) * a k) F = φ v * eval₂Hom φ a F) :
    ∃ α : X ⟶ X, IsIso α ∧ Eff i i (RingHom.id R) (fun k => (ξ k : R)) α := by
  obtain ⟨α, h1, h2, h3⟩ := aut R M F X i ξ 1 v h (by simpa using hv)
  refine ⟨α, h1, ?_, fun B g a φ c e => ?_⟩
  · have : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id R) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]
    rw [this, h2]; simp
  · simpa using h3 B g a φ c e

theorem eff_of_eff_pullback_fst {F : MvPolynomial (Fin (M + 1)) R} (h : Hyp M F i) (ψ : R →+* A) :
    ∃ i₂ : UnitarySimilitudeShimura.bc (i ≫ ProjSpace.π R M) ψ ⟶ Proj (HomogeneousGrading₂ A M), Hyp M (MvPolynomial.map ψ F) i₂ ∧
      i₂ ≫ ProjSpace.π A M = pullback.snd _ _ ∧ Eff i₂ i ψ (fun _ => 1) (pullback.fst _ _) ∧
      ∀ {R₂ : Type} [CommRing R₂] {T : Scheme.{0}} (iT : T ⟶ Proj (HomogeneousGrading₂ R₂ M)) (θ : A →+* R₂) (ξ : Fin (M + 1) → R₂)
        (t : T ⟶ UnitarySimilitudeShimura.bc (i ≫ ProjSpace.π R M) ψ), t ≫ pullback.snd _ _ = iT ≫ ProjSpace.π R₂ M ≫ UnitarySimilitudeShimura.spectrumMap₂ θ →
        Eff iT i (θ.comp ψ) ξ (t ≫ pullback.fst _ _) → Eff iT i₂ θ ξ t := by
  obtain ⟨i₂, h1, h2, h3⟩ := bc R A M F X i ψ h
  have cond : pullback.fst (i ≫ ProjSpace.π R M) (UnitarySimilitudeShimura.spectrumMap₂ ψ) ≫ i ≫ ProjSpace.π R M =
      pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ := pullback.condition
  obtain ⟨μ, m1, m2⟩ := HypersurfaceAutomorphismAnyRank.gl (A := A) (pullback.fst (i ≫ ProjSpace.π R M) (UnitarySimilitudeShimura.spectrumMap₂ ψ) ≫ i) (pullback.snd _ _)
    (fun B _ a => a) (fun _ _ _ _ _ => rfl) (fun _ _ _ h => h) (fun _ _ _ _ _ => rfl)
  have mu : i₂ = μ := ext_loc _ _ fun x => by
    obtain ⟨B, g, a, u1, u2, u3⟩ := HypersurfaceAutomorphismAnyRank.nb i₂ x
    refine ⟨_, g, u1, u2, ?_⟩
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ pullback.snd (i ≫ ProjSpace.π R M) (UnitarySimilitudeShimura.spectrumMap₂ ψ))
    have := m2 B g a φ (by simpa only [Category.assoc] using h3 B g a u3) hφ.symm
    exact IsHomogeneousCoords.uniq u3 this (by simp only [Category.assoc, h2, m1])
  refine ⟨i₂, h1, h2, ⟨?_, fun B g a φ c e => ?_⟩, ?_⟩
  · rw [cond, ← Category.assoc i₂, h2]
  · have : (fun k => φ.hom (1 : A) * a k) = a := by funext k; simp
    simp only [this] at *
    exact h3 B g a c
  · intro R₂ _ T iT θ ξ t e1 e2
    refine ⟨by rw [h2, e1], fun B g a φ c e => ?_⟩
    have c1 := e2.2 B g a φ c e
    rw [mu]
    have := m2 B (g ≫ t) _ (CommRingCat.ofHom θ ≫ φ) (by simpa only [Category.assoc] using c1)
      (by rw [Category.assoc, e1, ← Category.assoc g, ← Category.assoc, Category.assoc g, e, Spec.map_comp])
    simpa only [Category.assoc] using this
end FermatCohomologyPairing
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatCohomologyPairing
variable {R A : Type} [CommRing R] [CommRing A] {M m : ℕ} {X : Scheme.{0}}

structure HypersurfaceBaseChange₂ (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (ψ : R →+* A) where
  i₂ : UnitarySimilitudeShimura.bc (i ≫ ProjSpace.π R M) ψ ⟶ Proj (HomogeneousGrading₂ A M)
  mono : Mono i₂
  snd : i₂ ≫ ProjSpace.π A M = pullback.snd _ _
  fst : Eff i₂ i ψ (fun _ => 1) (pullback.fst _ _)
  lift : ∀ {R₂ : Type} [CommRing R₂] {T : Scheme.{0}} (iT : T ⟶ Proj (HomogeneousGrading₂ R₂ M)) (θ : A →+* R₂) (ξ : Fin (M + 1) → R₂)
    (t : T ⟶ UnitarySimilitudeShimura.bc (i ≫ ProjSpace.π R M) ψ), t ≫ pullback.snd _ _ = iT ≫ ProjSpace.π R₂ M ≫ UnitarySimilitudeShimura.spectrumMap₂ θ →
    Eff iT i (θ.comp ψ) ξ (t ≫ pullback.fst _ _) → Eff iT i₂ θ ξ t

attribute [instance] HypersurfaceBaseChange₂.mono

theorem exists_hypersurfaceBaseChange₂ {F : MvPolynomial (Fin (M + 1)) R} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} (h : Hyp M F i) (ψ : R →+* A) :
    ∃ B : HypersurfaceBaseChange₂ i ψ, Hyp M (MvPolynomial.map ψ F) B.i₂ := by
  obtain ⟨i₂, h1, h2, h3, h4⟩ := eff_of_eff_pullback_fst h ψ
  have := h1.1
  exact ⟨⟨i₂, inferInstance, h2, h3, fun iT θ ξ t e f => h4 iT θ ξ t e f⟩, h1⟩

theorem map_fermatForm (ψ : R →+* A) : MvPolynomial.map ψ (fermatDiagonalForm M m (fun _ => (1 : R))) = fermatDiagonalForm M m (fun _ => (1 : A)) := by
  simp [fermatDiagonalForm, map_sum]

theorem eval_fermatForm_substitution (ξ : Fin (M + 1) → Rˣ) (h : ∀ k, ξ k ^ m = 1) (B : Type) [CommRing B] (φ : R →+* B)
    (a : Fin (M + 1) → B) : eval₂Hom φ (fun k => φ (ξ k) * a k) (fermatDiagonalForm M m (fun _ => (1 : R))) =
      φ ((1 : Rˣ) : R) * eval₂Hom φ a (fermatDiagonalForm M m (fun _ => (1 : R))) := by
  simp only [fermatDiagonalForm, map_sum, map_mul, map_pow, eval₂Hom_X', eval₂Hom_C, Units.val_one, map_one, one_mul, mul_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow, ← Units.val_pow_eq_pow_val, h k]
  simp

section GaloisMap₂
variable {Y : UnitarySimilitudeShimura.SmallScheme₃} {f : Y ⟶ UnitarySimilitudeShimura.Sp R} {φ : R →+* A} {σ : A →+* A}

theorem galMap_fst (h : σ.comp φ = φ) : UnitarySimilitudeShimura.galMap f φ σ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp [UnitarySimilitudeShimura.galMap, h, pullback.map]
  exact pullback.lift_fst _ _ _

theorem galMap_snd (h : σ.comp φ = φ) : UnitarySimilitudeShimura.galMap f φ σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ σ := by
  simp [UnitarySimilitudeShimura.galMap, h, pullback.map]
  exact pullback.lift_snd _ _ _
end GaloisMap₂

section tower
variable {X₀ : Scheme.{0}} {i₀ : X₀ ⟶ Proj (HomogeneousGrading₂ ℤ M)}
variable (toQ : A →+* Qb) (mA : HypersurfaceBaseChange₂ i₀ (Int.castRingHom A)) (mQ : HypersurfaceBaseChange₂ i₀ (Int.castRingHom Qb)) (B : HypersurfaceBaseChange₂ mA.i₂ toQ)

theorem specMap_comp_intCast₂ : UnitarySimilitudeShimura.spectrumMap₂ toQ ≫ UnitarySimilitudeShimura.spectrumMap₂ (Int.castRingHom A) = UnitarySimilitudeShimura.spectrumMap₂ (Int.castRingHom Qb) := by
  have : Int.castRingHom Qb = toQ.comp (Int.castRingHom A) := RingHom.ext_int _ _
  rw [this, UnitarySimilitudeShimura.spectrumMap₂, UnitarySimilitudeShimura.spectrumMap₂, UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem fst_cond : (pullback.fst (mA.i₂ ≫ ProjSpace.π A M) (UnitarySimilitudeShimura.spectrumMap₂ toQ) ≫ pullback.fst (i₀ ≫ ProjSpace.π ℤ M)
    (UnitarySimilitudeShimura.spectrumMap₂ (Int.castRingHom A))) ≫ i₀ ≫ ProjSpace.π ℤ M =
    pullback.snd (mA.i₂ ≫ ProjSpace.π A M) (UnitarySimilitudeShimura.spectrumMap₂ toQ) ≫ UnitarySimilitudeShimura.spectrumMap₂ (Int.castRingHom Qb) := by
  rw [Category.assoc, pullback.condition, mA.snd.symm, ← specMap_comp_intCast₂ toQ, ← Category.assoc, pullback.condition, Category.assoc]

def tau : UnitarySimilitudeShimura.bc (mA.i₂ ≫ ProjSpace.π A M) toQ ⟶ UnitarySimilitudeShimura.bc (i₀ ≫ ProjSpace.π ℤ M) (Int.castRingHom Qb) :=
  pullback.lift _ _ (fst_cond toQ mA)

def tauInv : UnitarySimilitudeShimura.bc (i₀ ≫ ProjSpace.π ℤ M) (Int.castRingHom Qb) ⟶ UnitarySimilitudeShimura.bc (mA.i₂ ≫ ProjSpace.π A M) toQ :=
  pullback.lift (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ toQ) (by
    rw [pullback.condition, Category.assoc, specMap_comp_intCast₂])) (pullback.snd _ _) (by
    rw [mA.snd]; exact pullback.lift_snd _ _ _)

theorem tau_fst : tau toQ mA ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
theorem tau_snd : tau toQ mA ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
theorem inv_snd : tauInv toQ mA ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
theorem inv_fst_fst : tauInv toQ mA ≫ pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [← Category.assoc, tauInv, pullback.lift_fst]; exact pullback.lift_fst _ _ _
theorem inv_fst_snd : tauInv toQ mA ≫ pullback.fst _ _ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ toQ := by
  rw [← Category.assoc, tauInv, pullback.lift_fst]; exact pullback.lift_snd _ _ _

theorem tau_iso : IsIso (tau toQ mA) := by
  refine ⟨tauInv toQ mA, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, inv_fst_fst, tau_fst, Category.id_comp]
      · simp only [Category.assoc, inv_fst_snd, Category.id_comp]
        rw [reassoc_of% (tau_snd toQ mA), ← pullback.condition, ← mA.snd]
    · simp only [Category.assoc, inv_snd, tau_snd, Category.id_comp]
  · apply pullback.hom_ext
    · simp only [Category.assoc, tau_fst, inv_fst_fst, Category.id_comp]
    · simp only [Category.assoc, tau_snd, inv_snd, Category.id_comp]

theorem tau_eff : Eff B.i₂ mQ.i₂ (RingHom.id _) (fun _ => 1) (tau toQ mA) := by
  refine mQ.lift _ _ _ _ ?_ ?_
  · have : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id Qb) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]
    rw [this, Category.comp_id, B.snd]; exact tau_snd toQ mA
  · have e := Eff.comp B.fst mA.fst
    have e2 : (RingHom.id Qb).comp (Int.castRingHom Qb) = toQ.comp (Int.castRingHom A) := RingHom.ext_int _ _
    rw [e2]
    simp only [map_one, mul_one] at e
    rw [tau_fst]
    simpa using e

theorem tau_gal {g : Qb →+* Qb} (hg : g.comp toQ = toQ) :
    UnitarySimilitudeShimura.galMap (mA.i₂ ≫ ProjSpace.π A M) toQ g ≫ tau toQ mA =
      tau toQ mA ≫ UnitarySimilitudeShimura.galMap (i₀ ≫ ProjSpace.π ℤ M) (Int.castRingHom Qb) g := by
  have hz : g.comp (Int.castRingHom Qb) = Int.castRingHom Qb := RingHom.ext_int _ _
  apply pullback.hom_ext
  · rw [Category.assoc, tau_fst, Category.assoc, galMap_fst hz, tau_fst, reassoc_of% (galMap_fst hg)]
  · rw [Category.assoc, tau_snd, Category.assoc, galMap_snd hz, galMap_snd hg, reassoc_of% (tau_snd toQ mA)]
end tower
end FermatCohomologyPairing
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace SymmetrisedCharLattice

section scheme
variable {R : Type} [CommRing R] {M : ℕ}

theorem exists_dworkHypersurface₂ (hM : 1 ≤ M) (c τ : R) :
    ∃ (X : Scheme.{0}) (i : X ⟶ Proj (HomogeneousGrading₂ R M)), Hyp M (dwF M c τ) i :=
  hyp R M (M + 1) _ (Nat.succ_pos _) ((dworkFormJacobianCriterion_holds₂ R M hM).1 c τ).1
def dwX (hM : 1 ≤ M) (c τ : R) : Scheme.{0} := (exists_dworkHypersurface₂ hM c τ).choose
def dwI (hM : 1 ≤ M) (c τ : R) : dwX hM c τ ⟶ Proj (HomogeneousGrading₂ R M) := (exists_dworkHypersurface₂ hM c τ).choose_spec.choose
theorem dwH (hM : 1 ≤ M) (c τ : R) : Hyp M (dwF M c τ) (dwI hM c τ) :=
  (exists_dworkHypersurface₂ hM c τ).choose_spec.choose_spec
def dworkStructureMapAllRanks (hM : 1 ≤ M) (c τ : R) : dwX hM c τ ⟶ UnitarySimilitudeShimura.Sp R := dwI hM c τ ≫ ProjSpace.π R M

theorem map_dworkForm₂ {A : Type} [CommRing A] (φ : R →+* A) (c τ : R) :
    MvPolynomial.map φ (dwF M c τ) = dwF M (φ c) (φ τ) := by
  simp only [dwF, map_sub, map_sum, map_mul, map_pow, map_prod, MvPolynomial.map_C, MvPolynomial.map_X, map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

def IsSub {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (ξ : Fin (M + 1) → R) (p : Equiv.Perm (Fin (M + 1)))
    (α : X ⟶ X) : Prop :=
  IsIso α ∧ α ≫ i ≫ ProjSpace.π R M = i ≫ ProjSpace.π R M ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) a (φ : .of R ⟶ B), IsHomogeneousCoords (g ≫ i) a →
      g ≫ i ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ α ≫ i) (fun k => φ.hom (ξ k) * a (p k))
def sm {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (ξ : Fin (M + 1) → R) (p : Equiv.Perm (Fin (M + 1))) : X ⟶ X :=
  if h : ∃ α, IsSub i ξ p α then h.choose else 𝟙 X
def pm (M : ℕ) (b : ZMod (M + 1)) : Equiv.Perm (Fin (M + 1)) :=
  if h : IsUnit b then ((ZMod.finEquiv (M + 1)).toEquiv.trans (Units.mulLeft h.unit)).trans
    (ZMod.finEquiv (M + 1)).symm.toEquiv else 1
theorem finEquiv_eq_natCast_val (k : Fin (M + 1)) : ZMod.finEquiv (M + 1) k = (k.val : ZMod (M + 1)) := by
  exact (ZMod.natCast_zmod_val (ZMod.finEquiv (M + 1) k)).symm
theorem natCast_mulPerm_val {b : ZMod (M + 1)} (h : IsUnit b) (k : Fin (M + 1)) :
    (((pm M b k).val : ℕ) : ZMod (M + 1)) = b * (k.val : ZMod (M + 1)) := by
  rw [← finEquiv_eq_natCast_val, ← finEquiv_eq_natCast_val, pm, dif_pos h]
  simp [Units.mulLeft]
theorem mulPerm_zero₃ (b : ZMod (M + 1)) : pm M b 0 = 0 := by
  unfold pm
  split_ifs with h
  · simp [Units.mulLeft]
  · rfl
end scheme

variable (l : ℕ) [Fact l.Prime]

abbrev V (X : Scheme.{0}) (r : ℕ) : Type := Ql l ⊗[ℚ_[l]] (EtaleCohomologyTheory.W l).H X r
def pb {X Y : Scheme.{0}} (f : X ⟶ Y) (r : ℕ) : V l Y r →ₗ[Ql l] V l X r :=
  ((EtaleCohomologyTheory.W l).pull f r).baseChange (Ql l)
def Lat (X : Scheme.{0}) (r : ℕ) : Submodule (Ol l) (V l X r) :=
  Submodule.span (Ol l) {v | ∃ t : EtaleCohomologyTheory.IntegralAdicCohomology l X r, v = (1 : Ql l) ⊗ₜ[ℚ_[l]]
    (show (EtaleCohomologyTheory.W l).H X r from (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] t)}

section act
variable {M : ℕ}
def DiagonalRootsProdOne (M : ℕ) : Set (Fin (M + 1) → Qb) := {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1}
structure Act (M : ℕ) (X : Scheme.{0}) where
  h : (Fin (M + 1) → Qb) → (X ⟶ X)
  p : ZMod (M + 1) → (X ⟶ X)
  d : Qb → (X ⟶ X)
def hAct {K : Type} [CommRing K] {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ K M)) (θ : Qb →+* K) : Act M X where
  h ξ := sm i (fun k => θ (ξ k)) 1
  p b := sm i (fun _ => 1) (pm M b)
  d z := sm i (Function.update (fun _ => 1) 0 (θ z)) 1

variable {X : Scheme.{0}} (A : Act M X) (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ) (n u r : ℕ)
def diagonalCharValue (ξ : Fin (M + 1) → Qb) : Ql l := ∏ k, j (ξ k) ^ a k
def Ech : V l X r →ₗ[Ql l] V l X r :=
  ((Nat.card (DiagonalRootsProdOne M) : Ql l))⁻¹ • ∑ᶠ (ξ : Fin (M + 1) → Qb) (_ : ξ ∈ DiagonalRootsProdOne M), diagonalCharValue l j a ξ • pb l (A.h ξ) r
def PullbackSymmetrisationAllRanks : V l X r →ₗ[Ql l] V l X r := ∑ m ∈ Finset.range n, pb l (A.p ((u : ZMod (M + 1)) ^ m)) r
def SymmetrisedEigenspaceAllRanks : Submodule (Ql l) (V l X r) := LinearMap.range (PullbackSymmetrisationAllRanks l A n u r ∘ₗ Ech l A j a r)
def SymmetrisedEigenlatticeAllRanks : Submodule (Ol l) (V l X r) := Lat l X r ⊓ (SymmetrisedEigenspaceAllRanks l A j a n u r).restrictScalars (Ol l)
def IsScalingEigenbasis₂ (b : Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlatticeAllRanks l A j a n u r)) : Prop :=
  ∀ z : Qb, z ^ (M + 1) = 1 → ∀ m : Fin n, pb l (A.d z) r (b m : V l X r) =
    (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • (b m : V l X r)
def bs : Option (Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlatticeAllRanks l A j a n u r)) :=
  if h : ∃ b, IsScalingEigenbasis₂ l A j a n u r b then some h.choose
  else if h : Nonempty (Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlatticeAllRanks l A j a n u r)) then some h.some else none
end act

section mat
variable {W : Type} [AddCommGroup W] [Module (Ql l) W]
def Stab (L : Submodule (Ol l) W) (T : W →ₗ[Ql l] W) : Prop := Function.Bijective T ∧ ∀ v, T v ∈ L ↔ v ∈ L
def Stab.eqv {L : Submodule (Ol l) W} {T : W →ₗ[Ql l] W} (h : Stab l L T) : L ≃ₗ[Ol l] L :=
  LinearEquiv.ofBijective ((T.restrictScalars (Ol l)).restrict fun v hv => (h.2 v).2 hv)
    ⟨fun x y e => Subtype.ext (h.1.1 (congrArg Subtype.val e)), fun y => by
      obtain ⟨v, hv⟩ := h.1.2 (y : W)
      exact ⟨⟨v, (h.2 v).1 (hv ▸ y.2)⟩, Subtype.ext hv⟩⟩
def mxB {n : ℕ} {L : Submodule (Ol l) W} (b : Module.Basis (Fin n) (Ol l) L) (T : W →ₗ[Ql l] W) :
    GL (Fin n) (Ol l) :=
  if h : Stab l L T then Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (Stab.eqv l h)) else 1
def mxO {n : ℕ} {L : Submodule (Ol l) W} (b : Option (Module.Basis (Fin n) (Ol l) L)) (T : W →ₗ[Ql l] W) :
    GL (Fin n) (Ol l) := (b.map fun b => mxB l b T).getD 1
end mat

def mat {M : ℕ} {X : Scheme.{0}} (A : Act M X) (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ) (n u r : ℕ)
    (T : V l X r →ₗ[Ql l] V l X r) : GL (Fin n) (Ol l) := mxO l (bs l A j a n u r) T

section fibre
variable {M : ℕ} (hM : 1 ≤ M) (n u : ℕ)
def k0 (c τ : Qb) : Fld := DworkFamily.K0 (M + 1) n u ⊔ IntermediateField.adjoin ℚ {c, τ}
theorem c_mem (c τ : Qb) : c ∈ k0 (M := M) n u c τ :=
  (le_sup_right : _ ≤ k0 (M := M) n u c τ) (IntermediateField.subset_adjoin _ _ (by simp))
theorem t_mem (c τ : Qb) : τ ∈ k0 (M := M) n u c τ :=
  (le_sup_right : _ ≤ k0 (M := M) n u c τ) (IntermediateField.subset_adjoin _ _ (by simp))
abbrev fX (c τ : Qb) : Scheme.{0} :=
  dwX (R := k0 (M := M) n u c τ) hM ⟨c, c_mem n u c τ⟩ ⟨τ, t_mem n u c τ⟩
abbrev ff (c τ : Qb) : fX hM n u c τ ⟶ UnitarySimilitudeShimura.Sp (k0 (M := M) n u c τ) := dworkStructureMapAllRanks hM _ _
abbrev fe (c τ : Qb) : k0 (M := M) n u c τ →+* Qb := algebraMap _ Qb
abbrev geometricDworkFibreAllRanks (c τ : Qb) : Scheme.{0} := UnitarySimilitudeShimura.bc (ff hM n u c τ) (fe (M := M) n u c τ)
theorem exists_dworkFibre_baseChange (c τ : Qb) : ∃ B : FermatCohomologyPairing.HypersurfaceBaseChange₂ (dwI hM (R := k0 (M := M) n u c τ) ⟨c, c_mem n u c τ⟩ ⟨τ, t_mem n u c τ⟩)
    (fe (M := M) n u c τ), Hyp M (dwF M c τ) B.i₂ := by
  obtain ⟨B, h⟩ := FermatCohomologyPairing.exists_hypersurfaceBaseChange₂ (dwH hM ⟨c, c_mem n u c τ⟩ ⟨τ, t_mem n u c τ⟩) (fe (M := M) n u c τ)
  rw [map_dworkForm₂] at h
  exact ⟨B, h⟩
def dworkFibreBaseChangeDataAllRanks (c τ : Qb) : FermatCohomologyPairing.HypersurfaceBaseChange₂ (dwI hM (R := k0 (M := M) n u c τ) ⟨c, c_mem n u c τ⟩ ⟨τ, t_mem n u c τ⟩)
    (fe (M := M) n u c τ) := (exists_dworkFibre_baseChange hM n u c τ).choose
def iq (c τ : Qb) : geometricDworkFibreAllRanks hM n u c τ ⟶ Proj (HomogeneousGrading₂ Qb M) := (dworkFibreBaseChangeDataAllRanks hM n u c τ).i₂
theorem iqH (c τ : Qb) : Hyp M (dwF M c τ) (iq hM n u c τ) := (exists_dworkFibre_baseChange hM n u c τ).choose_spec
def gm (c τ : Qb) (g : G) : geometricDworkFibreAllRanks hM n u c τ ⟶ geometricDworkFibreAllRanks hM n u c τ :=
  UnitarySimilitudeShimura.galMap (ff hM n u c τ) (fe (M := M) n u c τ) (g : Qb →+* Qb)
variable (j : Qb →+* Ql l)
def fA (c τ : Qb) : Act M (geometricDworkFibreAllRanks hM n u c τ) := hAct (iq hM n u c τ) (RingHom.id Qb)
def fm (c τ : Qb) (T : V l (geometricDworkFibreAllRanks hM n u c τ) (M - 1) →ₗ[Ql l] V l (geometricDworkFibreAllRanks hM n u c τ) (M - 1)) : GL (Fin n) (Ol l) :=
  mat l (fA hM n u c τ) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) T
def R (c τ : Qb) : AutomorphyLiftingStatement.Rep n (Ol l) := fun g =>
  if c ≠ 0 ∧ τ ^ (M + 1) ≠ c then fm l hM n u j c τ (pb l (gm hM n u c τ g) (M - 1)) else 1
def V0 (σ : G) (z : Qb) : GL (Fin n) (Ol l) :=
  fm l hM n u j 1 0 (pb l ((fA hM n u 1 0).d z⁻¹) (M - 1) ∘ₗ pb l (gm hM n u 1 0 σ) (M - 1))
end fibre
end SymmetrisedCharLattice
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
variable {l : ℕ} [Fact l.Prime]

theorem pull_bij {X Y : SmallScheme₂} (g : X ⟶ Y) (i : ℕ)
    (h : ∀ n, Function.Bijective (puL (ZMod (l ^ (n + 1))) g (i : ℤ))) (n : ℕ) :
    Function.Bijective (ConstantSheafCohomology.pull g (Zn l n) i) := by
  cases n with
  | zero =>
    have := TorsionEtaleCohomology.sub_zero (l := l) (X := X) i
    have := TorsionEtaleCohomology.sub_zero (l := l) (X := Y) i
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n =>
    have e : ∀ y, levelCohomologyEquiv X (n + 1) i (ConstantSheafCohomology.pull g (Zn l (n + 1)) i y) = puL _ g i (levelCohomologyEquiv Y (n + 1) i y) :=
      fun y => levelCohomologyEquiv_pull g (n + 1) i y
    constructor
    · intro a b hab
      apply (levelCohomologyEquiv Y (n + 1) i).injective
      apply (h n).1
      rw [← e, ← e, hab]
    · intro y
      obtain ⟨z, hz⟩ := (h n).2 (levelCohomologyEquiv X (n + 1) i y)
      obtain ⟨a, rfl⟩ := (levelCohomologyEquiv Y (n + 1) i).surjective z
      exact ⟨a, (levelCohomologyEquiv X (n + 1) i).injective (by rw [e, hz])⟩

theorem adicPullback_bijective {X Y : SmallScheme₂} (g : X ⟶ Y) (i : ℕ) (h : ∀ n, Function.Bijective (ConstantSheafCohomology.pull g (Zn l n) i)) :
    Function.Bijective (adicPullback (l := l) g i) := by
  constructor
  · intro a b hab
    refine Subtype.ext (funext fun n => (h n).1 ?_)
    have := congrArg (fun x => x.1 n) hab
    simpa only [adicPullback, IntegralAdicCohomology.pull_apply] using this
  · intro y
    choose x hx using fun n => (h n).2 (y.1 n)
    have hc : x ∈ IntegralAdicCohomology l Y i := fun n m e => (h m).1 (by
      rw [hx m, ← y.2 n m e, ← hx n]
      exact (ConstantSheafCohomology.pull_map g (Zn.r e) i (x n)))
    refine ⟨⟨x, hc⟩, Subtype.ext (funext fun n => ?_)⟩
    change ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull g (Zn l n) i) ⟨x, hc⟩).1 n = _
    rw [IntegralAdicCohomology.pull_apply]
    exact hx n

theorem iso_lev {X Y : SmallScheme₂} (g : X ⟶ Y) [IsIso g] (n i : ℕ) : Function.Bijective (ConstantSheafCohomology.pull g (Zn l n) i) := by
  have e1 := ConstantSheafCohomology.pull_comp g (inv g) (M := Zn l n) i
  have e2 := ConstantSheafCohomology.pull_comp (inv g) g (M := Zn l n) i
  rw [IsIso.hom_inv_id, ConstantSheafCohomology.pull_id] at e1
  rw [IsIso.inv_hom_id, ConstantSheafCohomology.pull_id] at e2
  exact ⟨fun a b hab => by
      have := congrArg (ConstantSheafCohomology.pull (inv g) (Zn l n) i) hab
      simpa only [← LinearMap.comp_apply, ← e2, LinearMap.id_apply] using this,
    fun y => ⟨ConstantSheafCohomology.pull (inv g) (Zn l n) i y, by
      rw [← LinearMap.comp_apply, ← e1, LinearMap.id_apply]⟩⟩

theorem iso_bij {X Y : SmallScheme₂} (g : X ⟶ Y) [IsIso g] (i : ℕ) : Function.Bijective (adicPullback (l := l) g i) := by
  have e1 := adicPullback_comp (l := l) g (inv g) i
  have e2 := adicPullback_comp (l := l) (inv g) g i
  rw [IsIso.hom_inv_id, adicPullback_id] at e1
  rw [IsIso.inv_hom_id, adicPullback_id] at e2
  exact ⟨fun a b hab => by
      have := congrArg (adicPullback (l := l) (inv g) i) hab
      simpa only [← LinearMap.comp_apply, ← e2, LinearMap.id_apply] using this,
    fun y => ⟨adicPullback (l := l) (inv g) i y, by
      rw [← LinearMap.comp_apply, ← e1, LinearMap.id_apply]⟩⟩

section trait
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] (hl : IsUnit (l : O))
  {d : ℕ} {X : SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp O} (hf : UnitarySimilitudeShimura.SP d f)
include hO hl hf
theorem lev_gen {X' : SmallScheme₂} {f' : X' ⟶ Sp K} {g : X' ⟶ X} (sq : IsPullback g f' f (specMapOfRingHom₂ (algebraMap O K))) (n i : ℕ) :
    Function.Bijective (ConstantSheafCohomology.pull g (Zn l n) i) :=
  pull_bij g i (fun n =>
    (isPush_u_genericFibre (Λ := ZMod (l ^ (n + 1))) (K := K) hl (good_of_smoothProper hl hf n) sq).acyc i i (zero_add _)) n

theorem pull_specialFibre_bijective {X' : SmallScheme₂} {f' : X' ⟶ Sp (IsLocalRing.ResidueField O)} {g : X' ⟶ X}
    (sq : IsPullback g f' f (specMapOfRingHom₂ (IsLocalRing.residue O))) (n i : ℕ) :
    Function.Bijective (ConstantSheafCohomology.pull g (Zn l n) i) :=
  pull_bij g i (fun n =>
    (acycMap_specialFibre (Λ := ZMod (l ^ (n + 1))) (K := K) hl (good_of_smoothProper hl hf n) sq).acyc (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _) i i
      (zero_add _)) n
end trait
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice
variable {R : Type} [CommRing R] {M : ℕ}

theorem eval_dworkForm₂ {B : Type} [CommRing B] (φ : R →+* B) (c τ : R) (a : Fin (M + 1) → B) :
    eval₂Hom φ a (dwF M c τ) =
      ∑ k : Fin (M + 1), (if k = 0 then φ c else 1) * a k ^ (M + 1) - ((M + 1 : ℕ) : B) * φ τ * ∏ k, a k := by
  simp only [dwF, map_sub, map_sum, map_mul, map_pow, map_prod, eval₂Hom_C, eval₂Hom_X', map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem mulPerm_apply_zero (b : ZMod (M + 1)) : pm M b 0 = 0 := by
  unfold pm
  split_ifs with h
  · exact mul_zero _
  · rfl

theorem eval_sub {B : Type} [CommRing B] (φ : R →+* B) (c τ : R) (a : Fin (M + 1) → B) (ξ : Fin (M + 1) → B)
    (p : Equiv.Perm (Fin (M + 1))) (h1 : ∀ k, ξ k ^ (M + 1) = 1) (h2 : ∏ k, ξ k = 1) (h3 : p 0 = 0) :
    eval₂Hom φ (fun k => ξ k * a (p k)) (dwF M c τ) = eval₂Hom φ a (dwF M c τ) := by
  rw [eval_dworkForm₂, eval_dworkForm₂]
  have e1 : ∏ k, (ξ k * a (p k)) = ∏ k, a k := by
    rw [Finset.prod_mul_distrib, h2, one_mul, Equiv.prod_comp p a]
  have e2 : ∀ k, (if k = 0 then φ c else 1) * (ξ k * a (p k)) ^ (M + 1) =
      (if p k = 0 then φ c else 1) * a (p k) ^ (M + 1) := fun k => by
    have : p k = 0 ↔ k = 0 := ⟨fun e => p.injective (e.trans h3.symm), fun e => e ▸ h3⟩
    rw [mul_pow, h1, one_mul]
    simp only [this]
  rw [e1, Finset.sum_congr rfl fun k _ => e2 k,
    Equiv.sum_comp p fun k => (if k = 0 then φ c else 1) * a k ^ (M + 1)]

theorem isSub_substitution_of_prod_eq_one₂ {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {c τ : R} (h : Hyp M (dwF M c τ) i)
    (ξ : Fin (M + 1) → Rˣ) (p : Equiv.Perm (Fin (M + 1))) (h1 : ∀ k, ξ k ^ (M + 1) = 1) (h2 : ∏ k, ξ k = 1)
    (h3 : p 0 = 0) : IsSub i (fun k => (ξ k : R)) p (sm i (fun k => (ξ k : R)) p) := by
  have hx : ∃ α, IsSub i (fun k => (ξ k : R)) p α := by
    obtain ⟨α, a1, a2, a3⟩ := aut R M _ X i ξ p 1 h (fun B _ φ a => by
      rw [Units.val_one, map_one, one_mul]
      refine eval_sub φ c τ a _ p (fun k => ?_) ?_ h3
      · rw [← map_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one, map_one]
      · rw [← map_prod, ← Units.coe_prod, h2, Units.val_one, map_one])
    exact ⟨α, a1, a2, a3⟩
  unfold sm
  rw [dif_pos hx]
  exact hx.choose_spec

def uH (θ : Qb →+* R) (ξ : Fin (M + 1) → Qb) (hξ : ξ ∈ DiagonalRootsProdOne M) (k : Fin (M + 1)) : Rˣ :=
  Units.map θ.toMonoidHom (IsUnit.unit (M := Qb) (Ne.isUnit (a := ξ k) fun e => by
    have h1 : ξ k ^ (M + 1) = 1 := hξ.1 k
    rw [e, zero_pow (Nat.succ_ne_zero M)] at h1
    exact zero_ne_one h1))

theorem isSub_dwork_diagonalAction {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {c τ : R} (h : Hyp M (dwF M c τ) i) (θ : Qb →+* R)
    (ξ : Fin (M + 1) → Qb) (hξ : ξ ∈ DiagonalRootsProdOne M) : IsSub i (fun k => θ (ξ k)) 1 ((hAct i θ).h ξ) := by
  have e : ∀ k, ((uH θ ξ hξ k : Rˣ) : R) = θ (ξ k) := fun k => by simp [uH]
  have := isSub_substitution_of_prod_eq_one₂ h (uH θ ξ hξ) 1 (fun k => Units.ext (by
    rw [Units.val_pow_eq_pow_val, e, ← map_pow, hξ.1 k, map_one, Units.val_one]))
    (Units.ext (by
      rw [Units.coe_prod, Finset.prod_congr rfl fun k _ => e k, ← map_prod, hξ.2, map_one, Units.val_one])) rfl
  simp only [e] at this
  exact this

theorem isSub_dwork_permAction {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {c τ : R} (h : Hyp M (dwF M c τ) i) (θ : Qb →+* R)
    (b : ZMod (M + 1)) : IsSub i (fun _ => 1) (pm M b) ((hAct i θ).p b) := by
  have := isSub_substitution_of_prod_eq_one₂ h (fun _ => 1) (pm M b) (fun k => one_pow _) (by simp) (mulPerm_apply_zero b)
  simp only [Units.val_one] at this
  exact this

theorem IsSub.eff {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))}
    {α : X ⟶ X} (h : IsSub i ξ p α) : Eff i i ξ p α := h.2.2
theorem IsSub.ovr {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))}
    {α : X ⟶ X} (h : IsSub i ξ p α) : LiesOverSpecMap₂ i i (RingHom.id R) α := by
  rw [LiesOverSpecMap₂, h.2.1]
  simp

end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace SymmetrisedCharLattice
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {M : ℕ}
  {X X' X'' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)} {i'' : X'' ⟶ Proj (HomogeneousGrading₂ R'' M)}

def ActsByPermSubstitution (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)) (ψ : R' →+* R) (ξ : Fin (M + 1) → R)
    (p : Equiv.Perm (Fin (M + 1))) (α : X ⟶ X') : Prop :=
  α ≫ i' ≫ ProjSpace.π R' M = i ≫ ProjSpace.π R M ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ ∧
  ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) a (φ : .of R ⟶ B), IsHomogeneousCoords (g ≫ i) a →
    g ≫ i ≫ ProjSpace.π R M = Spec.map φ → IsHomogeneousCoords (g ≫ α ≫ i') (fun k => φ.hom (ξ k) * a (p k))

theorem ActsByPermSubstitution.of_eff {ψ : R' →+* R} {ξ : Fin (M + 1) → R} {α : X ⟶ X'} (h : Eff i i' ψ ξ α) :
    ActsByPermSubstitution i i' ψ ξ 1 α := h

theorem ActsByPermSubstitution.uniq [Mono i'] {ψ : R' →+* R} {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} {α β : X ⟶ X'}
    (h : ActsByPermSubstitution i i' ψ ξ p α) (h' : ActsByPermSubstitution i i' ψ ξ p β) : α = β := by
  refine ext_loc _ _ fun x => ?_
  obtain ⟨B, g, a, h1, h2, h3⟩ := HypersurfaceAutomorphismAnyRank.nb i x
  refine ⟨_, g, h1, h2, ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ i ≫ ProjSpace.π R M)
  have c := h.2 B g a φ h3 hφ.symm
  have c' := h'.2 B g a φ h3 hφ.symm
  have e : (g ≫ α ≫ i') ≫ ProjSpace.π R' M = (g ≫ β ≫ i') ≫ ProjSpace.π R' M := by
    simp only [Category.assoc, h.1, h'.1]
  have := IsHomogeneousCoords.uniq c c' e
  rw [← cancel_mono i']
  simpa only [Category.assoc] using this

theorem ActsByPermSubstitution.comp {ψ : R' →+* R} {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} {α : X ⟶ X'}
    {ψ' : R'' →+* R'} {ξ' : Fin (M + 1) → R'} {p' : Equiv.Perm (Fin (M + 1))} {β : X' ⟶ X''}
    (h : ActsByPermSubstitution i i' ψ ξ p α) (h' : ActsByPermSubstitution i' i'' ψ' ξ' p' β) :
    ActsByPermSubstitution i i'' (ψ.comp ψ') (fun k => ξ (p' k) * ψ (ξ' k)) (p * p') (α ≫ β) := by
  refine ⟨?_, fun B g a φ c e => ?_⟩
  · simp only [Category.assoc]
    rw [h'.1, reassoc_of% h.1]
    simp only [UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  · have c1 := h.2 B g a φ c e
    have e1 : (g ≫ α) ≫ i' ≫ ProjSpace.π R' M = Spec.map (CommRingCat.ofHom ψ ≫ φ) := by
      rw [Category.assoc, h.1, ← Category.assoc g, ← Category.assoc, Category.assoc g, e, Spec.map_comp]
    have c2 := h'.2 B (g ≫ α) _ (CommRingCat.ofHom ψ ≫ φ) (by simpa only [Category.assoc] using c1) e1
    have : (fun k => φ.hom (ξ (p' k) * ψ (ξ' k)) * a ((p * p') k)) =
        fun k => (CommRingCat.ofHom ψ ≫ φ).hom (ξ' k) * (φ.hom (ξ (p' k)) * a (p (p' k))) := by
      funext k
      simp only [map_mul, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, Equiv.Perm.coe_mul,
        Function.comp_apply]
      ring
    rw [this]
    simpa only [Category.assoc] using c2

theorem ActsByPermSubstitution.id' : ActsByPermSubstitution i i (RingHom.id R) (fun _ => 1) 1 (𝟙 X) := FermatCohomologyPairing.Eff.id'

theorem specMap_ringHom_id₄ : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id R) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]

theorem isSub_iff {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} {α : X ⟶ X} :
    IsSub i ξ p α ↔ IsIso α ∧ ActsByPermSubstitution i i (RingHom.id R) ξ p α := by
  unfold IsSub ActsByPermSubstitution
  rw [specMap_ringHom_id₄]
  simp

theorem isSub_chosen_substitution {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} (h : ∃ α, IsSub i ξ p α) :
    IsSub i ξ p (sm i ξ p) := by
  unfold sm
  rw [dif_pos h]
  exact h.choose_spec

theorem substitution_unique [Mono i] {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))} {α : X ⟶ X}
    (h : ActsByPermSubstitution i i (RingHom.id R) ξ p α) (hi : IsIso α) : sm i ξ p = α :=
  ActsByPermSubstitution.uniq (isSub_iff.1 (isSub_chosen_substitution ⟨α, isSub_iff.2 ⟨hi, h⟩⟩)).2 h

theorem eval_dworkForm_substitution₂ {c τ : R} (ξ : Fin (M + 1) → Rˣ) (p : Equiv.Perm (Fin (M + 1))) (h0 : p 0 = 0)
    (hx : ∀ k, ξ k ^ (M + 1) = 1) (ht : τ * ∏ k, (ξ k : R) = τ) (B : Type) [CommRing B] (φ : R →+* B)
    (a : Fin (M + 1) → B) :
    eval₂Hom φ (fun k => φ (ξ k) * a (p k)) (dwF M c τ) = φ ((1 : Rˣ) : R) * eval₂Hom φ a (dwF M c τ) := by
  have hx' : ∀ k, φ (ξ k) ^ (M + 1) = 1 := fun k => by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hx k]; simp
  have e1 : ∑ k, φ (if k = 0 then c else 1) * a (p k) ^ (M + 1) =
      ∑ k, φ (if k = 0 then c else 1) * a k ^ (M + 1) := by
    rw [← Equiv.sum_comp p (fun k => φ (if k = 0 then c else 1) * a k ^ (M + 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : p k = 0 ↔ k = 0 := ⟨fun h => p.injective (h.trans h0.symm), fun h => h ▸ h0⟩
    simp only [this]
  have e2 : ∏ k, a (p k) = ∏ k, a k := Equiv.prod_comp p a
  have e3 : φ τ * ∏ k, φ (ξ k) = φ τ := by
    rw [← map_prod, ← map_mul, ht]
  simp only [dwF, map_sub, map_sum, map_mul, map_pow, map_prod, eval₂Hom_C, eval₂Hom_X', mul_pow, hx', one_mul,
    Finset.prod_mul_distrib, map_one, Units.val_one]
  rw [e1, e2, ← mul_assoc, mul_assoc (φ _) (φ τ), e3]

section Q
variable {c τ : Qb} {X₁ : Scheme.{0}} {i₁ : X₁ ⟶ Proj (HomogeneousGrading₂ Qb M)}

theorem isSub_substitution_dworkForm (h : Hyp M (dwF M c τ) i₁) (ξ : Fin (M + 1) → Qb) (p : Equiv.Perm (Fin (M + 1))) (h0 : p 0 = 0)
    (hx : ∀ k, ξ k ^ (M + 1) = 1) (ht : τ * ∏ k, ξ k = τ) : IsSub i₁ ξ p (sm i₁ ξ p) := by
  have hne : ∀ k, ξ k ≠ 0 := fun k e => by
    have := hx k
    rw [e, zero_pow (Nat.succ_ne_zero _)] at this
    exact zero_ne_one this
  obtain ⟨α, h1, h2, h3⟩ := aut Qb M _ X₁ i₁ (fun k => Units.mk0 (ξ k) (hne k)) p 1 h
    (fun B _ φ a => eval_dworkForm_substitution₂ _ p h0 (fun k => Units.ext (by simpa using hx k)) (by simpa using ht) B φ a)
  exact isSub_chosen_substitution ⟨α, h1, h2, fun B g a φ c e => by simpa using h3 B g a φ c e⟩

end Q

section gal
variable (hM : 1 ≤ M) (n u : ℕ) (c τ : Qb)

theorem fix_k0 {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) :
    (g : Qb →+* Qb).comp (fe (M := M) n u c τ) = fe (M := M) n u c τ := by
  ext x
  exact mem_Gal.1 hg _ x.2
end gal
end SymmetrisedCharLattice
end DworkFamily.DworkGeometryAllRanks
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice
variable {R R' : Type} [CommRing R] [CommRing R'] {M : ℕ}

theorem exists_substitution_map_perm_scaling {X X' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)}
    {F : MvPolynomial (Fin (M + 1)) R} {F' : MvPolynomial (Fin (M + 1)) R'} (θ : R →+* R')
    (h : Hyp M F i) (h' : Hyp M F' i') (ξ : Fin (M + 1) → R'ˣ) (p : Equiv.Perm (Fin (M + 1)))
    (hz : ∀ (B : Type) [CommRing B] (φ : R' →+* B) (a : Fin (M + 1) → B), eval₂Hom φ a F' = 0 →
      eval₂Hom (φ.comp θ) (fun k => φ (ξ k) * a (p k)) F = 0) :
    ∃ α : X' ⟶ X, ActsByPermSubstitution i' i θ (fun k => (ξ k : R')) p α := by
  obtain ⟨α, h1, h2⟩ := smap θ h h' ξ p hz
  exact ⟨α, h1, h2⟩

def up (w : R) : Fin (M + 1) → R := Function.update (fun _ => 1) 0 w
theorem up_zero (w : R) : up (M := M) w 0 = w := Function.update_self ..
theorem up_ne (w : R) {k : Fin (M + 1)} (h : k ≠ 0) : up (M := M) w k = 1 := Function.update_of_ne h ..
theorem map_up {B : Type} [CommRing B] (φ : R →+* B) (w : R) (k : Fin (M + 1)) : φ (up w k) = up (φ w) k := by
  by_cases h : k = 0
  · subst h; simp [up_zero]
  · simp [up_ne _ h]
theorem prod_up (w : R) : ∏ k : Fin (M + 1), up (M := M) w k = w := by
  rw [up, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp
def upU (w : Rˣ) : Fin (M + 1) → Rˣ := Function.update (fun _ => 1) 0 w
theorem coe_upU_apply (w : Rˣ) (k : Fin (M + 1)) : ((upU w k : Rˣ) : R) = up (w : R) k := by
  by_cases h : k = 0
  · subst h; simp [upU, up]
  · simp [upU, up, Function.update_of_ne h]

theorem eval_up {B : Type} [CommRing B] (φ : R →+* B) (ψ : R' →+* B) (c τ : R) (c' τ' : R') (w : B)
    (a : Fin (M + 1) → B) (h1 : ψ c' = φ c * w ^ (M + 1)) (h2 : ψ τ' = φ τ * w) :
    eval₂Hom φ (fun k => up w k * a k) (dwF M c τ) = eval₂Hom ψ a (dwF M c' τ') := by
  rw [eval_dworkForm₂, eval_dworkForm₂, Finset.prod_mul_distrib, prod_up, h2]
  have e : ∀ k : Fin (M + 1), (if k = 0 then φ c else 1) * (up w k * a k) ^ (M + 1) =
      (if k = 0 then ψ c' else 1) * a k ^ (M + 1) := fun k => by
    by_cases h : k = 0
    · subst h; simp only [if_true, up_zero, h1, mul_pow]; ring
    · simp [h, up_ne _ h]
  rw [Finset.sum_congr rfl fun k _ => e k]
  ring

theorem sq_comm {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {X₁ X₂ : Scheme.{0}} {i₁ : X₁ ⟶ Proj (HomogeneousGrading₂ R₁ M)}
    {i₂ : X₂ ⟶ Proj (HomogeneousGrading₂ R₂ M)} [Mono i₁] {ρ : R₁ →+* R₂} {ψ₁ : R₁ →+* R₁} {ψ₂ : R₂ →+* R₂}
    {x y₂ : Fin (M + 1) → R₂} {y₁ : Fin (M + 1) → R₁} {p q₁ q₂ : Equiv.Perm (Fin (M + 1))}
    {ι : X₂ ⟶ X₁} {A₁ : X₁ ⟶ X₁} {A₂ : X₂ ⟶ X₂} (E : ActsByPermSubstitution i₂ i₁ ρ x p ι) (E₁ : ActsByPermSubstitution i₁ i₁ ψ₁ y₁ q₁ A₁)
    (E₂ : ActsByPermSubstitution i₂ i₂ ψ₂ y₂ q₂ A₂) (h₁ : ρ.comp ψ₁ = ψ₂.comp ρ)
    (h₂ : ∀ k, x (q₁ k) * ρ (y₁ k) = y₂ (p k) * ψ₂ (x k)) (h₃ : p * q₁ = q₂ * p) :
    ι ≫ A₁ = A₂ ≫ ι := by
  have c₁ := E.comp E₁
  have c₂ := E₂.comp E
  rw [h₁, funext h₂, h₃] at c₁
  exact c₁.uniq c₂

theorem exists_substitution_map_coord_scaling {X X' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)}
    {F : MvPolynomial (Fin (M + 1)) R} {F' : MvPolynomial (Fin (M + 1)) R'} (θ : R →+* R')
    (h : Hyp M F i) (h' : Hyp M F' i') (w : R'ˣ)
    (hz : ∀ (B : Type) [CommRing B] (φ : R' →+* B) (a : Fin (M + 1) → B), eval₂Hom φ a F' = 0 →
      eval₂Hom (φ.comp θ) (fun k => up (φ w) k * a k) F = 0) :
    ∃ α : X' ⟶ X, ActsByPermSubstitution i' i θ (up (w : R')) 1 α := by
  obtain ⟨α, hα⟩ := exists_substitution_map_perm_scaling θ h h' (upU w) 1 (fun B _ φ a e => by
    have e' : (fun k => φ (upU w k) * a ((1 : Equiv.Perm (Fin (M + 1))) k)) = fun k => up (φ w) k * a k := by
      funext k
      rw [coe_upU_apply, map_up]
      rfl
    rw [e']
    exact hz B φ a e)
  rw [funext (coe_upU_apply w)] at hα
  exact ⟨α, hα⟩

section lvl
variable {O L L₂ : Type} [CommRing O] [CommRing L] [CommRing L₂] {Xo Y : Scheme.{0}} {io : Xo ⟶ Proj (HomogeneousGrading₂ O M)}
  {iY : Y ⟶ Proj (HomogeneousGrading₂ L₂ M)} {tO : O} {c τ : L₂}

theorem lvl (ho : Hyp M (dwF M 1 tO) io) (θ : O →+* L) (e : L ≃+* L₂) (hY : Hyp M (dwF M c τ) iY) (w : L₂ˣ)
    (h1 : c = (w : L₂) ^ (M + 1)) (h2 : τ = e (θ tO) * w) :
    ∃ a : Y ⟶ UnitarySimilitudeShimura.bc (io ≫ ProjSpace.π O M) θ, IsIso a ∧
      ActsByPermSubstitution iY io ((e : L →+* L₂).comp θ) (up (w : L₂)) 1 (a ≫ pullback.fst _ _) ∧
      a ≫ pullback.snd _ _ = iY ≫ ProjSpace.π L₂ M ≫ UnitarySimilitudeShimura.spectrumMap₂ (e : L →+* L₂) := by
  obtain ⟨B, hB⟩ := FermatCohomologyPairing.exists_hypersurfaceBaseChange₂ ho θ
  rw [map_dworkForm₂, map_one] at hB
  have := hY.1
  obtain ⟨α, hα⟩ := exists_substitution_map_coord_scaling (e : L →+* L₂) hB hY w (fun B _ φ a hz => by
    have := eval_up (φ.comp (e : L →+* L₂)) φ 1 (θ tO) c τ (φ w) a (by simp [h1]) (by simp [h2])
    rw [← hz, ← this])
  obtain ⟨α', hα'⟩ := exists_substitution_map_coord_scaling (e.symm : L₂ →+* L) hY hB (Units.map (e.symm : L₂ →* L) w⁻¹) (fun B _ φ a hz => by
    have hx : e.symm (w : L₂) * (Units.map (e.symm : L₂ →* L) w⁻¹ : Lˣ) = 1 := by
      change e.symm (w : L₂) * e.symm ((w⁻¹ : L₂ˣ) : L₂) = 1
      rw [← map_mul]; simp
    have := eval_up (φ.comp (e.symm : L₂ →+* L)) φ c τ 1 (θ tO) (φ (Units.map (e.symm : L₂ →* L) w⁻¹ : Lˣ)) a (by
      change φ 1 = φ (e.symm c) * _
      rw [h1, map_pow e.symm, ← map_pow φ, ← map_mul, ← mul_pow, hx, one_pow]) (by
      change φ (θ tO) = φ (e.symm τ) * _
      rw [h2, map_mul e.symm, ← map_mul φ, mul_assoc, hx, mul_one, RingEquiv.symm_apply_apply])
    rw [← hz, ← this])
  have c1 := hα.comp hα'
  have c2 := hα'.comp hα
  have s1 : ((e : L →+* L₂)).comp (e.symm : L₂ →+* L) = RingHom.id _ := by ext x; simp
  have s2 : ((e.symm : L₂ →+* L)).comp (e : L →+* L₂) = RingHom.id _ := by ext x; simp
  have v1 : (fun k : Fin (M + 1) => (up (w : L₂) ((1 : Equiv.Perm (Fin (M + 1))) k)) *
      (e : L →+* L₂) (up ((Units.map (e.symm : L₂ →* L) w⁻¹ : Lˣ) : L) k)) = fun _ => 1 := by
    funext k
    rw [map_up]
    by_cases h : k = 0
    · subst h; simp [up_zero]
    · simp [up_ne _ h]
  have v2 : (fun k : Fin (M + 1) => (up ((Units.map (e.symm : L₂ →* L) w⁻¹ : Lˣ) : L) ((1 : Equiv.Perm (Fin (M + 1))) k)) *
      (e.symm : L₂ →+* L) (up (w : L₂) k)) = fun _ => 1 := by
    funext k
    rw [map_up]
    by_cases h : k = 0
    · subst h
      simp only [Equiv.Perm.one_apply, up_zero, Units.coe_map, MonoidHom.coe_coe, RingHom.coe_coe, ← map_mul]
      simp
    · simp [up_ne _ h]
  rw [s1, v1, mul_one] at c1
  rw [s2, v2, mul_one] at c2
  have i1 : α ≫ α' = 𝟙 Y := c1.uniq ActsByPermSubstitution.id'
  have i2 : α' ≫ α = 𝟙 _ := c2.uniq ActsByPermSubstitution.id'
  have c3 := hα.comp (ActsByPermSubstitution.of_eff B.fst)
  have v3 : (fun k : Fin (M + 1) => (up (w : L₂) ((1 : Equiv.Perm (Fin (M + 1))) k)) * (e : L →+* L₂) 1) = up (w : L₂) := by
    funext k
    simp
  rw [v3, mul_one] at c3
  refine ⟨α, ⟨α', i1, i2⟩, c3, ?_⟩
  rw [← B.snd]
  exact hα.1
end lvl
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatCohomologyPairing

structure FermatVarietyData₂ (m M : ℕ) [NeZero m] where
  X₀ : Scheme.{0}
  i₀ : X₀ ⟶ Proj (HomogeneousGrading₂ ℤ M)
  h₀ : Hyp M (fermatDiagonalForm M m (fun _ => (1 : ℤ))) i₀
  mQ : HypersurfaceBaseChange₂ i₀ (Int.castRingHom Qb)
  hQ : Hyp M (fermatDiagonalForm M m (fun _ => (1 : Qb))) mQ.i₂
  h : (Fin (M + 1) → rootsOfUnity m Qb) →
    (UnitarySimilitudeShimura.bc (i₀ ≫ ProjSpace.π ℤ M) (Int.castRingHom Qb) ⟶ UnitarySimilitudeShimura.bc (i₀ ≫ ProjSpace.π ℤ M) (Int.castRingHom Qb))
  iso : ∀ ξ, IsIso (h ξ)
  eff : ∀ ξ, Eff mQ.i₂ mQ.i₂ (RingHom.id Qb) (fun k => ((ξ k : Qbˣ) : Qb)) (h ξ)

theorem frm {R : Type} [CommRing R] {M m : ℕ} (hm : 0 < m) (hM : 1 ≤ M) : Frm M m (fermatDiagonalForm M m (fun _ => (1 : R))) :=
  ((dworkFormJacobianCriterion_holds₂ R M hM).2 m _ hm).1

theorem fd_ne (m M : ℕ) [NeZero m] (hM : 1 ≤ M) : Nonempty (FermatVarietyData₂ m M) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨X₀, i₀, h₀⟩ := hyp ℤ M m _ hm (frm (R := ℤ) hm hM)
  obtain ⟨mQ, hQ⟩ := exists_hypersurfaceBaseChange₂ h₀ (Int.castRingHom Qb)
  rw [map_fermatForm] at hQ
  have ex : ∀ ξ : Fin (M + 1) → rootsOfUnity m Qb, ∃ α, IsIso α ∧
      Eff mQ.i₂ mQ.i₂ (RingHom.id Qb) (fun k => ((ξ k : Qbˣ) : Qb)) α := fun ξ =>
    eff_aut hQ (fun k => (ξ k : Qbˣ)) 1 (eval_fermatForm_substitution (m := m) _ (fun k => (ξ k).2))
  choose h h1 h2 using ex
  exact ⟨⟨X₀, i₀, h₀, mQ, hQ, h, h1, h2⟩⟩

theorem smoothProper_fermat_of_isUnit {A : Type} [CommRing A] {M m : ℕ} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ A M)} (hm : 0 < m) (hM : 1 ≤ M)
    (hu : IsUnit (m : A)) (h : Hyp M (fermatDiagonalForm M m (fun _ => (1 : A))) i) : UnitarySimilitudeShimura.SP (M - 1) (i ≫ ProjSpace.π A M) := by
  have := hypersurfaceSmoothProjective_holds₂ A M m _ X i hM hm (frm hm hM) h (((dworkFormJacobianCriterion_holds₂ A M hM).2 m _ hm).2 hu fun _ => isUnit_one)
  exact this

namespace FermatVarietyData₂
variable {m M : ℕ} [NeZero m] (D : FermatVarietyData₂ m M)

abbrev f : D.X₀ ⟶ UnitarySimilitudeShimura.Sp ℤ := D.i₀ ≫ ProjSpace.π ℤ M
abbrev FermatGeometricFibre : UnitarySimilitudeShimura.SmallScheme₃ := UnitarySimilitudeShimura.bc D.f (Int.castRingHom Qb)
abbrev fQ : D.FermatGeometricFibre ⟶ UnitarySimilitudeShimura.Sp Qb := D.mQ.i₂ ≫ ProjSpace.π Qb M
abbrev gm (g : G) : D.FermatGeometricFibre ⟶ D.FermatGeometricFibre := UnitarySimilitudeShimura.galMap D.f (Int.castRingHom Qb) (g : Qb →+* Qb)

theorem h_one : D.h 1 = 𝟙 _ := by
  have := D.eff 1
  refine Eff.uniq this ?_
  simpa using Eff.id' (i := D.mQ.i₂)

theorem h_mul (ξ ξ') : D.h (ξ * ξ') = D.h ξ ≫ D.h ξ' := by
  refine Eff.uniq (D.eff _) ?_
  have := Eff.comp (D.eff ξ) (D.eff ξ')
  simpa using this

theorem hz (g : Qb →+* Qb) : g.comp (Int.castRingHom Qb) = Int.castRingHom Qb := RingHom.ext_int _ _

theorem gm_eff (g : G) : Eff D.mQ.i₂ D.mQ.i₂ (g : Qb →+* Qb) (fun _ => 1) (D.gm g) := by
  refine D.mQ.lift _ _ _ _ ?_ ?_
  · rw [galMap_snd (hz _), ← Category.assoc, D.mQ.snd]
  · rw [galMap_fst (hz _), hz]
    exact D.mQ.fst

theorem gm_mul (g g' : G) : D.gm (g * g') = D.gm g ≫ D.gm g' := by
  refine Eff.uniq (ψ := ((g * g' : G) : Qb →+* Qb)) (ξ := fun _ => 1) (D.gm_eff _) ?_
  have := Eff.comp (D.gm_eff g) (D.gm_eff g')
  have e : ((g * g' : G) : Qb →+* Qb) = (g : Qb →+* Qb).comp (g' : Qb →+* Qb) := RingHom.ext fun _ => rfl
  rw [e]
  simpa using this

theorem gm_one : D.gm 1 = 𝟙 _ := by
  refine Eff.uniq (D.gm_eff 1) ?_
  have e : ((1 : G) : Qb →+* Qb) = RingHom.id Qb := RingHom.ext fun _ => rfl
  rw [e]
  exact Eff.id'

theorem gm_h (g : G) {ξ ξ' : Fin (M + 1) → rootsOfUnity m Qb}
    (hx : ∀ i, g ((ξ i : Qbˣ) : Qb) = ((ξ' i : Qbˣ) : Qb)) : D.gm g ≫ D.h ξ = D.h ξ' ≫ D.gm g := by
  have e1 := Eff.comp (D.gm_eff g) (D.eff ξ)
  have e2 := Eff.comp (D.eff ξ') (D.gm_eff g)
  refine Eff.uniq e1 ?_
  have e : (RingHom.id Qb).comp (g : Qb →+* Qb) = (g : Qb →+* Qb).comp (RingHom.id Qb) := rfl
  rw [← e]
  convert e2 using 2
  simpa using hx _

instance gm_iso (g : G) : IsIso (D.gm g) :=
  ⟨D.gm g⁻¹, by rw [← gm_mul]; simp [gm_one], by rw [← gm_mul]; simp [gm_one]⟩

instance h_iso (ξ) : IsIso (D.h ξ) := D.iso ξ

theorem h_over (ξ) : D.h ξ ≫ D.fQ = D.fQ := by
  have := (D.eff ξ).1
  have e : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id Qb) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]
  rw [e, Category.comp_id] at this
  simpa using this

theorem gm_over (g : G) : D.gm g ≫ D.fQ = D.fQ ≫ UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb) := by
  have := (D.gm_eff g).1
  simpa using this
end FermatVarietyData₂
end FermatCohomologyPairing
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatCohomologyPairing
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m] (W : UnitarySimilitudeShimura.Coh l) (hW : UnitarySimilitudeShimura.WeilCoh W) (D : FermatVarietyData₂ m M)

namespace FermatVarietyData₂
def rho (i : ℕ) : (Fin (M + 1) → rootsOfUnity m Qb) →* Module.End ℚ_[l] (W.H D.FermatGeometricFibre i) where
  toFun ξ := W.pull (D.h ξ) i
  map_one' := by rw [h_one, hW.pull_id]; rfl
  map_mul' ξ ξ' := by rw [h_mul, hW.pull_comp]; rfl

def galoisActionOnCohomology (i : ℕ) : G →* Module.End ℚ_[l] (W.H D.FermatGeometricFibre i) where
  toFun g := W.gal D.f (Int.castRingHom Qb) i g
  map_one' := by
    have : W.gal D.f (Int.castRingHom Qb) i 1 = W.pull (D.gm 1) i := rfl
    rw [this, gm_one, hW.pull_id]; rfl
  map_mul' g g' := by
    have : W.gal D.f (Int.castRingHom Qb) i (g * g') = W.pull (D.gm (g * g')) i := rfl
    rw [this, gm_mul, hW.pull_comp]; rfl

theorem galoisActionOnCohomology_mul_rho (i : ℕ) (g : G) {ξ ξ' : Fin (M + 1) → rootsOfUnity m Qb}
    (hx : ∀ k, g ((ξ k : Qbˣ) : Qb) = ((ξ' k : Qbˣ) : Qb)) :
    D.galoisActionOnCohomology W hW i g * D.rho W hW i ξ = D.rho W hW i ξ' * D.galoisActionOnCohomology W hW i g := by
  have e := congrArg (fun u => W.pull u i) (D.gm_h g hx)
  simp only [hW.pull_comp] at e
  exact e
end FermatVarietyData₂

structure FermatModel {A : Type} [CommRing A] (D : FermatVarietyData₂ m M) (toQ : A →+* Qb) where
  mA : HypersurfaceBaseChange₂ D.i₀ (Int.castRingHom A)
  hA : Hyp M (fermatDiagonalForm M m (fun _ => (1 : A))) mA.i₂
  B : HypersurfaceBaseChange₂ mA.i₂ toQ
  hB : Hyp M (fermatDiagonalForm M m (fun _ => (1 : Qb))) B.i₂

theorem tw_ne {A : Type} [CommRing A] (D : FermatVarietyData₂ m M) (toQ : A →+* Qb) : Nonempty (FermatModel D toQ) := by
  obtain ⟨mA, hA⟩ := exists_hypersurfaceBaseChange₂ D.h₀ (Int.castRingHom A)
  rw [map_fermatForm] at hA
  obtain ⟨B, hB⟩ := exists_hypersurfaceBaseChange₂ hA toQ
  rw [map_fermatForm] at hB
  exact ⟨⟨mA, hA, B, hB⟩⟩

namespace FermatModel
variable {A : Type} [CommRing A] {D} {toQ : A →+* Qb} (t : FermatModel D toQ)

abbrev fA : UnitarySimilitudeShimura.bc D.f (Int.castRingHom A) ⟶ UnitarySimilitudeShimura.Sp A := t.mA.i₂ ≫ ProjSpace.π A M
abbrev Y : UnitarySimilitudeShimura.SmallScheme₃ := UnitarySimilitudeShimura.bc t.fA toQ
abbrev τ : t.Y ⟶ D.FermatGeometricFibre := tau toQ t.mA

instance : IsIso t.τ := tau_iso toQ t.mA

def Tq (i : ℕ) : (W.H D.FermatGeometricFibre i) ≃ₗ[ℚ_[l]] (W.H t.Y i) :=
  LinearEquiv.ofLinear (W.pull t.τ i) (W.pull (inv t.τ) i)
    (by rw [← hW.pull_comp, IsIso.hom_inv_id, hW.pull_id])
    (by rw [← hW.pull_comp, IsIso.inv_hom_id, hW.pull_id])

theorem pullbackAlongTau_apply (i : ℕ) (x) : t.Tq W hW i x = W.pull t.τ i x := rfl

theorem gal_pullbackAlongTau_comm (i : ℕ) (g : G) (hg : (g : Qb →+* Qb).comp toQ = toQ) (x) :
    W.gal t.fA toQ i g (t.Tq W hW i x) = t.Tq W hW i (D.galoisActionOnCohomology W hW i g x) := by
  have e := congrArg (fun u => W.pull u i x) (tau_gal toQ t.mA hg)
  simp only [hW.pull_comp] at e
  exact e

theorem gal_conj (i : ℕ) (g : G) (hg : (g : Qb →+* Qb).comp toQ = toQ) :
    W.gal t.fA toQ i g = (t.Tq W hW i).conj (D.galoisActionOnCohomology W hW i g) := by
  ext y
  obtain ⟨x, rfl⟩ := (t.Tq W hW i).surjective y
  rw [gal_pullbackAlongTau_comm W hW t i g hg]
  simp [LinearEquiv.conj_apply]
end FermatModel
end FermatCohomologyPairing
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
def FermatCohomologyData₂.L {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {m M : ℕ} [NeZero m] (p : FermatCohomologyData₂ l j m M) (a : Fin (M + 1) → ZMod m) :
    Submodule (Ql l) (Ql l ⊗[ℚ_[l]] p.V) where
  carrier := {v | ∀ ξ, LinearMap.baseChange (Ql l) (p.ρ ξ) v = (chi j a ξ)⁻¹ • v}
  add_mem' := fun {x y} hx hy ξ => by rw [map_add, hx, hy, smul_add]
  zero_mem' := fun ξ => by simp
  smul_mem' := fun c x hx ξ => by rw [map_smul, hx, smul_comm]

namespace T
def JacobiCharsAreGaloisEigenvalues : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l)
  (pk : ∀ (m M : ℕ) [NeZero m], ¬ l ∣ m → 1 ≤ M → FermatCohomologyData₂ l j m M), ∃ J : DworkFamily.Jac l j,
  ∀ (m M : ℕ) [NeZero m] (hl : ¬ l ∣ m) (hM : 1 ≤ M) (a : Fin (M + 1) → ZMod m), (∀ i, a i ≠ 0) → ∑ i, a i = 0 →
    ∀ g ∈ Gal (cyc m), ∀ v ∈ (pk m M hl hM).L a, LinearMap.baseChange (Ql l) ((pk m M hl hM).gal g) v =
      ((J.th m (M + 1) a g : Ol l) : Ql l) • v
def WeightedAffineCountEqJacobiCount₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (m M : ℕ) [NeZero m] (a : Fin (M + 1) → ZMod m)
  (P : Ideal Zb) (Q : ℕ) (η : (Fin (M + 1) → rootsOfUnity m Qb) → Fin (M + 1) → Zb), P.IsMaximal → (m : Zb) ∉ P →
  1 < Q → (∀ ξ i, ((η ξ i : Zb) : Qb) * ((ξ i : Qbˣ) : Qb) = 1) →
  ∑ ξ, chi j a ξ * ((Nat.card {x : Fin (M + 1) → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.fer m (M + 1) x = 0 ∧
      ∀ i, x i ^ Q = Ideal.Quotient.mk P (η ξ i) * x i} : Ql l) / ((Q : Ql l) - 1)) =
    (m : Ql l) ^ (M + 1) * j (DworkFamily.fermatJacobiTwistedCount m (M + 1) a P Q)
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section

namespace DworkFamily.DworkGeometryAllRanks

def PowerSumVandermonde.PowerSumsDetermineNonzeroMultiset : Prop := ∀ (K : Type) [Field K] [CharZero K] (A B : Multiset K),
  ((∀ r : ℕ, 1 ≤ r → (A.map (· ^ r)).sum = (B.map (· ^ r)).sum) → (∀ x ∈ A, x ≠ 0) → (∀ x ∈ B, x ≠ 0) → A = B) ∧
  ((∀ x ∈ A, x ≠ 0) → (∀ x ∈ B, x ≠ 0) →
    ∀ γ : K, γ ≠ 0 → (∀ r : ℕ, 1 ≤ r → (A.map (· ^ r)).sum * (B.map (· ^ r)).sum = γ ^ r) →
      A.card = 1 ∧ B.card = 1)

theorem exp_repaired : PowerSumVandermonde.PowerSumsDetermineNonzeroMultiset := fun _ _ _ A B =>
  ⟨fun h hA hB => PowerSumVandermonde.eq_of_power_sums A B h hA hB,
   fun hA hB γ hγ h => PowerSumVandermonde.card_of_power_sum_mul A B hA hB γ hγ h⟩

theorem not_auxStatement : ¬ T.PowerSumsDetermineMultiset₃ := by
  intro h
  have h1 := ((h ℚ ({0, 1} : Multiset ℚ) ({1} : Multiset ℚ)).2 1 one_ne_zero (fun r hr => by
    have : r ≠ 0 := by omega
    simp [this])).1
  simp at h1

end DworkFamily.DworkGeometryAllRanks

end
section

noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.JacobiEigenspaceCharacterAnyRank

section Abs
variable {K V Γ : Type} [Field K] [AddCommGroup V] [Module K V] [Group Γ] [Fintype Γ]

def eA (ρ : Γ →* Module.End K V) (χ : Γ → K) : Module.End K V :=
  (Fintype.card Γ : K)⁻¹ • ∑ ξ, χ ξ • ρ ξ

def lA (ρ : Γ →* Module.End K V) (χ : Γ → K) : Submodule K V where
  carrier := {v | ∀ ξ, ρ ξ v = (χ ξ)⁻¹ • v}
  add_mem' := fun ha hb ξ => by rw [map_add, ha ξ, hb ξ, smul_add]
  zero_mem' := fun ξ => by simp
  smul_mem' := fun c v h ξ => by rw [map_smul, h ξ, smul_comm]

variable {ρ : Γ →* Module.End K V} {χ : Γ → K}

omit [Fintype Γ] in
lemma mem_inverseEigenspace_iff {v : V} : v ∈ lA ρ χ ↔ ∀ ξ, ρ ξ v = (χ ξ)⁻¹ • v := Iff.rfl

lemma eigenProjector_apply (v : V) : eA ρ χ v = (Fintype.card Γ : K)⁻¹ • ∑ ξ, χ ξ • ρ ξ v := by
  simp [eA, LinearMap.sum_apply]

lemma eigenProjector_mem_eigenspace (hm : ∀ a b, χ (a * b) = χ a * χ b) (h0 : ∀ a, χ a ≠ 0) (v : V) : eA ρ χ v ∈ lA ρ χ := by
  intro η
  rw [eigenProjector_apply, map_smul, map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft η) _ _ fun ξ => ?_
  rw [map_smul, ← Module.End.mul_apply, ← map_mul, Equiv.coe_mulLeft, hm, smul_smul,
    inv_mul_cancel_left₀ (h0 η)]

lemma eigenProjector_eq_self_of_mem (h0 : ∀ a, χ a ≠ 0) (hn : (Fintype.card Γ : K) ≠ 0) {v : V} (hv : v ∈ lA ρ χ) :
    eA ρ χ v = v := by
  rw [eigenProjector_apply]
  have : ∀ ξ, χ ξ • ρ ξ v = v := fun ξ => by rw [hv ξ, smul_smul, mul_inv_cancel₀ (h0 ξ), one_smul]
  simp only [this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ hn, one_smul]

end Abs

section Tr
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma trace_restr {E T : Module.End K V} {L : Submodule K V} (h1 : ∀ v, E v ∈ L) (h2 : ∀ v ∈ L, E v = v)
    (hT : ∀ v ∈ L, T v ∈ L) :
    LinearMap.trace K L (T.restrict hT) = LinearMap.trace K V (E * T) := by
  let π : V →ₗ[K] L := E.codRestrict L h1
  have e1 : π ∘ₗ L.subtype = LinearMap.id := by
    ext x
    exact h2 x x.2
  have e2 : (L.subtype ∘ₗ T.restrict hT) ∘ₗ π = T * E := by
    ext x
    rfl
  have e3 := LinearMap.trace_comp_comm' (R := K) (L.subtype ∘ₗ T.restrict hT) π
  rw [e2] at e3
  have e4 : π ∘ₗ L.subtype ∘ₗ T.restrict hT = T.restrict hT := by
    rw [← LinearMap.comp_assoc, e1, LinearMap.id_comp]
  rw [e4] at e3
  rw [LinearMap.trace_mul_comm, e3]

variable [IsAlgClosed K]

lemma tr_pow_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (r : ℕ) :
    (A ^ r).trace = (A.charpoly.roots.map (· ^ r)).sum := by
  have h : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A.charpoly.roots :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
      IsAlgClosed.card_roots_eq_natDegree).symm
  rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ h r, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol,
    Polynomial.roots_multiset_prod_X_sub_C]

lemma exists_eig (T S : Module.End K V) (h : T * S = 1) : ∃ A : Multiset K,
    A.card = Module.finrank K V ∧ (∀ x ∈ A, x ≠ 0) ∧
      ∀ r, LinearMap.trace K V (T ^ r) = (A.map (· ^ r)).sum := by
  let b := Module.finBasis K V
  let X := LinearMap.toMatrixAlgEquiv b T
  have hX : X * LinearMap.toMatrixAlgEquiv b S = 1 := by rw [← map_mul, h, map_one]
  refine ⟨X.charpoly.roots, ?_, fun x hx e => ?_, fun r => ?_⟩
  · rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
    simp
  · have d : X.det = 0 := by
      rw [Matrix.det_eq_prod_roots_charpoly]
      exact Multiset.prod_eq_zero (e ▸ hx)
    have := congrArg Matrix.det hX
    rw [Matrix.det_mul, d, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  · rw [← tr_pow_roots, LinearMap.trace_eq_matrix_trace K b]
    show _ = (LinearMap.toMatrixAlgEquiv b T ^ r).trace
    rw [← map_pow]
    rfl

lemma rank_one [CharZero K] {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (T S : Module.End K V) (h : T * S = 1) (T' S' : Module.End K W) (h' : T' * S' = 1)
    (γ : K) (hγ : γ ≠ 0)
    (H : ∀ r, 1 ≤ r → LinearMap.trace K V (T ^ r) * LinearMap.trace K W (T' ^ r) = γ ^ r) :
    Module.finrank K V = 1 ∧ Module.finrank K W = 1 := by
  obtain ⟨A, a1, a2, a3⟩ := exists_eig T S h
  obtain ⟨B, b1, b2, b3⟩ := exists_eig T' S' h'
  have := (DworkFamily.DworkGeometryAllRanks.exp_repaired K A B).2 a2 b2 γ hγ fun r hr => by rw [← a3, ← b3, H r hr]
  rw [← a1, ← b1]
  exact this

end Tr
end DworkFamily.DworkGeometryAllRanks.JacobiEigenspaceCharacterAnyRank
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra

theorem diagonal_aut_trivial_off_middle : T.DiagonalAutTrivialOffMiddle := by
  intro l _ k _ w v M m a X i α j₀ ζ hM hm hmu hau hl hH hζ hc hα r hr
  have hM1 : 1 ≤ M := by omega
  have hFr := (dworkFormJacobianCriterion_holds₂ _ M hM1).2 m a hm
  have hSP : UnitarySimilitudeShimura.SP (M - 1) (i ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) := hypersurfaceSmoothProjective_holds₂ _ M m _ X i hM1 hm hFr.1 hH (hFr.2 hmu hau)
  have hy := EtaleCohomologyTheory.sp_pullback_snd_spm hSP (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  have hW := EtaleCohomologyTheory.weilCoh l
  have : Mono i := by
    have := hH.1
    infer_instance
  let ξ : Fin (M + 1) → UnitarySimilitudeShimura.LocalizedIntegers w := fun k => (Function.update (fun _ => (1 : (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ)) j₀ ζ k : UnitarySimilitudeShimura.LocalizedIntegers w)
  have hS : DiagonalVanishingAnyRank.ScalesCoordinates₂ i α ξ := hc
  have h1 : ∀ k, k ≠ j₀ → ξ k = 1 := fun k hk => by simp [ξ, Function.update_of_ne hk]
  have hξ : ∀ k, ξ k ^ m = 1 := fun k => by
    by_cases hk : k = j₀
    · subst hk
      simp only [ξ, Function.update_self]
      rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]
    · rw [h1 k hk, one_pow]
  have : IsIso α := DiagonalVanishingAnyRank.isIso_of hS hα hm hξ
  have : IsIso (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α hα) := by
    unfold UnitarySimilitudeShimura.bcMap
    infer_instance
  obtain ⟨g, hg1, hg2, -⟩ := HypersurfaceSmoothnessAnyRank.chart (fermatDiagonalForm M m a) hH j₀
  have hU : IsAffine (UnitarySimilitudeShimura.bc (g.opensRange.ι ≫ i ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) v.toRes) := by
    have : IsAffine g.opensRange := isAffineOpen_opensRange g
    exact isAffine_of_isAffineHom (pullback.snd (g.opensRange.ι ≫ i ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.spectrumMap₂ v.toRes))
  have hlow : ∀ r, r < M - 1 → (EtaleCohomologyTheory.W l).pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α hα) r = LinearMap.id := fun r hr =>
    DiagonalVanishingAnyRank.pull_baseChangeMap_eq_id_of_lt hW v (M - 1) hSP hy hl g.opensRange hU α hα (fun x z hz hn => by
      obtain ⟨b, hb⟩ := co_field (z.1 ≫ i)
      have hfix := DiagonalVanishingAnyRank.fix hS j₀ h1 z.1 b hb (CommRingCat.ofHom v.toRes) z.2 hα
        (DiagonalVanishingAnyRank.co_zero j₀ g hg2 z.1 b hb hn)
      obtain ⟨y, e1, e2⟩ := hz
      refine ⟨y.map α hα, ?_, ?_⟩
      · change _ ≫ y.1 ≫ α = x.1 ≫ α
        rw [← Category.assoc, e1]
      · change _ ≫ y.1 ≫ α = z.1
        rw [← Category.assoc, e2, hfix]) r hr
  have hcc : UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α hα ≫ pullback.snd (i ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) =
      pullback.snd _ _ := by
    unfold UnitarySimilitudeShimura.bcMap
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  rcases lt_or_gt_of_ne hr with h | h
  · exact hlow r h
  · by_cases h2 : r ≤ 2 * (M - 1)
    · exact DiagonalVanishingAnyRank.pull_eq_id_of_dual_degree₂ hW _ _ hcc (M - 1) hy r (2 * (M - 1) - r) (by omega) (hlow _ (by omega))
    · have := (hW.fin _ _ hy).2 r (by omega)
      exact LinearMap.ext fun x => Subsingleton.elim _ _
end DworkFamily.DworkGeometryAllRanks
end
end

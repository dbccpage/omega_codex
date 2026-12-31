import Mathlib

open NumberField IsDedekindDomain MeasureTheory Polynomial Matrix
open scoped Classical

noncomputable section
namespace CuspidalFunctoriality

variable (K : Type) [Field K] [NumberField K]

abbrev A := AdeleRing (𝓞 K) K
abbrev G (n : ℕ) := GL (Fin n) (A K)
abbrev Fin' := HeightOneSpectrum (𝓞 K)
abbrev Place := InfinitePlace K ⊕ Fin' K

variable {K}

def prF (v : Fin' K) : A K →+* v.adicCompletion K :=
  (RestrictedProduct.evalRingHom (fun w : Fin' K => w.adicCompletion K)
    (B := fun w : Fin' K => w.adicCompletionIntegers K) (𝓕 := Filter.cofinite) v).comp
    (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

def prI (v : InfinitePlace K) : A K →+* v.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) v).comp
    (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

variable {n : ℕ}

def trivAt (n : ℕ) : Place K → Subgroup (G K n)
  | .inl v => (GeneralLinearGroup.map (prI v)).ker
  | .inr v => (GeneralLinearGroup.map (prF v)).ker

def LocalGLInAdelic (n : ℕ) (v : Place K) : Subgroup (G K n) := ⨅ (w : Place K) (_ : w ≠ v), trivAt n w

def LocalSLInAdelic (n : ℕ) (v : Place K) : Subgroup (G K n) := LocalGLInAdelic n v ⊓ GeneralLinearGroup.det.ker

def Kv (n : ℕ) (v : Fin' K) : Subgroup (G K n) :=
  LocalGLInAdelic n (.inr v) ⊓ ((GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range.comap
    (GeneralLinearGroup.map (prF v)))

def q (v : Fin' K) : ℕ := Ideal.absNorm v.asIdeal

def heckeSet (n : ℕ) (v : Fin' K) (i : ℕ) : Set (G K n) :=
  {x | ∃ k ∈ Kv n v, ∃ k' ∈ Kv n v, ∃ t ∈ LocalGLInAdelic n (.inr v), ∃ ϖ : v.adicCompletion K,
    Valued.v ϖ = WithZero.exp (-1 : ℤ) ∧
    (GeneralLinearGroup.map (prF v) t).val = diagonal (fun j : Fin n => if j.val < i then ϖ else 1) ∧
    x = k * t * k'}

def HeckeEigen (φ : G K n → ℂ) (v : Fin' K) (i : ℕ) (c : ℂ) : Prop :=
  ∃ s : Finset (G K n), (s : Set (G K n)) ⊆ heckeSet n v i ∧
    (∀ x ∈ heckeSet n v i, ∃! y, y ∈ s ∧ y⁻¹ * x ∈ Kv n v) ∧
    ∀ g, ∑ y ∈ s, φ (g * y) = c * φ g

def SatakeVec (φ : G K n → ℂ) (v : Fin' K) (α : Multiset ℂ) : Prop :=
  α.card = n ∧ (∀ k ∈ Kv n v, ∀ g, φ (g * k) = φ g) ∧
    ∀ i, 1 ≤ i → i ≤ n →
      HeckeEigen φ v i ((Real.sqrt (q v) : ℂ) ^ (i * (n - i)) * α.esymm i)

def blk (K : Type) [Field K] [NumberField K] (n k : ℕ) :
    AddSubgroup (Matrix (Fin n) (Fin n) (A K)) :=
  ⨅ (i : Fin n) (j : Fin n) (_ : ¬ (i.val < k ∧ k ≤ j.val)), (entryAddMonoidHom (A K) i j).ker

def blkRat (K : Type) [Field K] [NumberField K] (n k : ℕ) : AddSubgroup (blk K n k) :=
  ((algebraMap K (A K)).mapMatrix (m := Fin n)).toAddMonoidHom.range.addSubgroupOf (blk K n k)

def Cuspidal (φ : G K n → ℂ) : Prop :=
  ∀ k, 0 < k → k < n → ∀ g : G K n,
    letI : MeasurableSpace (blk K n k ⧸ blkRat K n k) := borel _
    ∀ μ : Measure (blk K n k ⧸ blkRat K n k), μ.IsAddHaarMeasure →
    ∀ f : blk K n k ⧸ blkRat K n k → ℂ,
      (∀ (X : blk K n k) (u : G K n), u.val = 1 + X.val → f X = φ (u * g)) → ∫ x, f x ∂μ = 0

structure IsCuspForm (φ : G K n → ℂ) : Prop where
  pos : 0 < n
  ne_zero : φ ≠ 0
  cont : Continuous φ
  bdd : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C
  rat : ∀ (γ : GL (Fin n) K) g, φ (GeneralLinearGroup.map (algebraMap K (A K)) γ * g) = φ g
  central : ∀ z : (A K)ˣ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, φ (GeneralLinearGroup.scalar _ z * g) = c * φ g
  cusp : Cuspidal φ
  eigen : ∀ᶠ v : Fin' K in Filter.cofinite, ∃ α, SatakeVec φ v α

def SameRep (φ ψ : G K n → ℂ) : Prop :=
  IsCuspForm ψ ∧ ∀ᶠ v : Fin' K in Filter.cofinite, ∃ α, SatakeVec φ v α ∧ SatakeVec ψ v α

def Satake (φ : G K n → ℂ) (v : Fin' K) (α : Multiset ℂ) : Prop :=
  ∃ ψ, SameRep φ ψ ∧ SatakeVec ψ v α

def ratCentre (K : Type) [Field K] [NumberField K] (n : ℕ) : Subgroup (G K n) :=
  (GeneralLinearGroup.map (algebraMap K (A K))).range ⊔ (GeneralLinearGroup.scalar (Fin n)).range

def IsCoeff (ψ c : G K n → ℂ) : Prop :=
  letI : MeasurableSpace (G K n ⧸ ratCentre K n) := borel _
  ∃ μ : Measure (G K n ⧸ ratCentre K n), IsProbabilityMeasure μ ∧
    (∀ g : G K n, μ.map (fun y => g • y) = μ) ∧
    ∀ x, ∃ f : G K n ⧸ ratCentre K n → ℂ,
      (∀ g : G K n, f g = ψ (g⁻¹ * x) * starRingEnd ℂ (ψ g⁻¹)) ∧ c x = ∫ y, f y ∂μ

def TemperedAt (φ : G K n → ℂ) (v : Place K) : Prop :=
  letI : MeasurableSpace (LocalSLInAdelic n v) := borel _
  ∃ ψ c, SameRep φ ψ ∧ IsCoeff ψ c ∧ ∃ ν : Measure (LocalSLInAdelic n v), ν.IsHaarMeasure ∧
    ∀ p : ℝ, 2 < p → MemLp (fun x : LocalSLInAdelic n v => c x) (ENNReal.ofReal p) ν

def SupercuspidalAt (φ : G K n → ℂ) (v : Fin' K) : Prop :=
  ∃ ψ c, SameRep φ ψ ∧ IsCoeff ψ c ∧ HasCompactSupport (fun x : LocalSLInAdelic n (.inr v) => c x)

structure Isobaric (K : Type) [Field K] [NumberField K] (N : ℕ) where
  r : ℕ
  d : Fin r → ℕ
  φ : (i : Fin r) → G K (d i) → ℂ
  s : Fin r → ℝ
  sum_d : ∑ i, d i = N
  cusp : ∀ i, IsCuspForm (φ i)

def Isobaric.Unitary {N : ℕ} (P : Isobaric K N) : Prop := ∀ i, P.s i = 0

def Isobaric.Sat {N : ℕ} (P : Isobaric K N) (v : Fin' K) (β : Multiset ℂ) : Prop :=
  ∃ α : Fin P.r → Multiset ℂ, (∀ i, Satake (P.φ i) v (α i)) ∧
    β = ∑ i, (α i).map (fun a => a * (((q v : ℝ) ^ (-P.s i) : ℝ) : ℂ))

def euler (α : Multiset ℂ) (f : ℕ) : ℂ[X] := (α.map fun a => 1 - C a * X ^ f).prod

def tensor (α β : Multiset ℂ) : Multiset ℂ := α.bind fun a => β.map fun b => a * b

def symmetricPowerMultiset (a b : ℂ) (k : ℕ) : Multiset ℂ := (Multiset.range (k + 1)).map fun i => a ^ i * b ^ (k - i)

def RealOrCM (K : Type) [Field K] [NumberField K] : Prop := IsTotallyReal K ∨ IsCMField K

section Parts
variable (F : Type) [Field F] [NumberField F]

def FunctionFormAutomorphicInduction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], RealOrCM K →
  ∀ (N : ℕ) (S : G K N → ℂ), IsCuspForm S →
  ∃ P : Isobaric F (N * Module.finrank F K), P.Unitary ∧
    ∀ v : Fin' F, Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal →
    ∀ (T : Finset (Fin' K)), (∀ w, w ∈ T ↔ w.asIdeal.LiesOver v.asIdeal) →
    ∀ α : Fin' K → Multiset ℂ, (∀ w ∈ T, Satake S w (α w)) →
    ∃ β, P.Sat v β ∧ euler β 1 = ∏ w ∈ T, euler (α w) (w.asIdeal.inertiaDeg (𝓞 F))

def FunctionFormTensorProductLift : Prop :=
  ∀ (a b : ℕ) (π₁ : G F a → ℂ) (π₂ : G F b → ℂ), IsCuspForm π₁ → IsCuspForm π₂ →
  ∃ P : Isobaric F (a * b),
    (∀ v α β γ, Satake π₁ v α → Satake π₂ v β → P.Sat v γ → γ = tensor α β) ∧
    (((∀ᶠ v : Fin' F in Filter.cofinite, TemperedAt π₁ (.inr v)) ∨
      (∀ᶠ v : Fin' F in Filter.cofinite, TemperedAt π₂ (.inr v))) →
      P.Unitary ∧ ∀ v α β, Satake π₁ v α → Satake π₂ v β → P.Sat v (tensor α β))

def Tempered {K : Type} [Field K] [NumberField K] {n : ℕ} (π : G K n → ℂ) : Prop :=
  (∀ v : Place K, TemperedAt π v) ∧ ∀ v α, Satake π v α → ∀ x ∈ α, ‖x‖ = 1

def FunctionFormTemperedness : Prop :=
  (∀ a ≤ 5, ∀ π : G F a → ℂ, IsCuspForm π → Tempered π) ∧
  (∀ (K : Type) [Field K] [NumberField K] [Algebra F K],
    Group.IsSolvable (IntermediateField.normalClosure F K (AlgebraicClosure K) ≃ₐ[F]
      IntermediateField.normalClosure F K (AlgebraicClosure K)) →
    ∀ a ≤ 5, ∀ π : G K a → ℂ, IsCuspForm π → Tempered π) ∧
  (∀ a ≥ 6, ∀ π : G F a → ℂ, IsCuspForm π →
    (∃ v, SupercuspidalAt π v ∨ ∃ α, Satake π v α ∧ ∀ x ∈ α, ‖x‖ = 1) → Tempered π)

def FunctionFormSymmetricPowerLift : Prop :=
  ∀ π : G F 2 → ℂ, IsCuspForm π → ∀ k : ℕ, ∃ P : Isobaric F (k + 1), P.Unitary ∧
    ∀ v a b, Satake π v {a, b} → P.Sat v (symmetricPowerMultiset a b k)

def toAut (σ : Field.absoluteGaloisGroup F) : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := σ

instance instSMulCommClassAlgEquivAlgebraicClosureRingOfIntegers : SMulCommClass (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F)
    (𝓞 (AlgebraicClosure F)) :=
  ⟨fun σ r x => by
    apply Subtype.ext
    change σ ((r • x : 𝓞 (AlgebraicClosure F)) : AlgebraicClosure F) =
      ((r • (σ • x) : 𝓞 (AlgebraicClosure F)) : AlgebraicClosure F)
    rw [Algebra.smul_def, Algebra.smul_def]
    change σ (algebraMap F _ (r : F) * (x : AlgebraicClosure F)) =
      algebraMap F _ (r : F) * σ (x : AlgebraicClosure F)
    rw [map_mul, AlgEquiv.commutes]⟩

def IsConj (σ : Field.absoluteGaloisGroup F) : Prop :=
  ∃ ι : AlgebraicClosure F →+* ℂ, ∀ x, ι (toAut F σ x) = starRingEnd ℂ (ι x)

def FunctionFormArtinAutomorphy : Prop :=
  ∀ (N : ℕ) (ρ : Field.absoluteGaloisGroup F →* GL (Fin N) ℂ), Continuous ρ → 0 < N →
    (∀ W : Submodule ℂ (Fin N → ℂ), (∀ σ, ∀ x ∈ W, (ρ σ).val *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∀ c, IsConj F c → ∃ z : ℂˣ, ρ c = GeneralLinearGroup.scalar _ z) →
    ∃ π : G F N → ℂ, IsCuspForm π ∧
      ∀ (v : Fin' F) (Q : Ideal (𝓞 (AlgebraicClosure F))), Q.IsPrime → Q.LiesOver v.asIdeal →
        (∀ τ, toAut F τ ∈ Q.inertia (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → ρ τ = 1) →
        ∀ σ, IsArithFrobAt (𝓞 F) (toAut F σ) Q → Satake π v (ρ σ).val.charpoly.roots

def FunctionFormBaseChange : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], RealOrCM K →
  ∀ (N : ℕ) (π : G F N → ℂ), IsCuspForm π →
  ∃ P : Isobaric K N, P.Unitary ∧
    ∀ (v : Fin' F) (w : Fin' K), w.asIdeal.LiesOver v.asIdeal → ∀ α, Satake π v α →
      P.Sat w (α.map fun a => a ^ w.asIdeal.inertiaDeg (𝓞 F))

end Parts

def TheoremC : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F →
    FunctionFormAutomorphicInduction F ∧ FunctionFormTensorProductLift F ∧ FunctionFormTemperedness F ∧ FunctionFormSymmetricPowerLift F ∧ FunctionFormArtinAutomorphy F ∧ FunctionFormBaseChange F

end CuspidalFunctoriality

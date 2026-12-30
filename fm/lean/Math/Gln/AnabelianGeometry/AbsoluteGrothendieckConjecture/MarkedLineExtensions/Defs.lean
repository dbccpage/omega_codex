import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.Main

namespace AbsoluteGrothendieck.LocalLinesDensityOne
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity
noncomputable section

abbrev Kb (k : Type) [Field k] : Type := AlgebraicClosure k
abbrev AbsGaloisGroup₂ (k : Type) [Field k] : Type := Kb k ≃ₐ[k] Kb k

section Gp
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def ClosedCyclicSubgroup₂ (x : E) : Subgroup E := (Subgroup.zpowers x).topologicalClosure
def IsCharacterModOn (F : Subgroup E) (M : ℕ+) (l : E → ZMod M) : Prop :=
  IsLocallyConstant (fun u : F => l u) ∧ ∀ u ∈ F, ∀ v ∈ F, l (u * v) = l u + l v
def HasSumZeroCharacters (F : Subgroup E) {n : ℕ} (x : Fin n → E) : Prop := ∀ M : ℕ+,
  (∀ a : Fin n → ZMod M, (∃ l : E → ZMod M, IsCharacterModOn F M l ∧ ∀ c : Fin n, l (x c) = a c) ↔ ∑ c : Fin n, a c = 0) ∧
  ∀ l : E → ZMod M, IsCharacterModOn F M l → (∀ c : Fin n, l (x c) = 0) → ∀ u ∈ F, l u = 0
def Nrm (F N : Subgroup E) (M : ℕ+) {n : ℕ} (x : Fin n → E) : Prop := ∀ (c : Fin n), ∀ f ∈ F,
  f ∈ Subgroup.normalizer ((ClosedCyclicSubgroup₂ (x c) ⊔ N : Subgroup E) : Set E) → ∀ l : E → ZMod M, IsCharacterModOn F M l → l (x c) = 0 → l f = 0
def Pre0 (F : Subgroup E) {n : ℕ} (x : Fin n → E) : Prop := (∀ c : Fin n, x c ∈ F) ∧ (List.ofFn x).prod = 1 ∧
  ∀ (P : Type) [Group P] [Finite P] (ξ : Fin n → P), (List.ofFn ξ).prod = 1 →
    ∃! t : F →* P, IsLocallyConstant t ∧ ∀ (c : Fin n) (h : x c ∈ F), t ⟨x c, h⟩ = ξ c
end Gp

section Gl
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def Eps (ε : ℕ+ → Kb k) : Prop :=
  (∀ M : ℕ+, IsPrimitiveRoot (ε M) (M : ℕ)) ∧ ∀ M N : ℕ+, ε (M * N) ^ (N : ℕ) = ε M
def Chi (σ : AbsGaloisGroup₂ k) (M a : ℕ) : Prop := ∀ ζ : Kb k, ζ ^ M = 1 → σ ζ = ζ ^ a
variable (pr : E →* AbsGaloisGroup₂ k)
def IsCyclotomicMarking {n : ℕ} (x : Fin n → E) : Prop := ∀ (e : E) (c : Fin n), ∃ f ∈ pr.ker,
  ∀ N : Subgroup E, N.Normal → IsOpen (N : Set E) → ∀ a : ℕ, Chi (pr e) N.index a →
    (f * e) * x c * (f * e)⁻¹ * (x c ^ a)⁻¹ ∈ N
structure Mark {n : ℕ} (x : Fin n → E) : Prop where
  cont : Continuous pr
  mem : ∀ c : Fin n, x c ∈ pr.ker
  ab : HasSumZeroCharacters pr.ker x
  nrm : ∀ M : ℕ+, Nrm pr.ker ⊥ M x
  onto : ∀ (σ : AbsGaloisGroup₂ k) (c : Fin n), ∃ e ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x c) : Set E), pr e = σ
  chi : ∀ (M : ℕ+) (l : E → ZMod M), IsCharacterModOn pr.ker M l → ∀ (e : E) (c : Fin n) (a : ℕ), Chi (pr e) M a →
    l (e * x c * e⁻¹) = a * l (x c)
variable (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E)
def Cls (j i l : Fin (m + 2)) (d : Hat k) : Prop := ∀ M : ℕ+, ∃ r : Kb k,
  r ^ (M : ℕ) = algebraMap k (Kb k) (d.1 M : k) ∧
  ∀ la : E → ZMod M, IsCharacterModOn pr.ker M la → (∀ c : Fin (m + 2), la (x c.castSucc) = if c = j then 1 else 0) →
    ∀ e ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x i.castSucc) : Set E), ∀ e' ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x l.castSucc) : Set E),
      pr e = pr e' → pr e r = ε M ^ (la (e * e'⁻¹)).val * r
def Dcl (d : Fin (m + 2) → Fin (m + 2) → Hat k) : Prop :=
  (∀ j : Fin (m + 2), 0 < j → Cls pr ε x 0 j 1 (d 0 j)) ∧
  ∀ i j : Fin (m + 2), 0 < i → i < j → ∃ a : Hat k, Cls pr ε x i j 0 a ∧
    ∀ M : ℕ+, ∃ z : kˣ, (d i j).1 M = - a.1 M * (d 0 i).1 M * z ^ (M : ℕ)
end Gl

section Ln
variable (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
def IsPlaceOverPoint (O : ValuationSubring Ω) (a : Ω) : Prop := IsAlgebraic K a ∧ (∀ c : K, algebraMap K Ω c ∈ O) ∧
  algebraMap (RatFunc K) Ω RatFunc.X - a ∈ O.nonunits
def Ine (O : ValuationSubring Ω) (γ : Ω ≃ₐ[RatFunc K] Ω) : Prop :=
  (∀ z : Ω, IsAlgebraic K z → γ z = z) ∧ ∀ z : Ω, z ∈ O ↔ γ z ∈ O
end Ln

section Loc
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (pr : E →* AbsGaloisGroup₂ k)
  (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K)
def Line (M : ℕ+) (h : ZMod M) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : Algebra (RatFunc K) Ω) (_ : IsScalarTower K (RatFunc K) Ω)
    (_ : IsAlgClosure (RatFunc K) Ω) (ι : Kb k →+* Ω) (N : Subgroup E) (_ : N.Normal)
    (π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N),
    (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap K Ω (algebraMap k K c)) ∧
    (∀ l : E → ZMod M, IsCharacterModOn pr.ker M l → ∀ u ∈ N, l u = 0) ∧ Nrm pr.ker N M x ∧ Continuous π ∧
    (∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (e : E), π γ = (e : E ⧸ N) → ∀ z : Kb k, ι (pr e z) = γ (ι z)) ∧
    (∀ (O : ValuationSubring Ω) (a : Ω), IsPlaceOverPoint K O a → (∀ c : Fin (m + 2), a ≠ algebraMap K Ω (y c)) →
      ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ → π γ = 1) ∧
    ∀ c : Fin (m + 2), ∃ (O : ValuationSubring Ω) (f x' : E) (ν : Ω ≃ₐ[RatFunc K] Ω),
      IsPlaceOverPoint K O (algebraMap K Ω (y c)) ∧ f ∈ pr.ker ∧
      (∀ e : E, (∃ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ∧ π γ = ((f * e * f⁻¹ : E) : E ⧸ N)) ↔
        e ∈ ClosedCyclicSubgroup₂ (x c.castSucc) ⊔ N) ∧
      Ine K O ν ∧ (∀ r : Ω, r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c) →
        ν r = ι (ε M) * r) ∧ π ν = ((f * x' * f⁻¹ : E) : E ⧸ N) ∧
      ∀ l : E → ZMod M, IsCharacterModOn pr.ker M l → l x' = h * l (x c.castSucc)
def Full : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : Algebra (RatFunc K) Ω) (_ : IsScalarTower K (RatFunc K) Ω)
    (_ : IsAlgClosure (RatFunc K) Ω) (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E),
    (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap K Ω (algebraMap k K c)) ∧ Continuous π ∧
    (∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (z : Kb k), ι (pr (π γ) z) = γ (ι z)) ∧
    (∀ (O : ValuationSubring Ω) (a : Ω), IsPlaceOverPoint K O a → (∀ c : Fin (m + 2), a ≠ algebraMap K Ω (y c)) →
      ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ → π γ = 1) ∧
    ∀ c : Fin (m + 2), ∃ (O : ValuationSubring Ω) (f : E) (ν : Ω ≃ₐ[RatFunc K] Ω),
      IsPlaceOverPoint K O (algebraMap K Ω (y c)) ∧ f ∈ pr.ker ∧ Ine K O ν ∧
      (∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c) →
        ν r = ι (ε M) * r) ∧ π ν = f * x c.castSucc * f⁻¹
end Loc

section Pl
variable {k : Type} [Field k] [NumberField k]
def Imm (v : HeightOneSpectrum (𝓞 k)) (K : Type) [Field K] [Algebra k K] (w : Valuation K (WithZero (Multiplicative ℤ))) :
    Prop := (∀ c : k, w (algebraMap k K c) = v.valuation k c) ∧
  ∀ z : K, w z ≤ 1 → ∃ a : 𝓞 k, w (z - algebraMap k K (a : k)) < 1
def uu {K : Type} [Field K] {m : ℕ} (y : Fin (m + 2) → K) (i j : Fin (m + 2)) : K := (y j - y i) / (y 1 - y 0)
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (pr : E →* AbsGaloisGroup₂ k)
  (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E)
def Good (v : HeightOneSpectrum (𝓞 k)) (K : Type) [Field K] [Algebra k K]
    (w : Valuation K (WithZero (Multiplicative ℤ))) (y : Fin (m + 2) → K) : Prop :=
  Imm v K w ∧ Function.Injective y ∧
  (∀ M : ℕ+, (M : ℕ) + 1 = Ideal.absNorm v.asIdeal → Line pr ε x K y M 1) ∧
  ∀ B : ℕ, ∃ (M : ℕ+) (h : ZMod M), B < M ∧ IsUnit h ∧ Line pr ε x K y M h
end Pl

end
end AbsoluteGrothendieck.LocalLinesDensityOne

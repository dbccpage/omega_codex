import Gln.Functoriality.SmallRank.Statements.MaassForms.Main

open scoped NumberField Pointwise Matrix Kronecker
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
section
variable {m n : ℕ} {A : Type} [CommRing A]

noncomputable def dg (χ : Fin n → G → Aˣ) : Rep n A := fun g =>
  ⟨Matrix.diagonal fun j => (χ j g : A), Matrix.diagonal fun j => ((χ j g)⁻¹ : Aˣ),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
noncomputable def kroneckerGL₂ (g w : GL (Fin m) A) : GL (Fin (m * m)) A :=
  Units.map (Matrix.reindexAlgEquiv A A finProdFinEquiv).toMulEquiv.toMonoidHom
    (Matrix.GeneralLinearGroup.kronecker g w)
noncomputable def tens (r w : Rep m A) : Rep (m * m) A := fun g => kroneckerGL₂ (r g) (w g)
noncomputable def tw (r : Rep m A) (θ : G → Aˣ) : Rep m A := fun g => dg (fun _ => θ) g * r g
open Classical in
def IsInd (L M : Fld) (σ : Fin m → G) (θ : G → Aˣ) (w : Rep m A) : Prop :=
  ∀ g ∈ Gal L, ∀ i j, (w g).val i j =
    if (σ i)⁻¹ * g * σ j ∈ Gal M then (θ ((σ i)⁻¹ * g * σ j) : A) else 0
end

structure Cyc (m : ℕ) (F F' E₀ : Fld) (σ : Fin m → G) : Prop where
  sol : SolStep F F'
  tr : TR F'
  mem : ∀ j, σ j ∈ Gal (F ⊔ E₀)
  hom : ∃ ξ : G → Multiplicative (ZMod m), IsHom (Gal F) ξ ∧ (∀ g ∈ Gal F, ξ g = 1 ↔ g ∈ Gal F') ∧
    ∀ j, ξ (σ j) = Multiplicative.ofAdd (j.val : ZMod m)

def Big {m l : ℕ} [Fact l.Prime] (S : Set (GL (Fin m) (kl l))) : Prop :=
  ∃ (f : ℕ) (F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)) (N₀ H H₁ : Subgroup (GL (Fin m) (kl l)))
    (X : GL (Fin m) (kl l)), 23 ≤ l ^ f ∧
    ((∀ g, (F' g).val = g.val.map (· ^ l ^ f)) ∨ ∀ g, (F' g).val = (g⁻¹.val.map (· ^ l ^ f))ᵀ) ∧
    N₀ = F'.eqLocus (MonoidHom.id _) ⊓ Matrix.GeneralLinearGroup.det.ker ∧
    (H : Set (GL (Fin m) (kl l))) = S ∧ H₁ = H.map (MulAut.conj X).toMonoidHom ∧ Finite H ∧
    N₀ ≤ H₁ ∧ H₁ ≤ F'.eqLocus (MonoidHom.id _) ⊔ Subgroup.center _ ∧ ¬ l ∣ N₀.relIndex H₁ ∧
    ⁅N₀, N₀⁆ = N₀

structure Base (m : ℕ) (F E₀ : Fld) (S : Finset ℕ) : Prop where
  tr : TR F
  imaginaryQuadratic₂ : ImaginaryQuadratic E₀
  prime : ∀ p ∈ S, p.Prime
  small : ∀ p : ℕ, p.Prime → p ≤ m ^ 2 + 1 → p ∈ S
  ram : ∀ p : ℕ, p.Prime → ¬ UnramIn p (F ⊔ E₀) → p ∈ S
  unram : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal F ≤ Gal E₀
  split : ∀ P : Ideal Zb, P.IsMaximal → ((m : Zb) ∈ P ∨ ¬ UnramAt P F) → SplitAt P F E₀

structure Ok (m : ℕ) (D : Data) : Prop where
  base : Base m D.F D.E₀ D.S₁
  tp : ∀ i, (D.t i).Prime
  qp : ∀ i, (D.q i).Prime
  tne : D.t 0 ≠ D.t 1
  qne : D.q 0 ≠ D.q 1
  tq : ∀ i j, D.t i ≠ D.q j
  wmax : ∀ i, (D.w i).IsMaximal
  qw : ∀ i, (D.q i : Zb) ∈ D.w i
  tS : ∀ i, D.t i ∉ D.S₁
  qS : ∀ i, D.q i ∉ D.S₁
  deg : ∀ i, Dec (D.w i) ≤ Gal (D.F ⊔ D.E₀)
  ord : ∀ i, orderOf (D.q i : ZMod (D.t i)) = m
  big : ∀ i, D.t i * m ^ 2 < D.q i
  tame : ∀ i, Tame (D.w i) (D.t i) (D.θ i)
  omega : ∀ (i : Fin 2) (Ω : Fld), FiniteDimensional ℚ Ω → D.F ⊔ D.E₀ ≤ Ω →
    (D.F ⊔ D.E₀).relfinrank Ω ≤ m.factorial →
    (∀ P : Ideal Zb, P.IsMaximal → Off D.S₁ P → (i = 1 → ¬ Same D.F (D.w 0) P) →
      Ine P ⊓ Gal (D.F ⊔ D.E₀) ≤ Gal Ω) → Dec (D.w i) ≤ Gal Ω

variable {m : ℕ} (W : World m)

def IsSteinbergOfGivenTypes (D : Data) (π : W.Cusp) : Prop :=
  W.RC D.F D.E₀ π ∧ W.w0 π ∧ (∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → W.st π P) ∧
    (∀ i, W.typ π (D.w i) (D.q i) (D.θ i)) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∉ P → (∀ i, ¬ Same D.F (D.w i) P) → W.unr π P

def IsPotentiallyCrystalline (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep m (Ol l)) : Prop :=
  ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ W.cris l k' P ρ
def IsCrystallineDiagonalizable (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep m (Ol l)) : Prop :=
  ∃ χ : Fin m → G → (Ol l)ˣ, IsRep (loc k P) (dg χ) ∧ W.cris l k P (dg χ) ∧ W.simB l k P ρ (dg χ)
def PD : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep m (Ol l)), FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∈ P → IsRep (loc k P) ρ → IsPotentiallyCrystalline W l k P ρ →
    ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ IsCrystallineDiagonalizable W l k' P ρ

structure Ch (F' E₀ : Fld) {l : ℕ} [Fact l.Prime] (θ : G → (Ol l)ˣ) : Prop where
  rep : IsRep (Gal (F' ⊔ E₀)) (dg (n := m) fun _ => θ)
  pol : ∀ s ∈ Gal F', s ∉ Gal E₀ → ∀ g ∈ Gal (F' ⊔ E₀),
    eps l g ^ (m * m - m) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1
  alg : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsPotentiallyCrystalline W l (F' ⊔ E₀) P (dg fun _ => θ)

def TransferViaTensorProduct : Prop :=
  ∀ (D : Data) (K : Fld) (π π' : W.Cusp) (l : ℕ) [Fact l.Prime] ι, Ok m D → TR K → IsSteinbergOfGivenTypes W D π →
    IsSteinbergOfGivenTypes W D π' → l ≠ m →
    Big (red (W.r π l ι) '' (Gal (K ⊔ D.F ⊔ D.E₀) ⊓ Gal (cyc l) : Subgroup G)) →
    Irr (Gal (K ⊔ D.F ⊔ D.E₀) ⊓ Gal (cyc l)) (red (W.r π l ι)) →
    Iso (Gal (D.F ⊔ D.E₀)) (red (W.r π l ι)) (red (W.r π' l ι)) →
    W.Good K D.F D.E₀ π' → W.Good K D.F D.E₀ π

def ExistsAuxiliaryExtension : Prop :=
  ∀ (F E₀ N₀ : Fld) (B : Finset ℕ), TR F → ImaginaryQuadratic E₀ → FiniteDimensional ℚ N₀ → (∀ p ∈ B, p.Prime) →
    2 ∈ B → (∀ p : ℕ, p.Prime → ¬ UnramIn p E₀ → p ∈ B) →
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → SplitAt P F E₀) →
    ∃ F', SolStep F F' ∧ TR F' ∧ LinearlyDisjointFromGalois F F' N₀ ∧
      (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → SplitAt P F F') ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ UnramAt P F' → SplitAt P F' E₀

def Tower : Prop :=
  ∀ (F E₀ N N₀ : Fld) (B Z : Finset ℕ), TR F → ImaginaryQuadratic E₀ → FiniteDimensional ℚ N →
    FiniteDimensional ℚ N₀ → (∀ p ∈ B, p.Prime) → (∀ p ∈ Z, p.Prime ∧ p ∉ B ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal E₀) →
    ∃ F', Relation.ReflTransGen SolStep F F' ∧ TR F' ∧ LinearlyDisjointFromGalois F F' N₀ ∧
      (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → SplitAt P F' N) ∧
      (∀ P : Ideal Zb, P.IsMaximal → ¬ Off Z P → SplitAt P F F') ∧
      (∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal F' ≤ Gal E₀) ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ UnramAt P F' → SplitAt P F' E₀

def CycEx : Prop :=
  ∀ (m : ℕ) (F E₀ N₀ : Fld) (B : Finset ℕ), m.Prime → m ≠ 2 → TR F → ImaginaryQuadratic E₀ →
    FiniteDimensional ℚ N₀ → F ≤ N₀ → ∃ F' σ, Cyc m F F' E₀ σ ∧ (∀ j, σ j ∈ Gal N₀) ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → SplitAt P F F'

def Teich : Prop := ∀ (l : ℕ) [Fact l.Prime], ∃ ω : (kl l)ˣ →* (Ol l)ˣ,
  ∀ x, IsLocalRing.residue (Ol l) (ω x) = x

def IndEx : Prop :=
  ∀ (m : ℕ) (W : World m) (l : ℕ) [Fact l.Prime] (F F' E₀ : Fld) σ (θ : G → (Ol l)ˣ), Odd m → TR F →
    ImaginaryQuadratic E₀ → Cyc m F F' E₀ σ → Ch W F' E₀ θ → ∃ w, IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w ∧
      IsRep (Gal (F ⊔ E₀)) w ∧ ∀ r : Rep m (Ol l), Polar F E₀ r → Polar F E₀ (tens r w)

def InducedCharacterAbsIrreducible : Prop :=
  ∀ (m l : ℕ) [Fact l.Prime] (F F' E₀ : Fld) σ (θ : G → (kl l)ˣ) (w : Rep m (kl l))
    (H₀ : Subgroup G) (x : G) (j₀ : Fin m), m.Prime → l ≠ m → ImaginaryQuadratic E₀ → Cyc m F F' E₀ σ →
    IsHom (Gal (F' ⊔ E₀)) θ → IsHom (Gal (F ⊔ E₀)) w → IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w →
    H₀ ≤ Gal (F ⊔ E₀) → (∀ j, σ j ∈ H₀) → (w '' H₀).Finite → x ∈ H₀ → x ∈ Gal (F' ⊔ E₀) →
    (∀ j, θ ((σ j)⁻¹ * x * σ j) = 1 ↔ j ≠ j₀) →
    Irr H₀ w ∧ ∃ U : Subgroup (GL (Fin m) (kl l)), (U : Set _) = w '' H₀ ∧ Finite U ∧
      IsSolvable U ∧ ¬ l ∣ Nat.card U

def AdequateIrreducibleImage : Prop :=
  ∀ (m l : ℕ) [Fact l.Prime] (H₀ : Subgroup G) (r w : Rep m (kl l)), m.Prime → m ≠ 2 → l ≠ m →
    IsHom H₀ r → IsHom H₀ w → Big (r '' H₀) → Irr H₀ w →
    (∃ U : Subgroup (GL (Fin m) (kl l)), (U : Set _) = w '' H₀ ∧ Finite U ∧ IsSolvable U ∧
      ¬ l ∣ Nat.card U) → Irr H₀ (tens r w) ∧ Adequate (tens r w '' H₀)

end TensorProductLifting

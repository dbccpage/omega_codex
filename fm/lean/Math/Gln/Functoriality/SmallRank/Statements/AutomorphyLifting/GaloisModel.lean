import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.Statement
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.AdelicHecke

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement

abbrev Ql (l : ℕ) [Fact l.Prime] : Type := PadicAlgCl l
noncomputable abbrev Ol (l : ℕ) [Fact l.Prime] : ValuationSubring (Ql l) :=
  (Valued.v : Valuation (Ql l) NNReal).valuationSubring
abbrev kl (l : ℕ) [Fact l.Prime] : Type := IsLocalRing.ResidueField (Ol l)
abbrev Rep (m : ℕ) (A : Type) [CommRing A] : Type := G → GL (Fin m) A

section
variable {m l : ℕ} [Fact l.Prime] {A : Type}

noncomputable def gen (ρ : Rep m (Ol l)) : Rep m (Ql l) :=
  fun g => Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (ρ g)
noncomputable def red (ρ : Rep m (Ol l)) : Rep m (kl l) :=
  fun g => Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) (ρ g)
noncomputable def eps (l : ℕ) [Fact l.Prime] (g : G) : Ql l :=
  algebraMap ℚ_[l] (Ql l) ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l])

def IsHom {M : Type} [Monoid M] (H : Subgroup G) (r : G → M) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b
def IsRep (H : Subgroup G) (ρ : Rep m (Ol l)) : Prop :=
  IsHom H ρ ∧ ContinuousOn (fun g => ((gen ρ g).val : Matrix (Fin m) (Fin m) (Ql l))) H
def Iso [CommRing A] (H : Subgroup G) (r r' : Rep m A) : Prop :=
  ∃ X : GL (Fin m) A, ∀ h ∈ H, r' h = X * r h * X⁻¹
def Irr [Field A] (H : Subgroup G) (r : Rep m A) : Prop :=
  ∀ V : Submodule A (Fin m → A), (∀ h ∈ H, ∀ v ∈ V, (r h).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
noncomputable def loc (k : Fld) (P : Ideal Zb) : Subgroup G := Dec P ⊓ Gal k
def Unram [CommRing A] (k : Fld) (P : Ideal Zb) (r : Rep m A) : Prop := ∀ g ∈ Ine P ⊓ Gal k, r g = 1
def Off (B : Finset ℕ) (P : Ideal Zb) : Prop := ∀ p ∈ B, p.Prime → (p : Zb) ∉ P
def Same (k : Fld) (P P' : Ideal Zb) : Prop := ∃ g ∈ Gal k, P' = g • P
noncomputable def cyc (n : ℕ) : Fld := IntermediateField.adjoin ℚ {z : Qb | z ^ n = 1}
def NoZeta (n : ℕ) (k : Fld) : Prop := ∀ z ∈ k, z ^ n = 1 → z = 1
def TR (k : Fld) : Prop := FiniteDimensional ℚ k ∧ NumberField.IsTotallyReal k
def ImaginaryQuadratic (E₀ : Fld) : Prop :=
  ∃ (d : ℕ) (δ : Qb), 0 < d ∧ δ ^ 2 = -(d : Qb) ∧ E₀ = IntermediateField.adjoin ℚ {δ}
def LinearlyDisjointFromGalois (k N M : Fld) : Prop := ∀ g ∈ Gal k, ∃ h ∈ Gal N, h⁻¹ * g ∈ Gal M
def Polar (F E₀ : Fld) (ρ : Rep m (Ol l)) : Prop :=
  ∀ s ∈ Gal F, s ∉ Gal E₀ → ∃ X : GL (Fin m) (Ql l), ∀ g ∈ Gal (F ⊔ E₀),
    eps l g ^ (m - 1) • ((gen ρ (s * g * s⁻¹)).val * X.val * (gen ρ g).valᵀ) = X.val
def Flag (H : Subgroup G) (ρ : Rep m (Ol l)) (χ : G → (Ql l)ˣ) : Prop :=
  IsHom H χ ∧ ∃ X : GL (Fin m) (Ql l), ∀ g ∈ H, (X * gen ρ g * X⁻¹).val.BlockTriangular id ∧
    ∀ i : Fin m, (X * gen ρ g * X⁻¹).val i i = χ g * (eps l g ^ i.val)⁻¹
def Tame [CommRing A] (P : Ideal Zb) (t : ℕ) (θ : G → Aˣ) : Prop :=
  IsHom (Ine P) θ ∧ (∀ g, θ g ^ t = 1) ∧ (∃ g ∈ Ine P, θ g ≠ 1) ∧
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal N, θ g = 1
def TypeAt (k : Fld) (P : Ideal Zb) (ρ : Rep m (Ol l)) (q : ℕ) (θ : G → (Ql l)ˣ) : Prop :=
  ∃ X : GL (Fin m) (Ql l), ∀ g ∈ Ine P ⊓ Gal k,
    (X * gen ρ g * X⁻¹).val = Matrix.diagonal fun j : Fin m => ((θ g ^ q ^ j.val : (Ql l)ˣ) : Ql l)
noncomputable def pull (ι : Ql l ≃+* ℂ) (θ : G → ℂˣ) : G → (Ql l)ˣ :=
  fun g => Units.map ι.symm.toRingHom.toMonoidHom (θ g)
def Adequate (S : Set (GL (Fin m) (kl l))) : Prop :=
  (∀ c : GL (Fin m) (kl l) → kl l, (∀ g ∈ S, ∀ h ∈ S, c (g * h) = c g + c h) → ∀ g ∈ S, c g = 0) ∧
  (∀ c : GL (Fin m) (kl l) → Matrix (Fin m) (Fin m) (kl l),
    (∀ g ∈ S, ∀ h ∈ S, ∃ a : kl l, c (g * h) = c g + g.val * c h * g⁻¹.val + a • 1) →
    ∃ X, ∀ g ∈ S, ∃ a : kl l, c g = g.val * X * g⁻¹.val - X + a • 1) ∧
  ∀ V : Submodule (kl l) (Matrix (Fin m) (Fin m) (kl l)), V ≠ ⊥ →
    (∀ g ∈ S, ∀ x ∈ V, g.val * x * g⁻¹.val ∈ V) →
    (∀ V' ≤ V, (∀ g ∈ S, ∀ x ∈ V', g.val * x * g⁻¹.val ∈ V') → V' = ⊥ ∨ V' = V) →
    ∃ σ ∈ S, ¬ l ∣ orderOf σ ∧ ∃ (α : kl l) (e : Matrix (Fin m) (Fin m) (kl l)), e * e = e ∧
      σ.val * e = α • e ∧ e * σ.val = α • e ∧ (∀ v, σ.val *ᵥ v = α • v → e *ᵥ v = v) ∧
      ∃ x ∈ V, (e * x).trace ≠ 0
def HasDirichletDensityOne (𝓛 : Set ℕ) : Prop :=
  NumberField.Set.HasDirichletDensity
    {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ∈ 𝓛} 1
end

abbrev LocPred (m : ℕ) : Type := ∀ (l : ℕ) [Fact l.Prime], Fld → Ideal Zb → Rep m (Ol l) → Prop

structure World (m : ℕ) where
  Cusp : Type
  fld : Cusp → Fld
  dual : Cusp → Cusp
  cj : Cusp → Cusp
  tw : Fld → Cusp → Cusp
  bc : Cusp → Cusp → Prop
  ω : Cusp → (Qb →+* ℂ) → (ℝˣ →* ℂˣ)
  act : (ℂ ≃+* ℂ) → Cusp → Cusp
  r : Cusp → ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep m (Ol l)
  unr : Cusp → Ideal Zb → Prop
  st : Cusp → Ideal Zb → Prop
  typ : Cusp → Ideal Zb → ℕ → (G → ℂˣ) → Prop
  w0 : Cusp → Prop
  wt : Cusp → ℕ
  sp : LocPred m
  cris : LocPred m
  eta : LocPred m
  pd : LocPred m
  pct : ∀ (l : ℕ) [Fact l.Prime], Fld → Ideal Zb → Rep m (Ol l) → ℕ → (G → (Ql l)ˣ) → Prop
  simB : ∀ (l : ℕ) [Fact l.Prime], Fld → Ideal Zb → Rep m (Ol l) → Rep m (Ol l) → Prop
  sim : ∀ (l : ℕ) [Fact l.Prime], Fld → Ideal Zb → Rep m (Ol l) → Rep m (Ol l) → Prop

namespace World
variable {m : ℕ} (W : World m)

def RC (F E₀ : Fld) (π : W.Cusp) : Prop :=
  TR F ∧ ImaginaryQuadratic E₀ ∧ W.fld π = F ⊔ E₀ ∧ W.cj π = W.dual π
def SD (F : Fld) (τ : W.Cusp) : Prop := TR F ∧ W.fld τ = F ∧ τ = W.dual τ
def Pol (π : W.Cusp) : Prop := (∃ F E₀, W.RC F E₀ π) ∨ ∃ F, W.SD F π
def Auto (F E₀ : Fld) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (R : Rep m (Ol l)) : Prop :=
  ∃ Pi, W.RC F E₀ Pi ∧ Iso (Gal (F ⊔ E₀)) (gen R) (gen (W.r Pi l ι))
def Good (K F E₀ : Fld) (π : W.Cusp) : Prop :=
  ∃ (l : ℕ) (_ : Fact l.Prime) (ι : Ql l ≃+* ℂ), W.Auto (K ⊔ F) E₀ l ι (W.r π l ι)

def SelfDualTotallyRealBaseChange : Prop :=
  ∀ (F K : Fld) (τ : W.Cusp), F ≤ K → TR K → W.SD F τ →
    (∃ B : Finset ℕ, ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), l ∉ B →
      Irr (Gal F) (gen (W.r τ l ι))) →
    ∃ τK, W.SD K τK ∧ ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
      Iso (Gal K) (gen (W.r τ l ι)) (gen (W.r τK l ι))
end World

structure Data where
  F : Fld
  E₀ : Fld
  S₁ : Finset ℕ
  t : Fin 2 → ℕ
  q : Fin 2 → ℕ
  w : Fin 2 → Ideal Zb
  θ : Fin 2 → G → ℂˣ

def IsOverSetOrRamified (F : Fld) (S₁ : Finset ℕ) (P : Ideal Zb) : Prop := (∃ p ∈ S₁, (p : Zb) ∈ P) ∨ ¬ UnramAt P F

structure Base (m : ℕ) (F E₀ : Fld) (S₁ : Finset ℕ) : Prop where
  tr : TR F
  imaginaryQuadratic₂ : ImaginaryQuadratic E₀
  prime : ∀ p ∈ S₁, p.Prime
  small : ∀ p : ℕ, p.Prime → p ≤ m ^ 2 + 1 → p ∈ S₁
  unram : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal F ≤ Gal E₀
  split : ∀ P : Ideal Zb, P.IsMaximal → IsOverSetOrRamified F S₁ P → SplitAt P F E₀

structure Data.Ok (m : ℕ) (D : Data) : Prop where
  base : Base m D.F D.E₀ D.S₁
  tp : ∀ i, (D.t i).Prime
  qp : ∀ i, (D.q i).Prime
  tne : D.t 0 ≠ D.t 1
  qne : D.q 0 ≠ D.q 1
  tq : ∀ i j, D.t i ≠ D.q j
  wmax : ∀ i, (D.w i).IsMaximal
  qw : ∀ i, (D.q i : Zb) ∈ D.w i
  wS : ∀ i, ¬ IsOverSetOrRamified D.F D.S₁ (D.w i)
  deg : ∀ i, Dec (D.w i) ≤ Gal (D.F ⊔ D.E₀)
  ord : ∀ i, orderOf (D.q i : ZMod (D.t i)) = m
  big : ∀ i, D.t i * m ^ 2 < D.q i
  tame : ∀ i, Tame (D.w i) (D.t i) (D.θ i)
  omega : ∀ (i : Fin 2) (Ω : Fld), FiniteDimensional ℚ Ω → D.F ⊔ D.E₀ ≤ Ω →
    (D.F ⊔ D.E₀).relfinrank Ω ≤ m.factorial →
    (∀ P : Ideal Zb, P.IsMaximal → ¬ IsOverSetOrRamified D.F D.S₁ P → (i = 1 → ¬ Same D.F (D.w 0) P) →
      Ine P ⊓ Gal (D.F ⊔ D.E₀) ≤ Gal Ω) → Dec (D.w i) ≤ Gal Ω

def World.InSteinbergTypeClass {m : ℕ} (W : World m) (D : Data) (π : W.Cusp) : Prop :=
  W.RC D.F D.E₀ π ∧ W.w0 π ∧ (∀ P : Ideal Zb, P.IsMaximal → IsOverSetOrRamified D.F D.S₁ P → W.st π P) ∧
    (∀ i, W.typ π (D.w i) (D.q i) (D.θ i)) ∧
    ∀ P : Ideal Zb, P.IsMaximal → ¬ IsOverSetOrRamified D.F D.S₁ P → (∀ i, ¬ Same D.F (D.w i) P) → W.unr π P

end AutomorphyLiftingStatement

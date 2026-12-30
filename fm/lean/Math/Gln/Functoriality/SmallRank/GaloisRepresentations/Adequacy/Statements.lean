import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalStatements

open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open scoped Matrix

namespace TameTaylorWilesSystems
section
variable {m c n l : ℕ} [Fact l.Prime]
noncomputable def kroneckerGLUnequalRank {A : Type} [CommRing A] (g : GL (Fin m) A) (w : GL (Fin c) A) : GL (Fin (m * c)) A :=
  Units.map (Matrix.reindexAlgEquiv A A finProdFinEquiv).toMulEquiv.toMonoidHom
    (Matrix.GeneralLinearGroup.kronecker g w)
noncomputable def kroneckerRep₃ {A : Type} [CommRing A] (r : Rep m A) (u : Rep c A) : Rep (m * c) A :=
  fun g => kroneckerGLUnequalRank (r g) (u g)
def IsAdequateSpanning (S : Set (GL (Fin m) (kl l))) : Prop :=
  ∃ H : Subgroup (GL (Fin m) (kl l)), (H : Set _) = S ∧ Finite H ∧ Adequate S ∧
    Submodule.span (kl l) {x | ∃ g ∈ S, g.val = x ∧ ¬ l ∣ orderOf g} = ⊤
def IsBigSimpleModCentre (S : Set (GL (Fin m) (kl l))) : Prop :=
  ∃ (f : ℕ) (F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)) (N₀ H H₁ : Subgroup (GL (Fin m) (kl l)))
    (X : GL (Fin m) (kl l)), 23 ≤ l ^ f ∧ LarsenPink.Kind (l ^ f) F' ∧
    N₀ = LarsenPink.fix F' ⊓ Matrix.GeneralLinearGroup.det.ker ∧
    (H : Set (GL (Fin m) (kl l))) = S ∧ H₁ = H.map (MulAut.conj X).toMonoidHom ∧ Finite H ∧
    N₀ ≤ H₁ ∧ H₁ ≤ LarsenPink.fix F' ⊔ Subgroup.center _ ∧ ¬ l ∣ N₀.relIndex H₁ ∧
    ⁅N₀, N₀⁆ = N₀ ∧ IsSimpleGroup (N₀ ⧸ Subgroup.center N₀)
def Aff (e : Fin n ≃ ZMod l × ZMod c) (g : GL (Fin n) (kl l)) (s b : ZMod l) (d : ZMod c) : Prop :=
  ∀ i j, g.val i j ≠ 0 → e i = (s * (e j).1 + b, (e j).2 + d)
def Cyc (t q : ℕ) (x : GL (Fin m) (kl l)) : Prop :=
  ∃ (Y : GL (Fin m) (kl l)) (ζ : kl l), IsPrimitiveRoot ζ t ∧
    (Y * x * Y⁻¹).val = Matrix.diagonal fun j => ζ ^ q ^ j.val
end

namespace T
def AdTens : Prop := ∀ (m c l : ℕ) [Fact l.Prime] (H₀ K : Subgroup G) (r : Rep m (kl l))
  (u : Rep c (kl l)), 3 ≤ m → Odd m → IsHom H₀ r → IsHom H₀ u → IsBigSimpleModCentre (r '' H₀) → IsAdequateSpanning (u '' H₀) →
  K ≤ H₀ → (∀ g ∈ H₀, ∀ h ∈ K, g * h * g⁻¹ ∈ K) → (∃ h ∈ K, r h ∉ Subgroup.center _) →
  (∃ U : Subgroup (GL (Fin c) (kl l)), Group.IsSolvable U ∧ ∀ h ∈ K, u h ∈ U) →
  IsAdequateSpanning (kroneckerRep₃ r u '' H₀) ∧ Irr H₀ (kroneckerRep₃ r u)
def AdBasic : Prop := ∀ (m l : ℕ) [Fact l.Prime] (S : Set (GL (Fin m) (kl l))),
  (IsBigSimpleModCentre S → TensorProductLifting.Big S ∧ (3 ≤ m → Odd m → IsAdequateSpanning S)) ∧
  (∀ (H₀ : Subgroup G) (r : Rep m (kl l)), S = r '' H₀ → IsAdequateSpanning S → Irr H₀ r) ∧
  ∀ X : GL (Fin m) (kl l), (IsAdequateSpanning S → IsAdequateSpanning ((fun g => X * g * X⁻¹) '' S)) ∧
    (IsBigSimpleModCentre S → IsBigSimpleModCentre ((fun g => X * g * X⁻¹) '' S))
def AdPrime : Prop := ∀ (n l : ℕ) [Fact l.Prime] (H₀ : Subgroup G) (r : Rep n (kl l))
  (U : Subgroup (GL (Fin n) (kl l))), 0 < n → IsHom H₀ r → Irr H₀ r → (U : Set _) = r '' H₀ →
  ¬ l ∣ Nat.card U → IsAdequateSpanning (r '' H₀)
def AdequacyDihedralCase : Prop := ∀ (n c l : ℕ) [Fact l.Prime] (e : Fin n ≃ ZMod l × ZMod c)
  (H : Subgroup (GL (Fin n) (kl l))), l ≠ 2 → ¬ l ∣ c → Finite H →
  (∀ g ∈ H, ∃ s b d, (s = 1 ∨ s = -1) ∧ Aff e g s b d) →
  (∀ b d, ∃ g ∈ H, Aff e g (-1) b d) →
  (∀ i j, i ≠ j → ∃ a ∈ H, Aff e a 1 0 0 ∧ a.val i i ≠ a.val j j) → IsAdequateSpanning (H : Set (GL (Fin n) (kl l)))
def AdequacyElement : Prop := ∀ (m l t q : ℕ) [Fact l.Prime] (Δ : Type) [Group Δ] [Finite Δ]
  (r : Δ →* GL (Fin m) (kl l)) (M : Subgroup Δ) (x φ g₀ : Δ), 3 ≤ m → Odd m → t.Prime →
  orderOf (q : ZMod t) = m → IsBigSimpleModCentre (Set.range r) → Cyc t q (r x) → r (φ * x * φ⁻¹) = r x ^ q →
  M.Normal → (∃ h ∈ M, r h ∉ Subgroup.center _) →
  ∃ n : M, (∀ i, n ∈ derivedSeries M i) ∧ r (g₀ * n * x * (g₀ * n)⁻¹) = r x ^ q ∧
    ∃ a : kl l, (r (g₀ * n)).val.charpoly = X ^ m - C a
def AdequacyElementPair : Prop := ∀ (m l t q : ℕ) [Fact l.Prime] (Δ : Type) [Group Δ] [Finite Δ]
  (r : Fin 2 → Δ →* GL (Fin m) (kl l)) (M : Subgroup Δ) (x φ g₀ : Δ), 3 ≤ m → Odd m → t.Prime →
  orderOf (q : ZMod t) = m → M.Normal →
  (∀ i, IsBigSimpleModCentre (Set.range (r i)) ∧ Cyc t q (r i x) ∧ r i (φ * x * φ⁻¹) = r i x ^ q ∧
    ∃ h ∈ M, r i h ∉ Subgroup.center _) →
  ∃ n : M, (∀ i, n ∈ derivedSeries M i) ∧ ∀ i, ∃ a : kl l, (r i (g₀ * n)).val.charpoly = X ^ m - C a
def AdTame : Prop := ∀ (n h c₀ l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol l))
  (e : ℕ) (s : G), FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∈ P → IsRep (loc k P) ρ →
  Box n h k P ρ → e = (Gal k).relIndex (Ine P) → 0 < h → c₀ * (e * h) + 1 < l → LarsenPink.Gen P l s →
  s ^ e ∈ Gal k → ∀ μ μ' : kl l, (red ρ (s ^ e)).val.charpoly.IsRoot μ →
    (red ρ (s ^ e)).val.charpoly.IsRoot μ' → ∀ c : ℕ, 0 < c → c ≤ c₀ → μ ^ c = μ' ^ c → μ = μ'
def AdNormal : Prop := ∀ (m l : ℕ) [Fact l.Prime] (Γ : Subgroup (GL (Fin m) (kl l))), 3 ≤ m →
  (∀ t, Finite Γ → LarsenPink.Concl l t Γ → IsBigSimpleModCentre (Γ : Set (GL (Fin m) (kl l)))) ∧
  ∀ Γ' Γ'' : Subgroup (GL (Fin m) (kl l)), IsBigSimpleModCentre (Γ : Set (GL (Fin m) (kl l))) → Γ' ≤ Γ'' → Γ'' ≤ Γ →
    (∀ g ∈ Γ, ∀ h ∈ Γ', g * h * g⁻¹ ∈ Γ') → ¬ Γ' ≤ Subgroup.center _ →
    ⁅Γ, Γ⁆ ≤ Γ' ∧ IsBigSimpleModCentre (Γ'' : Set (GL (Fin m) (kl l)))
end T
end TameTaylorWilesSystems

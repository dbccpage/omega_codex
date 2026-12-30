import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.Main
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.MarkedLineGroup

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR AffineCurveCorrespondences PuncturedLineSections

noncomputable section

def HOd (R : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ), Prop) : Prop := ∀ (p e : ℕ) [Fact p.Prime], 3 < p → 4 ≤ e → R p (2 ^ e)
def Ge (p : ℕ) [Fact p.Prime] (g : G0 p) : Prop := ∀ c : k0 p, g (c : Ω0 p) = c
def PwL : Prop := HOd fun p _ N => (OrbifoldTripodKernel p N).Normal ∧ (∀ g ∈ OrbifoldTripodKernel p N, Ge p g) ∧ (∀ w : ValuationSubring (Ω0 p), w ≠ ⊤ → (OrbifoldTripodKernel p N).relIndex (InertiaClosureSubgroup₂ p N {w}) ≠ 0 ∧
    ∀ g : G0 p, Ge p g → (g ∈ InertiaClosureSubgroup₂ p N {w} ↔ ∀ x ∈ OrbifoldTowerField p N, g x ∈ w ↔ x ∈ w)) ∧ ∀ y, IsReachedByMobiusAndSquareRoots p N (yy p) y → y ∈ OrbifoldTowerField p N ∧ SameInseparabilityDegree p (yy p) y ∧ (∀ g : G0 p, IsReachedByMobiusAndSquareRoots p N (yy p) (g y)) ∧
  (∀ σ : RingAut (Ω0 p), (∀ c : k0 p, σ (c : Ω0 p) = c) → σ y = y → σ (yy p) = yy p) ∧ ∀ (w w' : ValuationSubring (Ω0 p)) (v : Option (k0 p)), TakesValueAt p w y v → TakesValueAt p w' y v →
    ∃ g : G0 p, Ge p g ∧ g y = y ∧ ∀ x, g x ∈ w' ↔ x ∈ w
def PwM : Prop := HOd fun p _ N => (∃ y, y ^ 8 = yy p ∧ IsReachedByMobiusAndSquareRoots p N (yy p) y ∧ HasAtLeastFullMarks p y 8 ∧ ∀ w : ValuationSubring (Ω0 p), w.valuation (yy p - 1) < 1 → IsUnramifiedOverCusp p y w) ∧
  ∀ (y : Ω0 p) (n : ℕ), IsReachedByMobiusAndSquareRoots p N (yy p) y → HasAtLeastFullMarks p y n → 7 ≤ n → (∀ y', IsReachedByMobiusAndSquareRoots p N y y' → HasAtLeastFullMarks p y' n) ∧ ∀ (v₀ v₁ : Option (k0 p)) (m : ℕ), ∃ y', IsReachedByMobiusAndSquareRoots p N y y' ∧ HasAtLeastFullMarks p y' m ∧
    (m : ℕ∞) ≤ {x : Ω0 p | ∃ g : G0 p, Ge p g ∧ g y = y ∧ x = g y'}.encard ∧
    ∀ w : ValuationSubring (Ω0 p), IsUnramifiedOverCusp p y w → TakesValueAt p w y v₀ ∨ TakesValueAt p w y v₁ → IsUnramifiedOverCusp p y' w
def PwG : Prop := HOd fun p _ N => ∀ (y₀ : Ω0 p) (w₀ w₁ : ValuationSubring (Ω0 p)) (g : G0 p), IsReachedByMobiusAndSquareRoots p N (yy p) y₀ → HasAtLeastFullMarks p y₀ 7 → IsUnramifiedOverCusp p y₀ w₀ → IsUnramifiedOverCusp p y₀ w₁ → w₁ = w₀ ∨ Apa p y₀ w₀ w₁ → Ge p g →
  (∀ y, IsReachedByMobiusAndSquareRoots p N y₀ y → IsUnramifiedOverCusp p y w₀ → IsUnramifiedOverCusp p y w₁ → g y = y) → g ∈ InertiaClosureSubgroup₂ p N {w₀, w₁}
def PwF : Prop := HOd fun p _ N => ∀ (y : Ω0 p) (w : Fin 3 → ValuationSubring (Ω0 p)), IsReachedByMobiusAndSquareRoots p N (yy p) y → HasAtLeastFullMarks p y 7 → (∀ i, IsUnramifiedOverCusp p y (w i)) → (∀ i j, i ≠ j → Apa p y (w i) (w j)) →
  ∀ b ∈ InertiaClosureSubgroup₂ p N {w 0, w 1}, ∀ c ∈ InertiaClosureSubgroup₂ p N {w 1, w 2}, b * c ∈ InertiaClosureSubgroup₂ p N {w 0, w 2} → ∃ i ∈ InertiaClosureSubgroup₂ p N {w 0}, ∃ j ∈ InertiaClosureSubgroup₂ p N {w 1}, b = i * j
def PwZ : Prop := HOd fun p _ N => ∀ (U : Subgroup (G0 p)) (z : G0 p), IsOpen (U : Set (G0 p)) → Ge p z → (∀ v ∈ U, Ge p v → z * v * z⁻¹ * v⁻¹ ∈ OrbifoldTripodKernel p N) → z ∈ OrbifoldTripodKernel p N
def PwP : Prop := HOd fun p _ N => ∀ w w' : ValuationSubring (Ω0 p), w.valuation (yy p - 1) < 1 → w'.valuation (yy p - 1) < 1 → ¬ SameTowerPlace p N w w' → (∃ u, IsFullyMarkedLevel p N w' u ∧ IsUnramifiedOverCusp p u w ∧ TakesValueAt p w u none) ∧
  ∀ (n : ℕ) (U : Subgroup (G0 p)), IsOpen (U : Set (G0 p)) → ∃ (y : Ω0 p) (g : G0 p) (w'' : ValuationSubring (Ω0 p)), g ∈ U ∧ Ge p g ∧ (∀ x, g x ∈ w'' ↔ x ∈ w) ∧ IsReachedByMobiusAndSquareRoots p N (yy p) y ∧ HasAtLeastFullMarks p y n ∧
    IsUnramifiedOverCusp p y w ∧ IsUnramifiedOverCusp p y w' ∧ IsUnramifiedOverCusp p y w'' ∧ Apa p y w w' ∧ Apa p y w w'' ∧ Apa p y w' w''
def PwN : Prop := ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (P : MvPolynomial (Fin 2) k), P ≠ 0 → ∀ (S S' : Ω) (T : Finset k), P.totalDegree < T.card → S ≠ 0 →
  (∀ c ∈ T, MvPolynomial.aeval ![algebraMap k Ω c * S, algebraMap k Ω c * S'] P = 0) → ∃ e : k, S' = algebraMap k Ω e * S
def PwA : Prop := ∀ (Γ H : Type) [Group Γ] [Group H] (φ ψ : Γ →* H) (I : Subgroup H), Finite I → (∀ q, ∃ a ∈ I, ∃ b ∈ I, ψ q = a * φ q * b) →
  ∃ a ∈ I, ∃ V : Subgroup Γ, V.FiniteIndex ∧ V.Normal ∧ ∀ q ∈ V, ψ q = a * φ q * a⁻¹
def PwC : Prop := HOd fun p _ N => ∀ C (w : ValuationSubring (Ω0 p)) Pa, w.valuation (yy p - 1) < 1 → IsPartnerRelation p N C w Pa → ∃ π : RingAut (Ω0 p), ∀ u, IsFullyMarkedLevel p N w u → Pa u (π u)
def PwB : Prop := HOd fun p _ N => ∀ F C (w : ValuationSubring (Ω0 p)) Pa (π : RingAut (Ω0 p)), Cro p N F C → w.valuation (yy p - 1) < 1 → IsPartnerRelation p N C w Pa → (∀ u, IsFullyMarkedLevel p N w u → Pa u (π u)) →
  ∀ q ∈ C, ∀ w' : ValuationSubring (Ω0 p), (∀ x, q.2 x ∈ w' ↔ x ∈ w) → ∃ β ∈ InertiaClosureSubgroup₂ p N {w, w'}, ∀ x, q.1 (π x) = π (β (q.2 x))
def PwE : Prop := HOd fun p _ N => ∀ F C (w : ValuationSubring (Ω0 p)) Pa, Cro p N F C → w.valuation (yy p - 1) < 1 → IsPartnerRelation p N C w Pa → ∃ π : Ω0 p →+* Ω0 p, ∀ q ∈ C, ∀ x ∈ OrbifoldTowerField p N, π (q.2 x) = q.1 (π x)
def PwW : Prop := HOd fun p _ N => ∀ (w : ValuationSubring (Ω0 p)) (a : ℕ), w.valuation (yy p - 1) < 1 → (∀ σ τ, IsUnramifiedPlaceFixingMap p N w a σ → IsUnramifiedPlaceFixingMap p N w a τ → IsUnramifiedPlaceFixingMap p N w a (σ * τ)) ∧
  ∀ u, IsFullyMarkedLevel p N w u → (∀ g ∈ DecompositionOverFiniteField p w a, g u = u) → ∃ σ, IsUnramifiedPlaceFixingMap p N w a σ ∧ σ (yy p) = u
def PwS : Prop := ∀ (p : ℕ) (κ : Type) [Field κ] [Finite κ] [CharP κ p] (D : ℕ) (z : AdjoinRoot ((Polynomial.X : Polynomial κ) ^ D))
    (Γ : Subgroup (AdjoinRoot ((Polynomial.X : Polynomial κ) ^ D) ≃ₐ[κ] AdjoinRoot ((Polynomial.X : Polynomial κ) ^ D))), 3 < p → z = AdjoinRoot.root _ →
  (∀ v : κ, ∃ γ ∈ Γ, γ z * (1 + v • z) = z) → (∃ γ ∈ Γ, ∃ c : κ, c ≠ 0 ∧ z ^ 4 ∣ γ z - z - c • z ^ 3) → ∀ γ, z ^ 4 ∣ γ z - z → γ ∈ Γ
def PwD : Prop := HOd fun p _ N => ∀ (w : ValuationSubring (Ω0 p)) (f : ℕ) (T : Finset (Ω0 p)), w.valuation (yy p - 1) < 1 → f = orderOf (p : ZMod N) → (∀ u ∈ T, IsFullyMarkedLevel p N w u) →
  ∃ e : ℕ, (∀ u ∈ T, ∀ g ∈ DecompositionOverFiniteField p w (f * 2 ^ e), g u = u) ∧ Dns p N w (f * 2 ^ e)
def FermatCoversDef12 : Prop := Br → PwL
def FermatCoversDef13 : Prop := Br → PwL → PwM
def FermatCoversDef10 : Prop := Br → PwL → PwM → PgG → PwG
def FermatCoversDef9 : Prop := Br → PwL → PairedLettersFreeProduct → PwF
def FermatCoversDef14 : Prop := PwL → PwM → PwG → PwP
def FermatCoversDef5 : Prop := PwL → PwC
def FermatCoversDef4 : Prop := PwL → PwM → PwG → PwP → PwN → PwB
def FermatCoversDef8 : Prop := PwL → PwF → PwZ → PwP → PwA → PwC → PwB → PwE
def FermatCoversDef15 : Prop := Br → PwL → PwW
def FermatCoversDef7 : Prop := PwL → PwM → PwW → PwS → PwD
def FermatCoversDef3 : Prop := LocalDataNearOneFixingConstants → PwE → EquivariantTowerHomFixingConstants
def Fre (p : ℕ) [Fact p.Prime] (N : ℕ) (E : IntermediateField (K0 p) (Ω0 p)) : Prop := FiniteDimensional (K0 p) E ∧ (∀ x ∈ E, x ∈ OrbifoldTowerField p N) ∧
  ∀ (w : ValuationSubring (Ω0 p)) (i : G0 p), w ≠ ⊤ → HE.InertAt i w → i ∈ E.fixingSubgroup → i ∈ OrbifoldTripodKernel p N
def PwY : Prop := HOd fun p _ N => (∃ E, Fre p N E ∧ E.fixingSubgroup.Normal) ∧ ∀ E, Fre p N E → GeometricProLKernelSet p 2 (⟨E, ∅⟩ : Cv (K0 p)) = (OrbifoldTripodKernel p N : Set (G0 p))
def PwI : Prop := HOd fun p _ N => ∀ F C E, Cro p N F C → Fre p N E → ∃ F' : IntermediateField (K0 p) (Ω0 p), FiniteDimensional (K0 p) F' ∧ F ≤ F' ∧
  Cor p 2 (⟨F', ∅⟩ : Cv (K0 p)) ⟨E, ∅⟩ (C ⊓ E.fixingSubgroup.comap (MonoidHom.snd _ _))
def FermatCoversDef1 : Prop := HOd fun p _ N => ∀ σ, IsTowerSelfMap p N σ → ∀ a : ℕ, 1 ≤ a → ∃ F C, Cro p N F C ∧ (∀ q ∈ C, ∀ c : Ω0 p, c ^ p ^ a = c → q.1 c = c) ∧ ∀ q ∈ C, ∀ x ∈ OrbifoldTowerField p N, σ (q.2 x) = q.1 (σ x)
def FermatCoversDef16 : Prop := Br → PwL → PwY
def FermatCoversDef17 : Prop := Br → PwL → PwY → PwZ
def FermatCoversDef11 : Prop := Br → PwL → PwY → PwI
def FermatCoversDef2 : Prop := PwL → FermatCoversDef1

end

end FermatCoverSystems
end G
end PadicSections

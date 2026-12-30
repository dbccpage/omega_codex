import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Statement

open NumberField Matrix
open scoped Classical

namespace GeneralLinearForms.MainStatements₂
variable (K : Type) [Field K] [NumberField K]

def Good : Prop := SatakeSystemBackground.WeakInduction ℚ K ∧ SatakeSystemBackground.WeakBaseChange ℚ K

namespace Langlands
variable (L : Langlands)
structure GoodTransfers : Prop where
  ring (ε : K →+* Qbar) (P Q : Isobaric K) :
    L.χ ε (P + Q) = L.χ ε P + L.χ ε Q ∧ L.χ ε (tensor P Q) = L.χ ε P * L.χ ε Q ∧ L.χ ε (dual P) = star (L.χ ε P)
  lift (ε : K →+* Qbar) (s m : ℕ) (π : Fin s → CuspidalRep K) (r : UnitaryRep (Compact π) m) (P) (ρ : ∀ i, UnitaryRep (L.sub ε) (π i).n) :
    IsLift π r P → (∀ i, L.IsParameter ε {π i} (ρ i)) → ∀ z : L.sub ε, L.χ ε P z = (r fun i => ρ i z).val.trace
  restriction (E : Type) [Field E] [NumberField E] [Algebra K E] (ε : E →+* Qbar) (P : Isobaric K) : Good E →
    ∀ z ∈ L.sub ε, L.χ ε (baseChange E P) z = L.χ (ε.comp (algebraMap K E)) P z
  induction (E : Type) [Field E] [NumberField E] [Algebra K E] (ε : K →+* Qbar) (P : Isobaric E) : Good E →
    L.χ ε (induce K P) = ∑ ε' : E →+* Qbar with ε'.comp (algebraMap K E) = ε, L.χ ε' P
  artin (r : Artin K) (ε : r.N →+* Qbar) (P z σ) : r.Gives P → (∀ a, ε (σ a) = L.gal z (ε a)) → L.χ (ε.comp (algebraMap K r.N)) P z = (r.ρ σ).val.trace
  scalars (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (ε : N →+* Qbar) (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)]
    [∀ i, Algebra K (E i)] (P : ∀ i, Isobaric (E i)) (d : Fin s → ℕ) : (∀ i, Good (E i)) → (∀ i, (P i).rank = d i) → ∃ l : L.sub (ε.comp (algebraMap K N)) →* LGroup K N E d,
      (∀ z a, ε ((l z).right a) = L.gal z.val (ε a)) ∧
      (∀ z i (x : E i →ₐ[K] N), (l z).right.toAlgHom.comp x = x → ((l z).left i x).val.trace = L.χ (ε.comp x.toRingHom) (P i) z.val) ∧
      ∀ (m : ℕ) (r : LGroup K N E d →* ComplexUnitaryGroup₂ m), (Continuous fun U => r (SemidirectProduct.inl U)) →
        ∃ Q : Isobaric K, ∀ z, (r (l z)).val.trace = L.χ (ε.comp (algebraMap K N)) Q z.val

structure GoodLaws : Prop where
  bijection (ε : K →+* Qbar) : L.Bijection ε
  finite (ε : K →+* Qbar) (p : ℕ) [Fact p.Prime] (v P) : L.IsPlace ε p v → L.AtPrime ε p v P
  infinite (P : Isobaric K) : L.AtInfinity P
  transfers : L.GoodTransfers K
end Langlands

structure OverGoodField : Prop where
  foundations : Foundations K
  ramanujan : (∀ π : CuspidalRep K, Ramanujan π) ∧ Main.SelbergConj K
  riemann : Riemann K
  extension (E : Type) [Field E] [NumberField E] [Algebra K E] : Good E → Extension K E
  strongArtin (r : Artin K) : ∃! P, r.Gives P
  reciprocity (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ ∀ j : PadicAlgCl ℓ ≃+* ℂ, Reciprocity K j
  algebraicity (π : CuspidalRep K) (x : ℝ) : IsLAlgebraic₂ {(π, x)} → Algebraicity π x
  functoriality : Lifts K ∧ ∀ π : CuspidalRep K, CuspidalityCriterion π
  satoTate (s : ℕ) (π : Fin s → CuspidalRep K) : ∃ t Γ, SatoTate π t Γ
  artinType (π : CuspidalRep K) : (∀ τ, π.exponents τ = Multiset.replicate π.n 0) → ∃ r : Artin K, r.Gives {π}
  varieties (X : Variety K) : ∃ P, X.IsAutomorphic P

structure GoodResult : Prop where
  good : Good ℚ ∧ Good (CyclotomicField 4 ℚ)
  group : ∃ L : Langlands, ∀ (F : Type) [Field F] [NumberField F], Good F → L.GoodLaws F
  fields (F : Type) [Field F] [NumberField F] : Good F → OverGoodField F
  maass : Main.Hecke ∧ Main.Laplace
  quarter : Quarter ∧ LeastEigenvalue

end GeneralLinearForms.MainStatements₂

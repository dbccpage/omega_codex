import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Words.Words
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FrobeniusSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Part01

noncomputable section
namespace ProPGrothendieck.FreeCase
open Module Filter ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
section
variable (p : ℕ) [Fact p.Prime] {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {C : Fin r → IntermediateField k F}
variable (C)
def ModelGaloisEndomorphisms (J : Fin r → Finset F) (A : Finset k) : Set (End ℚ_[p] (∀ i, PadicH1OfSubfield p (C i))) := {M | ∃ g : RingAut k, (∀ c ∈ A, g c = c) ∧ ∀ i, ∃ a : ConstantPreservingAutomorphisms k F, a.1.2 = g ∧ (∀ z ∈ J i, a.1.1 z = z) ∧ (∀ z, a.1.1 z ∈ C i ↔ z ∈ C i) ∧ ∀ v, CarriesFunctionTo a.1.1 (v i).1 (M v i).1}
def CorrespondenceEndomorphisms : Set (End ℚ_[p] (∀ i, PadicH1OfSubfield p (C i))) := {N | ∃ c : MotivicMarkedExtensions.ProPCurves.G.PrimeFreeCorrespondence C, ∀ v, (∀ i ≠ c.j, N v i = 0) ∧ ∀ u : c.N, (N v c.j).1 u = ∑ᶠ t : Ge (C c.j) ⧸ c.N.toSubgroup, (v c.i).1 (c.f (MulAut.conjNormal (H := c.N.toSubgroup) t.out u))}
end
def CurveClassComplementsCommutants : Prop := ∀ (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [CharZero k] [IsAlgClosure ℚ k] [Field F] [Algebra k F] [IsAlgClosed F] (r : ℕ) (C : Fin r → IntermediateField k F) J A, (∀ i, Cv (C i) ∅ ∧ IntermediateField.adjoin k (J i : Set F) = C i) →
  HasStableComplements₂ (ModelGaloisEndomorphisms p C J A) ∧ ∀ N, (∀ M ∈ ModelGaloisEndomorphisms p C J A, Commute N M) → N ∈ Submodule.span ℚ_[p] (CorrespondenceEndomorphisms p C)
def Up {k L L' : Type} [Field k] [Field L] [Algebra k L] [Field L'] [Algebra k L'] (e : L →+* L') (U : FW.Pic k L' →+ FW.Pic k L) : Prop := ∃ r : FW.Pl k L' → FW.Pl k L, (∀ W, (r W).1 = W.1.comap e) ∧ ∀ E : _ →₀ ℤ, U E = E.mapDomain r
def PushforwardsExistTorsionCompatible : Prop := ∀ (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F], Nonempty (k →+* PadicAlgCl p) →
  (∀ (L L' : Type) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (e : L →ₐ[k] L'), FW.Fn k L → FW.Fn k L' → ∃ U, Up (k := k) e.toRingHom U) ∧ ∃ (b : ∀ C : IntermediateField k F, PadicH1OfSubfield p C →+ FW.Pic k C) (χ : RingAut k → ℚ_[p]ˣ), ∀ C, Cv C ∅ →
    (∃ (w : ℕ) (e : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] PadicH1OfSubfield p C), ∀ v, b C (e v) = 0 ↔ ∀ i, ‖v i‖ ≤ 1) ∧ (∀ x (n : ℕ), p ^ n • x = 0 → x ∈ (b C).range) ∧ ∀ a : ConstantPreservingAutomorphisms k F,
      (∀ s : RingAut C, (∀ z : C, a.1.1 z = s z) → ∃ U, Up s.symm.toRingHom U ∧ ∀ v v', CarriesFunctionTo a.1.1 v.1 v'.1 → b C (χ a.1.2 • v') = U (b C v)) ∧
      ∀ (X : IntermediateField k F) (e : C →ₐ[k] X) U, Cv X ∅ → a.1.2 = 1 → (∀ z : C, a.1.1 z = e z) → Up e.toRingHom U → ∃ d ≠ (0 : ℕ), ∀ v v', CarriesFunctionTo a.1.1 v.1 v'.1 → U (b X v') = d • b C v
def OfB : Prop := (PushforwardsExistTorsionCompatible → FW.F1 → FW.F2 → CurveClassComplementsCommutants) ∧ (CurveClassComplementsCommutants → ∀ (p : ℕ) [Fact p.Prime], AbsoluteGenusZero.SemisimpleAndTateProperty p)
end ProPGrothendieck.FreeCase

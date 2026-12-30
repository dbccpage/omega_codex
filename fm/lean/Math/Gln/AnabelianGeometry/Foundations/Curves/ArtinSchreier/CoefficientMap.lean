import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.FunctionFieldMap
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.ArtinSchreierPicard.CoefficientMap₂
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard PadicSections.G.ArtinSchreierPicard.ArtinSchreierExistence₂ PadicSections.G.ArtinSchreierPicard.FunctionFieldMap

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def e2 (g : k ≃+* k) : P2 k ≃+* P2 k := Polynomial.mapEquiv (Polynomial.mapEquiv g)

theorem e2_f (l : ℕ) (g : k ≃+* k) : e2 g (X ^ l - X - C (X ^ 2)) = X ^ l - X - C (X ^ 2) := by
  simp [e2, Polynomial.mapEquiv_apply]

theorem span_eq (l : ℕ) (g : k ≃+* k) : Ideal.span {(X ^ l - X - C (X ^ 2) : P2 k)} =
    (Ideal.span {(X ^ l - X - C (X ^ 2) : P2 k)}).map ((e2 g : P2 k ≃+* P2 k) : P2 k →+* P2 k) := by
  rw [Ideal.map_span, Set.image_singleton]
  congr 2
  exact (e2_f l g).symm

def eR (l : ℕ) (g : k ≃+* k) : ArtinSchreierRing l k ≃+* ArtinSchreierRing l k :=
  Ideal.quotientEquiv _ _ (e2 g) (span_eq l g)

theorem eR_adjoinRoot_mk (l : ℕ) (g : k ≃+* k) (p : P2 k) :
    eR l g (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (e2 g p) :=
  Ideal.quotientEquiv_mk _ _ _ _ _

theorem psi_C {l : ℕ} {Y w : F} (h : w ^ l - w = Y ^ 2) (c : k) :
    psi (k := k) l Y w h (AdjoinRoot.mk _ (C (C c))) = algebraMap k F c := by
  rw [psi_mk]; simp [ev]

theorem modelCondition_of_hypotheses : ModelStatement.ArtinSchreierAutExtension := by
  intro l k F _ _ _ Y w hA g
  haveI : Fact l.Prime := ⟨hA.1⟩
  haveI := hA.2.2.1
  haveI : IsDomain (ArtinSchreierRing l k) := artinSchreier_ring_isDomain l k hA.2.1
  set h := hA.2.2.2.2.2.2
  let eF : ArtinSchreierFunctionField l k ≃+* ArtinSchreierFunctionField l k := IsFractionRing.ringEquivOfRingEquiv (eR l g)
  let σ : F ≃+* F := (eqv hA).symm.trans (eF.trans (eqv hA))
  have key : ∀ a : ArtinSchreierRing l k, σ (psi (k := k) l Y w h a) = psi (k := k) l Y w h (eR l g a) := by
    intro a
    have h1 : eqv hA (algebraMap _ (ArtinSchreierFunctionField l k) a) = psi (k := k) l Y w h a := Phi_alg hA a
    have h2 : eqv hA (algebraMap _ (ArtinSchreierFunctionField l k) (eR l g a)) = psi (k := k) l Y w h (eR l g a) := Phi_alg hA _
    rw [← h1, ← h2]
    simp only [σ, eF, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  have hc : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (g c) := by
    intro c
    rw [← psi_C h c, key, eR_adjoinRoot_mk, ← psi_C h (g c)]
    congr 2
    simp [e2, Polynomial.mapEquiv_apply]
  refine ⟨⟨σ, fun c => ⟨g c, hc c⟩, fun c => ⟨g.symm c, ?_⟩⟩, hc, ?_, ?_⟩
  · rw [RingEquiv.symm_apply_eq, hc, RingEquiv.apply_symm_apply]
  · have := key (AdjoinRoot.mk _ (C X))
    rw [eR_adjoinRoot_mk, show e2 g (C X) = C X by simp [e2, Polynomial.mapEquiv_apply], psi_mk] at this
    simpa [ev] using this
  · have := key (AdjoinRoot.mk _ X)
    rw [eR_adjoinRoot_mk, show e2 g X = X by simp [e2, Polynomial.mapEquiv_apply], psi_mk] at this
    simpa [ev] using this
end PadicSections.G.ArtinSchreierPicard.CoefficientMap₂

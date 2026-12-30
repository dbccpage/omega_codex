import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Maps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.FamilyDivisibility
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.DeepPrimes
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}
  {X : Forms B W L A} {Θ Θ' : Bool → (edge B L S).𝔸 A} {w : Place p} {φ : L.toSubgroup} {P : Polynomial A}

theorem NormRelations.cancel_eul {G H : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
    {E : Edge p G} {E' : Edge p H} {φ} (h : E.IsHom E' φ) (y : Pt p A) {Θ : E.𝔸 A} {g F F'} (h0 : P.coeff 0 = 1)
    (inf : P = 1 ∨ ¬ IsOfFinOrder g) (e : Edge.map h (.id A) Θ = eul E' P g * F)
    (n : EqAt E' (NormRelations.taut y.C).x (Edge.map h (.id _) (E.spec y.f Θ)) (eul E' (P.map y.f) g * F')) : E'.spec y.f F = F' := by
  have n := eq_of_dense (p := p) fun (_ : y.C.WW) z => Subtype.ext (z _ n)
  rw [← Edge.spec_map, e, RingHom.map_mul, spec_eul] at n
  refine (mul_cancel_left_mem_nonZeroDivisors ?_).1 n
  obtain rfl | inf := inf
  · rw [Polynomial.map_one, eul, Polynomial.aeval_one, RingHom.map_one]; exact Submonoid.one_mem _
  · exact (regular_eul (by simp [h0]) inf).mem_nonZeroDivisors

namespace Values.IsΘ
variable (h : V.IsΘ X ν S Θ)
include h

theorem twist (η : Cl L.toSubgroup S →* Aˣ) (hη) {ξ : Chars (Cl L.toSubgroup S) ℂ_[p]} (f : IsOfFinOrder ξ)
    (e : ∀ x ∈ X.pts, ∀ g, x (η g) = algebraMap ℂ_[p] _ (ξ g)) : V.IsΘ X (tw ν ξ) S fun t => (edge B L S).twist η hη (Θ t) := 
  ⟨h.fix.tw f, fun x hx t => NormRelations.theta_twist (h.out x hx t) η hη (e x hx)⟩

variable (hV : V.Laws)
include hV

theorem unique (k : V.IsΘ X ν S Θ') : Θ = Θ' := funext fun t => eq_of_dense <| X.dense.mono fun x hx =>
  (X.lim x hx).elim fun _ l => NormRelations.theta_unique hV h.fix l.2 (h.out x hx t) (k.out x hx t)

end Values.IsΘ

end ArtinSoluble.L.Fam

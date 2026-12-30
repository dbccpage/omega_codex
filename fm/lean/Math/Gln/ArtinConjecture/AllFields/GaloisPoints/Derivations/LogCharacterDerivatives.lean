import Gln.ArtinConjecture.AllFields.GaloisPoints.Derivations.AlgebraDerivations
import Gln.ArtinConjecture.AllFields.GaloisPoints.Properties
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
namespace ArtinAllFields.Gal.GaloisPointDerivations
open ArtinSoluble ArtinSoluble.CA Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {R k : Type} [CommRing R] [CommRing k]
  {P : GPt F n R} {f : R →+* k} {d : R → k}

theorem exists_dual {s} (hd : d ∈ Der f s) : ∃ Φ : R →+* DualNumber k, ∀ a, (Φ a).fst = f a ∧ (Φ a).snd = d a := by
  have h1 : d 1 = 0 := by simpa using hd.2.1 1 1
  exact ⟨.mk' ⟨⟨fun a => .inl (f a) + .inr (d a), by simp [h1]⟩, fun a b => by ext <;> simp [hd.2.1, mul_comm]⟩
    fun a b => by ext <;> simp [hd.1], fun a => ⟨add_zero _, zero_add _⟩⟩

theorem der_χ (hP : IsFlagged S R P) (ht : f ∘ P.t = 0) {J d} (hd : d ∈ P.fib f J) (i) :
    (∀ g h, d.1 (P.χ i (g * h)) = (P.map f).χ i g * d.1 (P.χ i h) + d.1 (P.χ i g) * (P.map f).χ i h) ∧
      ∀ v ∈ J, ∀ g ∈ Dec v, d.1 (P.χ i g) = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_dual hd.1
  have t0 : Φ ∘ P.t = 0 := funext fun j => TrivSqZeroExt.ext ((hΦ _).1.trans (congrFun ht j)) ((hΦ _).2.trans (hd.1.2.2 _ ⟨j, rfl⟩))
  have m (x y) : Φ (triangularAlgebraMul P.t x y i i) = Φ (x i i) * Φ (y i i) := by simpa [t0, triangularAlgebraMul_zero_apply_self] using congrFun₂ (map_orderMul P.t Φ x y) i i
  refine ⟨fun g h => ?_, fun v hv g hg => ?_⟩
  · simpa [hΦ, GPt.χ, hP.mul] using congrArg TrivSqZeroExt.snd (m (P.x g).y (P.x h).y)
  have : Φ (P.χ i g) = Φ ((P.loc v g).y i i) := by simp [GPt.χ, GPt.loc, unipotentConj, m, (hP.uni v).2, ((hP.uni v).uinv P.t).1.2]
  rw [← (hΦ _).2, this, (hΦ _).2, hd.2.2.2.2 v (.inr hv) g hg]
  simp [algebraCommutator, ht, triangularAlgebraMul_zero_apply_self, mul_comm]

end ArtinAllFields.Gal.GaloisPointDerivations

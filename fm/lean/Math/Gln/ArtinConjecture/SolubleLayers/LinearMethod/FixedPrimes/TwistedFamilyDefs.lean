import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Defs
noncomputable section
namespace ArtinSoluble.L.Fix
open Lines Polynomial
variable {p : ℕ} [Fact p.Prime] {B : Base p} {D D' : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup] [B.Over D'.K.toSubgroup]
  {Λ Λ' R : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] [CommRing R]
  {f : ℕ} {Z : Set (Place p)} {γ : D.GK}

variable (B) in
def eul {K : LimitField p} [B.Over K.toSubgroup] (H : Place p → Λ[X]) (S : Lev K) (Z : Set (Place p)) : 𝔸 B Λ S :=
  ∏ᶠ (v : MulAction.orbitRel.Quotient K.toSubgroup (Place p)) (_ : v.out ∈ Z),
    at' B S (inK K (Classical.epsilon (v.out.IsFrob K))) (H v.out)

abbrev Ups (f : ℕ) : Type := Multiplicative (ZMod f)

def atChar {K : LimitField p} [B.Over K.toSubgroup] (S : Lev K) (j : Λ' →+* Λ) [IsLocalHom j] (η : Ups f →* Λˣ) :
    MonoidAlgebra (𝔸 B Λ' S) (Ups f) →+* 𝔸 B Λ S :=
  MonoidAlgebra.liftNCRingHom (push B S S le_rfl subset_rfl j) ((algebraMap Λ _).toMonoidHom.comp ((Units.coeHom Λ).comp η))
    fun _ _ => .all _ _

variable (D) in
structure Twisted (hK : D'.K ≤ D.K) (π : D.GK →* Ups f) (Z : Set (Place p)) (Θ' : ∀ T : Lev D'.K, 𝔸 B Λ' T) (H' : Place p → Λ'[X])
    (b : Λ' →+* Λ) [IsLocalHom b] (H : Place p → Λ[X]) where
  Θ : ∀ S : Lev D.K, MonoidAlgebra (𝔸 B Λ S) (Ups f)
  coeff_zero : ∀ w ∉ D.R, D.Good w → w.IsDeep D.K → (H w).coeff 0 = 1
  lower_eq : ∀ (S T : Lev D.K) (h : S.S ⊆ T.S), D.IsGoodModulus S.S → D.IsGoodModulus T.S → ∀ w ∉ S.S,
    T.S = S.S ∪ w.prime D.K → ∀ φ : D.GK, w.IsFrob D.K φ →
    MonoidAlgebra.mapRingHom _ (lower B h) (Θ T) = aeval (MonoidAlgebra.single (π φ) (univ B Λ S φ : 𝔸 B Λ S)) (H w) * Θ S
  artin : ∀ S : Lev D.K, D.IsGoodModulus S.S →
    Associated (Algebra.norm (𝔸 B Λ S) (Θ S)) (down B S hK b (Θ' _ * eul B H' _ Z))

end ArtinSoluble.L.Fix

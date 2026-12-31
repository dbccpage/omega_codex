import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernelDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneMeasure
open Matrix NumberField ArtinAllFields.Cx
open ArtinSoluble.Z.K.Ad (val)
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R]

def cl (P : Set (Pl K)) : (Af K)ˣ →* (Af K)ˣ := (mix P).comp ((MonoidHom.id _).prod invMonoidHom)

def glue (S : Set (Pl K)) (a : (Af K)ˣ) (y : Af K) : (Af K)ˣ := if h : IsUnit (idem S * y + idem Sᶜ * a.val) then h.unit else 1

def shell (S : Set (Pl K)) (a : (Af K)ˣ) : Set (Af K) := {y | ∀ v, val v y ≤ val v a.val ∧ (v ∈ S → val v y = val v a.val)}

def unitCube (c : List (Kron.Vx K (Fin 1 × Fin 1)) → Set (Fin 1 × Fin 1 → Af K) → R) (ε : Fin n → Kˣ) (U : Set (Af K)) : R :=
  Kron.kuhn (c · {y | y (0, 0) ∈ U}) fun T : Finset (Fin (n + 1)) =>
    ((GeneralLinearGroup.scalar _ (∏ i, if i.succ ∈ T then ε i else 1), if 0 ∈ T then ⊤ else ⊥), 0)

variable (K) in
def fundUnit (i : Fin (Units.rank K)) : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom (Units.fundSystem K i)

def weight [Algebra ℤ_[p] R] (X : Side p K) (la : (Af K)ˣ → R) (x : (Af K)ˣ) : R := la (cl X.P x) * eps p X.P R x⁻¹

end ArtinAllFields.Zeta.RankOneMeasure

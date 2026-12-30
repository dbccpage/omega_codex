import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.Statements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.PowerInOpenSubgroup

namespace PadicSections
namespace G

open HE

theorem pow_mem_barPart {K : Type} [Field K] (p : ℕ) {g : GK K} (hg : g ∈ barPart (K := K) p ⊤)
    (n : ℕ) : g ^ n ∈ barPart (K := K) p ⊤ := by
  refine ⟨Subgroup.mem_top _, fun x hx => ?_⟩
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hg.2 x hx, ih]

theorem compatibleGeometricCharSystem_pow {K : Type} [Field K] {p l : ℕ} {U : Subgroup (GK K)}
    {Xi : ℕ → GK K → Cl K} (hXi : IsCompatibleGeometricCharSystem p l U Xi) {g : GK K} (hgU : g ∈ U)
    (hgb : g ∈ barPart (K := K) p ⊤) (d n : ℕ) : Xi d (g ^ (n + 1)) = Xi d g ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ g (n + 1), (hXi d).1 _ (U.pow_mem hgU _) (pow_mem_barPart p hgb _) g hgU hgb, ih,
      ← pow_succ]

theorem compatibleGeometricCharSystem_lift {K : Type} [Field K] {p l : ℕ} {U : Subgroup (GK K)}
    {Xi : ℕ → GK K → Cl K} (hXi : IsCompatibleGeometricCharSystem p l U Xi) {g : GK K} (hgU : g ∈ U)
    (hgb : g ∈ barPart (K := K) p ⊤) (c v : ℕ) : Xi (c + v) g ^ (l ^ v) = Xi c g := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ', pow_mul, ← add_assoc, ((hXi (c + v)).2.1 g hgU hgb).2, ih]

end G
end PadicSections

import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.MultivectorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.GenericPoint
namespace ArtinSoluble.L.Crys.Root
open Lines
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D D' : Setting p} (Z : R.Zeta D) (L : R.Level D) {Q : n → Marked p} {T : Lev D.K}

theorem Level.proj_apply (h : L.T ⊆ T.S) (g) : L.proj T (toTorus _ _ g) = L.tor g := KuriharaTheta.proj_apply L h g

theorem Level.isHom (h : L.T ⊆ T.S) : (T.edge D.B).IsHom L.E (L.proj T) := KuriharaTheta.isHom L h

theorem exists_padic (R : Root p C A) : ∃ c : ℤ_[p] →+* R.Λ, ∀ a, R.ι (c a) = algebraMap C A (algebraMap ℚ_[p] C a) := KuriharaTheta.exists_padic R

namespace Zeta
theorem wide (h : L.T ⊆ T.S) : Multivectors.Wide D.B Z.mv.X.S₀ (1 : Fam.Ch D.K) T.S := Z.mv.S₀_eq ▸ KuriharaTheta.wide Z L h

theorem exists_chart (h : L.geo.AreLines Q) {χ} (c : χ ∈ L.clean) : ∃ T, L.Covers Q T ∧ IsUnit (ev R.ι (Z.eul L Q T) χ) ∧
    ∀ x y : n → ℤ_[p], ∃ l, IsTame (T := T) l ∧ dirMono Q l = Expansion.mono x y := KuriharaTheta.exists_chart Z L h c

def IsGeneric (t : Bool) (Q : n → Marked p) (κ : Finset n → FractionRing (L.E.𝔸 R.Λ)) : Prop :=
  ∀ T (h : L.Covers Q T), ∃ c : Finset n → Fix.𝔸 D.B R.Λ T, (∀ J, (c J).IsOver) ∧
    Z.jetΘ T t = ∑ J, c J * algebraMap _ _ (Expansion.mono (fun i => Iwasawa.of R.Λ (toTorus D.K.toSubgroup T.S (inK _ (Q i).τ)) - 1)
      (fun i => 1 - Iwasawa.of R.Λ (toTorus _ _ (inK _ (Q i).φ))) J) ∧
    ∀ J, algebraMap _ _ (Edge.map (L.isHom h.sub) (.id R.Λ) (c J)) = Z.eul L Q T • κ J

theorem exists_generic (h : L.geo.AreLines Q) (t) : ∃ κ, Z.IsGeneric L t Q κ := KuriharaTheta.exists_gen Z L _ h t

variable {Z L}

theorem IsGeneric.shrink {t κ} (k : Z.IsGeneric L t Q κ) (h : L.geo.AreLines Q) {m : Type} [Fintype m] [DecidableEq m] (e : m ↪ n) :
    L.geo.AreLines (Q ∘ e) ∧ ∀ κ', Z.IsGeneric L t (Q ∘ e) κ' → ∀ J, κ' J = κ (J.map e) := KuriharaTheta.Gen.shrink k h e

theorem IsGeneric.theta_mem_forms_fractionRing {κ} (k : Z.IsGeneric L true Q κ) (h : L.geo.AreLines Q) {e : Iwasawa R.Λ L.G} {θ : Finset n → L.E.𝔸 R.Λ}
    (eq : ∀ J, algebraMap _ _ (θ J) = e • κ J) (ne : ∃ J, ¬ IsNilpotent (θ J)) : algebraMap _ (FractionRing (L.E.𝔸 R.Λ)) ∘ θ ∈
      Rep.forms (K := D.K) (Iwasawa R.Λ L.G) (L.geo.univ.base (FractionRing (L.E.𝔸 R.Λ))) L.T Q (L.geo.rows (algebraMap _ _) Q) := KuriharaTheta.Gen.theta_mem_forms_genericPoint k h eq ne

end Zeta
end ArtinSoluble.L.Crys.Root

import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.StageDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.ZetaOperator
noncomputable section
namespace ArtinSoluble.L.Fam.Values
open Filter Ultra
open Z (Form)
open ArtinGalois.Z (Geo Lev)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} (V : Values B W)

def pUnit (K : PField p) : Kˣ := .mk0 p (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

def IsNormalisedByLocalModel : Prop := ∃ (𝔈 : Loc.Curve p) (𝒱 : Loc.Weight W.N), (∀ x, Vec.ex 𝔈 x = V.z.e (.ofAdd x)) ∧
  (∀ k, 𝒱.doubledWeightSize k = ∑ w ∈ W.weights, (2 * (w + k) - 1)) ∧
  ∀ (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K], ∃ (F : Loc.Model 𝔈 K) (a : Vec.Vectors F 𝒱),
    (∀ t χ, Loc.IsAlg χ → (∀ σ, side σ = t → W.top < Loc.integerWeights χ σ) → F.PosOn t 𝒱 χ) ∧
    ∀ t (ϰ : Chars Kˣ ℂ_[p]) n χ, V.u K t ϰ n χ =
      a.u t (ϰ.toMonoidHom.comp (Units.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom)) n χ * ((ϰ * χ ^ W.N) (pUnit K) : ℂ_[p]) ^ (n / 2)

section
variable (bnd : Subgroup GQ → Set QPlace → ℕ) {L : LimitField p} [B.Over L.toSubgroup] (s : Bool) (ν : Ch L)
  (S : Set (Place p)) [Fact (IsLevel L.toSubgroup S)]

def One : Prop := ∀ (ϰ : Ch L) (e : ℕ) (C : Coef p), IsFix ϰ → (∀ g, (ν g : ℂ_[p]) ∈ C.Br) →
  ∃ (c m : ℕ) (P : ℕ → Chars (Cl L.toSubgroup S) ℂ_[p] → Prop), (edge B L S).Far P ∧
    ∀ (st : Stage B ν S) (π : Form) (S₁ : Set QPlace), st.Big bnd → π.G = st.G → IsBasic B W π →
      (∀ v, st.cen π v = B.comp v.emb ϰ) → (∀ v, ToralAt π v (p ^ e)) → IsLev p st.G S₁ → (∀ t, st.q t ∉ S₁) →
      (∀ v ∉ S₁, π.Unr v ∧ ∀ i, (π.H B.ι v).coeff i ∈ C.IntegersInComplexPadic) →
      ∃ Θ : (edge B L S).𝔸 C.Br, Θ.Over c m ∧ ∀ n δ, P n δ → st.Takes V s π Θ n δ

def BoundaryOperatorLaws : Prop := (∀ g, (ν g : ℂ_[p]) ∈ Z.WittSubring p) → Z.UnrOut S ν →
  ∀ (st : Stage B ν S) (G : Geo B.toZ false ∅) (D : Lev G) (C : Coef p), st.Big bnd → G.G = st.G → G.S = st.T →
    (∀ σ, Finset.univ.image (G.k σ) = W.weights) → G.O = C.IntegersInComplexPadic →
    ∃ Z : D.GradedEndomorphismCoordinates ((edge B L S).𝔸 C.Br), (∀ i a a' β, (Z i a a' β).IsOver) ∧ (edge B L S).Far fun n δ => ∀ z : Roots p ℂ_[p],
      let χ := (edge B L S).θ z n * δ
      let e : D.GradedEndomorphismCoordinates ℂ_[p] := fun i a a' β => (edge B L S).val C.Br.subtype (Z i a a' β) χ
      st.Adm W s χ → D.Chain (RingHom.id _) e ∧ ∀ y π, D.OccursInComplex (RingHom.id _) y π → D.Acts (RingHom.id _) e y π (st.target V s π n χ)
end

structure Laws : Prop where
  isU : V.IsNormalisedByLocalModel
  op : ∃ bnd, ∀ (L : LimitField p) [B.Over L.toSubgroup] s (ν : Ch L) S [Fact (IsLevel L.toSubgroup S)], IsFix ν →
    V.One bnd s ν S ∧ V.BoundaryOperatorLaws bnd s ν S

end ArtinSoluble.L.Fam.Values

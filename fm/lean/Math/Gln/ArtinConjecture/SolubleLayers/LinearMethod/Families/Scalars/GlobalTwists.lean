import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Values
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.UniversalSite
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}

theorem IsLift.isAlg {χ : Ch L} {χ' k} (h : IsLift B χ χ' k) (g : 𝔾 p) : Loc.IsAlg (B.comp g χ) ∧
    ∀ s : PadicAbsoluteGaloisGroup₂ p, Loc.integerWeights (B.comp g χ) (s.toAlgHom.comp (B.fld L g).val) = k (toAbsoluteGalois p (B.dec₀ s * g)) := Scal.isAlg h g

theorem prod_comp_pUnit {χ : Ch L} (h : Z.UnrOut (pPlaces p) χ) : ∏ v : B.PrimesAboveP L, B.comp v.emb χ (Values.pUnit _) = 1 := Scal.al_eq_one_of_unramifiedOutside B h

namespace Values
open Scal

theorem IsNormalisedByLocalModel.scal_mul (h : V.IsNormalisedByLocalModel) (t : Bool) (ϰ χ : Ch L) (n : ℕ) {η : Chars (Cl L.toSubgroup S) ℂ_[p]} (k : ∀ d ∈ (edge B L S).D, η d = 1) :
    V.scal t ϰ n (tw χ η) = V.scal t ϰ n χ * (∏ v : B.PrimesAboveP L, (B.comp v.emb (tw 1 η) (pUnit _) : ℂ_[p])) ^ (W.N * (n / 2)) := by
  have e : ∀ v : B.PrimesAboveP L, u0 V t (B.comp v.emb ϰ) n (B.comp v.emb (tw χ η)) = u0 V t (B.comp v.emb ϰ) n (B.comp v.emb χ) := fun v =>
    u0_congr h _ _ _ fun z m => by rw [B.comp_apply, B.comp_apply, Scal.tw_apply]; exact mul_eq_left.2 (k _ ((site B _ v.emb).mem z m))
  rw [scal_eq, scal_eq, ← Units.coe_prod, ← auxMap_apply_formula, Fintype.prod_congr _ _ e, Scal.tw_eq, map_mul]
  push_cast; ring

theorem IsNormalisedByLocalModel.scal_ne_zero (h : V.IsNormalisedByLocalModel) (t : Bool) {ϰ : Ch L} (hϰ : IsFix ϰ) (hν : IsFix ν) :
    (edge B L S).Far fun n δ => ∀ z : Roots p ℂ_[p],
      IsCrit B W t (tw ν ((edge B L S).θ z n * δ)) → V.scal t ϰ n (tw ν ((edge B L S).θ z n * δ)) ≠ 0 := 
  (far_good S h hϰ hν).mono fun n δ _ g z ⟨χ', k, l, c⟩ => by
    rw [scal_eq]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => ?_) (Units.ne_zero _)
    obtain ⟨η, -, g⟩ := g v z _ _ l
    exact g.ne t fun σ e => by rw [wts_comp_eq_of_isLift l]; exact c.1 _ (glob_mem.2 e)

end Values
end ArtinSoluble.L.Fam

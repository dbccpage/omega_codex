import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Boundary
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Sums
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EndLemmas.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b c k : ℕ} {S T : D.K.Lev}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 O D.K n)} {C : Cut n}
  (e : C.k' = 0)
include e

theorem not_interior (dp : S.IsDeep) (hS : S.Large) {𝔯 : Ideal (C.𝕋₃ O D.K)} (q : 𝔯.IsPrime) (l : ends₃ O C S ≤ 𝔯)
    (N : IsNoetherianRing (𝕋 O D.K n ⧸ 𝔯.comap (C.in₀ O _))) : ¬ Interior S (𝔯.comap (C.in₀ O _)) := EndLemmas.not_interior e dp hS q l N

theorem ends_finite (dp : S.IsDeep) (hS : S.Large) : ((Ideal.Quotient.mk (ends₃ O C S)).comp (C.in₀ O D.K).toRingHom).Finite :=
  EndLemmas.finite e dp hS _ Ideal.mk_ker.ge Ideal.Quotient.mk_surjective

theorem ends_onto (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ b 𝔰, Clear b 𝔶 S 𝔰 →
    ∃ u ∉ hecke 𝔰, ∀ r, ∃ a, C.in₀ O D.K u * r - C.in₀ O D.K a ∈ ends₃ O C S := by
  filter_upwards [same_of_contributes y, far_isLevel.filter_mono (high_le (A := A)), show ∀ᶠ S in high A, S.Large from mem_inf_of_right (mem_principal_self _)]
    with S h dp hS b 𝔰 c
  have le : Cond.all O n { zero := .univ, modp := True } S ≤ (zeroSetCondition D b .univ).diag.all O n S := by
    refine sup_le_sup_left (Ideal.span_mono fun r (h : Cond.Eqn ..) => ?_) _
    change Cond.Eqn _ _ _ r
    induction h with
    | w => exact .w
    | tri v g i k h => exact .tri v g i k h
    | chr v g i => exact .chr v g i
    | tors v g j h => exact .tors v g j h
    | wt _ _ _ _ h => cases h
    | zero j h => exact .zero j h
    | cut _ _ _ _ h => exact h.choose_spec.1.elim
    | half _ _ _ _ h => exact h.elim
    | tie _ _ _ _ h => exact h.elim
    | modp a h u => exact .modp a h u
  exact EndLemmas.onto e dp.2 hS c.prime c.ge (fun _ => trivial) fun I f u => (h 𝔰 ⟨c.prime, le.trans c.ge, c.le⟩ I f fun a m _ => u a m).imp fun _ k => k.2.2 b c u

end ArtinAllFields.EF.RankInduction₂.Purity₃

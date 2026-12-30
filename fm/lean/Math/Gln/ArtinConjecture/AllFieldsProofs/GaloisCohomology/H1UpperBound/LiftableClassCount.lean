import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.CocycleDecomposition
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge Module
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1UpperBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem liftSmall_holds : LiftSmall p := by
  intro H m R hI hfd
  obtain ⟨n, hn, cs, hcs, e, hdec⟩ := decomp hI hfd
  refine ⟨(p ^ e) ^ m, fun k => ?_⟩
  let Q := Quot fun x y : liftSet k H R => ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H (x.1 - y.1)
  have hq : ∀ q : Q, ∃ c ∈ ContinuousIntegralCocycles H R,
      ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H (q.out.1 - fun g => red k (c g)) := fun q => q.out.2.2
  choose c hc hcb using hq
  choose a c' hc' ρ t ht using fun q => hdec (c q) (hc q) k
  let ψ : Q → (Fin n → ZMod (p ^ k)) × (Fin m → ZMod (p ^ e)) :=
    fun q => (fun i => PadicInt.toZModPow k (a q i), ρ q)
  have hψ : Function.Injective ψ := by
    intro q1 q2 h
    have hρ : ρ q1 = ρ q2 := congrArg Prod.snd h
    have ha : ∀ i, PadicInt.toZModPow k (a q1 i) = PadicInt.toZModPow k (a q2 i) :=
      fun i => congrFun (congrArg Prod.fst h) i
    have key : ∀ g ∈ H, c q1 g - c q2 g = ∑ i, (a q1 i - a q2 i) • cs i g +
        (p : ℤ_[p]) ^ k • (c' q1 g - c' q2 g) + ((R g).mulVec (t q1 - t q2) - (t q1 - t q2)) := by
      intro g hg
      apply padicIntVectorCoe_injective
      rw [padicIntVecCoe_sub, ht q1 g hg, ht q2 g hg, hρ]
      simp only [padicIntVectorCoe_add, padicIntVecCoe_sub, padicIntVecCoe_sum, padicIntVecCoe_smul, padicIntVecCoe_mulVec, PadicInt.coe_sub, PadicInt.coe_pow,
        PadicInt.coe_natCast, sub_smul, smul_sub, Finset.sum_sub_distrib, map_sub, ArtinGalois.TateEulerLimit.integralMatrixRep]
      abel
    have hb : ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H ((fun g => red k (c q1 g)) - fun g => red k (c q2 g)) := by
      refine ⟨red k (t q1 - t q2), fun g hg => ?_⟩
      simp only [Pi.sub_apply]
      rw [← red_sub, key g hg, red_add, red_add, red_sum, red_pow_smul, red_sub, red_mulVec k hg]
      have h0 : ∀ i, red k ((a q1 i - a q2 i) • cs i g) = 0 := fun i => by
        rw [red_smul, map_sub, ha i, sub_self, zero_smul]
      simp only [h0, Finset.sum_const_zero, zero_add]
    have hq12 : ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H (q1.out.1 - q2.out.1) :=
      oneCoboundary_sub_trans (hcb q1) (oneCoboundary_sub_trans hb (oneCoboundary_sub_symm (hcb q2)))
    rw [← Quot.out_eq q1, ← Quot.out_eq q2]
    exact Quot.sound hq12
  have hcard : Nat.card Q ≤ Nat.card ((Fin n → ZMod (p ^ k)) × (Fin m → ZMod (p ^ e))) :=
    Nat.card_le_card_of_injective ψ hψ
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have e1 : Nat.card ((Fin n → ZMod (p ^ k)) × (Fin m → ZMod (p ^ e))) = (p ^ k) ^ n * (p ^ e) ^ m := by
    simp [Nat.card_prod, Nat.card_fun, Nat.card_zmod]
  show Nat.card Q ≤ _
  calc Nat.card Q ≤ (p ^ k) ^ n * (p ^ e) ^ m := e1 ▸ hcard
    _ = (p ^ e) ^ m * p ^ (k * n) := by rw [← pow_mul, mul_comm]
    _ ≤ (p ^ e) ^ m * p ^ (k * finrank ℚ_[p] (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R))) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (Nat.mul_le_mul_left k hn))

end
end ArtinGaloisProofs.TorsionH1UpperBound

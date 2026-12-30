import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.LiftStabilization
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1UpperBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def compSeq : Subring (∀ n : ℕ, ZMod (p ^ n)) where
  carrier := {x | ∀ a b (h : a ≤ b), zmodPowReduction₂ a b h (x b) = x a}
  mul_mem' hx hy a b h := by simp only [Pi.mul_apply, map_mul, hx a b h, hy a b h]
  one_mem' a b h := by simp only [Pi.one_apply, map_one]
  add_mem' hx hy a b h := by simp only [Pi.add_apply, map_add, hx a b h, hy a b h]
  zero_mem' a b h := by simp only [Pi.zero_apply, map_zero]
  neg_mem' hx a b h := by simp only [Pi.neg_apply, map_neg, hx a b h]

theorem exists_lim (x : ∀ n, ZMod (p ^ n)) (hx : ∀ a b (h : a ≤ b), zmodPowReduction₂ a b h (x b) = x a) :
    ∃ z : ℤ_[p], ∀ n, PadicInt.toZModPow n z = x n := by
  let f : ∀ n, compSeq p →+* ZMod (p ^ n) := fun n =>
    (Pi.evalRingHom (fun n => ZMod (p ^ n)) n).comp (compSeq p).subtype
  have hf : ∀ k1 k2 (hk : k1 ≤ k2), (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k1))).comp (f k2) = f k1 :=
    fun k1 k2 hk => by ext y; exact y.2 k1 k2 hk
  exact ⟨PadicInt.lift hf ⟨x, hx⟩, fun n => DFunLike.congr_fun (PadicInt.lift_spec hf n) ⟨x, hx⟩⟩

theorem exists_lim_from (k : ℕ) (v : ∀ i, ZMod (p ^ (k + i)))
    (hv : ∀ i, zmodPowReduction₂ (k + i) (k + i + 1) (Nat.le_succ _) (v (i + 1)) = v i) :
    ∃ z : ℤ_[p], ∀ i, PadicInt.toZModPow (k + i) z = v i := by
  have vc : ∀ a d, zmodPowReduction₂ (k + a) (k + (a + d)) (by omega) (v (a + d)) = v a := by
    intro a d
    induction d with
    | zero => exact zmodPowReduction_self _ _
    | succ d ih =>
      rw [← ih, ← hv (a + d), zmodPowReduction_comp]; rfl
  have vc' : ∀ a b (h : a ≤ b), zmodPowReduction₂ (k + a) (k + b) (by omega) (v b) = v a := by
    intro a b h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact vc a d
  obtain ⟨z, hz⟩ := exists_lim (fun n => zmodPowReduction₂ n (k + n) (Nat.le_add_left n k) (v n)) (fun a b h => by
    rw [zmodPowReduction_comp, ← vc' a b h, zmodPowReduction_comp])
  refine ⟨z, fun i => ?_⟩
  rw [hz (k + i)]
  exact vc' i (k + i) (Nat.le_add_left i k)

variable {H : Subgroup (Γ p)} {m : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}

theorem eq_of_levels (k : ℕ) {x y : ℤ_[p]} (h : ∀ n, PadicInt.toZModPow (k + n) x = PadicInt.toZModPow (k + n) y) :
    x = y := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  rw [← zmodPowReduction_toZModPow n (k + n) (Nat.le_add_left n k), h n, zmodPowReduction_toZModPow]

theorem konig_holds : Konig p := by
  intro H m R hI hpos k
  obtain ⟨d, hd⟩ := stab hpos k
  refine ⟨d, fun h ⟨hz, h', hz', hb⟩ => ?_⟩
  have hs : LiftsToEveryLevel H R k h := ⟨hz, hd h hz ⟨h', hz', hb⟩⟩
  choose F hF1 hF2 using fun a (x : {x : Γ p → Fin m → ZMod (p ^ a) // LiftsToEveryLevel H R a x}) => step hI hpos x.2
  let seq : (i : ℕ) → {x : Γ p → Fin m → ZMod (p ^ (k + i)) // LiftsToEveryLevel H R (k + i) x} := fun i =>
    Nat.rec (motive := fun i => {x : Γ p → Fin m → ZMod (p ^ (k + i)) // LiftsToEveryLevel H R (k + i) x}) ⟨h, hs⟩
      (fun i s => ⟨F (k + i) s, hF1 (k + i) s⟩) i
  let t : (i : ℕ) → Γ p → Fin m → ZMod (p ^ (k + i)) := fun i => (seq i).1
  have ht0 : t 0 = h := rfl
  have htz : ∀ i, ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (k + i) H R) H (t i) := fun i => (seq i).2.1
  have htc : ∀ i, ∀ g ∈ H, rdV (k + i) (k + i + 1) (Nat.le_succ _) (t (i + 1) g) = t i g :=
    fun i g hg => hF2 (k + i) (seq i) g hg
  have hlim : ∀ g ∈ H, ∀ l : Fin m, ∃ z : ℤ_[p], ∀ i, PadicInt.toZModPow (k + i) z = t i g l :=
    fun g hg l => exists_lim_from k (fun i => t i g l) (fun i => congrFun (htc i g hg) l)
  let c : Γ p → Fin m → ℤ_[p] := fun g l => if hg : g ∈ H then Classical.choose (hlim g hg l) else 0
  have hc : ∀ g ∈ H, ∀ i l, PadicInt.toZModPow (k + i) (c g l) = t i g l := fun g hg i l => by
    simp only [c, dif_pos hg]; exact Classical.choose_spec (hlim g hg l) i
  have hred : ∀ n, (fun g => red n (c g)) =
      fun g => if g ∈ H then rdV n (k + n) (Nat.le_add_left n k) (t n g) else 0 := by
    intro n; funext g
    by_cases hg : g ∈ H
    · simp only [if_pos hg]; funext l
      simp only [red, rdV, ← hc g hg n l, zmodPowReduction_toZModPow]
    · simp only [if_neg hg]; funext l
      simp [red, c, dif_neg hg]
  have hcZ : c ∈ ContinuousIntegralCocycles H R := by
    refine ⟨fun a ha b hb => ?_, fun n => ?_⟩
    · funext l
      refine eq_of_levels k fun n => ?_
      have e := congrFun ((htz n).cyc a ha b hb) l
      simp only [ArtinGalois.TateEulerIntegralRep.modPrimePowAction, if_pos ha, LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply, Pi.add_apply,
        Matrix.mulVec, dotProduct, Matrix.map_apply] at e
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, map_add, map_sum, map_mul, hc _ (H.mul_mem ha hb),
        hc _ ha, hc _ hb, e]
    · rw [hred n]
      exact smoothCochain_ite_mem hI.isOpen (oneCocycle_vectorReduction _ (htz n)).sm
  refine ⟨hz, c, hcZ, 0, fun g hg => ?_⟩
  have e : red k (c g) = h g := by
    funext l; exact hc g hg 0 l
  simp only [Pi.sub_apply, e, sub_self, map_zero]

end
end ArtinGaloisProofs.TorsionH1UpperBound

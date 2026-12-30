import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.CharacterWithWeights
set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.KatzUniquenessSigma
open ArtinSoluble ArtinSoluble.Z Filter Polynomial
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime]

theorem isFn_mul {G : Subgroup GQ} {S : Set QPlace} {f a : GQ → ℂ_[p]} (ha : IsChar G S a)
    (hf : IsFn G S f) : IsFn G S (a * f) := by
  refine ⟨ha.cont.mul hf.cont, fun g hg x hx y hy => ?_, fun v hv g hg i hi I => ?_⟩
  · simp only [Pi.mul_apply]
    rw [hf.comm g hg x hx y hy, ha.mul _ hg _ (G.mul_mem hx hy), ha.mul _ hg _ (G.mul_mem hy hx),
      ha.mul _ hx _ hy, ha.mul _ hy _ hx, mul_comm (a x)]
  · simp only [Pi.mul_apply]
    rw [hf.unr v hv g hg i hi I, ha.mul _ hg _ hi, ha.unr v hv i hi I, mul_one]

theorem trivTwist {B : Base p} {π π' α : Form} {χ : GQ → ℂ_[p]} (h : ArtinAllFieldsProofs.Z.G.IsTriv π)
    (t : π.IsTwist B.ι χ π') (hG : α.G = π.G) (a : α.IsPadicAvatar B.ι χ) (g : GQ) : π'.wt g = α.wt g := by
  refine wt_eq (ι := B.ι) (t.field.trans hG.symm) ?_ g
  filter_upwards [t.frob, a.frob] with v x y
  obtain ⟨φ, f⟩ := PartialLFunctionIdentity.exists_frob α v |>.imp fun φ e => e
  rw [x φ (hG ▸ f), y φ f]
  simp [Form.H, h.2]

theorem unique_aux {B : Base p} (z : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) {π π₀ : Form} {S : Set QPlace}
    (hG : π₀.G = π.G) (h₀ : ArtinAllFieldsProofs.Z.G.IsTriv π₀) (av : ∃ χ, π.IsPadicAvatar B.ι χ) (le : π.G ≤ B.E)
    (m : B.IsModulus false π.G S (B.P false)) {θ} (hθ : B.IsKatz false π S (B.P false) θ) {f : GQ → ℂ_[p]}
    (hf : IsFn π.G S f) : θ f = B.katz false π S f := by
  have hκ : B.IsKatz false π S (B.P false) (B.katz false π S) := Classical.epsilon_spec ⟨θ, hθ⟩
  obtain ⟨χ, hχ⟩ := av
  obtain ⟨ν, k, cν, wν, eν, kπ⟩ := exists_senWeights_padicAvatar hχ
  obtain ⟨a, ca, wa, a0⟩ := exists_negChar π cν wν fun v => mem_of_char m
  have m₀ : B.IsModulus false π₀.G S (B.P false) := hG.symm ▸ m
  have le₀ : π₀.G ≤ B.E := hG.symm ▸ le
  let A : GQ → ℂ_[p] := fun g => (a g : ℂ_[p])
  have cA : IsChar π.G S A := PadicHeckeCharacter.char_coe.2 ca
  have nA : ∀ g ∈ π.G, ‖A g‖ = 1 := fun g x =>
    (UniformSpace.Completion.norm_coe (a g)).trans (PadicHeckeCharacter.char_norm (PadicHeckeCharacter.open_grp (K := π.K)) ca x)
  let M : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] (GQ → ℂ_[p]) := LinearMap.mulLeft ℂ_[p] A
  let D := (θ - B.katz false π S).comp M
  have hk₀ := z.isKatz π₀ S h₀ le₀ m₀
  have key : B.IsKatz false π₀ S (B.P false) (B.katz false π₀ S + D) := by
    refine ⟨fun f hf r hr => ?_, fun χ π' hc t crit => ?_⟩
    · have r0 : 0 ≤ r := (norm_nonneg _).trans (hr 1 π₀.G.one_mem)
      rw [hG] at hf
      have hM : IsFn π.G S (A * f) := isFn_mul cA hf
      have hb : ∀ g ∈ π.G, ‖(A * f) g‖ ≤ r := fun g x => by
        rw [Pi.mul_apply, norm_mul, nA g x, one_mul]; exact hr g (hG ▸ x)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hk₀.bound f (hG.symm ▸ hf) r hr) ?_)
      show ‖θ (A * f) - B.katz false π S (A * f)‖ ≤ r
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hθ.bound _ hM r hb) ?_)
      rw [norm_neg]
      exact hκ.bound _ hM r hb
    · obtain ⟨hb, hv⟩ := hk₀.val χ π' hc t crit
      refine ⟨hb, ?_⟩
      obtain ⟨α, hαG, hα⟩ := t.alg
      obtain ⟨μ, l, cμ, wμ, eμ, kα⟩ := exists_senWeights_padicAvatar hα
      rw [hαG, hG] at cμ
      have cc : IsChar π.G S (A * χ) := PadicHeckeCharacter.char_mul cA (hG ▸ hc)
      have e : ∀ g ∈ π.G, ((a * μ) g : ℂ_[p]) = (A * χ) g := fun g x => by
        show P.toPadicComplex₂ (a g * μ g) = _
        rw [map_mul, Pi.mul_apply]
        exact congrArg _ (eμ g (by rw [hαG, hG]; exact x))
      have cm : IsChar π.G Set.univ (a * μ) := PadicHeckeCharacter.char_coe.1 <| PadicHeckeCharacter.char_congr
        (S := Set.univ) ⟨cc.cont, cc.one, cc.mul, by simp⟩ fun g x => (e g x).symm
      have wm := senWeights_mul π ca cμ wa wμ
      obtain ⟨β, tβ, Nβ, kβ⟩ := PadicHeckeCharacter.exists_twist π (isAlg_of_integer_weights π wm cm)
      have tβ' : π.IsTwist B.ι (A * χ) β := PartialLFunctionIdentity.congr tβ e
      have cβ : β.Critical (B.type false) := fun g n hn => by
        refine crit g n ?_
        rw [trivTwist h₀ t hαG hα g, kα]
        rw [kβ, kπ] at hn
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hn
      have d : θ (A * χ) = B.katz false π S (A * χ) :=
        (hθ.val _ β cc tβ' cβ).2.trans (hκ.val _ β cc tβ' cβ).2.symm
      show B.katz false π₀ S χ + (θ (A * χ) - B.katz false π S (A * χ)) = _
      rw [d, sub_self, add_zero]
      exact hv
  have cI : IsChar π.G S A⁻¹ := by
    simpa using PadicHeckeCharacter.char_zpow cA (-1)
  have g0 := isFn_mul cI hf
  have e := z.unique π₀ S h₀ le₀ m₀ _ key (A⁻¹ * f) (hG.symm ▸ g0)
  have ef : A * (A⁻¹ * f) = f := funext fun g => by
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← mul_assoc, mul_inv_cancel₀ (show A g ≠ 0 by simpa [A] using a0 g), one_mul]
  have e' : θ (A * (A⁻¹ * f)) - B.katz false π S (A * (A⁻¹ * f)) = 0 :=
    add_left_cancel (a := B.katz false π₀ S (A⁻¹ * f)) (e.trans (add_zero _).symm)
  rw [ef] at e'
  exact sub_eq_zero.1 e'

end ArtinAllFieldsLemmas.KatzUniquenessSigma

open ArtinSoluble ArtinSoluble.Z in
theorem ArtinAllFieldsProofs.C.KatzMeasureRankOne.uniqueF_holds : ArtinAllFieldsProofs.C.KatzMeasureRankOne.UniqueF := by
  intro p _ B _ z llc triv avs _ π S hN le m θ hθ f hf
  obtain ⟨π₀, hG, h₀⟩ := triv llc π hN
  exact ArtinAllFieldsLemmas.KatzUniquenessSigma.unique_aux z hG h₀ (avs B.ι π hN) le m hθ hf

end

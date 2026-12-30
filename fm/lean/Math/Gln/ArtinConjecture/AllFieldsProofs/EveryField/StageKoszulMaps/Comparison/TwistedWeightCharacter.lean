import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.WeightCharacter
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.QuotientConditions
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.OrderDivides
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Twist.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta ArtinAllFieldsProofs.StepFrameModP
variable {p n M q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} (δ : Fin n → (Af K)ˣ →* Rˣ)

variable (S) in
def wT (𝔟 : Ideal R) (θ : (Af K)ˣ →* Rˣ) (x : GA K n) : (R ⧸ 𝔟)ˣ :=
  wB X 𝔫 S δ 𝔟 x * (Units.map (Ideal.Quotient.mk 𝔟).toMonoidHom (θ (X.cls (part S x))))⁻¹

theorem twistedWeight_mul₂ (𝔟 : Ideal R) (θ : (Af K)ˣ →* Rˣ) :
    ∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, wT X 𝔫 S δ 𝔟 θ (a * b) = wT X 𝔫 S δ 𝔟 θ a * wT X 𝔫 S δ 𝔟 θ b := by
  intro a ha b hb
  simp only [wT]
  rw [wB_mul_of_mem_fine X 𝔫 δ 𝔟 a ha b hb, map_mul, map_mul, map_mul, map_mul, mul_inv, mul_mul_mul_comm]

theorem twistedWeight_part_compl (𝔟 : Ideal R) (θ : (Af K)ˣ →* Rˣ) (a : GA K n) : wT X 𝔫 S δ 𝔟 θ (part Sᶜ a) = 1 := by
  have h : part S (part Sᶜ a) = 1 := by rw [part_part, Set.inter_compl_self]; exact ArtinAllFields.Cx.Lc.part_empty _
  rw [wT, wB_part_compl, h, map_one, map_one, map_one, inv_one, mul_one]

theorem twistedWeight_eq_one_nhds (𝔟 : Ideal R) (θ : (Af K)ˣ →* Rˣ) (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part S))
    (hθ : IsLocallyConstant θ) : ∃ U ∈ nhds (1 : GA K n), ∀ a ∈ 𝔫.fine X S, part S a ∈ U → wT X 𝔫 S δ 𝔟 θ a = 1 := by
  obtain ⟨U, hU, h⟩ := exists_nhds_wB_eq_one X 𝔫 δ 𝔟 nil sm
  have c : IsLocallyConstant fun x : GA K n => θ (X.cls x) := hθ.comp_continuous (f := fun x : GA K n => X.cls x) (by fun_prop)
  have o : IsOpen ((fun x : GA K n => θ (X.cls x)) ⁻¹' {1}) := c.isOpen_fiber 1
  refine ⟨U ∩ _, Filter.inter_mem hU (o.mem_nhds (by simp)), fun a ha hp => ?_⟩
  have e : θ (X.cls (part S a)) = 1 := hp.2
  rw [wT, h a ha hp.1, e, map_one, inv_one, mul_one]

variable [NeZero q]

theorem hyp_wT (pos : n ≠ 0) (s : ℕ) : ∃ Bd : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (S : Set (Pl K))
    (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (θ : (Af K)ˣ →* Rˣ) (u : Fin (r + 1) → Kˣ) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K)
    (𝔟 : Ideal R) (ι : Type), IsChar p S δ → IsLocallyConstant θ → S.ncard ≤ s → IsBasis S u 0 τ ψ → 𝔟 ≠ ⊤ → (p : R) ∈ 𝔟 →
    let 𝔅 : Set (GA K n × Unit × (R ⧸ 𝔟)) := {b | b.1 ∈ 𝔫.fine X S ∧ b.2.2 = wT X 𝔫 S (Fin.init δ) 𝔟 θ b.1}
    let H : Hyp n (R ⧸ 𝔟) X S := ⟨ι →₀ R ⧸ 𝔟, indSub 𝔅 (.trivial (R ⧸ 𝔟) Unit (ι →₀ R ⧸ 𝔟)), ∅, ∅⟩
    (∀ a : GA K n, (part Sᶜ a, (1 : Unit), (1 : R ⧸ 𝔟)) ∈ 𝔅) ∧
    (∀ b ∈ 𝔅, ∃ g t, (succBlk B).IsTri X (levi (part S b.1, 1)) g t ∧ g ∈ cong (p * q ^ 2) K M ∧ ∃ s, t = s ^ q) ∧
    FrameConstruction.Modp H u 0 τ ψ ∧ ExactAbove H.low.Ch Bd ∧ ∃ b, ExactAbove (H.high 1 {true}).Ch b := by
  obtain ⟨Bd, h⟩ := hyp_facts (r := r) (q := q) X 𝔫 pos s
  refine ⟨Bd, fun R _ _ _ S δ θ u τ ψ 𝔟 ι hδ hθ hs ba ne hp => ?_⟩
  exact h R S u τ ψ 𝔟 ι (wT X 𝔫 S (Fin.init δ) 𝔟 θ) (q_dvd X 𝔫 ba) hδ.lev hs ba ne hp (twistedWeight_mul₂ X 𝔫 (Fin.init δ) 𝔟 θ)
    (twistedWeight_eq_one_nhds X 𝔫 (Fin.init δ) 𝔟 θ hδ.nil (fun i => hδ.smooth i.castSucc) hθ) (twistedWeight_part_compl X 𝔫 (Fin.init δ) 𝔟 θ)

end ArtinAllFieldsProofs.StageKoszulMapReduction

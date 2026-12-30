import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.ConjugationPullback
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzMeasureConjugation
open ArtinSoluble ArtinSoluble.Z Pointwise ArtinAllFieldsProofs.C.KatzMeasureRankOne

variable {p : ℕ} [Fact p.Prime] {B : Base p}

theorem conj_mem_iff (star : Bool) : Qb.conj ∈ B.E ↔ (!star) = star := by
  cases star <;> simp [B.imaginary]

theorem conj_inv_mem_iff (star : Bool) : Qb.conj⁻¹ ∈ B.E ↔ star = (!star) := by
  cases star <;> simp [B.imaginary]

theorem both (ex : ∀ (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus false π.G S (B.P false) →
      B.IsKatz false π S (B.P false) (B.katz false π S))
    (un : ∀ (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus false π.G S (B.P false) →
      ∀ θ, B.IsKatz false π S (B.P false) θ → ∀ f, IsFn π.G S f → θ f = B.katz false π S f)
    (star : Bool) (π : Form) (S : Set QPlace) (n : π.N = 1) (le : π.G ≤ B.E) (m : B.IsModulus star π.G S (B.P star)) :
    B.IsKatz star π S (B.P star) (B.katz star π S) ∧
      ∀ θ, B.IsKatz star π S (B.P star) θ → ∀ f, IsFn π.G S f → θ f = B.katz star π S f := by
  cases star
  · exact ⟨ex π S n le m, un π S n le m⟩
  obtain ⟨π', h⟩ := ArtinSoluble.X.D10.FactorInvariance.exists_conj π Qb.conj
  have ha : Qb.conj ∈ B.E ↔ false = true := conj_mem_iff true
  have hb : Qb.conj⁻¹ ∈ B.E ↔ true = false := conj_inv_mem_iff true
  have n' := (ArtinSoluble.X.D10.FactorInvariance.conj h).2.2.1.trans n
  have le' := le_E_conj h.field le
  have m' := isModulus_conj h.field ha m
  have k := isKatz_conj (conj_symm h) hb le' (ex π' _ n' le' m')
  rw [inv_smul_smul, B.smul_P hb] at k
  have spec : B.IsKatz true π S (B.P true) (B.katz true π S) := Classical.epsilon_spec ⟨_, k⟩
  have key (θ) (hθ : B.IsKatz true π S (B.P true) θ) (f : GQ → ℂ_[p]) (hf : IsFn π.G S f) :
      θ f = B.katz false π' (Qb.conj • S) fun g => f (Qb.conj⁻¹ * g * Qb.conj) := by
    have := un π' _ n' le' m' _ (B.smul_P ha ▸ isKatz_conj h ha le hθ) (fun g => f (Qb.conj⁻¹ * g * Qb.conj))
      (by simpa using IsFn.conj (a := Qb.conj⁻¹) (S := Qb.conj • S) (by simpa using hf) fun g hg => ((conj_symm h).field g).2 hg)
    rw [← this]
    simp only [LinearMap.comp_apply]
    exact congrArg θ (funext fun g => by simp [LinearMap.funLeft, mul_assoc])
  exact ⟨spec, fun θ hθ f hf => (key θ hθ f hf).trans (key _ spec f hf).symm⟩

theorem conj_of (hK : KatzInterpolationSigma) (hU : UniqueF) : ArtinAllFieldsProofs.C.KatzMeasureRankOne.Conj := by
  intro p _ B hs h hL hTr hAv hDv _ star π S n le m a π' star' hc ha f hf
  have b := both (fun π S n le m => hK B hs h hL hTr hAv hDv π S _ n le m) (hU B hs h hL hTr hAv hDv)
  refine katz_conj hc ha le (b star π S n le m).1 ?_ f hf
  exact (b star' π' _ ((ArtinSoluble.X.D10.FactorInvariance.conj hc).2.2.1.trans n) (le_E_conj hc.field le) (isModulus_conj hc.field ha m)).2

end ArtinAllFieldsLemmas.KatzMeasureConjugation

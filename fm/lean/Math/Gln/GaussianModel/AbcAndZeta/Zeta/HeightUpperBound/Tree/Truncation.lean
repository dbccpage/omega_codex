import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.UniformPoints
later_mathlib

open Function Discrete CatZeroCone EuclideanCone NumberField ModP FiltrationCone LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Γ Γ' Δ G α : Type} [Fintype Γ]
  [Fintype Γ'] [Fintype Δ] [Nonempty Δ] [AddCommGroup Γ] [AddCommGroup Γ'] [AddCommGroup G]
  {y : CenteredFamily X Γ} {u : CenteredFamily X Δ} {f : Δ → Γ} {δ e e' D : ℝ}

section Clip

variable {ρ : Γ → G} {ρ' : Γ' → G} {f' : Δ → Γ'} {t t' : Δ → G}

abbrev pairDifference (ρ : Γ → G) (ρ' : Γ' → G) (p : Γ' × Γ) : G := ρ p.2 - ρ' p.1

variable (ρ ρ' y) in
abbrev withDifferenceInfo : CenteredFamily X (Γ' × Γ) :=
  y.comap _ isBalanced_snd ∔ infoComp X (pairDifference ρ ρ')

variable (ρ ρ' y) in
abbrev clipped : CenteredFamily X Γ' := (withDifferenceInfo y ρ ρ').mapFst

theorem heightLE_clipped (h : ∀ ⦃E⦄, Uniform E → HeightLE (y E) D) ⦃E⦄
    (hE : Uniform E) : HeightLE (clipped y ρ ρ' E) D := by
  obtain ⟨S, hS, indep⟩ := hE.isLocal.exists_uniform_independent Γ
  have hP : Uniform (pair E S) := uniform_pair_iff.2 ⟨hE, hS, indep.symm⟩
  have sum : HeightLE (withDifferenceInfo y ρ ρ' (pair E S)) D := by
    simpa [hP, infoComp_apply] using! (h hS).coneAdd (heightLE_info_zero _)
  exact (withDifferenceInfo y ρ ρ').mapFst_apply hP ▸ sum.condProj E

theorem _root_.ModP.CenteredFamily.LeAlong.clipped_le_coneAdd (h : LeAlong f y u δ)
    (adds : HasSmallCarry e ρ f t)
    (adds' : HasSmallCarry e' ρ' f' t') {d : Δ → α} (known : (t - t').FactorsThrough d) :
    LeAlong f' (clipped y ρ ρ') (u ∔ infoComp X d) (δ + 2 * (e + e')) := by
  have moves_y : LeAlong (fun d => (f' d, f d)) (y.comap _ isBalanced_snd) u δ :=
    h.comap_left (.snd Γ' Γ) _ rfl
  have moves : HasSmallCarry (e + e') (pairDifference ρ ρ') (fun d => (f' d, f d)) (t - t') := by
    simpa [comp_def, add_comm] using! (adds'.prod adds).comp (AddMonoidHom.snd G G - .fst G G)
  exact (moves_y.coneAdd (moves.leAlong_infoComp_of_factorsThrough known)).map_left
    (.fst Γ' Γ) isBalanced_fst

theorem HasSmallCarry.clipped_le_one (adds : HasSmallCarry e ρ' f' t) :
    LeAlong f' (clipped y ρ ρ') 1 (2 * e) := by
  simpa using! (CenteredFamily.LeAlong.zero (y := 0)).clipped_le_coneAdd .zero adds
    (injective_id.factorsThrough _)

theorem HasIsometricDigits.randomShiftPairing_le_clipped {κ : Type} [Fintype κ]
    {γ : DigitProfile} {b : κ → DigitProfile} {ψ : Δ → κ → 𝓞 L} {ϱ : ℝ≥0}
    (chart : HasIsometricDigits X γ ψ)
    (full : digitFamily X (fun _ => γ) ψ = 1) (hb : ∀ k, b k ≤ ϱ • γ) (T : G →+ κ → 𝓞 L) :
    randomShiftPairing b ψ (T ∘ ρ) y ≤ randomShiftPairing b ψ (T ∘ ρ') (clipped y ρ ρ') := by
  let w := withDifferenceInfo y ρ ρ'
  have known : ((T ∘ ρ) ∘ Prod.snd - (T ∘ ρ') ∘ Prod.fst).FactorsThrough (pairDifference ρ ρ') :=
    fun _ _ same => by simpa using congrArg T same
  have replaced :
      randomShiftPairing b ψ ((T ∘ ρ) ∘ Prod.snd) (y.comap _ isBalanced_snd) + profileMass b ≤
      randomShiftPairing b ψ ((T ∘ ρ') ∘ Prod.fst) w + profileMass b :=
    chart.randomShiftPairing_add_le full hb le_rfl known
  let z := digitFamily X b (ψ ∘ Prod.fst + (T ∘ ρ') ∘ Prod.snd)
  have forget : IsBalanced (Prod.map id Prod.fst : Δ × Γ' × Γ → Δ × Γ') :=
    isBalanced_id.prodMap isBalanced_fst
  calc randomShiftPairing b ψ (T ∘ ρ) y
    _ = randomShiftPairing b ψ ((T ∘ ρ) ∘ Prod.snd) (y.comap _ isBalanced_snd) :=
        (randomShiftPairing_comap _).symm
    _ ≤ randomShiftPairing b ψ ((T ∘ ρ') ∘ Prod.fst) w := le_of_add_le_add_right replaced
    _ = ⟪(1 : CenteredFamily X Δ).prod w, z.comap _ forget⟫ := by
        rw [digitFamily_comap]
        rfl
    _ ≤ ⟪((1 : CenteredFamily X Δ).prod w).map _ forget, z⟫ := by
        grw [CenteredFamily.inner_comap_le_inner_map]
    _ = ⟪(1 : CenteredFamily X Δ).prod (clipped y ρ ρ'), z⟫ := by rw [CenteredFamily.prod_map]

end Clip

end HeightUpperBound

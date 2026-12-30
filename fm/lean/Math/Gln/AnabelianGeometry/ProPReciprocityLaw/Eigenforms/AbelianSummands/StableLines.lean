import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Germs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open Filter Matrix ProP.Count

variable {G k : Type} [Field k] {r n : ℕ} {F : Filter G} {H : Set G} {ρ ρ' : G → Mat r k}

variable (F ρ) in
def HasEventuallyStableLine : Prop := ∃ v : Fin r → k, v ≠ 0 ∧ ∀ᶠ σ in F, ∃ c : k, ρ σ *ᵥ v = c • v

variable (F ρ) in
def HasLineOrHyperplane : Prop := HasEventuallyStableLine F ρ ∨ HasEventuallyStableLine F fun σ => (ρ σ)ᵀ

theorem HasEventuallyStableLine.of_mul_eq_one (h : HasEventuallyStableLine F ρ) (inverse : ∀ᶠ σ in F, ρ' σ * ρ σ = 1) :
    HasEventuallyStableLine F ρ' := by
  obtain ⟨v, hv, h⟩ := h
  refine ⟨v, hv, (h.and inverse).mono fun σ ⟨⟨c, hc⟩, one⟩ => ?_⟩
  have : c • ρ' σ *ᵥ v = v := by rw [← mulVec_smul, ← hc, mulVec_mulVec, one, one_mulVec]
  exact ⟨c⁻¹, (eq_inv_smul_iff₀ (left_ne_zero_of_smul (this.trans_ne hv))).2 this⟩

theorem HasEventuallyStableLine.twist (h : HasEventuallyStableLine F ρ) {u : Mat r k} (hu : IsUnit u)
    (twist : ∀ᶠ σ in F, ∃ c : k, c ≠ 0 ∧ u * ρ σ = c • (ρ' σ * u)) : HasEventuallyStableLine F ρ' := by
  obtain ⟨v, hv, h⟩ := h
  refine ⟨u *ᵥ v, fun e => hv (mulVec_injective_of_isUnit hu (by simpa using e)),
    (h.and twist).mono fun σ ⟨⟨d, hd⟩, c, hc, e⟩ => ⟨c⁻¹ * d, ?_⟩⟩
  rw [mul_smul, eq_inv_smul_iff₀ hc, mulVec_mulVec, ← smul_mulVec, ← e, ← mulVec_mulVec, hd, mulVec_smul]

theorem HasLineOrHyperplane.twist (h : HasLineOrHyperplane F ρ) {u : Mat r k} (hu : IsUnit u)
    (twist : ∀ᶠ σ in F, ∃ c : k, c ≠ 0 ∧ u * ρ σ = c • (ρ' σ * u)) : HasLineOrHyperplane F ρ' := by
  have := hu.invertible
  refine h.imp (·.twist hu twist) fun h => h.twist (u := u⁻¹ᵀ) (by simpa using hu) <|
    twist.mono fun σ ⟨c, hc, e⟩ => ⟨c, hc, ?_⟩
  rw [← transpose_mul, ← transpose_mul, ← transpose_smul]
  exact congrArg _ (by simpa [mul_assoc] using congr(u⁻¹ * $e * u⁻¹))

theorem HasLineOrHyperplane.contragredient (h : HasLineOrHyperplane F ρ) (unit : ∀ᶠ σ in F, IsUnit (ρ σ)) :
    HasLineOrHyperplane F fun σ => (ρ σ)⁻¹ᵀ := by
  refine h.symm.imp (fun h => h.of_mul_eq_one ?_) fun h => h.of_mul_eq_one ?_ <;>
  · filter_upwards [unit] with σ unit
    have := unit.invertible
    simp [← transpose_mul]

theorem hasLineOrHyperplane_shift [Group G] {τ : G} (h : Normalises τ F) (i : ℕ) :
    HasLineOrHyperplane F (shift τ i ρ) ↔ HasLineOrHyperplane F ρ := by
  conv_rhs => rw [← h.pow i]
  rfl

variable [IsAlgClosed k]

theorem hasEventuallyStableLine_of_commute (hH : H ∈ F) (U : Submodule k (Fin r → k)) (ne : U ≠ ⊥)
    (stable : ∀ σ ∈ H, ∀ v ∈ U, ρ σ *ᵥ v ∈ U)
    (comm : ∀ σ ∈ H, ∀ σ' ∈ H, ∀ v ∈ U, ρ σ *ᵥ ρ σ' *ᵥ v = ρ σ' *ᵥ ρ σ *ᵥ v) : HasEventuallyStableLine F ρ := by
  induction U using WellFoundedLT.induction with | _ U ih
  by_contra none
  obtain ⟨v, hv, v0⟩ := U.ne_bot_iff.1 ne
  refine none ⟨v, v0, mem_of_superset hH fun σ hσ => ?_⟩
  have := Submodule.nontrivial_iff_ne_bot.2 ne
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((ρ σ).mulVecLin.restrict (p := U) (q := U) (stable σ hσ))
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have mem {x} : x ∈ Module.End.eigenspace (ρ σ).mulVecLin c ↔ ρ σ *ᵥ x = c • x := Module.End.mem_eigenspace_iff
  refine ⟨c, not_not.1 fun h => none <| ih (U ⊓ Module.End.eigenspace (ρ σ).mulVecLin c)
    (inf_lt_left.2 fun le => h (mem.1 (le hv))) ((Submodule.ne_bot_iff _).2
      ⟨w, ⟨w.2, mem.2 (congrArg Subtype.val hw.apply_eq_smul)⟩, by simpa using hw.2⟩)
    (fun σ' hσ' x hx => ⟨stable σ' hσ' x hx.1, mem.2 ?_⟩) fun σ hσ σ' hσ' x hx => comm σ hσ σ' hσ' x hx.1⟩
  rw [comm σ hσ σ' hσ' x hx.1, mem.1 hx.2, mulVec_smul]

theorem mulVec_mem_of_not_hasEventuallyStableLine (h : ¬HasEventuallyStableLine F fun σ => (ρ σ)ᵀ) (hH : H ∈ F) {γ : G → Mat n k}
    {W : Submodule k (Fin n → k)} {D : Matrix (Fin n) (Fin r) k} (hW : ∀ σ ∈ H, ∀ v ∈ W, γ σ *ᵥ v ∈ W)
    (hc : ∀ σ ∈ H, ∀ σ' ∈ H, ∀ v, (γ σ * γ σ' - γ σ' * γ σ) *ᵥ v ∈ W)
    (hD : ∀ σ ∈ H, ∃ c : k, D * ρ σ = c • (γ σ * D)) (v : Fin r → k) : D *ᵥ v ∈ W := by
  let U := (W.comap D.mulVecLin).dualAnnihilator.comap (dotProductEquiv k (Fin r)).toLinearMap
  have mem {x} : x ∈ U ↔ ∀ v, D *ᵥ v ∈ W → x ⬝ᵥ v = 0 := Submodule.mem_dualAnnihilator _
  choose! c hD using hD
  replace hD (σ) (hσ : σ ∈ H) (v) : D *ᵥ ρ σ *ᵥ v = c σ • γ σ *ᵥ D *ᵥ v := by
    rw [mulVec_mulVec, hD σ hσ, smul_mulVec, mulVec_mulVec]
  have zero : U = ⊥ := not_not.1 fun ne => h <| by
    refine hasEventuallyStableLine_of_commute hH U ne (fun σ hσ x hx => mem.2 fun v hv => ?_)
      fun σ hσ σ' hσ' x hx => dotProduct_eq _ _ fun v => ?_ <;> simp only [mulVec_transpose, ← dotProduct_mulVec]
    · exact mem.1 hx _ (hD σ hσ v ▸ W.smul_mem _ (hW σ hσ _ hv))
    · rw [eq_comm, ← sub_eq_zero, ← dotProduct_sub]
      refine mem.1 hx _ ?_
      simpa only [sub_mulVec, mulVec_sub, ← mulVec_mulVec, hD σ hσ, hD σ' hσ', mulVec_smul, smul_sub,
        smul_smul, mul_comm (c σ')] using W.smul_mem (c σ * c σ') (hc σ hσ σ' hσ' (D *ᵥ v))
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (W.comap D.mulVecLin) v).1 <|
    (dotProductEquiv k (Fin r)).surjective.forall.2 fun x hx => ?_
  simp [U.eq_bot_iff.1 zero x hx]

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands

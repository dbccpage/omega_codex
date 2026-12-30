import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Twist

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Half
open Matrix Siegel Series

variable {p : ℕ} [Fact p.Prime] {ι n : Type} [Fintype ι] [Fintype n] {E : Matrix ι ι ℤ} {δ : ℚ_[p]}
  {X Y Λ : Type*} [AddCommGroup X] [AddCommGroup Y]

structure IsDoubleProjection (E : Matrix ι ι ℤ) : Prop where
  symm : Eᵀ = E
  mul_self : E * E = (2 : ℤ) • E

theorem isDoubleProjection_two [DecidableEq ι] : IsDoubleProjection ((2 : ℤ) • 1 : Matrix ι ι ℤ) :=
  ⟨by rw [transpose_smul, transpose_one], by rw [smul_mul, one_mul]⟩

theorem IsDoubleProjection.mix_mix (h : IsDoubleProjection E) (x : ι → X) :
    mix E (mix E x) = mix E x + mix E x := by rw [Half.mix_mix, h.mul_self, smul_mix, two_smul]

theorem IsDoubleProjection.exists_equiv (hE : IsDoubleProjection E) (B : X →+ X →+ ℂ) (η η' : X →+ X)
    (hB : ∀ v w, B v w = B w v) (hη : ∀ v, B v (η v) + B (η v) (η v) = 0)
    (hl : ∀ v, η v + η' v + 2 • η' (η v) = 0) (hr : ∀ v, η' v + η v + 2 • η (η' v) = 0) :
    ∃ σ : (ι → X) ≃ (ι → X), ∀ v, (∀ i, σ v i = v i + η (mix E v i)) ∧
      ∑ i, B (σ v i) (σ v i) = ∑ i, B (v i) (v i) := by
  let f (η : X →+ X) (v : ι → X) : ι → X := v + fun i => η (mix E v i)
  have inv {η η' : X →+ X} (h : ∀ v, η v + η' v + 2 • η' (η v) = 0) (v) : f η' (f η v) = v := by
    ext i
    simp only [f, map_add, Pi.add_apply, ← map_mix, hE.mix_mix]
    linear_combination (norm := module) h (mix E v i)
  refine ⟨⟨f η, f η', inv hl, inv hr⟩, fun v => ⟨fun _ => rfl, ?_⟩⟩
  have h₁ := sum_mix B E v fun i => η (mix E v i)
  have h₂ := Fintype.sum_eq_zero _ fun i => hη (mix E v i)
  simp only [← map_mix η, hE.mix_mix, hE.symm, Equiv.coe_fn_mk, f, Pi.add_apply, map_add,
    AddMonoidHom.add_apply, Finset.sum_add_distrib, hB (η _) (v _)] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

variable [Module ℚ_[p] X] [Module ℚ_[p] Y]

def stretch (δ : ℚ_[p]) (E : Matrix ι ι ℤ) : (ι → X) →ₗ[ℚ_[p]] ι → X :=
  .id + ((δ - 1) / 2) • { mix E with map_smul' := mix_smul E }

theorem stretch_apply (x : ι → X) : stretch δ E x = x + ((δ - 1) / 2) • mix E x := rfl

theorem stretch_two [DecidableEq ι] (x : ι → X) : stretch δ ((2 : ℤ) • 1) x = δ • x := by
  rw [stretch_apply, smul_mix, one_mix]
  module

theorem map_stretch (f : X →ₗ[ℚ_[p]] Y) (x : ι → X) (i : ι) :
    f (stretch δ E x i) = stretch δ E (fun j => f (x j)) i := by
  simp [stretch_apply, map_mix]

theorem IsDoubleProjection.leftInverse (hE : IsDoubleProjection E) (h0 : δ ≠ 0) :
    Function.LeftInverse (stretch (X := X) δ⁻¹ E) (stretch δ E) := fun x => by
  rw [stretch_apply, stretch_apply, map_add, mix_smul, hE.mix_mix]
  match_scalars <;> field_simp
  ring

theorem IsDoubleProjection.sum_dotProduct (hE : IsDoubleProjection E) (h0 : δ ≠ 0)
    (x y : ι → n → ℚ_[p]) : ∑ i, stretch δ⁻¹ E x i ⬝ᵥ stretch δ E y i = ∑ i, x i ⬝ᵥ y i := by
  conv_rhs => rw [← hE.leftInverse h0 y]
  generalize stretch δ E y = z
  have : ∑ i, x i ⬝ᵥ mix E z i = ∑ i, mix Eᵀ x i ⬝ᵥ z i :=
    sum_mix (.mk' (fun x : n → ℚ_[p] => .mk' (x ⬝ᵥ ·) (dotProduct_add x))
      fun x y => AddMonoidHom.ext (add_dotProduct x y)) E x z
  simp [stretch_apply, Finset.sum_add_distrib, ← Finset.mul_sum, this, hE.symm]

def HasSymmetries (δ : ℚ_[p]) (w : Λ → ℂ) (x : Λ → (n → ℚ_[p]) × (n → ℚ_[p])) : Prop :=
  ∀ (ι : Type) [Fintype ι] (E : Matrix ι ι ℤ), IsDoubleProjection E → ∃ σ : (ι → Λ) ≃ (ι → Λ), ∀ v,
    ∏ i, w (σ v i) = ∏ i, w (v i) ∧ ∀ i, x (σ v i) =
      (stretch δ⁻¹ E (fun j => (x (v j)).1) i, stretch δ E (fun j => (x (v j)).2) i)

omit [Fintype n] in
theorem HasSymmetries.exists_pow {w : Λ → ℂ} {x : Λ → (n → ℚ_[p]) × (n → ℚ_[p])}
    (h : HasSymmetries δ w x) (j : ℕ) :
    ∃ σ : Λ ≃ Λ, ∀ v, w (σ v) = w v ∧ x (σ v) = ((δ ^ j)⁻¹ • (x v).1, δ ^ j • (x v).2) := by
  obtain ⟨σ, hσ⟩ := h Unit _ isDoubleProjection_two
  simp only [stretch_two, Fintype.prod_unique] at hσ
  induction j with
  | zero => exact ⟨.refl _, by simp⟩
  | succ j ih =>
    obtain ⟨ρ, hρ⟩ := ih
    refine ⟨ρ.trans ((Equiv.funUnique Unit Λ).permCongr σ), fun v =>
      ⟨(hσ fun _ => ρ v).1.trans (hρ v).1, ((hσ fun _ => ρ v).2 _).trans ?_⟩⟩
    simp [hρ, smul_smul, pow_succ, mul_comm]

theorem IsTwist.hasSymmetries [DecidableEq n] {Q : Matrix n n ℤ} (hQ : IsTwist p Q) {τ : Matrix n n ℂ}
    (hτ : τ.IsSymm) (hc : Commute τ (Q.map (↑))) :
    HasSymmetries (weilUnit p) (pairWeight (p := p) τ) (position Q) := by
  intro ι _ E hE
  obtain ⟨t, ht⟩ : ∃ t : awayInt p, (t : ℚ) = ((p : ℚ) ^ 4)⁻¹ :=
    ⟨⟨_, 4, 1, by simp [NeZero.ne p]⟩, rfl⟩
  have ht1 : t * p ^ 4 = 1 := Subtype.ext (by simp [ht, NeZero.ne p])
  have hQ' {K : Type} [Ring K] (x : n → K) : mix Q (mix Qᵀ x) = _ := hQ.transpose.mix_mix x
  let η (b : awayInt p) : (n → awayInt p) × (n → awayInt p) →+ (n → awayInt p) × (n → awayInt p) :=
    .mk' (fun v => ((t - 1) • v.1 + b • mix Qᵀ v.2, (t - 1) • v.2 - b • mix Q v.1)) fun v w => by
      ext1 <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> module
  have hη (b v) : η b v = ((t - 1) • v.1 + b • mix Qᵀ v.2, (t - 1) • v.2 - b • mix Q v.1) := rfl
  have inv (b : awayInt p) (hb : b ^ 2 = t ^ 2) (v) : η b v + η (-b) v + 2 • η (-b) (η b v) = 0 := by
    ext1 <;> simp only [hη, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_sub,
      mix_smul, hQ.mix_mix, hQ', Prod.fst_zero, Prod.snd_zero] <;> match_scalars <;>
      first | ring1 | linear_combination 2 * t * ht1 + 2 * ((p : awayInt p) ^ 4 - 1) * hb
  let B : (n → awayInt p) × (n → awayInt p) →+ (n → awayInt p) × (n → awayInt p) →+ ℂ :=
    .mk' (fun v => .mk' (fun w => castVec ℂ v.1 ⬝ᵥ τ *ᵥ castVec ℂ w.1 + castVec ℂ v.2 ⬝ᵥ τ *ᵥ castVec ℂ w.2)
      fun _ _ => by simp [mulVec_add]; ring) fun _ _ => AddMonoidHom.ext fun _ => by simp; ring
  have hB (v w) : B v w = castVec ℂ v.1 ⬝ᵥ τ *ᵥ castVec ℂ w.1 + castVec ℂ v.2 ⬝ᵥ τ *ᵥ castVec ℂ w.2 := rfl
  have hsymm (x y : n → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  have adj (x y : n → ℂ) : mix Qᵀ x ⬝ᵥ τ *ᵥ y = x ⬝ᵥ τ *ᵥ mix Q y := by
    rw [← dotProduct_mix, mix_eq_mulVec, mix_eq_mulVec, mulVec_mulVec, mulVec_mulVec, hc.eq]
  have adj' (x y : n → ℂ) : mix Q x ⬝ᵥ τ *ᵥ y = x ⬝ᵥ τ *ᵥ mix Qᵀ y := by rw [hsymm, ← adj, hsymm]
  have hiso (v) : B v (η t v) + B (η t v) (η t v) = 0 := by
    have := (adj' (castVec ℂ v.1) (castVec ℂ v.2)).symm.trans (hsymm _ _)
    simp only [hB, hη, map_add, map_sub, castVec_smul, castVec_mix, mulVec_add, mulVec_sub, mulVec_smul,
      add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      adj, adj', hQ.mix_mix, hQ', this, smul_eq_mul]
    have : (p : ℂ) ≠ 0 := NeZero.ne _
    push_cast [ht]
    field_simp
    ring
  have hpos (v) : position Q (η t v) = ((((weilUnit p)⁻¹ - 1) / 2) • (position Q v).1,
      ((weilUnit p - 1) / 2) • (position Q v).2) := by
    have := root_ne_zero p
    have := one_sub_root_ne_zero p
    have := one_add_root_ne_zero p
    ext1 <;> simp only [position_apply, components_apply, hη, map_add, map_sub, castVec_smul, castVec_mix,
      mix_smul, hQ.mix_mix_padic, weilUnit] <;> push_cast [ht] <;> rw [← one_sub_root_mul] <;>
      match_scalars <;> field_simp <;> ring
  obtain ⟨σ, hσ⟩ := hE.exists_equiv B (η t) (η (-t))
    (fun v w => congrArg₂ (· + ·) (hsymm _ _) (hsymm _ _)) hiso (inv t rfl)
    (by simpa only [neg_neg] using inv (-t) (neg_sq t))
  refine ⟨σ, fun v => ⟨?_, fun i => ?_⟩⟩
  · simp only [pairWeight, weight_eq, ← e_add, ← add_div, ← hB, ← e_finset_sum, ← Finset.sum_div, (hσ v).2]
  · rw [(hσ v).1, map_add, hpos, map_mix (position Q)]
    ext1 <;> simp only [stretch_apply, Pi.add_apply, Pi.smul_apply, mix_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]

end MainClauses.AnabelianReciprocity.Forms.Theta.Half

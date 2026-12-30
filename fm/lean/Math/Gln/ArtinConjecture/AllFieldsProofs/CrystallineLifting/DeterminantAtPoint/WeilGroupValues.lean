import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DeterminantAtPoint.LubinTateCharacter
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFieldsProofs.DeterminantAtPoint
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk PadicHodge
variable {p : ℕ} [Fact p.Prime] (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦]

theorem exists_extend (σ : Emb p 𝒦) : ∃ g : Γ p, ∀ a : 𝒦, g (a : Qp p) = σ a :=
  (exists_weil_emb σ).elim fun w h => ⟨gal w, h⟩

def evalAt (g : (baseK 𝒦).H) : ((baseK 𝒦).H →ₜ* (Qp p)ˣ) →* (Qp p)ˣ where
  toFun χ := χ g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem formula (c : Emb p 𝒦 → Prop) [DecidablePred c] (k : ℕ) {χ : (baseK 𝒦).H →ₜ* (Qp p)ˣ} {a : Γ p → ℤ} {y : Qp p}
    (h : (baseK 𝒦).IsCrysChar χ a y)
    (ha : ∀ (γ : Γ p) (σ : Emb p 𝒦), (∀ b : 𝒦, γ (b : Qp p) = σ b) → a γ = if c σ then -(k : ℤ) else 0)
    (w : weil 𝒦) (m : ℤ) (hm : deg w.1 = (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * m) :
    (χ (weilToGalois w) : Qp p) = mono (fun σ => if c σ then 1 else 0) (recip w) ^ k * y ^ m := by
  classical
  choose g hg using exists_extend 𝒦
  choose θ x hθ val using fun σ => exists_lt 𝒦 (g σ)
  let e : Emb p 𝒦 → ℤ := fun σ => if c σ then -(k : ℤ) else 0
  have hP := ArtinAllFields.SL.Loc.Base.IsCrysChar.prod Finset.univ fun σ => (hθ σ).zpow (e σ)
  set P := ∏ σ, θ σ ^ e σ with hPd
  set X := ∏ σ, x σ ^ e σ with hXd
  have wt : (∑ σ, e σ • fun γ : Γ p => if ∀ b : 𝒦, (γ⁻¹ * g σ) (b : Qp p) = b then (1 : ℤ) else 0) = a := by
    funext γ
    let σ₀ : Emb p 𝒦 := (γ : Qp p →ₐ[ℚ_[p]] Qp p).comp 𝒦.val
    have iff : ∀ σ, (∀ b : 𝒦, (γ⁻¹ * g σ) (b : Qp p) = b) ↔ σ = σ₀ := fun σ => by
      refine ⟨fun h => AlgHom.ext fun b => ?_, fun h b => ?_⟩
      · rw [← hg]; exact (γ.symm_apply_eq).1 (h b)
      · exact (γ.symm_apply_eq).2 ((hg σ b).trans (by rw [h]; rfl))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    exact (ha γ σ₀ fun b => rfl).symm
  rw [wt] at hP
  have d := h.div hP
  rw [sub_self] at d
  have u := galois_unramified_character_weil_eq_zpow 𝒦 d
  have one : ∀ (w : weil 𝒦) (n : ℕ), deg w.1 = (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * n →
      (χ (weilToGalois w) : Qp p) = mono (fun σ => if c σ then 1 else 0) (recip w) ^ k * y ^ n := fun w n hn => by
    have Pv : (P (weilToGalois w) : Qp p) = mono (fun σ => if c σ then 1 else 0) (recip w) ^ k * X ^ n := by
      have : P (weilToGalois w) = ∏ σ, θ σ (weilToGalois w) ^ e σ := by
        rw [hPd]
        exact (map_prod (evalAt 𝒦 (weilToGalois w)) _ _).trans (Finset.prod_congr rfl fun σ _ => map_zpow (evalAt 𝒦 (weilToGalois w)) _ _)
      rw [this, Units.coe_prod, hXd, mono, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [Units.val_zpow_eq_zpow_val, val σ w n (by push_cast; exact hn), hg, mul_zpow, ← zpow_natCast (x σ) n, ← zpow_natCast (x σ ^ e σ) n,
        ← zpow_mul, ← zpow_mul, mul_comm (n : ℤ)]
      by_cases h : c σ <;> simp [e, h]
    have X0 : X ≠ 0 := hP.ne_zero
    have q := u w n hn
    rw [show (χ / P) (weilToGalois w) = χ (weilToGalois w) / P (weilToGalois w) from rfl, Units.val_div_eq_div_val, div_eq_iff (Units.ne_zero _)] at q
    rw [q, Pv, zpow_natCast, div_pow]
    field_simp
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using one w n hm
  · have := one w⁻¹ n (by simp [hm])
    rw [map_inv, map_inv, map_inv, Units.val_inv_eq_inv_val] at this
    rw [← inv_inj, this, zpow_neg, zpow_natCast, mul_inv, inv_inv, ← inv_pow]
    congr 2
    simp only [mono, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun σ _ => by split_ifs <;> simp

end ArtinAllFieldsProofs.DeterminantAtPoint

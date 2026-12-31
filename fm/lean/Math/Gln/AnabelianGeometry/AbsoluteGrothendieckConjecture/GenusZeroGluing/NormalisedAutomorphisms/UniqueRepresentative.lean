import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.NormalisedAutomorphisms.Basic

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
noncomputable section
variable {l : ℕ} [Fact l.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem continuous_conj_mul_aut (β : MulAut F) (hβ : Continuous β) (h : F) : Continuous (MulAut.conj h * β) := by
  show Continuous (fun y => h * β y * h⁻¹)
  exact (continuous_const.mul hβ).mul continuous_const

theorem exists_normalised_representative {r : ℕ} {b : Fin (r + 2) → F} (hF : Fre l b)
    (e0 e1 : Multiplicative ℤ_[l] →* F) (he0 : Continuous e0) (he1 : Continuous e1)
    (h01 : e0 (Multiplicative.ofAdd 1) = b 0) (h11 : e1 (Multiplicative.ofAdd 1) = b 1)
    {lam : F → ℤ_[l]} (hl : IsHom l ⊤ lam) (hl0 : lam (b 0) = 1)
    (β : MulAut F) (u : ℤ_[l]ˣ) (hβ : Continuous β)
    (hb : ∀ c : Fin (r + 2), ∃ g : F, IsPadicPower₂ l (b c) (u : ℤ_[l]) (g * β (b c) * g⁻¹)) :
    ∃ q ∈ normalisedAuts e0 e1 lam he0 he1 hl, q.1.2 = u ∧ ∃ h : F, ∀ y : F, q.1.1 y = h * β y * h⁻¹ := by
  have hsc := actsByScalarOnHoms_of_basis hF β hβ u hb
  obtain ⟨g0, hp0⟩ := hb 0
  obtain ⟨g1, hp1⟩ := hb 1
  have q0 := eq_one_parameter_of_pw hp0 e0 he0 h01
  have q1 := eq_one_parameter_of_pw hp1 e1 he1 h11
  have hb0 : β (b 0) = g0⁻¹ * e0 (Multiplicative.ofAdd (u : ℤ_[l])) * g0 := by rw [← q0]; group
  have hb1 : β (b 1) = g1⁻¹ * e1 (Multiplicative.ofAdd (u : ℤ_[l])) * g1 := by rw [← q1]; group
  obtain ⟨s, hs⟩ : ∃ s, s = lam (g0 * g1⁻¹) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = e0 (Multiplicative.ofAdd (-s)) * g0 := ⟨_, rfl⟩
  have hsc' : ActsByScalarOnHoms l (MulAut.conj h * β) u := fun lam' hl' y => by
    show lam' (h * β y * h⁻¹) = _
    rw [isHom_top_map_conj hl', hsc lam' hl' y]
  have hmem : (MulAut.conj h * β, u) ∈ ScalarAutGroup l F := ⟨continuous_conj_mul_aut β hβ h, hsc'⟩
  refine ⟨⟨(MulAut.conj h * β, u), hmem⟩,
    ⟨?_, e0 (Multiplicative.ofAdd (-s)) * g0 * g1⁻¹, ?_, ?_⟩, rfl, h, fun y => rfl⟩
  · show h * β (e0 (Multiplicative.ofAdd 1)) * h⁻¹ = e0 (Multiplicative.ofAdd (u : ℤ_[l]))
    rw [h01, hb0, hh]
    calc _ = e0 (Multiplicative.ofAdd (-s)) * e0 (Multiplicative.ofAdd (u : ℤ_[l])) *
          (e0 (Multiplicative.ofAdd (-s)))⁻¹ := by group
      _ = e0 (Multiplicative.ofAdd (u : ℤ_[l])) := by
        rw [← map_inv, ← map_mul, ← map_mul, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add,
          show -s + (u : ℤ_[l]) + - -s = u by ring]
  · rw [isHom_top_map_mul hl, isHom_top_map_mul hl, isHom_one_parameter_linear lam hl e0 he0, h01, hl0, hs, isHom_top_map_mul hl, isHom_map_inv₂ hl]
    ring
  · show h * β (e1 (Multiplicative.ofAdd 1)) * h⁻¹ = e0 (Multiplicative.ofAdd (-s)) * g0 * g1⁻¹ *
      e1 (Multiplicative.ofAdd (u : ℤ_[l])) * (e0 (Multiplicative.ofAdd (-s)) * g0 * g1⁻¹)⁻¹
    rw [h11, hb1, hh]; group

theorem B_uniq {r : ℕ} {b : Fin (r + 2) → F} (hF : Fre l b)
    (e0 e1 : Multiplicative ℤ_[l] →* F) (he0 : Continuous e0) (he1 : Continuous e1)
    (h01 : e0 (Multiplicative.ofAdd 1) = b 0) (h11 : e1 (Multiplicative.ofAdd 1) = b 1)
    {lam : F → ℤ_[l]} (hl : IsHom l ⊤ lam) (hl0 : lam (b 0) = 1) (hl1 : lam (b 1) = 0)
    (q : ScalarAutGroup l F) (hq : q ∈ normalisedAuts e0 e1 lam he0 he1 hl) (hq2 : q.1.2 = 1)
    (hi : ∃ h : F, ∀ y : F, q.1.1 y = h * y * h⁻¹) : q = 1 := by
  obtain ⟨hq0, g, hg, hq1⟩ := hq
  obtain ⟨h, hh⟩ := hi
  rw [hq2, Units.val_one] at hq0 hq1
  have hw := inner_eq_one_of_normalised hF e0 e1 he0 he1 h01 h11 hl hl0 hl1 (1 : MulAut F) 1
    (fun lam' _ y => by simp) 1 g h (isHom_map_one hl) hg (by simp [h11])
    (by rw [MulAut.one_apply, ← hh, ← h01, hq0])
    (by rw [MulAut.one_apply, ← hh, ← h11, hq1, Units.val_one])
  exact Subtype.ext (Prod.ext (MulEquiv.ext fun y => by
    show q.1.1 y = y
    rw [hh, hw]; group) hq2)

end
end AbsoluteGrothendieck.GenusZeroProLGluing

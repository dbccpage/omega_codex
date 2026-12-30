import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FiniteStabilizer.OrderInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

section
variable {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] [Algebra (RatFunc k) E]
  [FiniteDimensional (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E] [IsScalarTower k F E]

def stabilisesPlace (W : Place k E) (σ : E ≃ₐ[F] E) : Prop := ∀ z : E, z ∈ W.1 ↔ σ z ∈ W.1

theorem algEquiv_apply_algebraMap_const₂ (σ : E ≃ₐ[F] E) (c : k) : σ (algebraMap k E c) = algebraMap k E c := by
  rw [IsScalarTower.algebraMap_apply k F E, σ.commutes]

theorem D_ord {W : Place k E} {σ : E ≃ₐ[F] E} (hσ : stabilisesPlace W σ) (z : E) : ord W (σ z) = ord W z :=
  ord_iso (W := W) (W' := W) σ.toRingEquiv hσ z

theorem D_G {W : Place k E} {σ : E ≃ₐ[F] E} (hσ : stabilisesPlace W σ) {n : ℤ} {z : E} (h : vanishesToOrder₂ W n z) :
    vanishesToOrder₂ W n (σ z) := by
  rcases h with h | h
  · left; rw [h, map_zero]
  · right; rw [D_ord hσ]; exact h

theorem hasValueAt_map_of_stabilisesPlace {W : Place k E} {σ : E ≃ₐ[F] E} (hσ : stabilisesPlace W σ) {z : E} {c : k} (h : hasValueAt₄ W z c) :
    hasValueAt₄ W (σ z) c := by
  unfold hasValueAt₄ at h ⊢
  rw [← algEquiv_apply_algebraMap_const₂ σ c, ← map_sub]
  exact D_G hσ h

theorem stabilisesPlace_mul {W : Place k E} {σ τ : E ≃ₐ[F] E} (hσ : stabilisesPlace W σ) (hτ : stabilisesPlace W τ) : stabilisesPlace W (σ * τ) := fun z => by
  rw [AlgEquiv.mul_apply]; exact (hτ z).trans (hσ (τ z))

theorem stabilisesPlace_inv {W : Place k E} {σ : E ≃ₐ[F] E} (hσ : stabilisesPlace W σ) : stabilisesPlace W σ⁻¹ := fun z => by
  have := hσ (σ⁻¹ z)
  rw [AlgEquiv.aut_inv] at this ⊢
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem stabilisesPlace_one (W : Place k E) : stabilisesPlace W (1 : E ≃ₐ[F] E) := fun z => by rw [AlgEquiv.one_apply]

theorem exists_hasValueAt_uniformizer_ratio {W : Place k E} {σ : E ≃ₐ[F] E} (hσ : stabilisesPlace W σ) {s : E} (hs : IsUnif W s) :
    ∃ c : k, c ≠ 0 ∧ hasValueAt₄ W (σ s / s) c := by
  have hs0 : s ≠ 0 := hs.1
  have hσs0 : σ s ≠ 0 := (_root_.map_ne_zero σ).mpr hs0
  have ho : ord W (σ s / s) = 0 := by rw [ord_div W hσs0 hs0, D_ord hσ, sub_self]
  obtain ⟨c, hc⟩ := exists_hasValueAt W (by rw [mem_iff_ord, ho])
  exact ⟨c, value_ne_zero_of_ord_eq_zero hc (div_ne_zero hσs0 hs0) ho, hc⟩

theorem hasValueAt_ratio_mul {W : Place k E} {σ τ : E ≃ₐ[F] E} (hσ : stabilisesPlace W σ) {s : E} (hs0 : s ≠ 0) {c d : k}
    (hc : hasValueAt₄ W (σ s / s) c) (hd : hasValueAt₄ W (τ s / s) d) : hasValueAt₄ W ((σ * τ) s / s) (d * c) := by
  have hσs0 : σ s ≠ 0 := (_root_.map_ne_zero σ).mpr hs0
  have e : (σ * τ) s / s = σ (τ s / s) * (σ s / s) := by
    rw [AlgEquiv.mul_apply, map_div₀, div_mul_div_comm, mul_comm (σ s) s, mul_div_mul_right _ _ hσs0]
  rw [e]
  exact hasValueAt_mul₂ (hasValueAt_map_of_stabilisesPlace hσ hd) hc

theorem exists_hasValueAt_ratio_pow_eq_one {W : Place k E} {V : Place k F} (h : W.1.comap (algebraMap F E) = V.1) {t : F}
    (ht : IsUnif V t) {s : E} (hs : IsUnif W s) (σ : E ≃ₐ[F] E) (hσ : stabilisesPlace W σ) :
    ∃ c : k, c ^ (ord W (algebraMap F E t)).toNat = 1 ∧ hasValueAt₄ W (σ s / s) c := by
  have hs1 : ord W s = 1 := ord_unif W hs
  have hs0 : s ≠ 0 := hs.1
  obtain ⟨c, -, hc⟩ := exists_hasValueAt_uniformizer_ratio hσ hs
  refine ⟨c, ?_, hc⟩
  have he := one_le_ord_algebraMap_uniformizer h ht
  set m := (ord W (algebraMap F E t)).toNat with hmdef
  have hm : (m : ℤ) = ord W (algebraMap F E t) := Int.toNat_of_nonneg (by omega)
  have hT0 : algebraMap F E t ≠ 0 := (_root_.map_ne_zero _).mpr ht.1
  have hsm : s ^ m ≠ 0 := pow_ne_zero _ hs0
  set v := algebraMap F E t / s ^ m with hv
  have hov : ord W v = 0 := by rw [hv, ord_div W hT0 hsm, ord_pow, hs1, hm]; ring
  have hv0 : v ≠ 0 := div_ne_zero hT0 hsm
  obtain ⟨b, hb⟩ := exists_hasValueAt W (by rw [mem_iff_ord, hov])
  have hb0 := value_ne_zero_of_ord_eq_zero hb hv0 hov
  have hσT : σ (algebraMap F E t) = algebraMap F E t := σ.commutes t
  have hσs0 : σ s ≠ 0 := (_root_.map_ne_zero σ).mpr hs0
  have heq : σ v * (σ s / s) ^ m = v := by
    rw [hv, map_div₀, hσT, map_pow, div_pow]
    field_simp
  have h1 := hasValueAt_mul₂ (hasValueAt_map_of_stabilisesPlace hσ hb) (hasValueAt_pow₂ hc m)
  rw [heq] at h1
  have h2 := hasValueAt_unique h1 hb
  have h3 : b * c ^ m = b * 1 := by rw [mul_one]; exact h2
  exact mul_left_cancel₀ hb0 h3

theorem eq_one_of_hasValueAt_ratio_one {W : Place k E} {s : E} (hs : IsUnif W s) (σ : E ≃ₐ[F] E) (hσ : stabilisesPlace W σ)
    (h1 : hasValueAt₄ W (σ s / s) 1) : σ = 1 := by
  classical
  have hs0 : s ≠ 0 := hs.1
  have hs1 : ord W s = 1 := ord_unif W hs
  set m := orderOf σ with hmdef
  have hm : 0 < m := orderOf_pos σ
  have hpow : ∀ i : ℕ, hasValueAt₄ W ((σ ^ i) s / s) 1 := by
    intro i
    induction i with
    | zero => rw [pow_zero, AlgEquiv.one_apply, div_self hs0]; exact hasValueAt_one W
    | succ i ih =>
      rw [pow_succ']
      have := hasValueAt_ratio_mul hσ hs0 h1 ih
      rwa [one_mul] at this
  have hu : hasValueAt₄ W (∑ i ∈ Finset.range m, (σ ^ i) s / s) (∑ i ∈ Finset.range m, (1 : k)) :=
    hasValueAt_sum _ _ _ (fun i _ => hpow i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hu
  have hm0 : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  obtain ⟨hu0, hou⟩ := ord_eq_zero_of_hasValueAt_ne_zero hu hm0
  set s' := ∑ i ∈ Finset.range m, (σ ^ i) s with hs'
  have hs'eq : s' = s * ∑ i ∈ Finset.range m, (σ ^ i) s / s := by
    rw [hs', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_div_cancel₀ _ hs0]
  have hs'0 : s' ≠ 0 := by rw [hs'eq]; exact mul_ne_zero hs0 hu0
  have hos' : ord W s' = 1 := by rw [hs'eq, ord_mul W hs0 hu0, hs1, hou]; ring
  have hfix : σ s' = s' := by
    rw [hs', map_sum]
    have e0 : ∀ i ∈ Finset.range m, σ ((σ ^ i) s) = (σ ^ (i + 1)) s := fun i _ => by
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [Finset.sum_congr rfl e0]
    have e1 := Finset.sum_range_succ' (fun i => (σ ^ i) s) m
    have e2 := Finset.sum_range_succ (fun i => (σ ^ i) s) m
    have hfm : (σ ^ m) s = s := by rw [hmdef, pow_orderOf_eq_one, AlgEquiv.one_apply]
    have hf0 : (σ ^ 0) s = s := by rw [pow_zero, AlgEquiv.one_apply]
    rw [hfm] at e2
    rw [hf0] at e1
    linear_combination e2 - e1
  have happrox : ∀ N : ℕ, ∀ z ∈ W.1, ∃ p : E, σ p = p ∧ vanishesToOrder₂ W N (z - p) := by
    intro N
    induction N with
    | zero =>
      intro z hz
      refine ⟨0, map_zero σ, ?_⟩
      rw [sub_zero, Nat.cast_zero, G_zero_iff]
      exact hz
    | succ N ih =>
      intro z hz
      obtain ⟨p, hp, hzp⟩ := ih z hz
      have hsN : s' ^ N ≠ 0 := pow_ne_zero _ hs'0
      obtain ⟨c, hc⟩ := ord_value W hsN (by rw [ord_pow, hos', mul_one]) hzp
      refine ⟨p + c • s' ^ N, ?_, ?_⟩
      · rw [map_add, hp, Algebra.smul_def, map_mul, algEquiv_apply_algebraMap_const₂, map_pow, hfix]
      · have e3 : z - (p + c • s' ^ N) = z - p - c • s' ^ N := by ring
        unfold vanishesToOrder₂
        rw [e3, Nat.cast_succ]
        exact hc
  have hfixW : ∀ z ∈ W.1, σ z = z := by
    intro z hz
    by_contra hne
    have hne' : σ z - z ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨p, hp, hzp⟩ := happrox ((ord W (σ z - z)).toNat + 1) z hz
    have h2 : σ z - z = σ (z - p) - (z - p) := by rw [map_sub, hp]; ring
    have h3 := vanishesToOrder_sub (D_G hσ hzp) hzp
    rw [← h2] at h3
    have h4 := Int.self_le_toNat (ord W (σ z - z))
    rcases h3 with h3 | h3
    · exact hne' h3
    · push_cast at h3
      omega
  ext z
  rw [AlgEquiv.one_apply]
  by_cases hz : z ∈ W.1
  · exact hfixW z hz
  · have hz' : z⁻¹ ∈ W.1 := (W.1.mem_or_inv_mem z).resolve_left hz
    have h5 := hfixW _ hz'
    rw [map_inv₀] at h5
    exact inv_injective h5
end

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

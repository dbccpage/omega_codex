import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.IntegralDerivations
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Different₂
open HE HR LocalFrobenius ComapCoprimePartFixed FieldOfCover IntegralDerivations
def DK (p : ℕ) (K : Type) [Field K] : Prop := ∀ (H : Subgroup (GK K)) (s : ClosureValuationSubring K), IsOpenGaloisSubgroup₂ H → s ≠ ⊤ → (∃ t, IsUniformizerFixedBy H s t) ∧ ∀ H' ≤ H, ∀ e, IsOpenGaloisSubgroup₂ H' → ee H' s = e * ee H s → ∃ k : ℕ,
  (∀ φ n n', ProductFormulaTraceTheory.IsSeparableFixedBy H φ → IsOrderOfDifferential H φ s n → (IsOrderOfDifferential H' φ s n' ↔ n' = e * n + k)) ∧ (H.carrier ∩ WildInertiaOver p {below s} ⊆ H' → k + 1 = e) ∧ ∀ t t', IsUniformizerFixedBy H s t → IsUniformizerFixedBy H' s t' → s.valuation t = s.valuation t' ^ e
variable {K : Type} [Field K] {p : ℕ} {H U : Subgroup (GK K)} {s : ClosureValuationSubring K} {t : Cl K}
theorem isOrderOfDifferential_act_of_normalizes {g : GK K} (hn : ∀ u ∈ U, g⁻¹ * u * g ∈ U) (hn' : ∀ u ∈ U, g⁻¹⁻¹ * u * g⁻¹ ∈ U) {n : ℤ} (ht : g t = t) (h : IsOrderOfDifferential U t s n) :
    IsOrderOfDifferential U t (act g s) n := fun τ δ hτ hd h1 => by
  have fb : ∀ x, ProductFormulaTraceTheory.IsSeparableFixedBy ⊥ x → ProductFormulaTraceTheory.IsSeparableFixedBy ⊥ (g x) := fun x hx => fixedBy_apply_of_normalizes (by simp) hx
  have := h (g⁻¹ τ) (((g⁻¹ : GK K) : Cl K →+ Cl K).comp (δ.comp (g : Cl K →+ Cl K))) (isUniformizerFixedBy_of_act hn hn' hτ)
    (fun x y hx hy => by simp [hd _ _ (fb x hx) (fb y hy)]) (by simp [h1])
  rw [act_valuation_eq_zpow_iff]
  simpa [ht] using this
variable (L : GaloisDiscreteIntegralDerivations K)
include L
theorem dd0 (hH : IsOpenGaloisSubgroup₂ H) (hs : s ≠ ⊤) (ht : IsUniformizerFixedBy H s t) : IsOrderOfDifferential H t s 0 := fun τ δ hτ hd h1 => by
  obtain ⟨h0, -, hi⟩ := (L H hH).2 s hs τ hτ
  have τ0 : τ ≠ 0 := by simpa using h0.ne'
  have hu : ProductFormulaTraceTheory.IsSeparableFixedBy H (t / τ) := (fx _).2 (div_mem ((fx _).1 ht.1) ((fx _).1 hτ.1))
  have v : s.valuation (t / τ) = 1 := by rw [map_div₀, valuation_eq_of_uf ht hτ, div_self h0.ne']
  have := hd _ _ (fixedBy_of_le bot_le hu) (fixedBy_of_le bot_le hτ.1)
  rw [div_mul_cancel₀ _ τ0, h1, mul_one] at this
  rw [this, zpow_zero, Valuation.map_add_eq_of_lt_left, v]
  rw [v, map_mul]
  exact (mul_le_of_le_one_right' ((s.valuation_le_one_iff _).2 (hi δ hd h1 _ hu ((s.valuation_le_one_iff _).1 v.le)))).trans_lt hτ.2.1
variable (D : DK p K)
include D
theorem not_dvd_ramificationIndex_of_wildInertia_subset [CharP (Cl K) p] (hH : IsOpenGaloisSubgroup₂ H) (hU : IsOpenGaloisSubgroup₂ U) (hl : U ≤ H) (hs : s ≠ ⊤) (hw : H.carrier ∩ WildInertiaOver p {below s} ⊆ U) {e : ℕ}
    (he : ee U s = e * ee H s) : ¬ p ∣ e := fun hp => by
  obtain ⟨⟨t, ht⟩, h⟩ := D H s hH hs
  obtain ⟨k, h1, h2, h3⟩ := h U hl e hU he
  obtain rfl := h2 hw
  have h4 := fun n => h1 t 0 n ht.1 (dd0 L hH hs ht)
  have := (h4 (k + 1)).1 fun τ δ hτ hd d1 => False.elim (by
    obtain ⟨h0, -, hi⟩ := (L U hU).2 s hs τ hτ
    have τ0 : τ ≠ 0 := by simpa using h0.ne'
    have hτ' : ∀ n : ℕ, ProductFormulaTraceTheory.IsSeparableFixedBy U (τ ^ n) := fun n => (fx _).2 (pow_mem ((fx _).1 hτ.1) n)
    have hw : ∀ n : ℕ, δ (τ ^ (n + 1)) = (n + 1 : ℕ) * τ ^ n := fun n => by
      induction n with
      | zero => simpa using d1
      | succ n ih => rw [pow_succ, hd _ _ (fixedBy_of_le bot_le (hτ' _)) (fixedBy_of_le bot_le hτ.1), ih, d1]; push_cast; ring
    have hu : ProductFormulaTraceTheory.IsSeparableFixedBy U (t / τ ^ (k + 1)) := (fx _).2 (div_mem ((fx _).1 (fixedBy_of_le hl ht.1)) ((fx _).1 (hτ' _)))
    have v : s.valuation (t / τ ^ (k + 1)) = 1 := by rw [map_div₀, h3 t τ ht hτ, map_pow, div_self (pow_pos h0 _).ne']
    have := hd _ _ (fixedBy_of_le bot_le hu) (fixedBy_of_le bot_le (hτ' (k + 1)))
    rw [div_mul_cancel₀ _ (pow_ne_zero _ τ0), hw, (CharP.cast_eq_zero_iff _ p _).2 hp, zero_mul, mul_zero, zero_add] at this
    have e := (h4 k).2 (by simp) τ δ hτ hd d1
    rw [this, map_mul, map_pow, zpow_natCast] at e
    exact ((mul_le_of_le_one_right' ((s.valuation_le_one_iff _).2 (hi δ hd d1 _ hu ((s.valuation_le_one_iff _).1 v.le)))).trans_lt
      (pow_lt_pow_right_of_lt_one₀ h0 hτ.2.1 (Nat.lt_succ_self k))).ne e)
  omega
theorem bd1 (E : LocalFrobeniusFacts p K) (N : OpenNormalSubgroup (GK K)) (V : ValuationSubring K) : ∃ b : ℕ, ∀ (H : Subgroup (GK K)) (s : ClosureValuationSubring K) t (k : ℤ),
    IsOpenGaloisSubgroup₂ H → s ≠ ⊤ → below s = V → WildInertiaOver p {V} ∩ N ⊆ H → IsUniformizerFixedBy ⊤ s t → IsOrderOfDifferential H t s k → k ≤ b * ee H s := by
  by_cases h : ∃ s : ClosureValuationSubring K, s ≠ ⊤ ∧ below s = V
  swap
  · exact ⟨0, fun _ s _ _ _ a b => absurd ⟨s, a, b⟩ h⟩
  obtain ⟨s0, hs0, rfl⟩ := h
  have hN : IsOpenGaloisSubgroup₂ N.toSubgroup := N.isOpen
  obtain ⟨k0, h0, -⟩ := (D ⊤ s0 isOpen_univ hs0).2 N.toSubgroup le_top _ hN ee_eq_ee_mul_ee_top
  refine ⟨k0 + 1, fun H s t k hH hs hb hw ht hk => ?_⟩
  obtain ⟨g, rfl⟩ := InfinitelyManyPlacesLemmas.conj _ _ hb.symm
  have d0 : IsOrderOfDifferential N.toSubgroup t (act g s0) k0 := isOrderOfDifferential_act_of_normalizes (fun u hu => N.isNormal'.conj_mem' u hu g) (fun u hu => N.isNormal'.conj_mem' u hu g⁻¹)
    (ht.1.2 g trivial) ((h0 t 0 _ ht.1 (dd0 L isOpen_univ hs0 (uf_of_uf_act (H := ⊤) trivial ht))).2 (by simp))
  have hH' : IsOpenGaloisSubgroup₂ (H ⊓ N.toSubgroup) := hH.inter hN
  have m1 := ramificationIdx_eq_relIndex_mul (s := act g s0) (inf_le_right : H ⊓ N.toSubgroup ≤ _)
  have m2 := ramificationIdx_eq_relIndex_mul (s := act g s0) (inf_le_left : H ⊓ N.toSubgroup ≤ _)
  obtain ⟨k1, h1, h1', -⟩ := (D _ _ hN hs).2 _ inf_le_right _ hH' m1
  obtain ⟨k2, h2, -⟩ := (D _ _ hH hs).2 _ inf_le_left _ hH' m2
  have e := (h2 t k _ (fixedBy_of_le le_top ht.1) hk).1 ((h1 t k0 _ (fixedBy_of_le le_top ht.1) d0).2 rfl)
  have e1 := h1' fun x hx => ⟨hw ⟨hb ▸ hx.2, hx.1⟩, hx.1⟩
  have n1 := Nat.pos_of_ne_zero (E _ hN _ hs).2.2.1
  have n2 : 0 < _ := Nat.pos_of_ne_zero (left_ne_zero_of_mul (m2 ▸ (E _ hH' _ hs).2.2.1))
  rw [m1, ← e1] at m2
  rw [← e1] at e
  generalize Subgroup.relIndex _ (H ⊓ _) = e2 at *
  have q : k1 + 1 ≤ e2 * ee H (act g s0) := m2 ▸ Nat.le_mul_of_pos_right _ n1
  refine le_of_mul_le_mul_left (a := (e2 : ℤ)) ?_ (by exact_mod_cast n2)
  have q' : ((k1 : ℤ) + 1) * (k0 + 1) ≤ e2 * ee H (act g s0) * (k0 + 1) := by exact_mod_cast Nat.mul_le_mul_right (k0 + 1) q
  push_cast at e ⊢
  nlinarith
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Different₂

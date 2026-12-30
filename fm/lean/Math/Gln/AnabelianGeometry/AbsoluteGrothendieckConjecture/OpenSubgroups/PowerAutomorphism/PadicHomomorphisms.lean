import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.FreeSystemExtension

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Topology Multiplicative
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def padicPowSubgroup (k : ℕ) : Subgroup (Multiplicative ℤ_[p]) where
  carrier := {z | ‖toAdd z‖ ≤ (p : ℝ) ^ (-(k : ℤ))}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, toAdd_mul] at *
    exact (PadicInt.nonarchimedean _ _).trans (max_le ha hb)
  one_mem' := by
    simp only [Set.mem_setOf_eq, toAdd_one, norm_zero]
    positivity
  inv_mem' := fun {a} ha => by simpa [toAdd_inv] using ha

instance instNormalPadicPowSubgroup (k : ℕ) : (padicPowSubgroup p k).Normal := Subgroup.normal_of_comm _

theorem mem_padicPowSubgroup (k : ℕ) (z : Multiplicative ℤ_[p]) :
    z ∈ padicPowSubgroup p k ↔ ‖toAdd z‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := Iff.rfl

theorem isOpen_padicPowSubgroup (k : ℕ) : IsOpen (padicPowSubgroup p k : Set (Multiplicative ℤ_[p])) := by
  have : (padicPowSubgroup p k : Set (Multiplicative ℤ_[p])) =
      toAdd ⁻¹' Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(k : ℤ))) := by
    ext z; simp [padicPowSubgroup]
  rw [this]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact (IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp _).ne').preimage continuous_toAdd

def multiplicativeToZModPow (k : ℕ) : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ k)) where
  toFun z := ofAdd (PadicInt.toZModPow k (toAdd z))
  map_one' := by simp
  map_mul' := fun a b => by simp [ofAdd_add]

theorem ker_multiplicativeToZModPow (k : ℕ) : (multiplicativeToZModPow p k).ker = padicPowSubgroup p k := by
  ext z
  rw [MonoidHom.mem_ker, mem_padicPowSubgroup]
  change ofAdd (PadicInt.toZModPow k (toAdd z)) = 1 ↔ _
  rw [ofAdd_eq_one, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]

theorem multiplicativeToZModPow_surjective (k : ℕ) : Function.Surjective (multiplicativeToZModPow p k) := by
  intro c
  obtain ⟨z, hz⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow k) (toAdd c)
  refine ⟨ofAdd z, ?_⟩
  change ofAdd (PadicInt.toZModPow k (toAdd (ofAdd z))) = c
  rw [toAdd_ofAdd, hz, ofAdd_toAdd]

theorem K_quot (k : ℕ) :
    Finite (Multiplicative ℤ_[p] ⧸ padicPowSubgroup p k) ∧ IsPGroup p (Multiplicative ℤ_[p] ⧸ padicPowSubgroup p k) := by
  let e := (QuotientGroup.quotientMulEquivOfEq (ker_multiplicativeToZModPow p k).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (multiplicativeToZModPow_surjective p k))
  have hc : Nat.card (Multiplicative ℤ_[p] ⧸ padicPowSubgroup p k) = p ^ k := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr (Multiplicative.toAdd), Nat.card_zmod]
  refine ⟨Nat.finite_of_card_ne_zero ?_, IsPGroup.of_card hc⟩
  rw [hc]
  exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem padicPowSubgroup_antitone (i j : ℕ) (h : i ≤ j) : padicPowSubgroup p j ≤ padicPowSubgroup p i := by
  intro z hz
  rw [mem_padicPowSubgroup] at *
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact hz.trans (zpow_le_zpow_right₀ hp (neg_le_neg (by exact_mod_cast h)))

theorem exists_prime_zpow_neg_lt (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, (p : ℝ) ^ (-(k : ℤ)) < ε := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  refine ⟨k, ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hk

theorem eq_one_of_forall_mem_padicPowSubgroup (w : Multiplicative ℤ_[p]) (hw : ∀ k, w ∈ padicPowSubgroup p k) : w = 1 := by
  by_contra hne
  have h0 : toAdd w ≠ 0 := fun h => hne (toAdd_eq_zero.1 h)
  obtain ⟨k, hk⟩ := exists_prime_zpow_neg_lt p _ (norm_pos_iff.2 h0)
  have := hw k
  rw [mem_padicPowSubgroup] at this
  linarith

theorem K_basis (U : Set (Multiplicative ℤ_[p])) (hU : U ∈ 𝓝 (1 : Multiplicative ℤ_[p])) :
    ∃ k, (padicPowSubgroup p k : Set (Multiplicative ℤ_[p])) ⊆ U := by
  have h0 : ofAdd ⁻¹' U ∈ 𝓝 (0 : ℤ_[p]) :=
    continuous_ofAdd.continuousAt.preimage_mem_nhds (by rw [ofAdd_zero]; exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
  obtain ⟨k, hk⟩ := exists_prime_zpow_neg_lt p ε hε
  refine ⟨k, fun z hz => ?_⟩
  have : toAdd z ∈ Metric.ball (0 : ℤ_[p]) ε := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hz hk
  have := hball this
  simpa using this

theorem exists_continuous_padic_hom_of_freeSystem {F : Type} [Group F] [TopologicalSpace F] {h : ℕ}
    (x : Fin h → (⊤ : Subgroup F)) (hx : FreeSys p ⊤ h x) (v : Fin h → ℤ_[p]) :
    ∃ l : F →* Multiplicative ℤ_[p], Continuous l ∧ ∀ k, l (x k) = ofAdd (v k) := by
  have : ∀ k, Finite (Multiplicative ℤ_[p] ⧸ padicPowSubgroup p k) := fun k => (K_quot p k).1
  exact exists_continuous_hom_of_freeSystem p x hx (padicPowSubgroup p) (fun k => (K_quot p k).2) (isOpen_padicPowSubgroup p)
    (fun i j => ⟨max i j, le_inf (padicPowSubgroup_antitone p _ _ (le_max_left _ _))
      (padicPowSubgroup_antitone p _ _ (le_max_right _ _))⟩)
    (eq_one_of_forall_mem_padicPowSubgroup p) (K_basis p) (fun k => ofAdd (v k))

theorem continuous_padic_hom_ext_of_freeSystem {F : Type} [Group F] [TopologicalSpace F] {h : ℕ}
    (x : Fin h → (⊤ : Subgroup F)) (hx : FreeSys p ⊤ h x) (l₁ l₂ : F →* Multiplicative ℤ_[p])
    (h₁ : Continuous l₁) (h₂ : Continuous l₂) (he : ∀ k, l₁ (x k) = l₂ (x k)) : l₁ = l₂ := by
  have : ∀ k, Finite (Multiplicative ℤ_[p] ⧸ padicPowSubgroup p k) := fun k => (K_quot p k).1
  exact continuous_hom_ext_of_freeSystem p x hx (padicPowSubgroup p) (fun k => (K_quot p k).2) (isOpen_padicPowSubgroup p) (eq_one_of_forall_mem_padicPowSubgroup p)
    l₁ l₂ h₁ h₂ he

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism

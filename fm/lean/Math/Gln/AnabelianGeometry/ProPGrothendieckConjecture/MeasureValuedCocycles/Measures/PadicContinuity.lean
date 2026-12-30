import Mathlib

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
variable {p : ℕ} [Fact p.Prime]

theorem continuous_hom_ext_of_topological_generators {P Q : Type*} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [T2Space Q] {S : Set P}
    (hS : Dense (Subgroup.closure S : Set P)) (f g : P →* Q) (hf : Continuous f) (hg : Continuous g) (h : ∀ a ∈ S, f a = g a) : f = g := by
  have : (f : P → Q) = g := Continuous.ext_on hS hf hg fun a ha => MonoidHom.eqOn_closure (fun a ha => h a ha) ha
  exact DFunLike.coe_injective this

theorem continuous_hom_padicInt_ext_one {Q : Type*} [Monoid Q] [TopologicalSpace Q] [T2Space Q] (f g : Multiplicative ℤ_[p] →* Q)
    (hf : Continuous f) (hg : Continuous g) (h : f (ofAdd 1) = g (ofAdd 1)) : f = g := by
  have : (fun t : ℤ_[p] => f (ofAdd t)) = fun t => g (ofAdd t) := by
    refine (PadicInt.denseRange_natCast (p := p)).equalizer (hf.comp continuous_ofAdd) (hg.comp continuous_ofAdd) ?_
    funext n
    have : ofAdd (n : ℤ_[p]) = ofAdd (1 : ℤ_[p]) ^ n := by rw [← ofAdd_nsmul]; simp
    simp [this, h]
  ext t
  exact congrFun this (toAdd t)

theorem map_apply_ofAdd_eq_conj_of_one {P Q : Type*} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (c : Multiplicative ℤ_[p] →ₜ* P) (c' : Multiplicative ℤ_[p] →ₜ* Q) (α : P →* Q) (hα : Continuous α) (u : ℤ_[p]) (q : Q)
    (h : α (c (ofAdd 1)) = q * c' (ofAdd u) * q⁻¹) (t : ℤ_[p]) : α (c (ofAdd t)) = q * c' (ofAdd (u * t)) * q⁻¹ := by
  let g : Multiplicative ℤ_[p] →* Q :=
    { toFun := fun t => q * c' (ofAdd (u * toAdd t)) * q⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [mul_add, ofAdd_add, mul_assoc] }
  have hg : Continuous g := by
    change Continuous fun t : Multiplicative ℤ_[p] => q * c' (ofAdd (u * toAdd t)) * q⁻¹
    fun_prop
  have := continuous_hom_padicInt_ext_one (α.comp c.toMonoidHom) g (hα.comp c.continuous_toFun) hg (by simpa [g] using h)
  exact DFunLike.congr_fun this (ofAdd t)

theorem toZModPow_eq_iff_norm_sub_le₃ (n : ℕ) (a b : ℤ_[p]) : PadicInt.toZModPow n a = PadicInt.toZModPow n b ↔ ‖a - b‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]

theorem isLocallyConstant_toZModPow₉ (n : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.ball_mem_nhds a hp] with b hb
  rw [toZModPow_eq_iff_norm_sub_le₃]
  exact (mem_ball_iff_norm.1 hb).le

theorem exists_level_of_isLocallyConstant {ι R : Type*} [Fintype ι] (φ : (ι → ℤ_[p]) → R) (hφ : IsLocallyConstant φ) :
    ∃ N : ℕ, ∀ t t' : ι → ℤ_[p], (∀ i, PadicInt.toZModPow N (t i) = PadicInt.toZModPow N (t' i)) → φ t = φ t' := by
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric (s := Set.univ) (c := fun t : ι → ℤ_[p] => φ ⁻¹' {φ t}) isCompact_univ
    (fun t => hφ _) (fun t _ => Set.mem_iUnion.2 ⟨t, rfl⟩)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hp)
  refine ⟨N, fun t t' h => ?_⟩
  obtain ⟨i, hi⟩ := H t trivial
  have h1 := hi (Metric.mem_ball_self hδ)
  have h2 : t' ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro j
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((toZModPow_eq_iff_norm_sub_le₃ N _ _).1 (h j).symm) ?_
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  exact h1.trans (hi h2).symm

theorem exists_padicInt_of_compatible_residues₂ (a : ∀ k, ZMod (p ^ k)) (h : ∀ k k' (hk : k ≤ k'), ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) (a k') = a k) :
    ∃ x : ℤ_[p], ∀ k, PadicInt.toZModPow k x = a k := by
  have := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun k => PadicInt.toZModPow (p := p) k ⁻¹' {a k})
    (fun k x hx => by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      rw [← h k (k + 1) k.le_succ, ← hx, ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ k.le_succ])
    (fun k => by
      obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) k) (a k)
      exact ⟨x, hx⟩)
    ((isLocallyConstant_toZModPow₉ 0).isClosed_fiber _).isCompact (fun k => (isLocallyConstant_toZModPow₉ k).isClosed_fiber _)
  obtain ⟨x, hx⟩ := this
  exact ⟨x, fun k => Set.mem_iInter.1 hx k⟩

theorem continuous_of_isLocallyConstant_toZModPow₂ {X : Type*} [TopologicalSpace X] (f : X → ℤ_[p]) (h : ∀ k, IsLocallyConstant fun x => PadicInt.toZModPow k (f x)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hp)
  filter_upwards [(h N).eventually_eq x] with y hy
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((toZModPow_eq_iff_norm_sub_le₃ N _ _).1 hy) ?_
  rwa [zpow_neg, zpow_natCast, ← inv_pow]
end ProPGrothendieck.MeasureValuedCocycles

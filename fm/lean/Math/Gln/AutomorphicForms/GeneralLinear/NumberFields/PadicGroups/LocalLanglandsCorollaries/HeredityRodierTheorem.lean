import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.HereditySections

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical TensorProduct Kronecker

noncomputable section
namespace GeneralLinearForms.LocalBijection.InducedSectionsHeredity
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place)
open RodierInducedWhittaker

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {L : Place v}
section
variable (h : m + m' = n)
variable {I : Adm v n} {τ : Adm v m} {τ' : Adm v m'} (ℓ : I.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V)
def Sec (f : (Fin m' × Fin m → kv v) → τ.V ⊗[ℂ] τ'.V) (x : I.V) : Prop :=
  (∀ g, cornerRank m m' g < m' → ℓ (I.ρ g x) = 0) ∧ ∀ z, ℓ (I.ρ (swapUnit v h * ux h z) x) = f z
variable {h ℓ} {f f' : (Fin m' × Fin m → kv v) → τ.V ⊗[ℂ] τ'.V} {x x' : I.V} {y : τ.V ⊗[ℂ] τ'.V}
theorem sec_iff {φ : (Fin m' × Fin m → kv v) → ℂ} : IsSection I h ℓ (fun z => φ (RodierInducedWhittaker.flat h z)) y x ↔ Sec h ℓ (fun z => φ z • y) x := and_congr_right fun _ => by
  simp only [(flat_surjective h).forall, ux_flat_eq_uni]
  exact ⟨fun a z => a _ z (swapUnit_val h), fun a w z b => eq_shuf_of_val_eq_shuffle _ h.le b ▸ a z⟩
theorem Sec.add (a : Sec h ℓ f x) (b : Sec h ℓ f' x') : Sec h ℓ (f + f') (x + x') :=
  ⟨fun g c => by rw [map_add, map_add, a.1 g c, b.1 g c, add_zero], fun z => by rw [map_add, map_add, a.2, b.2]; rfl⟩
theorem Sec.smul (a : Sec h ℓ f x) (c : ℂ) : Sec h ℓ (c • f) (c • x) :=
  ⟨fun g b => by rw [map_smul, map_smul, a.1 g b, smul_zero], fun z => by rw [map_smul, map_smul, a.2]; rfl⟩
theorem Sec.shift (a : Sec h ℓ f x) (c) : Sec h ℓ (fun z => f (z + c)) (I.ρ (ux h c) x) :=
  ⟨fun g b => by rw [← rep_mul, a.1 _ (by rwa [cornerRank_right (parab_of_upper _ (ux_mem_upper h c))])], fun z => by rw [← rep_mul, mul_assoc, ← ux_add_eq_mul, a.2]⟩

variable (H : Ind I h τ τ' ℓ) {A B : OpenAddSubgroup (Fin m' × Fin m → kv v)}
include H
theorem Sec.levi (s : Sec h ℓ f x) (a b) : Sec h ℓ (fun z => Adm.levi τ τ' a b (f ((b⁻¹.val ⊗ₖ a.valᵀ) *ᵥ z))) (I.ρ (bd ((add_comm m' m).trans h) (b, a)) x) :=
  ⟨fun g c => by rw [← rep_mul, s.1 _ (by rwa [cornerRank_right (blocks_bd _ b a).parab])], fun z => by
    beta_reduce
    rw [← s.2, ← H.jacquet _ _ _ _ (blocks_bd h a b), ← swapUnit_bd h ((add_comm m' m).trans h), ← rep_mul, ← rep_mul, mul_assoc, ux_mul_blockDiagonal]; simp only [mul_assoc, inv_mul_cancel_left]⟩
theorem Sec.unique (a : Sec h ℓ f x) (b : Sec h ℓ f' x') (e : ∀ z, f z = f' z) : x = x' := sub_eq_zero.1 <|
  H.section_unique (φ := fun _ => 0) (y := 0) ((sec_iff (φ := fun _ => 0)).2 ⟨fun g c => by rw [map_sub, map_sub, a.1 g c, b.1 g c, sub_zero],
    fun z => by rw [map_sub, map_sub, a.2, b.2, e, sub_self, smul_zero]⟩) ⟨by simp, by simp⟩
variable [AdeleTopologyProperties K]
theorem exists_sec (hA : IsCompact (A : Set (Fin m' × Fin m → kv v))) (y) : ∃ x, Sec h ℓ (fun z => (if z ∈ A then (1 : ℂ) else 0) • y) x := by
  obtain ⟨R, p, hR⟩ := hA.isBounded.exists_pos_norm_le
  refine (H.exists_section ?_ ?_ y).imp fun _ => sec_iff.1
  · exact (LocallyConstant.charFn ℂ A.isClopen).isLocallyConstant.comp_continuous (f := RodierInducedWhittaker.flat h) (continuous_pi fun _ => continuous_apply _)
  · exact .intro (isCompact_closedBall 0 R) fun z a => ite_eq_right fun b => a (mem_closedBall_zero_iff.2 ((norm_flat h p.le).1 (hR _ b)))
theorem exists_linear (hA : IsCompact (A : Set (Fin m' × Fin m → kv v))) : ∃ s : τ.V ⊗[ℂ] τ'.V →ₗ[ℂ] I.V, ∀ y, Sec h ℓ (fun z => (if z ∈ A then (1 : ℂ) else 0) • y) (s y) := by
  choose s hs using exists_sec H hA
  exact ⟨⟨⟨s, fun y y' => (hs _).unique H ((hs y).add (hs y')) fun _ => smul_add ..⟩, fun c y => (hs _).unique H ((hs y).smul c) fun _ => smul_comm ..⟩, hs⟩

variable {Λ : Module.Dual ℂ I.V} (hΛ : I.Whittaker L Λ) (ν : Measure (Fin m' × Fin m → kv v)) [ν.IsAddHaarMeasure]
  (a : Sec h ℓ (fun z => (if z ∈ A then (1 : ℂ) else 0) • y) x) (hA : IsCompact (A : Set (Fin m' × Fin m → kv v)))
include hΛ a hA
theorem volume_le (b : Sec h ℓ (fun z => (if z ∈ B then (1 : ℂ) else 0) • y) x') (le : B ≤ A) (one : ∀ z ∈ A, L.ψ (sup 0 (ux h z)) = 1) : ν.real B * Λ x = ν.real A * Λ x' := by
  obtain ⟨S, s, t⟩ := exists_cosets hA le
  have i (C : OpenAddSubgroup (Fin m' × Fin m → kv v)) : ∫ z, (if z ∈ C then (1 : ℂ) else 0) ∂ν = ν.real C := by
    simpa [Set.indicator] using integral_indicator_const (μ := ν) (1 : ℂ) C.isOpen.measurableSet
  have j : Integrable (fun z => if z ∈ B then (1 : ℂ) else 0) ν :=
    (integrableOn_const (C := (1 : ℂ)) ((measure_mono le).trans_lt hA.measure_lt_top).ne).integrable_indicator B.isOpen.measurableSet
  have e : x = ∑ c ∈ S, I.ρ (ux h c) x' := a.unique H (f' := fun z => ∑ c ∈ S, (if z + c ∈ B then (1 : ℂ) else 0) • y) ⟨fun g c => by simp only [map_sum, (b.shift _).1 g c, Finset.sum_const_zero],
    fun z => by simp only [map_sum, (b.shift _).2]⟩ fun z => by rw [t, Finset.sum_smul]
  rw [e, map_sum, ← i A, funext t, integral_finsetSum _ fun c _ => j.comp_add_right c, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c d => by rw [hΛ _ _ (uni_of_upper (ux_mem_upper h c)), one c (s c d), one_mul, integral_add_right_eq_self (fun z => if z ∈ B then (1 : ℂ) else 0), i]
theorem volume (b : Sec h ℓ (fun z => (if z ∈ B then (1 : ℂ) else 0) • y) x') (hB : IsCompact (B : Set (Fin m' × Fin m → kv v))) (one : ∀ z ∈ B, L.ψ (sup 0 (ux h z)) = 1) :
    Λ x = if ∀ z ∈ A, L.ψ (sup 0 (ux h z)) = 1 then (ν.real A / ν.real B : ℝ) * Λ x' else 0 := by
  have pos {C : OpenAddSubgroup (Fin m' × Fin m → kv v)} (c : IsCompact (C : Set (Fin m' × Fin m → kv v))) : (ν.real C : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 ((measureReal_ne_zero_iff c.measure_lt_top.ne).2 (C.isOpen.measure_ne_zero ν ⟨0, C.zero_mem⟩))
  split_ifs with c
  · have k : IsCompact ((A ⊓ B :) : Set (Fin m' × Fin m → kv v)) := hA.inter hB
    obtain ⟨z, d⟩ := exists_sec H k y
    have e := volume_le H hΛ ν a hA d inf_le_left c
    have e' := volume_le H hΛ ν b hB d inf_le_right one
    refine mul_left_cancel₀ (pos k) ?_
    rw [mul_left_comm, e, e', ← mul_assoc, ofReal_div, div_mul_cancel₀ _ (pos hB)]
  · simp only [not_forall] at c
    obtain ⟨z, d, e⟩ := c
    have := hΛ _ x (uni_of_upper (ux_mem_upper h z))
    rw [(a.shift z).unique H a fun _ => by simp only [add_mem_cancel_right d], eq_comm] at this
    exact by_contra fun b => e ((mul_eq_right₀ b).1 this)
end
theorem tensor {τ : Adm v m} {τ' : Adm v m'} {Λ₁ Λ₂} (h₁ : τ.OneWhittaker L Λ₁) (h₂ : τ'.OneWhittaker L Λ₂) (l : Module.Dual ℂ (τ.V ⊗[ℂ] τ'.V))
    (h : ∀ a b y y', Uni a → Uni b → l (τ.ρ a y ⊗ₜ τ'.ρ b y') = L.ψ (sup 0 b + sup 0 a) * l (y ⊗ₜ y')) : ∃ c : ℂ, ∀ y y', l (y ⊗ₜ y') = c * (Λ₂ y' * Λ₁ y) := by
  choose α hα using fun y' => (h₁ (l ∘ₗ (TensorProduct.mk ℂ _ _).flip y')).1 fun a y b => by simpa [Pairs.sup_one] using h a 1 y y' b Pairs.uni_one
  choose β hβ using fun y => (h₂ (l ∘ₗ TensorProduct.mk ℂ _ _ y)).1 fun b y' a => by simpa [Pairs.sup_one] using h 1 b y y' Pairs.uni_one a
  have a (y y') : l (y ⊗ₜ y') = α y' * Λ₁ y := congr($(hα y') y)
  have b (y y') : l (y ⊗ₜ y') = β y * Λ₂ y' := congr($(hβ y) y')
  by_cases! c : ∀ y, Λ₁ y = 0
  · exact ⟨0, by simp [a, c]⟩
  obtain ⟨x, c⟩ := c
  exact ⟨β x / Λ₁ x, fun y y' => by rw [← mul_assoc, div_mul_eq_mul_div, ← b, a x, mul_div_cancel_right₀ _ c, a]⟩
theorem Sec.lattice {h : m + m' = n} {I : Adm v n} {τ : Adm v m} {τ' : Adm v m'} {ℓ y x A} (H : Ind I h τ τ' ℓ) (s : Sec h ℓ (fun z => (if z ∈ A then (1 : ℂ) else 0) • y) x) (a b) :
    Sec h ℓ (fun z => (if z ∈ lattice a b A then (1 : ℂ) else 0) • Adm.levi τ τ' a b y) (I.ρ (bd ((add_comm m' m).trans h) (b, a)) x) := by
  convert s.levi H a b using 2
  exact (map_smul ..).symm

variable {h : m + 1 + (m' + 1) = n}
variable [AdeleTopologyProperties K] {I : Adm v n} {τ : Adm v (m + 1)} {τ' : Adm v (m' + 1)} {ℓ} (H : Ind I h τ τ' ℓ) {s : τ.V ⊗[ℂ] τ'.V →ₗ[ℂ] I.V}
  (hs : ∀ y, Sec h ℓ (fun z => (if z ∈ ball L.δ.ne_zero then (1 : ℂ) else 0) • y) (s y)) {Λ : Module.Dual ℂ I.V} (hΛ : I.Whittaker L Λ)
include H hs hΛ
theorem formula (a b y) : Λ (I.ρ (bd ((add_comm _ _).trans h) (b, a)) (s y)) =
    if ∀ i i₀ : Fin (m + 1), i₀.val = 0 → ‖lastRow₄ b‖ * ‖a⁻¹.val i i₀‖ ≤ 1 then sqrtDelta b a * Λ (s (TensorProduct.map (τ.ρ a) (τ'.ρ b) y)) else 0 := by
  have := L.self.haar
  have c : IsCompact (ball (m := m + 1) (m' := m' + 1) L.δ.ne_zero : Set (Fin (m' + 1) × Fin (m + 1) → kv v)) := isCompact_closedBall ..
  rw [volume H hΛ (Measure.pi fun _ => L.μ) ((hs y).lattice H a b) (compact_lattice a b c) (hs _) c one_ball, volume_lattice,
    mul_div_cancel_right₀ _ ((measureReal_ne_zero_iff c.measure_lt_top.ne).2 ((ball _).isOpen.measure_ne_zero _ ⟨0, zero_mem _⟩))]
  refine if_congr (one_iff a b) ?_ rfl
  rw [levi_eq, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, ← mul_assoc, sqrtDelta_swap b a, ← Real.mul_self_sqrt (x := _ / _) (by positivity), ofReal_mul]
  exact congrArg (· * _) (mul_inv_cancel_right₀ (sqrtDelta_ne_zero b a) _)
theorem exists_const {Λ₁ Λ₂} (h₁ : τ.OneWhittaker L Λ₁) (h₂ : τ'.OneWhittaker L Λ₂) : ∃ c : ℂ, ∀ y y', Λ (s (y ⊗ₜ y')) = c * (Λ₂ y' * Λ₁ y) :=
  tensor h₁ h₂ (Λ ∘ₗ s) fun a b y y' i j => by
    have := formula H hs hΛ a b (y ⊗ₜ y')
    rw [hΛ _ _ ((blocks_bd _ b a).uni_iff.2 ⟨j, i⟩), sup_bd, sqrtDelta_unit (by simp [Pairs.uni_det j]) (by simp [Pairs.uni_det i]), one_mul, ite_eq_left] at this
    · exact this.symm
    refine fun k k' c => (mul_le_of_le_one_left (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun r => ?_)).trans ?_
    · rw [Pairs.lastRow_succ, j _ _ r.le_last]; split_ifs <;> simp
    · rw [Pairs.uni_inv i _ _ (by omega)]; split_ifs <;> simp
theorem eq_zero {w : ℂ} (w0 : w ≠ 0) (hw : ∀ x, τ'.ρ (blockScalarDiagonal (m' + 1) L.ϖ) x = w • x) (h0 : ∀ y y', Λ (s (y ⊗ₜ y')) = 0) : Λ = 0 := by
  have := L.self.haar
  have z : Λ ∘ₗ s = 0 := TensorProduct.ext' h0
  have := H.generate ⟨LinearMap.ker (I.matrixCoefficientLinearMap Λ), fun g x a => (I.coef_move Λ g x).trans (funext fun _ => congrFun a _)⟩ fun e y c x a => (eq_or_ne x 0).elim (· ▸ zero_mem _) fun b =>
    funext <| WhittakerEigenvectorOnLevi.zero hΛ ⟨w0, b, H.T_ball hw a c⟩ fun g d => by
    obtain ⟨b, a', rfl⟩ := exists_bd ((add_comm _ _).trans h) d
    have a : Sec h ℓ (fun z => (if z ∈ ball e.2.1 then (1 : ℂ) else 0) • y) x := sec_iff.1 (by simpa only [mem_ball, norm_flat h (norm_nonneg _)] using a)
    rw [volume H hΛ (Measure.pi fun _ => L.μ) (a.lattice H a' b) (compact_lattice a' b (isCompact_closedBall ..)) (hs _) (isCompact_closedBall ..) one_ball, show Λ (s _) = 0 from congr($z _)]
    simp
  ext x
  simpa [Adm.coef] using congrFun (show I.coef Λ x = 0 from sub_eq_top.1 this x) 1
omit hs hΛ in
theorem rodier_oneWhittaker_induced {w : ℂ} (w0 : w ≠ 0) (hw : ∀ x, τ'.ρ (blockScalarDiagonal (m' + 1) L.ϖ) x = w • x) {Λ₁ Λ₂} (h₁ : τ.OneWhittaker L Λ₁) (h₂ : τ'.OneWhittaker L Λ₂) : ∃ Λ, I.OneWhittaker L Λ := by
  by_cases! z : ∀ Λ, I.Whittaker L Λ → Λ = 0
  · exact ⟨0, fun Λ => ⟨fun a => ⟨0, by simp [z Λ a]⟩, fun ⟨_, a⟩ u x _ => by simp [a]⟩⟩
  obtain ⟨Λ, hΛ, h0⟩ := z
  obtain ⟨s, hs⟩ := exists_linear H (A := ball L.δ.ne_zero) (isCompact_closedBall ..)
  obtain ⟨c, hc⟩ := exists_const H hs hΛ h₁ h₂
  have c0 : c ≠ 0 := fun a => h0 (eq_zero H hs hΛ w0 hw (by simp [hc, a]))
  refine ⟨Λ, fun Λ' => ⟨fun a => ?_, ?_⟩⟩
  · obtain ⟨c', hc'⟩ := exists_const H hs a h₁ h₂
    exact ⟨c' / c, sub_eq_zero.1 (eq_zero H hs (fun u x b => by simp [a u x b, hΛ u x b]; ring) w0 hw fun y y' => by simp [hc, hc']; field)⟩
  · rintro ⟨a, rfl⟩ u x b
    simp [hΛ u x b, mul_left_comm]

end GeneralLinearForms.LocalBijection.InducedSectionsHeredity

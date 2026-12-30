import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open Filter Topology Matrix ProP.Family ProP.Family.Varieties ProP.Count
open Forms.Siegel.Galois (ofInt ofInt_map)

variable {g a b n l : ℕ} [Fact l.Prime] {Ω Ω' : Mat g ℂ} {A A' : Mat a ℂ} {B B' : Mat b ℂ} {S : Set ℂ}
  {σ σ' : ℂ ≃+* ℂ} {γ γ' : Mat (g + g) ℤ_[l]} {m m' : Fin (g + g) → ℤ}

theorem torsionPoint_label_eq (h : IsPeriodMatrix Ω)
    (H : ∃ c : ℂ, torsionPoint Ω (l ^ (n + 1)) m = c • torsionPoint Ω (l ^ (n + 1)) m') (i) :
    (m i : ZMod (l ^ n)) = m' i := by
  obtain rfl | odd := (Fact.out : l.Prime).eq_two_or_odd'
  · obtain ⟨k, hk⟩ := (coord_eq_smul_iff h _ _).1 H
    have e : (m i - m' i : ℝ) = 2 ^ n * k i := by
      have := hk i
      rw [← sub_div, div_eq_iff (by positivity)] at this
      push_cast at this
      linear_combination this / 8
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨k i, mod_cast e⟩).symm
  · simpa only [map_intCast] using congrArg (ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n)))
      ((torsionPoint_eq_smul_iff h odd.pow m m').1 H i)

theorem exists_torsionPoint_label_eq_tateMatrix (k : IsTateMatrix σ Ω Ω' γ) (n : ℕ) (m : Fin (g + g) → ℤ) :
    ∃ m', (∃ c : ℂ, σ ∘ torsionPoint Ω (l ^ (n + 1)) m = c • torsionPoint Ω' (l ^ (n + 1)) m') ∧
      (γ.map (PadicInt.toZModPow n) *ᵥ fun i => (m i : ZMod (l ^ n))) = fun i => (m' i : ZMod (l ^ n)) := by
  obtain ⟨m', e⟩ := exists_intCast_eq (γ.map (PadicInt.toZModPow (n + 1)) *ᵥ fun i => (m i : ZMod (l ^ (n + 1))))
  refine ⟨m', k _ m m' e, funext fun i => ?_⟩
  have := congrArg (ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n))) (congrFun e i)
  simp only [mulVec, dotProduct, map_sum, _root_.map_mul, map_intCast, map_apply] at this ⊢
  simp only [this, ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ n.le_succ]

theorem mulVec_eq_of_carries (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (hγ : IsTateMatrix σ Ω Ω' γ)
    (k : ∃ c : ℂ, σ ∘ torsionPoint Ω (l ^ (n + 1)) m = c • torsionPoint Ω' (l ^ (n + 1)) m') :
    (γ.map (PadicInt.toZModPow n) *ᵥ fun i => (m i : ZMod (l ^ n))) = fun i => (m' i : ZMod (l ^ n)) :=
  let ⟨_, k', e⟩ := exists_torsionPoint_label_eq_tateMatrix hγ n m
  e.trans (funext (torsionPoint_label_eq h' (Profinite.proportional_of_carries h k' k)))

theorem ext_of_toZModPow_mulVec {X Y : Matrix (Fin b) (Fin a) ℤ_[l]} (H : ∀ n (m : Fin a → ℤ),
    (X.map (PadicInt.toZModPow n) *ᵥ fun i => (m i : ZMod (l ^ n))) =
      Y.map (PadicInt.toZModPow n) *ᵥ fun i => (m i : ZMod (l ^ n))) : X = Y := by
  have eq (n : ℕ) : X.map (PadicInt.toZModPow n) = Y.map (PadicInt.toZModPow n) :=
    ext_iff_mulVec.2 fun x => (exists_intCast_eq x).elim fun m e => e ▸ H n m
  exact Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun n => congrFun₂ (eq n) i j

theorem isTateMatrix_unique (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (k : IsTateMatrix σ Ω Ω' γ)
    (k' : IsTateMatrix σ Ω Ω' γ') : γ = γ' := ext_of_toZModPow_mulVec fun n m =>
  let ⟨_, H, e⟩ := exists_torsionPoint_label_eq_tateMatrix k n m
  e.trans (mulVec_eq_of_carries h h' k' H).symm

section conjugate
variable (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (k : IsConjugate σ Ω Ω') (hγ : IsTateMatrix σ Ω Ω' γ)
include h h' k hγ

theorem exists_inverse : ∃ δ, IsTateMatrix σ⁻¹ Ω' Ω δ ∧ δ * γ = 1 :=
  (exists_isTateMatrix l h' h (isConjugate_inv h k)).imp fun _ hδ =>
    ⟨hδ, isTateMatrix_unique h h (inv_mul_cancel σ ▸ isTateMatrix_mul hδ hγ) (isTateMatrix_one h)⟩

theorem isUnit_of_isTateMatrix : IsUnit γ :=
  (exists_inverse h h' k hγ).elim fun δ e => .of_mul_eq_one_right δ e.2

theorem isTateMatrix_inv : IsTateMatrix σ⁻¹ Ω' Ω γ⁻¹ :=
  (exists_inverse h h' k hγ).elim fun _ e => inv_eq_left_inv e.2 ▸ e.1

theorem multiplier_of_isTateMatrix :
    γᵀ * riemannForm ℤ_[l] g * γ = (cyclotomicCharacter ℂ l σ : ℤ_[l]) • riemannForm ℤ_[l] g := by
  obtain ⟨u, hu⟩ := Profinite.exists_isMatrix h h' k
  rw [isTateMatrix_unique h h' hγ (hu.isTateMatrix l), hu.multiplier, Profinite.toPadic_cyclotomic]

end conjugate

theorem mul_hom {φ φ'} (k : IsConjugateHom σ A A' B B' φ φ') (hB : IsPeriodMatrix B) (hB' : IsPeriodMatrix B')
    {γ δ} (hγ : IsTateMatrix (l := l) σ A A' γ) (hδ : IsTateMatrix (l := l) σ B B' δ) :
    δ * φ.map (Int.cast : ℤ → ℤ_[l]) = φ'.map (Int.cast : ℤ → ℤ_[l]) * γ := by
  refine ext_of_toZModPow_mulVec (X := δ * ofInt ℤ_[l] φ) (Y := ofInt ℤ_[l] φ' * γ) fun n m => ?_
  obtain ⟨m', carries, e⟩ := exists_torsionPoint_label_eq_tateMatrix hγ n m
  rw [Matrix.map_mul, Matrix.map_mul, ofInt_map, ofInt_map, ← mulVec_mulVec, ← mulVec_mulVec, e,
    ← Profinite.cast_mulVec, ← Profinite.cast_mulVec]
  refine mulVec_eq_of_carries hB hB' hδ ?_
  have H := k.2 (fun i => 8 * m i / (l ^ (n + 1) : ℕ)) fun i => 8 * m' i / (l ^ (n + 1) : ℕ)
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast] at H
  replace H := H carries
  rwa [← Profinite.point_two_smul, ← Profinite.point_two_smul, Profinite.map_mulVec_point,
    Profinite.map_mulVec_point, mulVec_smul, mulVec_smul, Profinite.point_two_smul,
    Profinite.point_two_smul] at H

theorem tate_eq (h : IsPeriodMatrix Ω) (k : IsTateMatrix σ Ω Ω γ) : tate l Ω σ = γ := by
  have H : ∃ γ, IsTateMatrix (l := l) σ Ω Ω γ := ⟨γ, k⟩
  rw [tate, dite_eq_left H]
  exact isTateMatrix_unique h h H.choose_spec k

theorem tate_mul (h : IsPeriodMatrix Ω) (k : IsConjugate σ Ω Ω) (k' : IsConjugate σ' Ω Ω) :
    tate l Ω (σ * σ') = tate l Ω σ * tate l Ω σ' :=
  tate_eq h (isTateMatrix_mul (isTateMatrix_tate l h k) (isTateMatrix_tate l h k'))

theorem tate_mul_hom (hA : IsPeriodMatrix A) (h : IsPeriodMatrix Ω) (kA : IsConjugate σ A A)
    (k : IsConjugate σ Ω Ω) {φ} (hφ : IsHom A Ω φ) :
    tate l Ω σ * φ.map (Int.cast : ℤ → ℤ_[l]) = φ.map (Int.cast : ℤ → ℤ_[l]) * tate l A σ :=
  mul_hom (isConjugateHom_self hA h kA k hφ) h h (isTateMatrix_tate l hA kA) (isTateMatrix_tate l h k)

theorem eventually_tate (h : IsVarietyOver S Ω) (n : ℕ) : ∀ᶠ σ in fixing (algebraicOver S),
    IsConjugate σ Ω Ω ∧ (tate l Ω σ).map (PadicInt.toZModPow n) = 1 := by
  refine (eventually_isConjugate h).and ?_
  simp only [ext_iff_mulVec, one_mulVec, eventually_all]
  intro x
  obtain ⟨m, rfl⟩ := exists_intCast_eq x
  have fixes {z} (hz : IsAlgebraic (moduliField Ω) z) : ∀ᶠ σ in fixing (algebraicOver S), σ z = z :=
    mem_iInf_of_mem z (mem_iInf_of_mem (mem_algebraicOver_of_isAlgebraic h hz) fun _ => id)
  filter_upwards [eventually_isConjugate h, eventually_all.2 fun β => eventually_all.2 fun β' =>
    fixes (isAlgebraic_torsionPoint h.1 (l ^ (n + 1)) m β β')] with σ k hσ
  exact mulVec_eq_of_carries h.1 h.1 (isTateMatrix_tate l h.1 k) (proportional_of_map_ratio (coord_ne_zero h.1 _) hσ)

theorem tendsto_tate (h : IsVarietyOver S Ω) :
    Tendsto (tate l Ω) (fixing (algebraicOver S)) (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt l hε
  refine (eventually_tate (l := l) h n).mono fun σ k => lt_of_le_of_lt ?_ hn
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.sub_mem_ker_iff]
  exact congrFun₂ (k.2.trans (PadicInt.toZModPow (p := l) n).mapMatrix.map_one.symm) i j

theorem facts (l : ℕ) [Fact l.Prime] (h : IsVarietyOver S Ω) :
    (∃ U ∈ fixing (algebraicOver S), ∀ σ ∈ U, (∀ γ, IsTateMatrix σ Ω Ω γ ↔ γ = tate l Ω σ) ∧
      ∀ σ' ∈ U, tate l Ω (σ * σ') = tate l Ω σ * tate l Ω σ') ∧
    Tendsto (tate l Ω) (fixing (algebraicOver S)) (𝓝 1) ∧
    ∀ (a : ℕ) (A : Mat a ℂ) φ, IsVarietyOver S A → IsHom A Ω φ → ∀ᶠ σ in fixing (algebraicOver S),
      tate l Ω σ * φ.map (Int.cast : ℤ → ℤ_[l]) = φ.map (Int.cast : ℤ → ℤ_[l]) * tate l A σ :=
  ⟨⟨_, eventually_isConjugate h, fun _ k => ⟨fun _ => ⟨fun hγ => (tate_eq h.1 hγ).symm,
    fun hγ => hγ ▸ isTateMatrix_tate l h.1 k⟩, fun _ => tate_mul h.1 k⟩⟩, tendsto_tate h,
    fun _ _ _ hA hφ => ((eventually_isConjugate hA).and (eventually_isConjugate h)).mono fun _ k =>
      tate_mul_hom hA.1 h.1 k.1 k.2 hφ⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Tate

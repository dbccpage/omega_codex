import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.GeometricPartLimit

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ}
theorem zmod_addHom_toZModPow_mul {k k' : ℕ} (θ : ZMod (p ^ k) →+ ZMod (p ^ k')) (a : ℤ_[p]) (x) : θ (PadicInt.toZModPow k a * x) = PadicInt.toZModPow k' a * θ x := by
  have : NeZero (p ^ (k + k')) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [← PadicInt.cast_toZModPow k (k + k') (by omega), ← PadicInt.cast_toZModPow k' (k + k') (by omega), ← ZMod.natCast_val, ← ZMod.natCast_val, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
section
variable {Y : Type} [TopologicalSpace Y] {m : TestFunctionFunctional p Y} (hm : IsPadicMeasure₂ m) {a : ℤ_[p]}
include hm
theorem Mz_toZModPow_mul (a : ℤ_[p]) : IsPadicMeasure₂ fun k φ => PadicInt.toZModPow k a * m k φ := ⟨fun k φ ψ => by simp only [hm.1, mul_add], fun k k' θ φ ψ h => by simp only [hm.2 k k' θ φ ψ h, zmod_addHom_toZModPow_mul]⟩
theorem apply_eq_zero_of_forall_toZModPow_mul_eq_zero (ha : a ≠ 0) (f : Y → ℤ_[p]) (c : Continuous f) (h : ∀ k, PadicInt.toZModPow k a * m k (l2f f c k) = 0) (k) : m k (l2f f c k) = 0 := by
  obtain ⟨x, hx⟩ := l2_lift m hm f c
  rw [← hx, (mul_eq_zero.1 (padicInt_eq_zero_of_toZModPow (a * x) fun k => by rw [map_mul, hx, h])).resolve_left ha, map_zero]
omit hm in
theorem exists_continuous_lift_locallyConstant_zmod {k : ℕ} (φ : LocallyConstant Y (ZMod (p ^ k))) : ∃ f c, φ = l2f f c k := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact ⟨_, (φ.map fun r => (r.val : ℤ_[p])).continuous, LocallyConstant.ext fun t => by simp [residueOfContinuousFunction_apply]⟩
end
section
variable {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A) {a : ℤ_[p]} (ha : a ≠ 0)
include ha
theorem exists_conj_mul_cusp_inv_mem_filtration (h1 : Λ.J1) (h2 : Λ.J2) (j : ℕ) (w : P) (h : w * (A.c a)⁻¹ ∈ Λ.H (j + 2))
    (hk : ∀ k (φ : LocallyConstant (Fin (j + 2) → F) _), (∀ t, PadicInt.toZModPow k a * k2_D φ t = 0) → Λ.pr (j + 2) (w * (A.c a)⁻¹) k φ = 0) : ∃ f ∈ A.N, f * w * f⁻¹ * (A.c a)⁻¹ ∈ Λ.H (j + 3) := by
  have ho := Λ.ms _ _ h
  have D : ∀ {k} (φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k))) t, k2_D φ t = φ (Fin.snoc t 1) - φ (Fin.cons 1 t) := fun _ _ => rfl
  obtain ⟨m, m1, m2⟩ := functionalsExtendToMeasures_holds p (Fin (j + 1) → F) Unit (fun k ψ r => ∃ φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k)),
      (∀ t, ψ () t = PadicInt.toZModPow k a * k2_D φ t) ∧ r = Λ.pr (j + 2) (w * (A.c a)⁻¹) k φ)
    (by rintro k _ ⟨φ, a, rfl⟩; exact hk k φ fun t => (a t).symm)
    (by
      rintro k ψ ψ' _ _ ⟨φ, a, rfl⟩ ⟨φ', a', rfl⟩
      exact ⟨φ + φ', fun t => by simp only [Pi.add_apply, LocallyConstant.add_apply, a, a', D]; ring, (ho.1 _ _ _).symm⟩)
    (by
      rintro k k' θ ψ ψ' _ ⟨φ, a, rfl⟩ b
      exact ⟨φ.map θ, fun t => by simp [a, b, zmod_addHom_toZModPow_mul, D], (ho.2 k k' θ _ _ fun _ => rfl).symm⟩)
  let m0 : TestFunctionFunctional p (Fin (j + 1) → F) := fun k ψ => m () k (ψ - LocallyConstant.const _ (ψ 1))
  have z0 : IsPadicMeasure₂ m0 := ⟨fun k φ ψ => Eq.trans (congrArg (m () k) (by ext t; change φ t + ψ t - (φ 1 + ψ 1) = φ t - φ 1 + (ψ t - ψ 1); ring)) ((m1 ()).1 k _ _),
    fun k k' θ φ ψ h => (m1 ()).2 k k' θ _ _ fun t => by change ψ t - ψ 1 = θ (φ t - φ 1); simp [h]⟩
  have e0 : ∀ k (φ : LocallyConstant _ (ZMod (p ^ k))) (ψ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))),
      (∀ t, ψ t = φ (Fin.snoc t 1) - φ (Fin.cons 1 t)) → Λ.pr (j + 2) (w * (A.c a)⁻¹) k φ = PadicInt.toZModPow k a * m0 k ψ := fun k φ ψ b => by
    have := m2 k (fun _ => (k2_D φ).map (PadicInt.toZModPow k a * ·)) _ ⟨φ, fun _ => rfl, rfl⟩
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    have e : (Fin.snoc (1 : Fin (j + 1) → F) 1 : Fin (j + 2) → F) = Fin.cons 1 1 := by
      have e1 : (Fin.snoc (1 : Fin (j + 1) → F) 1 : Fin (j + 2) → F) = 1 := funext fun i => Fin.lastCases (by simp) (by simp) i
      rw [e1]; exact funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [← this]
    exact Mz_map_const_mul (m1 ()) _ _ _ fun t => by change _ * k2_D φ t = _ * (ψ t - ψ 1); simp [b, e, D]
  have pm := (CL_of p F j _ _ ⟨Mz_toZModPow_mul z0 a, fun k r => by rw [show m0 k _ = 0 by simpa [m0] using (m1 ()).1 k 0 0, mul_zero]⟩ e0).1 ((h1 _ _ ho).2 ⟨_, h, rfl⟩)
  obtain ⟨f, hf, e⟩ := (h1 j m0 z0).1 fun b b1 b2 k φ ψ e => by
    obtain ⟨f, c, rfl⟩ := exists_continuous_lift_locallyConstant_zmod φ
    rw [show ψ = l2f (fun t => ∑ π ∈ BlockShuffles (j + 1) b, f (t ∘ π)) (by fun_prop) k from LocallyConstant.ext fun t => by simp [e, residueOfContinuousFunction_apply]]
    exact apply_eq_zero_of_forall_toZModPow_mul_eq_zero z0 ha _ _ (fun k => pm b b1 b2 k (l2f f c k) _ fun t => by simp [residueOfContinuousFunction_apply]) k
  have fN := inv_mem (k2_N Λ _ hf)
  refine ⟨f⁻¹, fN, ?_⟩
  have h3 := (Λ.no _).conj_mem _ h f⁻¹
  have h4 : f⁻¹ * A.c a * f⁻¹⁻¹ * (A.c a)⁻¹ ∈ Λ.H (j + 2) := by
    convert inv_mem (Λ.comm _ _ (map_lastCusp_eq_one A a) _ (inv_mem hf)) using 1; group
  rw [show f⁻¹ * w * f⁻¹⁻¹ * (A.c a)⁻¹ = f⁻¹ * (w * (A.c a)⁻¹) * f⁻¹⁻¹ * (f⁻¹ * A.c a * f⁻¹⁻¹ * (A.c a)⁻¹) by group]
  refine (Λ.ker _ _ (mul_mem h3 h4)).2 fun k φ => ?_
  rw [Λ.mul _ _ _ _ h3 _ h4, filtration_pr_conj₂ Λ _ k φ φ _ _ h fun t => by rw [show A.φ f⁻¹ = 1 from fN]; simp, h2 j _ (inv_mem hf) a k φ (k2_D φ) fun _ => rfl,
    filtration_pr_inv₂ Λ _ _ _ _ hf, e, e0 k φ (k2_D φ) fun _ => rfl]
  simp
theorem pr_commutator_cusp_eq_zero (h2 : Λ.J2) (j : ℕ) (κ : P) (hκ : κ ∈ A.N) (h : κ * A.c a * κ⁻¹ * (A.c a)⁻¹ ∈ Λ.H (j + 2))
    (k) (φ : LocallyConstant (Fin (j + 2) → F) _) (hφ : ∀ t, PadicInt.toZModPow k a * k2_D φ t = 0) : Λ.pr (j + 2) (κ * A.c a * κ⁻¹ * (A.c a)⁻¹) k φ = 0 := by
  rw [← Λ.one] at hκ
  obtain ⟨b, hb⟩ := Mz_exists_total_mass (Λ.ms _ _ hκ)
  have e : κ * A.c a * κ⁻¹ * (A.c a)⁻¹ = κ * A.c (-b) * A.c a * (κ * A.c (-b))⁻¹ * (A.c a)⁻¹ := by
    rw [mul_assoc κ (A.c (-b)), ← lastCusp_add, add_comm, lastCusp_add]; group
  have h0 := mul_mem hκ (k2_c1 Λ (-b))
  have m0 : ∀ l, κ * A.c (-b) ∈ Λ.H (l + 1) → M0 (Λ.pr (l + 1) (κ * A.c (-b))) := fun l hl => by
    cases l with
    | zero => exact ⟨Λ.ms _ _ hl, fun k r => by rw [Λ.mul _ _ _ _ hκ _ (k2_c1 Λ _), hb, Λ.pt]; simp⟩
    | succ l => exact nn_mass Λ l _ hl
  rw [e] at h ⊢
  generalize κ * A.c (-b) = x at h h0 m0
  have hl : ∀ l, l ≤ j → x ∈ Λ.H (l + 1) := fun l => by
    induction l with
    | zero => exact fun _ => h0
    | succ l ih =>
      intro hj
      have h1 := ih (by omega)
      refine (Λ.ker _ _ h1).2 fun k φ => ?_
      obtain ⟨f, c, rfl⟩ := exists_continuous_lift_locallyConstant_zmod φ
      refine apply_eq_zero_of_forall_toZModPow_mul_eq_zero (m0 l h1).1 ha f c (fun k => (CL_of p F l _ (fun _ _ => 0) ⟨Mz_toZModPow_mul (m0 l h1).1 a, fun k r => by rw [(m0 l h1).2, mul_zero]⟩ fun k φ ψ hψ => ?_).2 (fun _ _ => rfl) k _) k
      rw [← h2 l x h1 a k φ ψ hψ, (Λ.ker _ _ (filtration_antitone₂ Λ (by omega) h)).1 (filtration_antitone₂ Λ (by omega) h)]
  rw [h2 j x (hl j le_rfl) a k φ (k2_D φ) fun _ => rfl, ← Mz_map_const_mul (m0 j (hl j le_rfl)).1 _ _ (.const _ 0) fun t => (hφ t).symm, (m0 j (hl j le_rfl)).2]
theorem map_eq_one_of_commutator_cusp_mem_filtration (q : P) (h : q * A.c a * q⁻¹ * (A.c a)⁻¹ ∈ Λ.H 2) : A.φ q = 1 := by
  by_contra hq
  obtain ⟨U, hU, h1, h2⟩ := exists_isClopen_of_totally_separated hq
  refine ha (padicInt_eq_zero_of_toZModPow a fun k => ?_)
  let φ : LocallyConstant (Fin 1 → F) (ZMod (p ^ k)) := (LocallyConstant.indicator (LocallyConstant.const F 1) hU).comap ⟨fun t => t 0, continuous_apply 0⟩
  have c1 := k2_c1 Λ a
  obtain ⟨ψ, e⟩ := exists_Tv_of_continuous 1 (A.φ q • · : (Fin 1 → F) → _) (by fun_prop) φ
  have := (Λ.ker 1 _ (Λ.anti 1 h)).1 h k φ
  rw [Λ.mul _ _ _ _ ((Λ.no 1).conj_mem _ c1 q) _ (inv_mem c1), filtration_pr_inv₂ Λ _ _ _ _ c1, filtration_pr_conj₂ Λ _ k φ ψ _ _ c1 e, Λ.pt, Λ.pt, e,
    show φ (A.φ q • 1) = 1 from LocallyConstant.indicator_of_mem _ hU (by simpa using h1), show φ 1 = 0 from LocallyConstant.indicator_of_notMem _ hU h2] at this
  simpa using this
end
end ProPGrothendieck.MarkedExtensions₂

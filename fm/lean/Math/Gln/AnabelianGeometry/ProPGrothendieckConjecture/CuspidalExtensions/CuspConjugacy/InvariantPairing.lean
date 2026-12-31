import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspConjugacy.LimitOfConjugates

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A)

theorem k2_N (j : ℕ) : Λ.H j ≤ A.N := Λ.zero ▸ filtration_antitone₂ Λ (Nat.zero_le j)

theorem k2_fix (h1 : Λ.J1) (c : Multiplicative ℤ_[p] →ₜ* P) (hc : Function.Injective (A.φ.comp c)) (j : ℕ) (w : P) (h : w * (c (ofAdd 1))⁻¹ ∈ Λ.H (j + 1))
    (hk : ∀ k (φ : LocallyConstant _ _), (∀ t, φ (A.φ (c (ofAdd 1)) • t) = φ t) → Λ.pr (j + 1) (w * (c (ofAdd 1))⁻¹) k φ = 0) :
    ∃ f ∈ A.N, f * w * f⁻¹ * (c (ofAdd 1))⁻¹ ∈ Λ.H (j + 2) := by
  set d := c (ofAdd 1) with hd
  obtain ⟨m, m1, m2⟩ := cuspidal_extension_lemma_two p (Fin (j + 1) → F) Unit (fun _ _ => False) (fun _ t => A.φ d • t) (fun _ => Λ.pr (j + 1) (w * d⁻¹))
    (fun _ => continuous_const_smul _) (fun _ => Λ.ms _ _ h) fun k ψ _ b => by
      simp only [Finset.univ_unique, Finset.sum_singleton] at b ⊢
      exact hk k _ fun t => sub_eq_zero.1 (b t)
  have m3 := fun k φ ψ => m2 () k φ ψ (fun _ _ h => h.elim)
  have pm : KillsShuffles m := by
    intro a a1 a2 k φ ψ hψ
    rw [show ψ = shuffleSumTestFn a φ from LocallyConstant.ext fun t => by rw [hψ, shuffleSumTestFn_apply]]
    refine counting_TL_holds p F (A.φ.comp c) j (fun k φ => m k (shuffleSumTestFn a φ)) hc ⟨fun k φ ψ => ?_, fun k k' θ φ ψ h => m1.2 k k' θ _ _ fun t => ?_⟩ (fun k φ ψ hT => ?_) k φ
    · refine Eq.trans (congrArg (m k) ?_) (m1.1 k _ _)
      ext t
      simp [shuffleSumTestFn_apply, Finset.sum_add_distrib]
    · simp only [shuffleSumTestFn_apply, map_sum, h]
    · have e := m3 k (shuffleSumTestFn a φ) (shuffleSumTestFn a ψ) fun t => by
        simp only [shuffleSumTestFn_apply, hT _, map_one, one_mul]; rfl
      rw [(h1 j _ (Λ.ms _ _ h)).2 ⟨_, h, rfl⟩ a a1 a2 k φ _ (shuffleSumTestFn_apply a φ)] at e
      exact (sub_eq_zero.1 e.symm).symm
  obtain ⟨f, hf, e⟩ := (h1 j m m1).1 pm
  refine ⟨f, k2_N Λ _ hf, ?_⟩
  have h2 := (Λ.no _).conj_mem _ (inv_mem hf) d
  rw [show f * w * f⁻¹ * d⁻¹ = f * (w * d⁻¹) * (d * f⁻¹ * d⁻¹) by group]
  refine (Λ.ker _ _ (mul_mem (mul_mem hf h) h2)).2 fun k φ => ?_
  rw [Λ.mul _ _ _ _ (mul_mem hf h) _ h2, Λ.mul _ _ _ _ hf _ h, filtration_pr_conj₂ Λ _ k φ (gsT 1 (A.φ d • ·) (continuous_const_smul _) φ) _ _ (inv_mem hf) fun _ => rfl,
    filtration_pr_inv₂ Λ _ _ _ _ hf, e, m3 k φ (gsT 1 (A.φ d • ·) (continuous_const_smul _) φ) fun t => by simp [scaledTestFunction_apply]]
  ring

theorem leadingMeasure_one_eq_zero_of_powersAgreeOnCharacters (lx : SurfaceGroupPairLemma) (hn : 0 < n) (w d : P) (h : A.φ w = A.φ d) (ea : PowersAgreeOnCharacters p A.φ.toMonoidHom w d)
    (k) (φ : LocallyConstant _ _) (hφ : ∀ t, φ (A.φ d • t) = φ t) : Λ.pr 1 (w * d⁻¹) k φ = 0 := by
  obtain ⟨U, m, ψ, u1, u2, u3⟩ := k2_orb _ φ hφ
  obtain ⟨T, -, t1, t2⟩ := lx p g n P F A Λ k ψ
  obtain ⟨l, l1, l2⟩ := t2 _ (t1 hn U.toSubgroup U.isOpen' U.isNormal' u2)
  have h0 : w * d⁻¹ ∈ Λ.H 1 := by
    rw [Λ.one]; change A.φ _ = 1; simp [h]
  have hd : d ^ m ∈ U.toSubgroup.comap A.φ.toMonoidHom := by change A.φ _ ∈ U.toSubgroup; rwa [map_pow]
  have hw : w ^ m ∈ U.toSubgroup.comap A.φ.toMonoidHom := by change A.φ _ ∈ U.toSubgroup; rwa [map_pow, h]
  obtain ⟨a, b⟩ := leadingMeasure_pow_mul_pow_inv Λ 1 w d h0 m
  have := l2 (⟨_, hw⟩ * ⟨_, hd⟩⁻¹) (k2_N Λ _ a)
  rw [map_mul, map_inv, ea _ k l m hw hd U.isOpen' U.isNormal' l1, mul_inv_cancel] at this
  have := this.trans (b k ψ)
  rw [← Mz_map_sum (Λ.ms _ _ h0)] at this
  refine Eq.trans (congrArg _ ?_) this.symm
  ext t
  rw [u3]
  refine Eq.trans ?_ (map_sum (LocallyConstant.evalAddMonoidHom (Y := ZMod (p ^ k)) t) _ _).symm
  exact Finset.sum_congr rfl fun i _ => by change _ = PadicInt.toZModPow k 1 * ψ _; rw [map_one, one_mul]

theorem k2_can {k : ℕ} (u : ℤ_[p]ˣ) {x y : ZMod (p ^ k)} (h : PadicInt.toZModPow k (u : ℤ_[p]) * x = PadicInt.toZModPow k (u : ℤ_[p]) * y) : x = y :=
  (u.isUnit.map _).mul_left_cancel h

theorem k2_tw {X : Type} [TopologicalSpace X] {m : TestFunctionFunctional p X} (hm : IsPadicMeasure₂ m) (τ : X → X) (hτ : Continuous τ) (u : ℤ_[p]ˣ) (j k : ℕ) (φ ψ : LocallyConstant X (ZMod (p ^ k)))
    (h : PadicInt.toZModPow k (u : ℤ_[p]) * m k φ = m k (gsT ((u : ℤ_[p]) ^ (j + 1)) τ hτ φ)) (hT : IsScaledPullback (u ^ j : ℤ_[p]ˣ) τ φ ψ) : m k φ = m k ψ := by
  refine k2_can u (h.trans (hm.2 k k (AddMonoidHom.mulLeft _) _ _ fun t => ?_))
  rw [scaledTestFunction_apply, hT t, pow_succ', map_mul, mul_assoc, Units.val_pow_eq_pow_val]; rfl

theorem leadingMeasure_add_two_eq_zero_of_smul_invariant (S : ProPSurfaceGroup p g n F) (c z : Multiplicative ℤ_[p] →ₜ* P) (hc : Function.Injective (A.φ.comp c)) (σ : P →* P) (u : ℤ_[p]ˣ) (a : F) (b : MulAut F)
    (hb : Continuous b) (hu : ¬ IsOfFinOrder u) (en : A.MovesKernelCusps σ u fun x => a * b x) (e1 : σ (c (ofAdd 1)) = c (ofAdd (u : ℤ_[p])))
    (e2 : b (A.φ (c (ofAdd 1))) = a⁻¹ * A.φ (c (ofAdd (u : ℤ_[p]))) * a⁻¹⁻¹) (κ : P) (hκ : κ ∈ A.N) (e3 : σ (z (ofAdd 1)) = κ * z (ofAdd (u : ℤ_[p])) * κ⁻¹)
    (j : ℕ) (h : z (ofAdd 1) * (c (ofAdd 1))⁻¹ ∈ Λ.H (j + 2)) (k) (φ : LocallyConstant _ _) (hφ : ∀ t, φ (A.φ (c (ofAdd 1)) • t) = φ t) :
    Λ.pr (j + 2) (z (ofAdd 1) * (c (ofAdd 1))⁻¹) k φ = 0 := by
  obtain ⟨s1, s2⟩ := Λ.en _ _ _ en _ _ h
  obtain ⟨t1, t2⟩ := k2_ht Λ _ z c h u
  set d := c (ofAdd (u : ℤ_[p])) with hd
  have e4 : σ (z (ofAdd 1) * (c (ofAdd 1))⁻¹) = κ * (z (ofAdd (u : ℤ_[p])) * d⁻¹) * κ⁻¹ * (κ * (d * κ⁻¹ * d⁻¹)) := by
    rw [map_mul, map_inv, e1, e3]; group
  have t3 := (Λ.no _).conj_mem _ t1 κ
  have k1 : κ * (d * κ⁻¹ * d⁻¹) ∈ Λ.H (j + 2) := by
    rw [e4] at s1; exact (Subgroup.mul_mem_cancel_left _ t3).1 s1
  have key : ∀ l, κ ∈ Λ.H l → ∀ k φ ψ, IsScaledPullback 1 (A.φ d • ·) φ ψ → Λ.pr l (κ * (d * κ⁻¹ * d⁻¹)) k φ = Λ.pr l κ k φ - Λ.pr l κ k ψ := fun l hl k φ ψ h => by
    rw [Λ.mul _ _ _ _ hl _ ((Λ.no _).conj_mem _ (inv_mem hl) d), filtration_pr_conj₂ Λ _ _ _ _ _ _ (inv_mem hl) h, filtration_pr_inv₂ Λ _ _ _ _ hl]
    ring
  let μ : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] := ⟨AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight (u : ℤ_[p])), continuous_mul_const (u : ℤ_[p])⟩
  have hl : ∀ l, l ≤ j + 1 → κ ∈ Λ.H (l + 1) := fun l => by
    induction l with
    | zero => intro _; rw [zero_add, Λ.one]; exact hκ
    | succ l ih =>
      intro h
      have h1 := ih (by omega)
      refine (Λ.ker _ _ h1).2 (counting_TL_holds p F ((A.φ.comp c).comp μ) l _ (hc.comp fun x y e => u.mul_left_inj.1 e) (Λ.ms _ _ h1) fun k φ ψ h2 => ?_)
      have := key _ h1 k φ ψ (by rw [hd, ← one_mul (u : ℤ_[p])]; exact h2)
      rw [(Λ.ker _ _ (filtration_antitone₂ Λ (by omega) k1)).1 (filtration_antitone₂ Λ (by omega) k1)] at this
      exact sub_eq_zero.1 this.symm
  have hτ : Continuous fun t : Fin (j + 2) → F => (fun x => a * b x) ∘ t := continuous_pi fun i => continuous_const.mul (hb.comp (continuous_apply i))
  refine measure_eq_zero_of_scaledPullback_invariant (fun s t => ∃ r, s = A.φ (c (ofAdd r)) • t) _ _ (u ^ (j + 1)) (Λ.ms _ _ h) hτ (fun H => hu (H.of_pow (by simp))) ?_
    (fun k φ => k2_per S a b hb φ) (fun k φ ψ h1 => k2_tw (Λ.ms _ _ h) _ hτ u _ k φ ψ ?_) k φ (by rintro _ t ⟨r, rfl⟩; exact k2_inv (A.φ.comp c) φ hφ r t)
  · rintro _ t ⟨r, rfl⟩
    refine ⟨u * r, funext fun i => ?_⟩
    have := map_apply_ofAdd_eq_conj_of_one (A.φ.comp c) (A.φ.comp c) b.toMonoidHom hb u a⁻¹ e2 r
    change a * b (_ * _) = _ * (_ * _)
    rw [map_mul, show b (A.φ (c (ofAdd r))) = a⁻¹ * A.φ (c (ofAdd (u * r : ℤ_[p]))) * a⁻¹⁻¹ from this]; group
  · rw [← s2 k φ (gsT _ _ hτ φ) fun _ => rfl, e4, Λ.mul _ _ _ _ t3 _ k1, key _ (hl _ le_rfl) k φ φ fun t => by rw [map_one, one_mul]; exact (h1 _ _ ⟨_, rfl⟩).symm,
      filtration_pr_conj₂ Λ _ k φ φ _ _ t1 fun t => by simp [show A.φ κ = 1 from hκ], t2 k φ fun t => h1 _ _ ⟨_, rfl⟩]
    ring
end ProPGrothendieck.CuspidalExtension

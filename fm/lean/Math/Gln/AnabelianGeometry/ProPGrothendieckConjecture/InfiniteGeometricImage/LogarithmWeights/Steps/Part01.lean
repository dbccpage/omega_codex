import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
theorem bilinearFormBlocks_holds : BilinearFormBlocks := by
  intro k V _ _ _ _ _ _ ω T N e κ nd e0 n0 ⟨d, nl⟩ h c H
  have sh : ∀ β u, N ((T - β • 1) u) = (T - (β - κ) • 1) (N u) := fun β u => by
    have := LinearMap.congr_fun c u
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub, map_smul] at this ⊢
    rw [← this]; module
  have sp : ∀ β (m : ℕ) u, ((T - (β - κ) • 1) ^ m) (N u) = N (((T - β • 1) ^ m) u) := fun β m => m.rec (fun _ => rfl) fun m ih u => by rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← sh, ih]
  have h1 : ∀ β (m : ℕ) u, ((T - β • 1) ^ m) u = 0 → N u ≠ 0 → N (N u) = 0 → β = 0 ∨ ∃ q : ℚ, 0 ≤ q ∧ β - κ = q * κ := fun β m => m.rec (fun u o a => (a (by simp [show u = 0 from o])).elim) fun m ih u o a b =>
    (em (N ((T - β • 1) u) = 0)).elim (fun z => H β u _ o a b (sub_eq_zero.1 ((sh β u).symm.trans z))) fun z => ih _ o z (by rw [sh, sh, b, map_zero])
  have h2 : ∀ (s : ℕ) β (m : ℕ) u, ((T - β • 1) ^ m) u = 0 → N u ≠ 0 → (N ^ s) u = 0 → ∃ q : ℚ, β = q * κ ∧ (q = 0 ∨ 1 ≤ q) := fun s => s.rec (fun β m u _ a o => (a (by simp [show u = 0 from o])).elim) fun s ih β m u o a b => by
    obtain z | ⟨q, l, z⟩ : β = 0 ∨ ∃ q : ℚ, 0 ≤ q ∧ β - κ = q * κ := (em _).elim (h1 β m u o a) fun z => .inr ((ih _ m _ (by rw [sp, o, map_zero]) z b).imp fun q w => ⟨w.2.elim Eq.ge zero_le_one.trans, w.1⟩)
    exacts [⟨0, by simp [z], .inl rfl⟩, ⟨q + 1, by push_cast; linear_combination z, .inr (by linarith)⟩]
  have pa : ∀ a b, a + b ≠ e → ∀ (m n : ℕ) x y, ((T - a • 1) ^ m) x = 0 → ((T - b • 1) ^ n) y = 0 → ω x y = 0 := fun a b o m => m.rec (fun n x y u _ => by simp [show x = 0 from u]) fun m ih n =>
    n.rec (fun x y _ u => by simp [show y = 0 from u]) fun n ih' x y u v => mul_left_cancel₀ (sub_ne_zero.2 o) (by
      have p := ih _ _ y u v
      have q := ih' x _ u v
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, smul_eq_mul] at p q
      linear_combination (h x y).1 - p - q)
  have ex : ∀ {W : Type} [AddCommGroup W] [Module k W] (f : V →ₗ[k] W), f ≠ 0 → ∃ (β : k) (m : ℕ) (u : _), ((T - β • 1) ^ m) u = 0 ∧ f u ≠ 0 := fun f o => by
    by_contra! w
    exact o (LinearMap.ker_eq_top.1 (top_unique (T.iSup_maxGenEigenspace_eq_top.ge.trans (iSup_le fun β u m => ((T.mem_maxGenEigenspace β u).1 m).elim fun n => w β n u))))
  have du : ∀ β (m : ℕ) u, ((T - β • 1) ^ m) u = 0 → N u ≠ 0 → ∃ q q' : ℚ, β = q * κ ∧ e = (q + q' - 1 : ℚ) * κ ∧ (q = 0 ∨ 1 ≤ q) ∧ (q' = 0 ∨ 1 ≤ q') := fun β m u o a => by
    obtain ⟨γ, n, v, b, w⟩ := ex (ω (N u)) fun z => a (nd.1 _ (LinearMap.congr_fun z))
    obtain ⟨q, u1, u2⟩ := h2 d β m u o a (by simp [nl])
    obtain ⟨q', v1, v2⟩ := h2 d γ n v b (fun z => w (by simpa [z] using (h u v).2)) (by simp [nl])
    have := not_not.1 fun z => w (pa _ _ z m n _ v (by rw [sp, o, map_zero]) b)
    exact ⟨q, q', u1, by push_cast; linear_combination u1 + v1 - this, u2, v2⟩
  refine ⟨?_, fun z β u m o a => ?_⟩
  · obtain ⟨β, m, u, o, a⟩ := ex N n0
    obtain ⟨q, q', -, w, -⟩ := du β m u o a
    have := left_ne_zero_of_mul (w ▸ e0)
    exact ⟨_, inv_ne_zero (Rat.cast_ne_zero.1 this), by rw [w, Rat.cast_inv, inv_mul_cancel_left₀ this]⟩
  obtain ⟨q, q', rfl, w, a, b⟩ := du β m u o a
  subst z
  replace w : 1 = q + q' - 1 := Rat.cast_injective (α := k) (mul_right_cancel₀ e0 ((by simp : _ = κ).trans w))
  obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := a.imp_right fun a => b.symm.imp (fun b => by linarith) fun b => by linarith
  all_goals simp
end ProPGrothendieck.SO.P

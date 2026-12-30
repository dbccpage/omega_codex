import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Measures.RadicalDichotomy

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function Matrix
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O V s k)
theorem cocycle_one_eq_zero₃ : Γ.c 1 = 0 := by simpa using Γ.du.2.2.2.1 1 1
theorem affineAction_mul (y z : O) (a : Γ.M) : Γ.st (y * z) a = Γ.st y (Γ.st z a) := by
  simp only [FloorPairingModule.st, map_mul, Module.End.mul_apply, map_add, Γ.du.2.2.2.1 y z]
  abel
theorem affineAction_one (a : Γ.M) : Γ.st 1 a = a := by simp [FloorPairingModule.st, cocycle_one_eq_zero₃]
theorem affineAction_sub_affineAction (z : O) (u v : Γ.M) : Γ.st z u - Γ.st z v = Γ.ρ z (u - v) := by simp [FloorPairingModule.st]
theorem sub_eq_rho_inv_affineAction_sub {ι : Type} (y : ι → O) (t : ι → Γ.M) (y1 : O) (a b : ι) :
    Γ.st y1 (t a) - t b = Γ.ρ (y b)⁻¹ (Γ.st (y b * y1 * (y a)⁻¹) (Γ.st (y a) (t a)) - Γ.st (y b) (t b)) := by
  rw [← affineAction_sub_affineAction, ← affineAction_mul, ← affineAction_mul, ← affineAction_mul]
  simp [mul_assoc, affineAction_one]
theorem D_pow_rho_comm₂ (y : O) (m : Γ.M) : (Γ.D ^ k) (Γ.ρ y m) = Γ.ρ y ((Γ.D ^ k) m) := LinearMap.congr_fun ((Γ.du.2.2.1 y).pow_left k).eq m
theorem D_pow_affineAction_sub {h : Γ.M} (lh : Γ.IsPowerCoboundary h) (y : O) (u v : Γ.M) : (Γ.D ^ k) (Γ.st y u - v) = Γ.ρ y (h + (Γ.D ^ k) u) - (h + (Γ.D ^ k) v) := by
  rw [FloorPairingModule.st, map_sub, map_add, lh y, D_pow_rho_comm₂, map_add]
  abel
theorem pairing_rho_rho₂ (i : ℕ) (x z : O) (m w : Γ.M) : Γ.I i (Γ.ρ x m) (Γ.ρ z w) = Γ.I i (Γ.ρ (z⁻¹ * x) m) w := by
  rw [← (Γ.iv.1 i z (Γ.ρ (z⁻¹ * x) m) w).1, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
theorem eq_zero_of_forall_rho_eq [MeasureValuedCocycles.Pf O] (fm : FixedMeasuresVanish) (ch : IsOpenNormalChain p V) {m : Γ.M} (hm : ∀ y, Γ.ρ y m = m) : m = 0 := by
  obtain ⟨y0, -, hy⟩ := SetLike.exists_of_lt (ch.2.2.1 Nat.zero_lt_one)
  refine Γ.iv.2.2 m fun i => LinearMap.ext fun m' => ?_
  have := fm p O V s ch (fun i x => Γ.I i (Γ.ρ x m) m') y0 (Γ.iv.2.1 m m') (fun h => hy (iInf_le V 1 h)) (.inr fun i x => by
    change Γ.I i (Γ.ρ (x * y0) m) m' = _
    rw [map_mul, Module.End.mul_apply, hm])
  simpa using congrFun (congrFun this i) 1
theorem S_pow_mul_rho (n : ℕ) (y : O) : Γ.S ^ n * Γ.ρ y = Γ.ρ ((s ^ n) y) * Γ.S ^ n := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, (Γ.sm.2.2.2 y).1, ← mul_assoc, ih, mul_assoc, pow_succ s, MulAut.mul_apply]
theorem exists_S_pow_mul_succ_eq_smul_rho {n : ℕ} (j : ℕ) {w : Γ.M} (hw : ∃ y, (Γ.S ^ n) w = Γ.q ^ ((k + 1) * n) • Γ.ρ y w) :
    ∃ y, (Γ.S ^ (n * (j + 1))) w = Γ.q ^ ((k + 1) * (n * (j + 1))) • Γ.ρ y w := by
  induction j with
  | zero => simpa using hw
  | succ j ih =>
    obtain ⟨y, hy⟩ := hw
    obtain ⟨z, hz⟩ := ih
    refine ⟨(s ^ n) z * y, ?_⟩
    have e := LinearMap.congr_fun (S_pow_mul_rho Γ n z) w
    rw [Module.End.mul_apply, Module.End.mul_apply, hy] at e
    rw [show n * (j + 1 + 1) = n + n * (j + 1) by ring, pow_add, Module.End.mul_apply, hz]
    simp only [Units.smul_def, map_smul] at e ⊢
    rw [e, smul_smul, map_mul, Module.End.mul_apply, ← Units.val_mul, ← pow_add]
    congr 3
    ring
theorem branchedGaloisCover_sum_smul {ι : Type} [Fintype ι] (u : ι → Γ.M) (hu : ∀ a, Γ.IsTopWeight (u a)) (ν : ι → ℤ_[p]) : Γ.IsTopWeight (∑ a, ν a • u a) := by
  choose n hn hm using hu
  have h0 : ∏ a, n a ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hn a
  refine ⟨∏ a, n a, h0, Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.span_mono ?_ (hm a))⟩
  intro w hw
  obtain ⟨j, hj⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ a)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun e : j = 0 => h0 (by rw [hj, e, mul_zero]))
  change ∃ y, _
  rw [hj]
  exact exists_S_pow_mul_succ_eq_smul_rho Γ j hw
end
end ProPGrothendieck.SO.A.B

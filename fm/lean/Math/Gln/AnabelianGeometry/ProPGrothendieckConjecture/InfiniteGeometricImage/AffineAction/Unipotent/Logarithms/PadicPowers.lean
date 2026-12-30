import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootHomomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.SubfieldBasis

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Multiplicative ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : MulAut Y.Q} {M : Subgroup Y.Q}
theorem continuous_mulAut_pow₈ (h : Continuous k) (n : ℕ) : Continuous (k ^ n : MulAut Y.Q) := n.rec continuous_id fun n i => by rw [pow_succ]; exact i.comp h
theorem eq_of_forall_characteristic_inv_mul_mem {a b : Y.Q} (h : ∀ M, IsOpenCharacteristicSubgroup M → a⁻¹ * b ∈ M) : a = b := by
  by_contra z
  obtain ⟨N, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton (show (1 : Y.Q) ∈ ({a⁻¹ * b} : Set Y.Q)ᶜ from fun e => z (inv_mul_eq_one.1 e.symm))
  obtain ⟨M, m, c⟩ := exists_characteristic_le_of_isProPSurfaceGroup (fun N o _ => Y.pro ⟨N, o⟩) Y.sf N.toSubgroup N.isOpen
  exact l (m (h M c)) rfl
theorem exists_pPow_trivial_on_layer (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (c : IsOpenCharacteristicSubgroup M) : ∃ i : ℕ, ∀ y, y⁻¹ * (k ^ p ^ i) y ∈ M := by
  have := M.quotient_finite_of_isOpen c.1
  obtain ⟨i, t⟩ := (eventually_all.2 fun r : Y.Q ⧸ M => ((tendsto_aut_pow_apply (fun N o _ => Y.pro ⟨N, o⟩) Y.sf s r.out).const_mul r.out⁻¹).eventually_mem (c.1.mem_nhds (by simp))).exists
  refine ⟨i, fun y => ?_⟩
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul M y
  have := mul_mem (mul_mem h.2 (t y)) (inv_mem (c.2 _ (continuous_mulAut_pow₈ s.1 (p ^ i)) _ h.2))
  rw [e] at this
  simpa [mul_assoc] using this
theorem inv_mul_pow_apply_mem {a : MulAut Y.Q} (h : ∀ y, y⁻¹ * a y ∈ M) (j : ℕ) : ∀ y, y⁻¹ * (a ^ j) y ∈ M := by
  induction j with
  | zero => intro y; simp
  | succ j i => intro y; rw [pow_succ, MulAut.mul_apply]; simpa [mul_assoc] using mul_mem (h y) (i (a y))
theorem pow_apply_congr_of_modEq_prime_pow (ck : Continuous k) (c : IsOpenCharacteristicSubgroup M) {i : ℕ} (h : ∀ y, y⁻¹ * (k ^ p ^ i) y ∈ M) {n m : ℕ} (e : n ≡ m [MOD p ^ i]) (y : Y.Q) : ((k ^ m) y)⁻¹ * (k ^ n) y ∈ M := by
  have A : ∀ r j : ℕ, ((k ^ r) y)⁻¹ * (k ^ (r + p ^ i * j)) y ∈ M := fun r j => by
    rw [pow_add, pow_mul, MulAut.mul_apply, ← map_inv, ← map_mul]
    exact c.2 _ (continuous_mulAut_pow₈ ck r) _ (inv_mul_pow_apply_mem h j y)
  have a := A (n % p ^ i) (n / p ^ i)
  have b := A (m % p ^ i) (m / p ^ i)
  rw [Nat.mod_add_div] at a b
  rw [← show n % p ^ i = m % p ^ i from e] at b
  simpa [mul_assoc] using mul_mem (inv_mem b) a
def isPadicPower (k : MulAut Y.Q) (z : ℤ_[p]) (g : MulAut Y.Q) : Prop := ∀ M, IsOpenCharacteristicSubgroup M → ∀ i : ℕ, (∀ y, y⁻¹ * (k ^ p ^ i) y ∈ M) → ∀ y, ((k ^ z.appr i) y)⁻¹ * g y ∈ M
theorem modEq_appr_of_sub_mem_span_pow {z : ℤ_[p]} {i n : ℕ} (h : z - n ∈ Ideal.span {(p : ℤ_[p]) ^ i}) : n ≡ z.appr i [MOD p ^ i] :=
  (ZMod.natCast_eq_natCast_iff _ _ _).1 (PadicInt.zmod_congr_of_sub_mem_span i z _ _ h (PadicInt.appr_spec i z))
theorem isPadicPower_unique (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) {z g g'} (a : isPadicPower k z g) (b : isPadicPower k z g') : g = g' := MulEquiv.ext fun y => eq_of_forall_characteristic_inv_mul_mem fun M c => by
  obtain ⟨i, h⟩ := exists_pPow_trivial_on_layer s c
  simpa [mul_assoc] using mul_mem (inv_mem (a M c i h y)) (b M c i h y)
theorem exists_isPadicPower_of_compact {E : Type} [Group E] [TopologicalSpace E] [CompactSpace E] {κ : E →* MulAut Y.Q} (kc : Continuous fun z : E × Y.Q => κ z.1 z.2) (e : E) (z : ℤ_[p]) : ∃ x, isPadicPower (κ e) z (κ x) := by
  obtain ⟨x, t⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := fun i : ℕ => e ^ z.appr i) (by simp)
  refine ⟨x, fun M c i h y => by_contra fun o => ?_⟩
  have fr := mapClusterPt_iff_frequently.1 (t.2.continuousAt_comp (kc.comp (.prodMk_left y)).continuousAt) {q | ((κ e ^ z.appr i) y)⁻¹ * q ∈ M}ᶜ
    (((M.isClosed_of_isOpen c.1).preimage (continuous_const.mul continuous_id)).isOpen_compl.mem_nhds o)
  obtain ⟨j, a, b⟩ := (fr.and_eventually ((eventually_ge_atTop i).mono fun j l => pow_apply_congr_of_modEq_prime_pow (kc.comp (.prodMk_right e)) c h
    ((Nat.modEq_iff_dvd' (z.appr_mono l)).2 (z.dvd_appr_sub_appr i j l)).symm y)).exists
  exact a (by simpa using b)
theorem isPadicPower_add_mul (ck : Continuous k) {z w : ℤ_[p]} {g g'} (a : isPadicPower k z g) (b : isPadicPower k w g') : isPadicPower k (z + w) (g * g') := fun M c i h y => by
  have x := pow_apply_congr_of_modEq_prime_pow ck c h (modEq_appr_of_sub_mem_span_pow (z := z + w) (n := z.appr i + w.appr i) (by
    rw [Nat.cast_add, add_sub_add_comm]; exact add_mem (PadicInt.appr_spec i z) (PadicInt.appr_spec i w))) y
  have u := c.2 _ (continuous_mulAut_pow₈ ck (z.appr i)) _ (b M c i h y)
  rw [pow_add, MulAut.mul_apply] at x
  rw [map_mul, map_inv] at u
  simpa [mul_assoc] using mul_mem (mul_mem x u) (a M c i h (g' y))
theorem isPadicPower_one (ck : Continuous k) : isPadicPower k 1 k := fun M c i h y => by
  simpa using pow_apply_congr_of_modEq_prime_pow ck c h (modEq_appr_of_sub_mem_span_pow (z := 1) (n := 1) (by simp)) y
theorem padic_power_statement_holds : PadicPowersOfAutomorphisms := by
  rintro p _ Y _ ⟨-, E, _, _, _, _, κ, kc, rfl⟩ ⟨_, e, rfl⟩ s
  have ck : Continuous (κ e) := kc.comp (.prodMk_right e)
  choose x hx using exists_isPadicPower_of_compact kc e
  refine ⟨.mk' (fun z => ⟨κ (x z.toAdd), _, rfl⟩) fun a b => Subtype.ext (isPadicPower_unique s (hx _) (isPadicPower_add_mul ck (hx _) (hx _))), Subtype.ext (isPadicPower_unique s (hx _) (isPadicPower_one ck)), ?_⟩
  show Continuous fun w : Multiplicative ℤ_[p] × Y.Q => κ (x w.1.toAdd) w.2
  refine continuous_iff_continuousAt.2 fun ⟨z₀, y₀⟩ => ?_
  have cl : ∀ M, IsOpenCharacteristicSubgroup M → ∀ᶠ w : Multiplicative ℤ_[p] × Y.Q in 𝓝 (z₀, y₀), (κ (x z₀.toAdd) y₀)⁻¹ * κ (x w.1.toAdd) w.2 ∈ M := fun M c => by
    obtain ⟨i, h⟩ := exists_pPow_trivial_on_layer s c
    have hz : ∀ᶠ z : ℤ_[p] in 𝓝 (toAdd z₀), z - toAdd z₀ ∈ Ideal.span {(p : ℤ_[p]) ^ i} :=
      mem_of_superset (Metric.closedBall_mem_nhds _ (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-(i : ℤ)))) fun z hz =>
        (PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (by simpa [dist_eq_norm] using hz)
    have hy : ∀ᶠ y in 𝓝 y₀, y₀⁻¹ * y ∈ M := ((continuous_const.mul continuous_id).tendsto y₀).eventually_mem (c.1.mem_nhds (by simp))
    refine (((continuous_toAdd.tendsto z₀).eventually hz).prod_nhds hy).mono fun w ⟨a, b⟩ => ?_
    have t3 := pow_apply_congr_of_modEq_prime_pow ck c h (modEq_appr_of_sub_mem_span_pow (z := toAdd z₀) (n := (toAdd w.1).appr i) (by
      have := add_mem (neg_mem a) (PadicInt.appr_spec i (toAdd w.1))
      rwa [neg_sub, sub_add_sub_cancel] at this)) w.2
    have t4 := c.2 _ (continuous_mulAut_pow₈ ck ((toAdd z₀).appr i)) _ b
    rw [map_mul, map_inv] at t4
    simpa [mul_assoc] using mul_mem (mul_mem (mul_mem (inv_mem (hx (toAdd z₀) M c i h y₀)) t4) t3) (hx (toAdd w.1) M c i h w.2)
  have T : Tendsto (fun w : Multiplicative ℤ_[p] × Y.Q => (κ (x z₀.toAdd) y₀)⁻¹ * κ (x w.1.toAdd) w.2) (𝓝 (z₀, y₀)) (𝓝 1) := fun V hV => by
    obtain ⟨N, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
    obtain ⟨M, m, c⟩ := exists_characteristic_le_of_isProPSurfaceGroup (fun N o _ => Y.pro ⟨N, o⟩) Y.sf N.toSubgroup N.isOpen
    exact mem_of_superset (cl M c) fun w h => interior_subset (l (m h))
  simpa [ContinuousAt] using T.const_mul (κ (x z₀.toAdd) y₀)
end ProPGrothendieck.SO.A.U

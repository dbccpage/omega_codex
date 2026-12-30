import Gln.GaussianModel.AllRanks.MirrorAutomorphism.MatricesAwayFromPrime
import Gln.GaussianModel.AllRanks.ShtukaField.LatticeLinearDirections
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LinearDirections
import Mathlib.Algebra.Module.Lattice
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Localization.AsSubring

namespace Grand.Mirror.Lifting
open Filter Topology 𝔸 Matrix Far NumberField Module

theorem exists_lattice_basis {R K : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K] {k : ℕ}
    (M : Submodule R (Fin k → K)) [M.IsLattice K] : ∃ b : Basis (Fin k) K (Fin k → K), (∀ i, b i ∈ M) ∧ ∀ x ∈ M, ∀ i, ∃ r, algebraMap R K r = b.repr x i := by
  have := Submodule.IsLattice.free K M
  have := Submodule.IsLattice.finite K M
  let b := finBasisOfFinrankEq R M ((Submodule.IsLattice.finrank_of_pi K M).trans (Fintype.card_fin k))
  refine ⟨b.extendOfIsLattice K, by simp, fun x m i => ⟨b.repr ⟨x, m⟩ i, ?_⟩⟩
  have e : ∑ i, algebraMap R K (b.repr ⟨x, m⟩ i) • b.extendOfIsLattice K i = x := by
    simpa [-Basis.sum_repr] using congr($(b.sum_repr ⟨x, m⟩).1)
  conv_rhs => rw [← e, Basis.repr_sum_self]

variable {n : ℕ} [HasField n] {p : Nat.Primes} {g h : GL (Fin n) 𝔸}

theorem exists_semilocal (F : Type) [Field F] [NumberField F] (p : Nat.Primes) : ∃ R : Subalgebra (𝓞 F) F, IsPrincipalIdealRing R ∧ IsFractionRing R F ∧
    ∀ c, c ∈ R ↔ ∃ N : ℤ, ¬(p : ℤ) ∣ N ∧ IsIntegral ℤ (N * c) := by
  have ne : (p : ℤ) ≠ 0 := mod_cast p.2.ne_zero
  have prime := (Ideal.span_singleton_prime ne).2 (Nat.prime_iff_prime_int.1 p.2)
  let S := Algebra.algebraMapSubmonoid (𝓞 F) (Ideal.span {(p : ℤ)}).primeCompl
  have le : S ≤ nonZeroDivisors _ := algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul _ (Ideal.primeCompl_le_nonZeroDivisors _)
  have := IsLocalization.isDedekindDomain (𝓞 F) le (Localization.subalgebra.ofField F S le)
  have z {N : ℤ} (h : ¬(p : ℤ) ∣ N) : (N : F) ≠ 0 := Int.cast_ne_zero.2 fun e => h (by simp [e])
  refine ⟨Localization.subalgebra.ofField F S le, IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 F) (Ideal.span {(p : ℤ)})
    (mt Ideal.span_singleton_eq_bot.1 ne), inferInstance, fun c => ⟨?_, fun ⟨N, h, i⟩ => ⟨⟨_, i⟩, _, ⟨N, mt Ideal.mem_span_singleton.1 h, rfl⟩, ?_⟩⟩⟩
  · rintro ⟨a, _, ⟨N, h, rfl⟩, rfl⟩
    replace h := mt Ideal.mem_span_singleton.2 h
    exact ⟨N, h, by simpa [mul_left_comm (N : F), z h] using RingOfIntegers.isIntegral_coe a⟩
  · exact (eq_mul_inv_iff_mul_eq₀ (by simpa using z h)).2 ((mul_comm ..).trans (by simp; rfl))

theorem exists_local_intertwiner (Z : Subring ℚ) (inv : ∀ N : ℤ, ¬(p : ℤ) ∣ N → (N : ℚ)⁻¹ ∈ Z) (unit : ¬(p : ℤ) ∣ latticeDenominator n)
    (A : Fld n →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ) (int : ∀ {c}, IsIntegral ℤ c → ∀ i j, ∃ m : ℤ, m = latticeDenominator n * A c i j) :
    ∃ P Q : Matrix (Fin n) (Fin n) ℚ, P * Q = 1 ∧ (∀ i j, P i j ∈ Z) ∧ (∀ i j, Q i j ∈ Z) ∧ ∀ c, P * A c = mult n c * P := by
  obtain ⟨R, _, _, mem⟩ := exists_semilocal (Fld n) p
  have low (A : Fld n →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ) (int : ∀ {c}, IsIntegral ℤ c → ∀ i j, ∃ m : ℤ, m = latticeDenominator n * A c i j) (r : R) (i j) : A r i j ∈ Z := by
    obtain ⟨N, u, k⟩ := (mem _).1 r.2
    obtain ⟨m, e⟩ := int k i j
    have : N ≠ 0 := fun e => u (by simp [e])
    have := latticeDenominator_ne_zero n
    convert mul_mem (mul_mem (inv _ u) (inv _ unit)) (intCast_mem Z m) using 1
    rw [e, ← zsmul_eq_mul r.1, map_zsmul, Matrix.smul_apply, zsmul_eq_mul]; push_cast; field_simp
  obtain ⟨f, lin⟩ : ∃ f : (Fin (frank n) → Fld n) ≃ₗ[ℚ] Fin n → ℚ, ∀ (c : Fld n) x, f (c • x) = A c *ᵥ f x :=
    let ⟨γ, e⟩ := exists_intertwiner A
    ⟨(restrictionCoordinates n).trans (γ.1.toLinearEquiv' γ.invertible), fun c x => show γ.1 *ᵥ restrictionCoordinates n _ = _ *ᵥ γ.1 *ᵥ restrictionCoordinates n x by
      rw [← mult_restrictionCoordinates, mulVec_mulVec, mulVec_mulVec, e]⟩
  let v := (Pi.basisFun ℚ (Fin n)).map f.symm
  have : (Submodule.span R (Set.range v)).IsLattice (Fld n) := ⟨Submodule.fg_span (Set.finite_range _), by
    rw [Submodule.span_span_of_tower]; exact eq_top_iff.2 fun x _ => Submodule.span_le_restrictScalars ℚ _ _ (v.mem_span x)⟩
  obtain ⟨b, inside, span⟩ := exists_lattice_basis (Submodule.span R (Set.range v))
  have all x (m : x ∈ Submodule.span R (Set.range v)) : ∀ i, f x i ∈ Z := by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨j, rfl⟩ := m; intro i; by_cases e : i = j <;> simp [v, e]
    | zero => simp
    | add _ _ _ _ a b => exact fun i => by simpa using add_mem (a i) (b i)
    | smul r x _ a => intro i; rw [show f (r • x) = _ from lin r x]; simp only [mulVec, dotProduct]; exact Z.sum_mem fun j _ => mul_mem (low A int r i j) (a j)
  let e := f.symm.trans ((b.equivFun.restrictScalars ℚ).trans (restrictionCoordinates n))
  refine ⟨LinearMap.toMatrix' e.1, LinearMap.toMatrix' e.symm.1, by rw [← LinearMap.toMatrix'_comp]; simp, fun i j => ?_, fun i j => ?_,
    fun c => ext_of_mulVec_single fun i => ?_⟩
  · obtain ⟨⟨i, a⟩, rfl⟩ := (restrictionIndexEquiv n).surjective i
    obtain ⟨r, h⟩ := span _ (Submodule.subset_span ⟨j, rfl⟩) i
    have := low _ latticeDenominator_mult r (restrictionIndexEquiv n (i, a)) (restrictionIndexEquiv n (i, 0))
    rw [mult_restrictionIndexEquiv, show r.1 = _ from h] at this
    simpa [e, v] using this
  · rw [LinearMap.toMatrix'_apply]
    refine all (b.equivFun.symm ((restrictionCoordinates n).symm (Pi.single j 1))) ?_ i
    rw [Basis.equivFun_symm_apply]
    refine sum_mem fun k _ => Submodule.smul_mem _ (⟨_, (mem _).2 ⟨_, unit, ?_⟩⟩ : R) (inside k)
    have : (fun i => ((Pi.single j 1 : Fin n → ℤ) i : ℚ)) = Pi.single j 1 := by ext i; simp [Pi.single_apply]
    simpa [this] using latticeDenominator_restrictionCoordinates_symm (n := n) (Pi.single j 1) k
  · obtain ⟨x, h⟩ := f.surjective (Pi.single i 1)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← h, ← lin, LinearEquiv.coe_coe, e, LinearEquiv.trans_apply, f.symm_apply_apply, mult_restrictionCoordinates,
      LinearEquiv.restrictScalars_apply, b.equivFun.map_smul]

theorem exists_stable (unit : ¬(p : ℤ) ∣ latticeDenominator n) (i : finiteGL g ∈ integralGL _) (s : IsStable h) (same : forgetGL p g = forgetGL p h)
    (int : ∀ {c}, IsIntegral ℤ c → ∀ i j, ∃ m : ℤ, m = latticeDenominator n * multAt h c i j) : ∃ g', Agree p g g' ∧ IsStable g' ∧ multAt g' = multAt h := by
  have e : (unitAt p).2 ∈ Zhat := mem_Zhat_of_multiples (unitAt_mem p.2.not_dvd_one)
  let Z : Subring 𝔸f := ⟨⟨⟨⟨{q | (unitAt p).2 * q ∈ Zhat}, fun {a b} x y => by
    have := Zhat.mul_mem x y
    rwa [mul_mul_mul_comm, ← Prod.snd_mul, unitAt_mul_self] at this⟩, mul_mem e (one_mem _)⟩, fun x y => by simpa [mul_add] using Zhat.add_mem x y, by simp⟩,
    fun x => by simpa using x⟩
  obtain ⟨P, Q, one, a, b, lin⟩ := exists_local_intertwiner (Z.comap (algebraMap ℚ 𝔸f)) (fun N u => by
    have := (mem_multiples_iff (Int.cast_ne_zero.2 fun e : N = 0 => u (by simp [e]))).1
      (multiples_le N.sign (by rw [← Int.cast_mul, Int.mul_sign_self, Int.cast_natCast]) (unitAt_mem (mt Int.natCast_dvd.2 u)))
    rwa [Algebra.smul_def, mul_comm] at this) unit (multAt h) int
  let f (X Y : Matrix (Fin n) (Fin n) 𝔸) := (1 - unitAt p) • X + unitAt p • Y
  have mul X Y X' Y' : f X Y * f X' Y' = f (X * X') (Y * Y') := by
    simp only [f, add_mul, mul_add, smul_mul_smul]
    simp only [sub_mul, mul_sub, unitAt_mul_self, one_mul, mul_one, sub_self, sub_zero, zero_smul, add_zero, zero_add]
  have self X : f X X = X := by simp only [f]; module
  have inv : f g.1 (P.map (algebraMap ℚ 𝔸)) * f g⁻¹.1 (Q.map (algebraMap ℚ 𝔸)) = 1 := by rw [mul, g.mul_inv, ← Matrix.map_mul, one]; simp [self]
  have z : forget p (unitAt p) = 0 := forget_eq_zero.2 unitAt_mul_self
  let k : GL (Fin n) 𝔸 := ⟨_, _, inv, mul_eq_one_comm.1 inv⟩
  have val : k.1 = f h.1 (P.map (algebraMap ℚ 𝔸)) := congrArg (· + _) <| Matrix.ext fun i j => by
    have := forget_eq_zero.1 ((map_sub (forget p) (g.1 i j) (h.1 i j)).trans (sub_eq_zero.2 congr($(same).1 i j)))
    simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination -this
  have key c : k.1 * (multAt h c).map (algebraMap ℚ 𝔸) = multIn n 𝔸 c * k.1 := by
    rw [val, ← self ((multAt h c).map _), ← self (multIn n 𝔸 c), mul, mul, s.mul_multAt, ← Matrix.map_mul, lin, Matrix.map_mul, multIn_eq]
  have stable : IsStable k := fun c => ⟨_, key c⟩
  refine ⟨k, ⟨i, mem_integralGL.2 ⟨fun x y => ?_, fun x y => ?_⟩, Units.ext (Matrix.ext fun x y => ?_)⟩, stable, AlgHom.ext fun c => stable.multAt_eq (key c)⟩
  · exact add_mem (mul_mem (sub_mem (one_mem _) e) ((mem_integralGL.1 i).1 x y)) (a x y)
  · exact add_mem (mul_mem (sub_mem (one_mem _) e) ((mem_integralGL.1 i).2 x y)) (b x y)
  · change forget p (g.1 x y) = forget p ((1 - unitAt p) * g.1 x y + unitAt p * _)
    simp [z]

theorem stable_dual (s : IsStable g) : IsStable (twist n * dualGL g) ∧ ∀ c, multAt (twist n * dualGL g) c = (multAt g c)ᵀ := by
  have key c : (twist n * dualGL g).1 * (multAt g c)ᵀ.map (algebraMap ℚ 𝔸) = multIn n 𝔸 c * (twist n * dualGL g).1 := by
    have : (multAt g c).map (algebraMap ℚ 𝔸) * g⁻¹.1 = g⁻¹.1 * multIn n 𝔸 c := by
      rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, s.mul_multAt, Units.mul_inv_cancel_right]
    rw [Units.val_mul, val_dualGL, transpose_map, mul_assoc, ← transpose_mul, this, transpose_mul, transpose_multIn]
    simp only [← mul_assoc, val_twistIn_mul_self, one_mul]
  have stable : IsStable (twist n * dualGL g) := fun c => ⟨_, key c⟩
  exact ⟨stable, fun c => stable.multAt_eq (key c)⟩

theorem eventually_linear (h : GL (Fin n) 𝔸) : ∀ᶠ g in 𝓝 h, IsStable g → IsStable h ∧ multAt h = multAt g := by
  have apart (u : Fin n → 𝔸) : ∀ᶠ v in 𝓝 u, ∀ t, address 1 t = v → v = u := by
    obtain ⟨K, k, m⟩ := exists_compact_mem_nhds u
    filter_upwards [m, (((finite_address 1 k).image (address 1)).subset (Set.inter_subset_left (t := {u}ᶜ))).isClosed.compl_mem_nhds fun h => h.2 rfl] with v a b t e
    exact by_contra fun ne => b ⟨⟨t, Set.mem_preimage.2 (e ▸ a), e⟩, ne⟩
  have c (a i) : Continuous fun g : GL (Fin n) 𝔸 => (g⁻¹.1 * multIn n 𝔸 (fieldBasis n a) * g.1) i :=
    continuous_pi (((Units.continuous_coe_inv.matrix_mul continuous_const).matrix_mul Units.continuous_val).matrix_elem i)
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun i => ((c a i).tendsto h).eventually (apart _)] with g near s
  have e c : g⁻¹.1 * multIn n 𝔸 c * g.1 = (multAt g c).map (algebraMap ℚ 𝔸) := by rw [mul_assoc, ← s.mul_multAt, Units.inv_mul_cancel_left]
  have base a : h.1 * (Algebra.ofId ℚ 𝔸).mapMatrix (multAt g (fieldBasis n a)) = multIn n 𝔸 (fieldBasis n a) * h.1 := by
    rw [← Units.eq_inv_mul_iff_mul_eq, ← mul_assoc]
    exact (e _).symm.trans (funext fun i => near a i (multAt g (fieldBasis n a) i) (by rw [e, address_apply, Units.val_one, one_mulVec]; rfl))
  have key c : h.1 * (Algebra.ofId ℚ 𝔸).mapMatrix (multAt g c) = multIn n 𝔸 c * h.1 := by
    rw [← (fieldBasis n).sum_repr c]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, base]
  have stable : IsStable h := fun c => ⟨_, key c⟩
  exact ⟨stable, AlgHom.ext fun c => stable.multAt_eq (key c)⟩

end Grand.Mirror.Lifting

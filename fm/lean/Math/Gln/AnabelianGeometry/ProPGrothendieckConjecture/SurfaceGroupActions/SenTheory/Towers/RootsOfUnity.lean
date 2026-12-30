import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.CyclotomicNorms

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
theorem exists_algEquiv_forall_of_forall_le {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (R : ℕ → E → E → Prop)
    (h : ∀ m, ∃ s : E ≃ₐ[F] E, ∀ k ≤ m, ∀ x y, R k x y → s x = y) : ∃ s : E ≃ₐ[F] E, ∀ k x y, R k x y → s x = y := by
  have cl : ∀ x y : E, IsClosed {s : E ≃ₐ[F] E | s x = y} := fun x y => by
    by_cases e : ∃ g : E ≃ₐ[F] E, g x = y
    · obtain ⟨g, rfl⟩ := e
      have := (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := F) x)).preimage (continuous_const_mul g⁻¹)
      convert this using 1
      ext s
      simp [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    · convert isClosed_empty
      exact Set.eq_empty_of_forall_notMem fun g k => e ⟨g, k⟩
  have c2 : ∀ m, IsClosed {s : E ≃ₐ[F] E | ∀ k ≤ m, ∀ x y, R k x y → s x = y} := fun m => by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => cl _ _
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun m => {s : E ≃ₐ[F] E | ∀ k ≤ m, ∀ x y, R k x y → s x = y}) (fun m s hs k hk => hs k (hk.trans m.le_succ)) h (c2 0).isCompact c2
  exact ⟨s, fun k => Set.mem_iInter.1 hs k k le_rfl⟩
theorem primitiveRoot_pow_eq_pow_iff_zmod₃ {E : Type} [Field E] {z : E} {n i j : ℕ} (h : IsPrimitiveRoot z n) (n0 : n ≠ 0) : z ^ i = z ^ j ↔ (i : ZMod n) = j := by
  rw [(h.isOfFinOrder n0).pow_eq_pow_iff_modEq, ← h.eq_orderOf, ZMod.natCast_eq_natCast_iff]
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem prime_pow_ne_zero₂ (m : ℕ) : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
theorem zeta_add_pow_prime_pow (X : ClosedCurveField p) (k j : ℕ) : X.ζ (k + j) ^ p ^ j = X.ζ k := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_mul, ← add_assoc, (X.ep _).2, ih]
def rootOfUnityPadicPow (X : ClosedCurveField p) (m : ℕ) (a : ℤ_[p]) : Qb p := X.ζ m ^ (PadicInt.toZModPow m a).val
theorem rootOfUnityPadicPow_ne (m : ℕ) (a : ℤ_[p]) : rootOfUnityPadicPow X m a ≠ 0 := pow_ne_zero _ ((X.ep m).1.ne_zero (prime_pow_ne_zero₂ m))
theorem rootOfUnityPadicPow_down (k j : ℕ) (a : ℤ_[p]) : rootOfUnityPadicPow X (k + j) a ^ p ^ j = rootOfUnityPadicPow X k a := by
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) (k + j))
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) k)
  rw [rootOfUnityPadicPow, pow_right_comm, zeta_add_pow_prime_pow, rootOfUnityPadicPow, primitiveRoot_pow_eq_pow_iff_zmod₃ (X.ep k).1 (prime_pow_ne_zero₂ k), ZMod.natCast_val, ZMod.natCast_zmod_val]
  exact PadicInt.cast_toZModPow _ _ (Nat.le_add_right k j) a
theorem rootOfUnityPadicPow_inj {a b : ℤ_[p]} (h : ∀ m, rootOfUnityPadicPow X m a = rootOfUnityPadicPow X m b) : a = b := PadicInt.ext_of_toZModPow.1 fun m => by
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
  simpa using (primitiveRoot_pow_eq_pow_iff_zmod₃ (X.ep m).1 (prime_pow_ne_zero₂ m)).1 (h m)
theorem rootOfUnityPadicPow_zero (m : ℕ) : rootOfUnityPadicPow X m 0 = 1 := by simp [rootOfUnityPadicPow]
theorem rootOfUnityPadicPow_add_cyclotomicChar_mul (m : ℕ) (a b : ℤ_[p]) (σ : padicAbsGaloisGroup p) : rootOfUnityPadicPow X m (a + padicCyclotomicChar σ * b) = σ (rootOfUnityPadicPow X m b) * rootOfUnityPadicPow X m a := by
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
  rw [rootOfUnityPadicPow, rootOfUnityPadicPow, rootOfUnityPadicPow, map_pow, padicCyclotomicChar_bar m _ (X.ep m).1.pow_eq_one, ← pow_mul, ← pow_add, primitiveRoot_pow_eq_pow_iff_zmod₃ (X.ep m).1 (prime_pow_ne_zero₂ m)]
  simp [add_comm]
theorem minpoly_padic_primitiveRoot_eq_cyclotomic {ζ : Qb p} {k : ℕ} (hk : 1 ≤ k) (hζ : IsPrimitiveRoot ζ (p ^ k)) : minpoly ℚ_[p] ζ = cyclotomic (p ^ k) ℚ_[p] := by
  have i : IsIntegral ℚ_[p] ζ := Algebra.IsIntegral.isIntegral ζ
  have rt : aeval ζ (cyclotomic (p ^ k) ℚ_[p]) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hζ.isRoot_cyclotomic (Nat.pos_of_ne_zero (prime_pow_ne_zero₂ k))
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (cyclotomic.monic _ _) (minpoly.dvd _ _ rt) ?_).symm
  rw [natDegree_cyclotomic, Nat.totient_prime_pow Fact.out hk]
  by_contra! l
  obtain ⟨n, e⟩ := (norm_aeval_uniformizer_eq_zpow_and_coeff_le (norm_primitiveRoot_sub_one_pow₂ hk hζ) (taylor 1 (minpoly ℚ_[p] ζ)) (by rwa [natDegree_taylor])).1 (by simpa using minpoly.ne_zero i)
  rw [taylor_apply, aeval_comp] at e
  simp only [map_add, aeval_X, map_one, sub_add_cancel, minpoly.aeval, norm_zero] at e
  exact zpow_ne_zero n (norm_ne_zero_iff.2 (sub_ne_zero.2 (hζ.ne_one (Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)))) e.symm
theorem padicCyclotomicChar_surjective (X : ClosedCurveField p) (u : ℤ_[p]ˣ) : ∃ σ : padicAbsGaloisGroup p, padicCyclotomicChar σ = u := by
  obtain ⟨σ, h⟩ := exists_algEquiv_forall_of_forall_le (F := ℚ_[p]) (fun k x y => x = X.ζ k ∧ y = rootOfUnityPadicPow X k u) fun m => by
    have := NeZero.mk (prime_pow_ne_zero₂ (p := p) (m + 1))
    have pr : IsPrimitiveRoot (rootOfUnityPadicPow X (m + 1) u) (p ^ (m + 1)) :=
      (X.ep _).1.pow_of_coprime _ (ZMod.val_coe_unit_coprime (Units.map (PadicInt.toZModPow (m + 1)).toMonoidHom u))
    obtain ⟨s, hs⟩ := IsConjRoot.exists_algEquiv (K := ℚ_[p]) ((minpoly_padic_primitiveRoot_eq_cyclotomic m.succ_pos pr).trans (minpoly_padic_primitiveRoot_eq_cyclotomic m.succ_pos (X.ep _).1).symm)
    refine ⟨s, ?_⟩
    rintro k hk _ _ ⟨rfl, rfl⟩
    obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (hk.trans m.le_succ)
    rw [Nat.succ_eq_add_one] at e hs
    rw [← zeta_add_pow_prime_pow X k j, ← rootOfUnityPadicPow_down k j, ← e, map_pow, hs]
  exact ⟨σ, Units.ext (rootOfUnityPadicPow_inj (X := X) fun m => (padicCyclotomicChar_bar m _ (X.ep m).1.pow_eq_one σ).symm.trans (h m _ _ ⟨rfl, rfl⟩))⟩
theorem exists_aut_scaling_transcendental_lift {t : X.Ω} (ht : Transcendental (Qb p) t) (σ : padicAbsGaloisGroup p) {b : Qb p} (hb : b ≠ 0) : ∃ s : X.Au, s t = X.c b * t ∧ ∀ a, s (X.c a) = X.c (σ a) := by
  let : Algebra (Qb p)[X] X.Ω := (aeval t : (Qb p)[X] →ₐ[Qb p] X.Ω).toRingHom.toAlgebra
  have am : ∀ q : (Qb p)[X], algebraMap _ X.Ω q = aeval t q := fun _ => rfl
  have inj : Function.Injective (algebraMap (Qb p)[X] X.Ω) := transcendental_iff_injective.1 ht
  have : FaithfulSMul (Qb p)[X] X.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have : IsScalarTower (Qb p) (Qb p)[X] X.Ω := IsScalarTower.of_algebraMap_eq fun a => by simp [am]
  have : Algebra.IsAlgebraic (Qb p)[X] X.Ω := by
    have := trdeg_add_eq (Qb p) (Qb p)[X] (A := X.Ω)
    rw [X.dim, Polynomial.trdeg_of_isDomain] at this
    rw [← trdeg_eq_zero_iff]
    exact (Cardinal.add_one_inj.1 (by rw [add_comm, this, zero_add]))
  have : IsAlgClosure (Qb p)[X] X.Ω := ⟨inferInstance, this⟩
  let := invertibleOfNonzero hb
  let φ := (mapEquiv σ.toRingEquiv).trans (algEquivCMulXAddC b 0).toRingEquiv
  let s := IsAlgClosure.equivOfEquiv X.Ω X.Ω φ
  have hs : ∀ q, s (aeval t q) = aeval t (φ q) := IsAlgClosure.equivOfEquiv_algebraMap X.Ω X.Ω φ
  have hc : ∀ a, s (X.c a) = X.c (σ a) := fun a => by simpa [φ, c_eq_algebraMap₂] using hs (C a)
  refine ⟨{ s with commutes' := fun r => ?_ }, by simpa [φ, c_eq_algebraMap₂] using hs Polynomial.X, hc⟩
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω]
  exact (hc _).trans (by rw [σ.commutes]; rfl)
theorem exists_unit_pow_eq_one_add_prime_pow_mul {n : ℕ} (h : n ≠ 0) : ∃ m : ℕ, (n : ℤ_[p]) ∣ p ^ m ∧ ∀ b : ℤ_[p], ∃ u : ℤ_[p]ˣ, (u : ℤ_[p]) ^ n = 1 + p ^ m * b := by
  have n0 : (0 : ℝ) < ‖(n : ℤ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast h)
  have n1 := PadicInt.norm_le_one (n : ℤ_[p])
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (pow_pos n0 2) (show ‖(p : ℤ_[p])‖ < 1 by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  rw [← norm_pow] at hm
  refine ⟨m, ⟨⟨((p ^ m : ℤ_[p]) : ℚ_[p]) / (n : ℤ_[p]), ?_⟩, Subtype.ext ?_⟩, fun b => ?_⟩
  · rw [norm_div]; exact (div_le_one n0).2 (show ‖(p : ℤ_[p]) ^ m‖ ≤ ‖(n : ℤ_[p])‖ by nlinarith)
  · exact (mul_div_cancel₀ ((p ^ m : ℤ_[p]) : ℚ_[p]) (norm_pos_iff.1 n0)).symm
  have l : ‖(p : ℤ_[p]) ^ m * b‖ < ‖(n : ℤ_[p])‖ ^ 2 := (norm_mul_le_of_le le_rfl b.norm_le_one).trans_lt (by rwa [mul_one])
  generalize (p : ℤ_[p]) ^ m * b = d at l ⊢
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := p) (F := (Polynomial.X ^ n - C (1 + d) : ℤ_[p][X])) (a := 1) (by simpa [derivative_X_pow] using l)
  have e : z ^ n = 1 + d := by simpa [sub_eq_zero] using hz
  have u : IsUnit (z ^ n) := by
    rw [e, PadicInt.isUnit_iff, PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; nlinarith), norm_one, max_eq_left (PadicInt.norm_le_one _)]
  exact ⟨((isUnit_pow_iff h).1 u).unit, e⟩
end ProPGrothendieck.SenTheoryCharts

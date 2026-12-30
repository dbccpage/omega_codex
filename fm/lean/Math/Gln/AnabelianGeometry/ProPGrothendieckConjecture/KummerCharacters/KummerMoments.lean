import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.NumberFieldStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.NoInertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.DecompositionSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.GeneratorAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Main

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.ThricePuncturedLine (CjP)
variable {p : ℕ} [Fact p.Prime]
def AreKummerCharacterMoments {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (κ : ℕ → (Ω ≃ₐ[K] Ω) → ℚ_[p]) : Prop := ∃ ε ζ : ℕ → Ω, CurveSurfaceGroup.Eps p ε ∧ CurveSurfaceGroup.Eps p ζ ∧ ∀ g, cy p K Ω g = 1 → ∀ N,
  ∃ c : ZMod (p ^ N) → ZMod (p ^ N), (∀ a ≠ 0, ∀ r, r ^ p ^ N = 1 - ζ N ^ a.val → g r = ε N ^ (c a).val * r) ∧
    ∀ n : ℕ, ∃ z : ℤ_[p], z = n.factorial * κ n g ∧ PadicInt.toZModPow N z = ∑ a, a ^ n * c a
theorem mem_closed_submonoid_of_generators_and_ker {H P : Type} [Group H] [TopologicalSpace H] [CompactSpace H] [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) {q : H →* P} (c : Continuous q) {u v : H}
    (a : q u = A.x (ofAdd 1)) (b : q v = A.y (ofAdd 1)) (S : Submonoid H) (s : IsClosed (S : Set H)) (a' : u ∈ S) (b' : v ∈ S) (k : ∀ z, q z = 1 → z ∈ S) (z) : z ∈ S := by
  have t : IsClosed (S.map q : Set P) := (s.isCompact.image c).isClosed
  have w : ∀ (e : Multiplicative ℤ_[p] →ₜ* P), e (ofAdd 1) ∈ S.map q → (e (ofAdd 1))⁻¹ ∈ S.map q := fun e m => by
    simpa using PadicInt.denseRange_natCast.induction_on (p := fun t => e (ofAdd t) ∈ S.map q) (-1) (t.preimage (e.continuous.comp continuous_ofAdd)) fun n => by
      simpa [← map_pow, ← ofAdd_nsmul] using pow_mem m n
  obtain ⟨y, m, e⟩ : q z ∈ S.map q := closure_minimal (fun x h => Subgroup.closure_induction'' (by rintro _ (rfl | rfl); exacts [⟨u, a', a⟩, ⟨v, b', b⟩])
    (by rintro _ (rfl | rfl); exacts [w _ ⟨u, a', a⟩, w _ ⟨v, b', b⟩]) (one_mem _) (fun _ _ _ _ => mul_mem) h) t (A.gen _)
  simpa using mul_mem m (k (y⁻¹ * z) (by simp [e]))
theorem existsUnique_root_mem_valuationPrincipalUnits {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {O : ValuationSubring Ω} (h : ∀ q : ℚ, (q : Ω) ∈ O) {n : ℕ} (n0 : 0 < n) {u} (m : u ∈ valuationPrincipalUnits O) : ∃! r, r ^ n = u ∧ r ∈ valuationPrincipalUnits O := by
  have : NeZero n := ⟨n0.ne'⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω n
  obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq u n0
  refine existsUnique_of_exists_of_unique (by_contra fun y => ?_) fun a b ⟨a1, a2⟩ ⟨b1, b2⟩ => by_contra fun y => ?_
  · have := congrArg (fun P => O.valuation (P.eval 1)) (X_pow_sub_C_eq_prod z n0 e)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow, map_prod] at this
    exact ((O.valuation.map_sub_swap _ _).trans_lt m).not_ge (this ▸ Finset.one_le_prod' fun i _ => not_lt.1 fun l => y ⟨_, by rw [mul_pow, pow_right_comm, z.pow_eq_one, one_pow, one_mul, e],
      (O.valuation.map_sub_swap _ _).trans_lt l⟩)
  have := O.valuation.map_sum_lt one_ne_zero (s := Finset.range n) fun i _ => mul_mem (pow_mem a2 i) (pow_mem b2 (n - 1 - i))
  rw [Finset.sum_sub_distrib, (mul_eq_zero.1 (((Commute.all a b).geom_sum₂_mul n).trans (by rw [a1, b1, sub_self]))).resolve_right (sub_ne_zero.2 y)] at this
  exact (valuation_map_eq_one_of_ne_zero (Rat.castHom Ω) h (Nat.cast_ne_zero.2 n0.ne')).not_lt (by simpa using this)
theorem valuation_one_sub_eq_one_of_pow {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {s : Ω} {n : ℕ} (a : O.valuation s ≤ 1) (b : O.valuation (1 - s ^ n) = 1) : O.valuation (1 - s) = 1 := by
  refine (O.valuation.map_sub_le (map_one _).le a).eq_of_not_lt fun l => b.not_lt ?_
  rw [← mul_neg_geom_sum, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le l (O.valuation.map_sum_le fun i _ => by rw [map_pow]; exact pow_le_one₀ zero_le a)
variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
omit [CharZero k] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] in
theorem geometric_pow_fix_root {γ : Ω ≃ₐ[RatFunc k] Ω} (m : γ ∈ Geo k Ω) {n : ℕ} (n0 : 0 < n) {r : Ω} (h : γ (r ^ n) = r ^ n) : (γ ^ n) r = r := by
  obtain rfl | r0 := eq_or_ne r 0
  · exact map_zero _
  have e : (γ r / r) ^ n = 1 := by rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ r0)]
  have t : ∀ i : ℕ, (γ ^ i) r = (γ r / r) ^ i * r := fun i => i.rec (by simp) fun i u => by
    rw [pow_succ', AlgEquiv.mul_apply, u, map_mul, map_pow, m _ (.of_pow n0 (e ▸ isAlgebraic_one)), pow_succ, mul_assoc, div_mul_cancel₀ _ r0]
  rw [t, e, one_mul]
theorem fixes_root_of_inL {γ : Ω ≃ₐ[RatFunc k] Ω} (h : InL p k ![0, 1] γ) {N j : ℕ} {r : Ω} (e : (1 - r ^ p ^ j) ^ p ^ N = algebraMap (RatFunc k) Ω RatFunc.X) : γ r = r := by
  have pp := fun n => pow_pos (Fact.out : p.Prime).pos n
  have := LineInertia.isGalois_ratFunc_closure (K := k) (Ω := Ω)
  have : CompactSpace (Geo k Ω) := isCompact_iff_compactSpace.1 LineInertia.ge_geo_closed.isCompact
  let S := MulAction.stabilizer (Geo k Ω) r
  have o : IsOpen (S : Set (Geo k Ω)) := ((LineInertia.ge_ev_lc r).isOpen_fiber r).preimage continuous_subtype_val
  have := S.quotient_finite_of_isOpen o
  have := S.finiteIndex_of_finite_quotient
  refine S.normalCore_le (h.2 S.normalCore inferInstance (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (S.normalCore_isClosed (S.isClosed_of_isOpen o)))
    (IsPGroup.iff_card.1 fun x => x.inductionOn fun x => ⟨N + j, (QuotientGroup.eq_one_iff (x ^ p ^ (N + j))).2 fun y => ?_⟩) fun δ ⟨O, a, a1, a2, a3⟩ y => ?_)
  swap
  · rw [← conj_pow, pow_add, pow_mul]
    exact geometric_pow_fix_root (pow_mem (y * x * y⁻¹).2 _) (pp j) (by simpa only [map_sub, map_one, sub_right_inj] using geometric_pow_fix_root (r := 1 - r ^ p ^ j) (y * x * y⁻¹).2 (pp N) (e ▸ AlgEquiv.commutes _ _))
  replace e : (1 - y.1⁻¹ r ^ p ^ j) ^ p ^ N = algebraMap (RatFunc k) Ω RatFunc.X := by simpa using congrArg (y.1⁻¹ :) e
  have b := valuation_X_sub_eq_one_of_ne a1 isAlgebraic_zero (by simpa using a2 0)
  rw [sub_zero, ← e] at b
  have c := inertia_fixes_root_of_fixed_unit₂ a1.2.1 (comap_ne_top_of_isPlaceOverPoint a1) a3 (pp j) (w := y.1⁻¹ r) (by
    simpa using valuation_one_sub_eq_one_of_pow (valuation_eq_one_of_pow₄ (pp N) b).le (e ▸ (O.valuation.map_sub_swap _ _).trans (valuation_X_sub_eq_one_of_ne a1 isAlgebraic_one (by simpa using a2 1))))
    (by simpa using inertia_fixes_root_of_fixed_unit₂ a1.2.1 (comap_ne_top_of_isPlaceOverPoint a1) a3 (pp N) b (e ▸ AlgEquiv.commutes _ _))
  exact (congrArg y.1 c).trans (y.1.apply_symm_apply r)
theorem exists_cusp_inertia_lift {E : Type} [Group E] [TopologicalSpace E] [Pf E] {pr : E →* AbsGaloisGroup₂ k} {π : (Ω ≃ₐ[RatFunc k] Ω) →* E} (p1 : Continuous π) (p2 : Function.Surjective π)
    (p3 : ∀ γ, π γ ∈ pr.ker ↔ γ ∈ Geo k Ω) {ε : ℕ+ → Ω} (e1 : ∀ M : ℕ+, IsPrimitiveRoot (ε M) M) (e2 : ∀ M N : ℕ+, ε (M * N) ^ (N : ℕ) = ε M) (c : Multiplicative ℤ_[p] →ₜ* pr.ker)
    (l : pr.ker →* Multiplicative ℤ_[p]) (l1 : ∀ t, l (c t) = t) (l2 : ∀ g, Commute g (c (ofAdd 1)) → ∃ t, g = c t) (b : k) {h : ℤ_[p]ˣ}
    (H : ∀ ν, Can k ε (algebraMap k Ω b) ν → CjP p pr (c (ofAdd 1)) h (π ν)) : ∃ O ν, IsPlaceOverPoint k O (algebraMap k Ω b) ∧ Ine k O ν ∧ π ν = c (ofAdd 1) ∧
      ∀ e, MulAut.conjNormal e (c (ofAdd 1)) = c (ofAdd 1) → ∃ γ, π γ = e ∧ ∀ z, z ∈ O ↔ γ z ∈ O := by
  have := LineInertia.isGalois_ratFunc_closure (K := k) (Ω := Ω)
  obtain ⟨O, ν, a1, a2, a3, a4⟩ := exists_canonical_inertia_generator_at_point e1 e2 b
  obtain ⟨f, _, ⟨c', u, v, rfl⟩, w⟩ := H ν ⟨O, a1, a2, a4⟩
  obtain rfl := continuous_hom_padicInt_ext_one c' c.toMonoidHom u c.continuous v
  obtain ⟨φ, m⟩ := p2 f
  have i : ∀ γ, Ine k (O.comap φ.toRingHom) γ ↔ Ine k O (φ * γ * φ⁻¹) := fun γ => and_congr ⟨fun y => conj_mem_geometricGroup₂ y φ, fun y => show γ ∈ Geo k Ω by simpa [mul_assoc] using conj_mem_geometricGroup₂ y φ⁻¹⟩
    (φ.surjective.forall.trans (by simp)).symm
  have b1 : IsPlaceOverPoint k (O.comap φ.toRingHom) (algebraMap k Ω b) := ⟨a1.1, fun c => show φ _ ∈ O from ((φ.restrictScalars k).commutes c).symm ▸ a1.2.1 c, (ValuationSubring.mem_nonunits_iff _).2
    ((valuation_map_lt_one_iff₆ φ.toRingHom (fun _ => .rfl) _).1 (by simpa [show φ _ = _ from (φ.restrictScalars k).commutes b] using O.mem_nonunits_iff.1 a1.2.2))⟩
  generalize O.comap φ.toRingHom = W at i b1
  have b2 : ∀ t, ∃ γ, Ine k W γ ∧ π γ = c t := fun t => by
    simpa using PadicInt.denseRange_natCast.induction_on (p := fun t => (c (ofAdd (h.1 * t))).1 ∈ π '' {γ | Ine k W γ}) (h⁻¹.1 * t.toAdd)
      (((LineInertia.isClosed_setOf_inertia W).isCompact.image p1).isClosed.preimage (by fun_prop)) fun n => ⟨(φ⁻¹ * ν * φ) ^ n, (LineInertia.placeInertiaSubgroup k W).pow_mem (x := φ⁻¹ * ν * φ) ((i _).2 (by simpa [mul_assoc] using a2)) n, by
        simp [w, m, mul_assoc, mul_comm h.1, ← nsmul_eq_mul]⟩
  have b3 : ∀ γ, Ine k W γ → ∃ t, (c t).1 = π γ := fun γ y => by
    simpa [mul_assoc] using Subgroup.topologicalClosure_minimal _ (t := (pr.ker.subtype.comp c.toMonoidHom).range.comap (π.comp (MulAut.conj φ⁻¹).toMonoidHom))
      (Subgroup.zpowers_le.2 ⟨ofAdd h.1, by simp [w, m, mul_assoc]⟩) ((isCompact_range (continuous_subtype_val.comp c.continuous)).isClosed.preimage
        (p1.comp ((continuous_const.mul continuous_id).mul continuous_const))) ((a3 _).1 ((i γ).1 y))
  obtain ⟨μ, d1, d2⟩ := b2 (ofAdd 1)
  refine ⟨W, μ, b1, d1, d2, fun e y => ?_⟩
  obtain ⟨τ, rfl⟩ := p2 e
  obtain ⟨δ, g1, g2⟩ := LineInertia.ge_dec k Ω W b τ b1
  obtain ⟨q, z⟩ : ∃ q : pr.ker, q.1 = π (τ * δ⁻¹) := ⟨⟨_, (p3 _).2 fun z a => (g2 _ (a.algHom (δ⁻¹.restrictScalars k).toAlgHom)).symm.trans (δ.apply_symm_apply z)⟩, rfl⟩
  obtain ⟨t, x⟩ := b3 _ (inertia_conj_of_stabilizes g1 d1)
  have x' : q * c t * q⁻¹ = c (ofAdd 1) := y ▸ Subtype.ext (by simp [z, x, d2, mul_assoc])
  obtain rfl : t = ofAdd 1 := by simpa [l1] using congrArg l x'
  obtain ⟨t, rfl⟩ := l2 q (mul_inv_eq_iff_eq_mul.1 x')
  obtain ⟨η, j1, j2⟩ := b2 t
  exact ⟨η * δ, by simp [j2, z], fun z => (g1 z).trans (j1.2 _)⟩
end ProPGrothendieck.KummerCharacters₂

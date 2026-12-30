import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Kummer.UnramifiedClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.InfinitelyDivisibleElements.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.ValuationRings

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField Polynomial ProPGrothendieck.MeasureValuedCocycles
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {a b : F ≃ₐ[k] F} {n : ℕ} {y z c : F}
theorem exists_rootOfUnity_mul_of_pow_eq₂ (n0 : n ≠ 0) (h : z ^ n = y ^ n) : ∃ c, c ^ n = 1 ∧ z = c * y := by
  obtain rfl | o := eq_or_ne y 0
  · exact ⟨1, by simp, by simpa [n0] using h⟩
  exact ⟨z / y, by rw [div_pow, h, div_self (pow_ne_zero _ o)], (div_mul_cancel₀ _ o).symm⟩
theorem exists_rootOfUnity_apply_eq_mul₂ (n0 : n ≠ 0) (h : a (y ^ n) = y ^ n) : ∃ c, c ^ n = 1 ∧ a y = c * y := exists_rootOfUnity_mul_of_pow_eq₂ n0 (by rw [← map_pow, h])
theorem apply_eq_mul_of_pow_eq (n0 : n ≠ 0) (f : ∀ c, c ^ n = 1 → a c = c) (h : z ^ n = y ^ n) (e : a y = c * y) : a z = c * z := by
  obtain ⟨d, d1, rfl⟩ := exists_rootOfUnity_mul_of_pow_eq₂ n0 h
  rw [map_mul, f d d1, e]; ring
theorem commute_on_root_of_fix_rootsOfUnity (n0 : n ≠ 0) (f : ∀ c, c ^ n = 1 → a c = c) (g : ∀ c, c ^ n = 1 → b c = c) (h : a (y ^ n) = y ^ n) (i : b (y ^ n) = y ^ n) : a (b y) = b (a y) := by
  obtain ⟨c, c1, e⟩ := exists_rootOfUnity_apply_eq_mul₂ n0 h
  obtain ⟨d, d1, e'⟩ := exists_rootOfUnity_apply_eq_mul₂ n0 i
  rw [e, e', map_mul, map_mul, f d d1, g c c1, e, e']; ring
theorem pow_apply_eq_pow_mul_of_eigen (f : a c = c) (e : a y = c * y) (i : ℕ) : (a ^ i) y = c ^ i * y := by
  induction i with
  | zero => simp
  | succ i h => rw [pow_succ', AlgEquiv.mul_apply, h, map_mul, map_pow, f, e]; ring
theorem pow_fix_root_of_fix_rootsOfUnity (n0 : n ≠ 0) (f : ∀ c, c ^ n = 1 → a c = c) (h : a (y ^ n) = y ^ n) : (a ^ n) y = y := by
  obtain ⟨c, c1, e⟩ := exists_rootOfUnity_apply_eq_mul₂ n0 h
  rw [pow_apply_eq_pow_mul_of_eigen (f c c1) e, c1, one_mul]
theorem apply_eq_pow_mul_of_prod_roots [IsAlgClosed F] [CharZero F] {q : ℕ} (n0 : n ≠ 0) (q0 : q ≠ 0) (f : ∀ c, c ^ q = 1 → a c = c) (h : ∀ w, (1 - w ^ q) ^ n = 1 - y ^ q → a w = c * w) : a y = c ^ n * y := by
  have := NeZero.mk n0
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F n
  obtain ⟨α, e⟩ := IsAlgClosed.exists_pow_nat_eq (1 - y ^ q) n0.bot_lt
  choose w u using fun i : ℕ => IsAlgClosed.exists_pow_nat_eq (1 - ζ ^ i * α) q0.bot_lt
  have := congrArg (eval 1) (X_pow_sub_C_eq_prod hζ n0.bot_lt e)
  refine apply_eq_mul_of_pow_eq q0 f (y := ∏ i ∈ Finset.range n, w i) (by simpa [← Finset.prod_pow, u, eval_prod] using this) ?_
  rw [map_prod, Finset.prod_congr rfl fun i _ => h (w i) (by rw [u, sub_sub_cancel, mul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_mul, e]), Finset.prod_mul_distrib]
  simp
theorem sq_eq_one_of_three_points_equidistant [CharZero F] {ζ ε δ : F} (f : IsOfFinOrder ζ) (g : IsOfFinOrder ε) (h : IsOfFinOrder δ) (y0 : y ≠ 0) (u : 1 - ζ * y = ε * (1 - y)) (v : 1 - ζ ^ 2 * y = δ * (1 - y)) : ζ ^ 2 = 1 := by
  have i : ∀ x : F, IsOfFinOrder x → IsIntegral ℚ x := fun x a => let ⟨n, n0, e⟩ := a.exists_pow_eq_one; .of_pow n0 (e ▸ isIntegral_one)
  have : FiniteDimensional ℚ (adjoin ℚ {ζ, ε, δ}) := finiteDimensional_adjoin (by rintro x (rfl | rfl | rfl) <;> exact i _ ‹_›)
  let φ : adjoin ℚ {ζ, ε, δ} →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have k : ∀ w : adjoin ℚ {ζ, ε, δ}, IsOfFinOrder w.1 → starRingEnd ℂ (φ w) * φ w = 1 := fun w h => by
    obtain ⟨n, n0, e⟩ := h.exists_pow_eq_one
    rw [mul_comm, Complex.mul_conj, (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) n0.ne').1 (by rw [← map_pow, ← map_pow, show w ^ n = 1 from Subtype.ext e, map_one, map_one]), Complex.ofReal_one]
  let a : adjoin ℚ {ζ, ε, δ} := ⟨ζ, subset_adjoin _ _ (by simp)⟩
  let b : adjoin ℚ {ζ, ε, δ} := ⟨ε, subset_adjoin _ _ (by simp)⟩
  let c : adjoin ℚ {ζ, ε, δ} := ⟨δ, subset_adjoin _ _ (by simp)⟩
  have r : φ ((b - 1) * (c - a ^ 2)) = φ ((c - 1) * (b - a)) := congrArg φ (Subtype.ext (show (ε - 1) * (δ - ζ ^ 2) = (δ - 1) * (ε - ζ) by linear_combination (ε - ζ) * v - (δ - ζ ^ 2) * u))
  have s := congrArg (starRingEnd ℂ) r
  have ka := k a f
  have kb := k b g
  have kc := k c h
  simp only [map_mul, map_sub, map_pow, map_one] at r s
  have : (ζ - 1) * (δ - 1) * (ε - ζ) = 0 := congrArg Subtype.val (φ.injective (show φ ((a - 1) * (c - 1) * (b - a)) = φ 0 by
    simp only [map_mul, map_sub, map_one, map_zero]; grind))
  grind
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem cyclotomic_eq_one_iff_fix_rootsOfUnity {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed F] [CharZero F] {s : F ≃ₐ[k] F} : cy p k F s = 1 ↔ ∀ m (z : F), z ^ p ^ m = 1 → s z = z := MarkedSurfaceGroups.cyclotomicCharacter_eq_one_iff _
theorem isOfFinOrder_of_roots_fixed_over_cyclotomic (U : OpenSubgroup ((PadicAlgCl p) ≃ₐ[ℚ_[p]] (PadicAlgCl p))) {x : (PadicAlgCl p)} (x0 : x ≠ 0) (u : ∀ τ ∈ U, τ x = x) (h : ∀ n, ∃ y, y ^ p ^ n = x ∧ ∀ τ ∈ U, cy p _ _ τ = 1 → τ y = y) : IsOfFinOrder x := by
  choose y h b using h
  by_cases c : ∀ σ ∈ U, cy p _ _ σ = 1
  · exact HyperbolicCurves.isOfFinOrder_of_forall_fixed_root U x0 fun n => ⟨y n, fun τ t => b n τ t (c τ t), h n⟩
  push Not at c
  obtain ⟨σ, s, c⟩ := c
  obtain ⟨m, e⟩ := AbsoluteGenusZero.exists_bezout_one_sub_toZModPow (v := (cy p _ _ σ).1) (by simpa using c)
  refine (HyperbolicCurves.isOfFinOrder_of_forall_fixed_root U (pow_ne_zero (p ^ m) x0) fun n => ?_).of_pow (NeZero.ne _)
  obtain ⟨d, k, e⟩ := e n
  have y0 : y n ≠ 0 := fun z => x0 (by rw [← h n, z, zero_pow (NeZero.ne _)])
  have a : ∀ τ ∈ U.toSubgroup, τ (y n ^ p ^ n) = y n ^ p ^ n := fun τ t => by rw [h n]; exact u τ t
  refine ⟨(σ (y n) / y n ^ (PadicInt.toZModPow n (cy p _ _ σ).1).val) ^ d * x ^ k, fun τ t => by rw [map_mul, map_zpow₀, map_zpow₀, AbsoluteGenusZero.sa_fix _ s y0 a (b n) rfl τ t, u τ t], ?_⟩
  rw [mul_pow, ← zpow_natCast (_ ^ d), zpow_comm, zpow_natCast, div_pow, ← map_pow, a σ s, pow_right_comm, h n, ← zpow_natCast x (p ^ m), ← e,
    zpow_add₀ x0, zpow_mul, zpow_mul, zpow_sub₀ x0, zpow_one, zpow_natCast, zpow_natCast]
theorem exists_two_local_elements_moving_roots (o : p ≠ 2) {x : (PadicAlgCl p)} (x0 : x ≠ 0) (u : ∀ τ : (PadicAlgCl p) ≃ₐ[ℚ_[p]] (PadicAlgCl p), τ x = x) (f : ¬ IsOfFinOrder x) :
    (∃ σ, cy p ℚ_[p] (PadicAlgCl p) σ = 1 ∧ ∃ m η, η ^ p ^ m = x ∧ σ η ≠ η) ∧ ∃ σ, cy p ℚ_[p] (PadicAlgCl p) σ = 1 ∧ (∀ m η, η ^ p ^ m = x → σ η = η) ∧ ∃ m k w, (1 - w ^ p ^ k) ^ p ^ m = x ∧ σ w ≠ w := by
  have rt := fun (z : (PadicAlgCl p)) n => IsAlgClosed.exists_pow_nat_eq z (NeZero.pos (p ^ n))
  have A : ∃ σ, cy p ℚ_[p] (PadicAlgCl p) σ = 1 ∧ ∃ m η, η ^ p ^ m = x ∧ σ η ≠ η := by
    by_contra! h
    exact f (isOfFinOrder_of_roots_fixed_over_cyclotomic ⊤ x0 (fun τ _ => u τ) fun n => (rt x n).imp fun y e => ⟨e, fun τ _ c => h τ c n y e⟩)
  refine ⟨A, ?_⟩
  obtain ⟨g, g1, m, η, e, mv⟩ := A
  by_contra! h
  have n1 : ∀ η : (PadicAlgCl p), η ^ p ^ m = x → 1 - η ≠ 0 := fun η e z => f (by rw [← e, ← sub_eq_zero.1 z, one_pow]; exact IsOfFinOrder.one)
  have ge : ∀ η : (PadicAlgCl p), η ^ p ^ m = x → g η ^ p ^ m = x := fun η e => by rw [← map_pow, e, u]
  have B : ∀ η : (PadicAlgCl p), η ^ p ^ m = x → IsOfFinOrder ((1 - g η) / (1 - η)) := fun η e => by
    let S : (PadicAlgCl p) → OpenSubgroup ((PadicAlgCl p) ≃ₐ[ℚ_[p]] (PadicAlgCl p)) := fun z => ⟨_, stabilizer_isOpen_of_isIntegral z⟩
    refine isOfFinOrder_of_roots_fixed_over_cyclotomic (S η ⊓ S (g η)) (div_ne_zero (n1 _ (ge η e)) (n1 η e)) (fun τ t => by rw [map_div₀, map_sub, map_sub, map_one, show τ η = η from t.1, show τ (g η) = g η from t.2]) fun k => ?_
    obtain ⟨w, a⟩ := rt (1 - η) k
    refine ⟨g w / w, by rw [div_pow, ← map_pow, a, map_sub, map_one], fun τ t c => ?_⟩
    have := h ((g * τ)⁻¹ * (τ * g)) (by simp [g1, c]) (fun n z b => (g * τ).symm_apply_eq.2
      (commute_on_root_of_fix_rootsOfUnity (NeZero.ne _) (cyclotomic_eq_one_iff_fix_rootsOfUnity.1 c n) (cyclotomic_eq_one_iff_fix_rootsOfUnity.1 g1 n) (b ▸ u _) (b ▸ u _))) m k w (by rw [a, sub_sub_cancel, e])
    obtain ⟨l, l1, b⟩ := exists_rootOfUnity_apply_eq_mul₂ (a := τ) (y := w) (NeZero.ne (p ^ k)) (by rw [a, map_sub, map_one, show τ η = η from t.1])
    rw [map_div₀, show τ (g w) = g (τ w) from (g * τ).symm_apply_eq.1 this, b, map_mul, cyclotomic_eq_one_iff_fix_rootsOfUnity.1 g1 k l l1, mul_div_mul_left]
    rintro rfl
    exact zero_ne_one ((zero_pow (NeZero.ne _)).symm.trans l1)
  obtain ⟨ζ, z1, z⟩ := exists_rootOfUnity_apply_eq_mul₂ (a := g) (y := η) (NeZero.ne (p ^ m)) (e ▸ u _)
  have := sq_eq_one_of_three_points_equidistant (isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, z1⟩) (B η e) ((B η e).mul (B _ (ge η e))) (y := η) (fun z => x0 (by rw [← e, z, zero_pow (NeZero.ne _)]))
    (by rw [div_mul_cancel₀ _ (n1 η e), z]) (by
      rw [mul_right_comm, div_mul_cancel₀ _ (n1 η e), mul_div_cancel₀ _ (n1 _ (ge η e)), z, map_mul, cyclotomic_eq_one_iff_fix_rootsOfUnity.1 g1 m ζ z1, z]; ring)
  obtain ⟨i, hi⟩ := (hp.out.odd_of_ne_two o).pow (n := m)
  rw [hi, pow_succ, pow_mul, this, one_pow, one_mul] at z1
  exact mv (by rw [z, z1, one_mul])
section
variable {Ω k : Type} [Field Ω] [Field k] [CharZero k] {V : ValuationSubring Ω} (e : V →+* k) (hk : ∀ y, e y = 0 ↔ V.valuation y < 1) (σ : k →+* k)
theorem mem_valuationSubring_of_pow_mem₂ {y : Ω} {n : ℕ} (n0 : n ≠ 0) (h : y ^ n ∈ V) : y ∈ V := by
  rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff n0, V.valuation_le_one_iff] at h
theorem eq_of_pow_eq_of_residue_eq {y z : V} {n : ℕ} (n0 : n ≠ 0) (h : y ^ n = z ^ n) (a : e y = e z) (o : e z ≠ 0) : y = z := by
  have := geom_sum₂_mul y z n
  rw [h, sub_self, mul_eq_zero, sub_eq_zero] at this
  refine this.resolve_left fun s => ?_
  have := congrArg e s
  rw [e.map_geom_sum₂, a, geom_sum₂_self, map_zero] at this
  simp [n0, o] at this
omit [CharZero k] in
theorem exists_root_lift_residue [IsAlgClosed Ω] {a : V} {n : ℕ} (n0 : n ≠ 0) {z : k} (h : z ^ n = e a) : ∃ y, y ^ n = a ∧ e y = z := by
  obtain ⟨y, hy, u⟩ := MarkedExtensions₂.M.exists_root_lift_of_monic V e z _ (X ^ n - C a) (monic_X_pow_sub_C _ n0) rfl (by simp [eval₂_sub, h])
  exact ⟨y, by simpa [sub_eq_zero] using hy, u⟩
include hk
theorem residue_fixed_of_mem_adjoin [Algebra ℚ Ω] {t : V} (h : σ (e t) = e t) (y : V) (m : y.1 ∈ ℚ⟮t.1⟯) : σ (e y) = e y := by
  classical
  have c : ∀ q : ℚ, algebraMap ℚ Ω q ∈ V := fun q => by
    obtain ⟨i, -⟩ := MarkedExtensions₂.M.exists_inv_mem_map_eq_inv V e hk q.den (by simp)
    rw [← q.num_div_den, div_eq_mul_inv, map_mul, map_inv₀, map_intCast, map_natCast]
    exact mul_mem (intCast_mem _ _) i
  let φ : ℚ[X] →+* V := eval₂RingHom ((algebraMap ℚ Ω).codRestrict V c) t
  have a : ∀ f, (φ f : Ω) = aeval t.1 f := fun f => hom_eval₂ f _ V.subtype t
  have b : ∀ f, σ (e (φ f)) = e (φ f) := DFunLike.congr_fun (ringHom_ext' (f := σ.comp (e.comp φ)) (g := e.comp φ) (RingHom.ext_rat _ _) (by simp [φ, h]))
  obtain ⟨r, s, u⟩ := (mem_adjoin_simple_iff _ _).1 m
  obtain ⟨r', s', h1, h2, h3⟩ := extract_gcd r s
  obtain rfl | y0 := eq_or_ne y 0
  · simp
  have s0 : aeval t.1 s ≠ 0 := fun z => y0 (Subtype.ext (by rw [u, z, div_zero]; rfl))
  rw [eq_div_iff s0] at u
  generalize gcd r s = d at h1 h2
  subst h1 h2
  rw [map_mul] at s0
  have v : y * φ s' = φ r' := Subtype.ext (mul_left_cancel₀ (left_ne_zero_of_mul s0) (by rw [MulMemClass.coe_mul, a, a, ← map_mul, ← u, map_mul]; ring))
  have w := congrArg e v
  have w' := congrArg σ w
  rw [map_mul] at w
  rw [map_mul, map_mul, b, b, ← w] at w'
  refine mul_right_cancel₀ (fun z => ?_) w'
  have := ((gcd_isUnit_iff _ _).1 h3).map (e.comp φ)
  simp [← w, z] at this
omit [CharZero k] in
theorem exists_lift_residue_automorphism {L : Type} [Field L] [Algebra L Ω] [IsGalois L Ω] [IsAlgClosed Ω] (h : ∀ y : V, (∃ a, algebraMap L Ω a = y) → σ (e y) = e y) :
    ∃ γ : Ω ≃ₐ[L] Ω, ∀ y : V, ∃ m : γ y ∈ V, e ⟨γ y, m⟩ = σ (e y) := by
  let F := MarkedExtensions₂.M.baseResidueField₂ V e Ω hk
  let r : V →+* F := e.codRestrict F fun y => ⟨y, ⟨y, rfl⟩, rfl⟩
  have su : Function.Surjective r := fun ⟨_, y, _, a⟩ => ⟨y, Subtype.ext a⟩
  have hr : ∀ y, r y = 0 ↔ V.valuation y < 1 := fun y => Subtype.ext_iff.trans (hk y)
  obtain ⟨al, li⟩ := MarkedExtensions₂.M.isAlgebraic_baseResidueField_and_exists_lift (L := L) V r hr su
  have fx : ∀ a : MarkedExtensions₂.M.baseResidueField₂ V r L hr, σ a.1.1 = a.1.1 := fun ⟨_, y, a, rfl⟩ => h y a
  have st : ∀ z : F, σ z ∈ F := fun z => by
    obtain ⟨f, mo, a⟩ := (al.1 z).isIntegral
    obtain ⟨q, b, -, hq⟩ := lifts_and_natDegree_eq_and_monic ((mem_lifts _).2 (map_surjective r su (f.map (algebraMap _ F)))) (mo.map _)
    obtain ⟨y, -, u⟩ := MarkedExtensions₂.M.exists_root_lift_of_monic V e (σ z) _ q hq rfl (by
      have := congrArg (σ.comp F.subtype) a
      rw [hom_eval₂, map_zero, show (σ.comp F.subtype).comp (algebraMap _ F) = F.subtype.comp (algebraMap _ F) from RingHom.ext fx, ← eval₂_map, ← b, eval₂_map] at this
      exact this)
    exact u ▸ (r y).2
  let s : F →ₐ[MarkedExtensions₂.M.baseResidueField₂ V r L hr] F := { (σ.comp F.subtype).codRestrict F st with commutes' := fun a => Subtype.ext (fx a) }
  obtain ⟨g, kp, a⟩ := li (.ofBijective s (Algebra.IsAlgebraic.algHom_bijective s))
  refine ⟨g, fun y => ⟨(kp _).2 y.2, ?_⟩⟩
  obtain ⟨z, w, b, c, d⟩ := a (r y)
  have : r (⟨g y, (kp _).2 y.2⟩ - w) = 0 := (hr _).2 (by
    rw [AddSubgroupClass.coe_sub, b, ← map_sub]
    exact (FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V g kp _).trans_lt ((hr (y - z)).1 (by rw [map_sub, c, sub_self])))
  rw [map_sub, sub_eq_zero, d] at this
  exact congrArg Subtype.val this
end
end ProPGrothendieck.FourPuncturedLine

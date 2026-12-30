import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ThreeDistances
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.FixedRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Assembly

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.MarkedLine
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω} {V : ValuationSubring Ω} {e : V →+* PadicAlgCl p} {x : ℚ_[p]}
theorem pl_and_valuation_mul_one_sub_eq_one (tr : Transcendental ℚ t) (h : IsPadicPlaceAtPoint t V e x) (a : IsAlgebraic ℚ x) : IsPlaceTrivialOnConstants ℚ V ∧ V.valuation (t * (1 - t)) = 1 := by
  obtain ⟨h0, h1, h2, m, h3⟩ := h
  have : CharZero Ω := algebraRat.charZero _
  have u : ∀ y : V, e y ≠ 0 → V.valuation y = 1 := fun y o => (V.valuation_le_one y).eq_of_not_lt (mt (h2 y).2 o)
  refine ⟨⟨fun o => ?_, fun y b => ?_⟩, u (⟨t, m⟩ * (1 - ⟨t, m⟩)) (by
    rw [map_mul, map_sub, map_one, h3, ← map_one (algebraMap ℚ_[p] _), ← map_sub, ← map_mul, map_ne_zero]
    exact mul_ne_zero h0 (sub_ne_zero.2 h1.symm))⟩
  · obtain ⟨f, f0, f1⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 a
    have := (h2 (Polynomial.aeval ⟨t, m⟩ f)).1 (by
      rw [← show _ = e _ from Polynomial.aeval_algHom_apply e.toIntAlgHom _ f, show e.toIntAlgHom _ = (algebraMap ℚ_[p] _).toIntAlgHom x from h3, Polynomial.aeval_algHom_apply, f1, map_zero])
    exact tr ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).1 ⟨f, f0, by
      have a := Polynomial.aeval_algHom_apply V.subtype.toIntAlgHom (⟨t, m⟩ : V) f
      have b := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 this).resolve_right (by simp [o])
      exact a.trans b⟩)
  obtain ⟨N, n0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 b).exists_integral_multiple
  have i : V.valuation (N • y) ≤ 1 := (Valuation.valuationSubring.integers V.valuation).mem_of_integral i.tower_top
  rwa [zsmul_eq_mul, map_mul, show V.valuation (N : Ω) = 1 from u N (by simpa), one_mul, V.valuation_le_one_iff] at i
end
theorem exists_place_conj_by_algEquiv {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) (δ : Ω ≃ₐ[L] Ω) : ∃ W, IsPlaceTrivialOnConstants K W ∧ ∀ y, δ y ∈ W ↔ y ∈ V :=
  ⟨_, place_comap_algEquiv_symm (δ.restrictScalars K) v, by simp⟩
theorem algebraicPointRationality_holds (p : ℕ) [Fact p.Prime] : AlgebraicPointRationality p := by
  intro Ω _ _ t _ S V e x p2 tr _ sc h _ _ a X j S' o hS ne
  have : CharZero Ω := algebraRat.charZero _
  have := isAlgClosure_algebraicClosure_rat Ω
  have := IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ Ω)
  obtain ⟨v, vt⟩ := pl_and_valuation_mul_one_sub_eq_one tr h a
  obtain ⟨ζ, z⟩ := (rootsOfUnity_holds p Ω).1
  obtain ⟨-, re, cj⟩ := kummerCharactersInertiaOnLine_of_padicPowers padicPowers_holds₄ rootsOfUnity_holds p ℚ Ω ℚ⟮t⟯ (AdjoinSimple.gen ℚ t) ζ rfl (fun o => tr (isAlgebraic_iff.1 o :)) z
  have al : ∀ c : algebraicClosure ℚ Ω, IsAlgebraic ℚ c.1 := fun c => mem_algebraicClosure_iff.1 c.2
  replace re : ∀ y, V.valuation y = 1 → ∃ c : algebraicClosure ℚ Ω, V.valuation (y - c) < 1 := fun y m =>
    let ⟨c, c1, c2⟩ := (re V v).1 y ((V.valuation_le_one_iff _).1 m.le); ⟨⟨c, mem_algebraicClosure_iff.2 c1⟩, c2⟩
  have un : ∀ {y} {c d : algebraicClosure ℚ Ω}, V.valuation (y - c) < 1 → V.valuation (y - d) < 1 → c = d := fun {y c d} a b =>
    Subtype.ext (sub_eq_zero.1 (isAlgebraic_eq_zero_of_valuation_lt_one v ((al c).sub (al d)) (by simpa using V.valuation.map_sub_lt b a)))
  have mu : ∀ {y} (d : algebraicClosure ℚ Ω) {c : algebraicClosure ℚ Ω}, V.valuation (y - c) < 1 → V.valuation (d * y - (d * c :)) < 1 := fun d c a => by
    rw [MulMemClass.coe_mul, ← mul_sub, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (v.2 _ (al d)))).trans_lt a
  have pw : ∀ {y} m {c : algebraicClosure ℚ Ω}, V.valuation (y - c) < 1 → V.valuation (y ^ m - (c ^ m :)) < 1 := fun m c a => valuation_pow_sub_pow_lt_one₄ m (v.2 _ (al c)) a
  have nz : ∀ {y} {c : algebraicClosure ℚ Ω}, V.valuation y = 1 → V.valuation (y - c) < 1 → c ≠ 0 := fun a b o => by simp [o, a] at b
  have li : ∀ σ, ∃ γ ∈ S, X.M.π (j γ) = σ := fun σ => by
    obtain ⟨y, rfl⟩ := X.M.surj σ
    obtain ⟨y, rfl⟩ := o.2.1 y
    have := Ge_normal₃ ℚ⟮t⟯
    obtain ⟨s, s1, g, g1, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (sc.2.2.1.ge (Subgroup.mem_top y))
    exact ⟨s, s1, by rw [map_mul, map_mul, (mem_geometric_iff_projection_eq_one o).1 g1, mul_one]⟩
  obtain ⟨x0, hx⟩ := re t (HyperbolicCurves.valuation_mul_one_sub_eq_one_iff.1 vt).1
  have A : ∀ δ ∈ S, X.M.π (j δ) x0 = x0 → cy p ℚ _ (X.M.π (j δ)) = 1 → ∀ ε ≤ 1, ∀ n, ∀ r ∈ shiftedRootSet p t ε n, ∀ c : algebraicClosure ℚ Ω, V.valuation (r - c) < 1 →
      V.valuation (δ r - X.M.π (j δ) c) < 1 := fun δ d f k ε b n r m c l => by
    obtain ⟨W, w1, w2⟩ := exists_place_conj_by_algEquiv v δ
    obtain ⟨g, q⟩ := ((cj _ (al x0)).2 V v hx).1 W w1 (by simpa [algEquiv_adjoin_simple_fixes_gen, ← o.2.2.2.1, f] using (ac_lt δ.toRingEquiv w2 _).2 hx)
    have q : ∀ y, (g.1⁻¹ * δ) y ∈ V ↔ y ∈ V := fun y => by simpa [w2] using (q ((g.1⁻¹ * δ) y)).symm
    have w : X.M.π (j (g.1⁻¹ * δ)) = X.M.π (j δ) := by rw [map_mul, map_mul, (mem_geometric_iff_projection_eq_one o).1 (inv_mem g.2), one_mul]
    have := ra_mem.1 (mem_shiftedRootFixingSubgroup_of_mem_kernel (n := n) o tr b (γ := g.1⁻¹ * δ * δ⁻¹) (by rw [map_mul, map_inv]; exact ne δ d _ ((hS _).2 fun y => (q y).2) w k)) _ (map_mem_shiftedRootSet δ m)
    rw [← this, ← w, o.2.2.2.1, ← AlgEquiv.mul_apply, inv_mul_cancel_right, ← map_sub]
    exact (ac_lt (g.1⁻¹ * δ).toRingEquiv q _).2 l
  let φ : algebraicClosure ℚ Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x0).2 fun σ => by
    obtain ⟨γ, g, s⟩ := li σ
    have B : ∀ ε ≤ 1, ∀ u, u ^ p = t → ∀ w w' : algebraicClosure ℚ Ω, V.valuation (u - w) < 1 → V.valuation (γ u - w') < 1 →
        Complex.normSq ((ε : ℕ) - φ w') = Complex.normSq (ε - φ (σ w)) := fun ε b u hu w w' l l' => by
      have m : ε - u ∈ shiftedRootSet p t ε 0 := by simpa [shiftedRootSet]
      replace l : V.valuation (ε - u - (ε - w :)) < 1 := by rw [← Valuation.map_neg]; simpa using l
      replace l' : V.valuation (γ (ε - u) - (ε - w' :)) < 1 := by rw [← Valuation.map_neg]; simpa using l'
      have y0 := (map_ne_zero σ).2 (nz (valuation_shiftedRoot_eq_one b vt m).1 l)
      obtain ⟨k, k0, hk⟩ := kummer_exists_pow_eq_one_of_roots_fixed_cyclotomic (p := p) (T := {x0, σ x0, σ (ε - w), (ε - w') / σ (ε - w)}) (Set.toFinite _) (div_ne_zero (nz (valuation_shiftedRoot_eq_one b vt (map_mem_shiftedRootSet γ m)).1 l') y0) (by simp) fun n => by
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (ε - u) (NeZero.pos (p ^ n))
        have m' : r ∈ shiftedRootSet p t ε n := by simpa [shiftedRootSet, hr]
        obtain ⟨c, c1⟩ := re _ (valuation_shiftedRoot_eq_one b vt m').1
        obtain ⟨c', c2⟩ := re _ (valuation_shiftedRoot_eq_one b vt (map_mem_shiftedRootSet γ m')).1
        refine ⟨c' / σ c, by rw [div_pow, ← map_pow, un (pw _ c1) (hr ▸ l), un (pw _ c2) (by rwa [← map_pow, hr])], fun h f i => ?_⟩
        obtain ⟨δ, d, rfl⟩ := li h
        have s' : ∀ z, X.M.π (j (γ⁻¹ * δ * γ)) z = σ.symm (X.M.π (j δ) (σ z)) := fun z => by simp [s]
        have A' := A _ (mul_mem (mul_mem (inv_mem g) d) g) (by rw [s', f _ (by simp), σ.symm_apply_apply]) (by simp [i]) ε b
        have E := A' _ _ m _ l
        rw [s', f _ (by simp), σ.symm_apply_apply] at E
        have E := root_eq_of_pow_eq_of_valuation_sub_lt_one (r' := (γ⁻¹ * δ * γ) u) (r := u) v (NeZero.ne p) (by rw [← map_pow, hu, algEquiv_adjoin_simple_fixes_gen]) (by simpa using (valuation_shiftedRoot_eq_one b vt m).2) (by
          convert V.valuation.map_sub_lt l E using 2
          rw [map_sub, map_natCast]; ring)
        obtain ⟨ξ, e0, e1, e2⟩ := exists_root_of_unity_mul_of_pow_eq_pow (r' := (γ⁻¹ * δ * γ) r) (r := r) (NeZero.ne (p ^ n)) (by rw [← map_pow, hr, map_sub, map_natCast, E])
        obtain ⟨ξ, rfl⟩ : ∃ y : algebraicClosure ℚ Ω, y = ξ := ⟨⟨ξ, mem_algebraicClosure_iff.2 e1⟩, rfl⟩
        have e3 := un (A' _ _ m' _ c1) (e2 ▸ mu ξ c1)
        rw [s', σ.symm_apply_eq, map_mul] at e3
        have e4 : δ (γ r) = σ ξ * γ r := by simpa [← s, o.2.2.2.1] using congrArg γ e2
        rw [map_div₀, e3, un (A δ d (f _ (by simp)) i ε b _ _ (map_mem_shiftedRootSet γ m') _ c2) (e4 ▸ mu _ c2), mul_div_mul_left]
        rintro e5
        simp [show ξ = 0 by simpa using e5, NeZero.ne p] at e0
      have := (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) k0).1 (show Complex.normSq (φ _) ^ k = 1 by rw [← map_pow, ← map_pow, hk, map_one, map_one])
      rw [map_div₀, map_div₀, div_eq_one_iff_eq (by simpa only [map_ne_zero] using y0)] at this
      simpa using this
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos p)
    have hu' : γ u ^ p = t := by rw [← map_pow, hu, algEquiv_adjoin_simple_fixes_gen]
    obtain ⟨w, l⟩ := re u (valuation_eq_one_of_valuation_pow_eq_one (NeZero.ne p) (hu.symm ▸ (HyperbolicCurves.valuation_mul_one_sub_eq_one_iff.1 vt).1 :))
    obtain ⟨w', l'⟩ := re _ (valuation_eq_one_of_valuation_pow_eq_one (NeZero.ne p) (hu'.symm ▸ (HyperbolicCurves.valuation_mul_one_sub_eq_one_iff.1 vt).1 :))
    obtain ⟨η, y⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (algebraicClosure ℚ Ω) p
    have := φ.injective (eq_of_three_normSq_eq (η := φ (σ η)) p2 (by rw [← map_pow, ← map_pow, y.1, map_one, map_one]) (fun u => y.ne_one (Fact.out : p.Prime).one_lt (σ.injective (φ.injective (u.trans (by simp)))))
      (by simpa using B 0 zero_le_one u hu w w' l l') (by simpa using B 1 le_rfl u hu w w' l l')
      (by simpa using B 1 le_rfl (η * u) (by rw [mul_pow, hu, show η.1 ^ p = 1 from congrArg Subtype.val y.1, one_mul]) _ (σ η * w') (mu η l) (by
        rw [map_mul, ← o.2.2.2.1, s]; exact mu _ l')))
    rw [← un (pw p l) (hu.symm ▸ hx :), map_pow, ← this, un (pw p l) (hu.symm ▸ hx :), un (pw p l') (hu'.symm ▸ hx :)]
  obtain ⟨-, -, h2, m, h3⟩ := h
  have E := (h2 (q.den * ⟨t, m⟩ - q.num)).2 (by
    have := mu q.den hx
    rw [← hq, ← map_natCast (algebraMap ℚ _), ← map_mul, Rat.den_mul_eq_num, map_intCast, map_natCast] at this
    simpa using this)
  rw [map_sub, map_mul, h3, map_natCast, map_intCast, sub_eq_zero] at E
  refine ⟨q, mul_left_cancel₀ (Nat.cast_ne_zero.2 q.den_nz) ((algebraMap _ (PadicAlgCl p)).injective ?_)⟩
  rw [map_mul, map_natCast, E, ← Rat.cast_natCast, ← Rat.cast_mul]
  simp
end ProPGrothendieck.FourPuncturedLine

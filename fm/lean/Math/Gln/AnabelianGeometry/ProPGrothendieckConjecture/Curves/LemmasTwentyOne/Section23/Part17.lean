import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField Polynomial ProPGrothendieck.CurveTowers.S ProPGrothendieck.SurfaceActionLimitTower.A
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {D : Derivation k Ω Ω} {W W' : ValuationSubring Ω} {a b c d x y X Y φ ξ η : Ω}
structure w2S (D : Derivation k Ω Ω) (b c d x y : Ω) : Prop where
  eq : y ^ 2 = x ^ 3 + b * x ^ 2 + c * x + d
  dx : D x = 2 * y
  dy : D y = 3 * x ^ 2 + 2 * b * x + c
theorem w2_r (n : x - ξ ≠ 0) (h : φ * (x - ξ) = y + η) (e : y ^ 2 = x ^ 3 + b * x ^ 2 + c * x + d) (e' : η ^ 2 = ξ ^ 3 + b * ξ ^ 2 + c * ξ + d) :
    y = φ * (x - ξ) - η ∧ c = (x - ξ) * (φ ^ 2 - x - 2 * ξ - b) - 2 * φ * η - 3 * ξ ^ 2 - 2 * b * ξ ∧ d = η ^ 2 - ξ ^ 3 - b * ξ ^ 2 - c * ξ := by
  obtain rfl := eq_sub_of_add_eq h.symm
  exact ⟨rfl, mul_left_cancel₀ n (by linear_combination e' - e), by linear_combination -e'⟩
theorem w2_sub (s : w2S D b c d x y) (n : x - ξ ≠ 0) (h : φ * (x - ξ) = y + η) (e : η ^ 2 = ξ ^ 3 + b * ξ ^ 2 + c * ξ + d) (d1 : D ξ = 0) (d2 : D η = 0) (d3 : D b = 0) :
    D φ = x - (φ ^ 2 - x - (ξ + b)) ∧ w2S D b c d (φ ^ 2 - x - (ξ + b)) (-y - φ * (φ ^ 2 - x - (ξ + b) - x)) := by
  obtain ⟨u, v, w⟩ := w2_r n h s.eq e
  have := congrArg D h
  simp only [Derivation.leibniz, map_sub, map_add, d1, d2, s.dx, s.dy, smul_eq_mul] at this
  have f : D φ = x - (φ ^ 2 - x - (ξ + b)) := mul_left_cancel₀ n (by rw [u, v] at this; linear_combination this)
  refine ⟨f, by rw [w, v, u]; ring, ?_, ?_⟩ <;> simp only [sq φ, Derivation.leibniz, map_sub, map_add, map_neg, d1, d3, s.dx, s.dy, f, smul_eq_mul]
  · ring
  · rw [v, u]; ring
theorem w2_two (s : w2S D b c d x y) (s' : w2S D b c d X Y) (n : x - X ≠ 0) (d3 : D b = 0) : ∃ φ ξ η, D ξ = 0 ∧ D η = 0 ∧ η ^ 2 = ξ ^ 3 + b * ξ ^ 2 + c * ξ + d ∧ φ * (x - ξ) = y + η ∧ X = φ ^ 2 - x - (ξ + b) := by
  obtain ⟨φ, h⟩ : ∃ φ, φ * (x - X) = y + Y := ⟨_, div_mul_cancel₀ _ n⟩
  obtain ⟨u, v, w⟩ := w2_r n h s.eq s'.eq
  have := congrArg D h
  simp only [Derivation.leibniz, map_sub, map_add, s.dx, s.dy, s'.dx, s'.dy, smul_eq_mul] at this
  have f : D φ = x - X := mul_left_cancel₀ n (by rw [u, v] at this; linear_combination this)
  refine ⟨φ, φ ^ 2 - x - (X + b), -y - φ * (φ ^ 2 - x - (X + b) - x), ?_, ?_, by rw [w, v, u]; ring, by ring, by ring⟩ <;>
    simp only [sq φ, Derivation.leibniz, map_sub, map_add, map_neg, d3, s.dx, s.dy, s'.dx, f, smul_eq_mul]
  · rw [u]; ring
  · rw [v, u]; ring
theorem w2_i (h : a ∉ W) : a ≠ 0 ∧ W.valuation a⁻¹ < 1 := ⟨fun e => h (e ▸ zero_mem W), (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ W _).2 (.inr (by rwa [inv_inv]))⟩
theorem w2_m (h : W.valuation a < 1) : a ∈ W := (W.valuation_le_one_iff a).1 h.le
theorem w2_sq (h : a ^ 2 ∈ W) : a ∈ W := by
  rwa [← W.valuation_le_one_iff, map_pow, pow_le_one_iff two_ne_zero, W.valuation_le_one_iff] at h
theorem w2_reg (n : x ∉ W) (h : φ * (x - ξ) = y + η) (e : y ^ 2 = x ^ 3 + b * x ^ 2 + c * x + d) (e' : η ^ 2 = ξ ^ 3 + b * ξ ^ 2 + c * ξ + d) (m1 : ξ ∈ W) (m2 : η ∈ W) (m3 : b ∈ W) (m4 : c ∈ W) :
    φ ^ 2 - x - (ξ + b) ∈ W := by
  by_contra o
  obtain ⟨a0, a1⟩ := w2_i (show x - ξ ∉ W from fun m => n (by simpa using add_mem m m1))
  obtain ⟨b0, b1⟩ := w2_i (show φ ^ 2 - x - (ξ + b) - ξ ∉ W from fun m => o (by simpa using add_mem m m1))
  have v := (w2_r a0 h e e').2.1
  have a2 := mul_inv_cancel₀ a0
  have b2 := mul_inv_cancel₀ b0
  generalize (x - ξ)⁻¹ = α, (φ ^ 2 - x - (ξ + b) - ξ)⁻¹ = β at a1 b1 a2 b2
  have a3 := w2_m a1
  have b3 := w2_m b1
  have n3 : (3 : Ω) ∈ W := natCast_mem W 3
  have n2 : (2 : Ω) ∈ W := natCast_mem W 2
  have q := valuation_mul_lt_one_of_mem₈ a1 (add_mem (add_mem (mul_mem b3 b3) (mul_mem a3 b3)) (mul_mem (add_mem (mul_mem n3 m1) m3) (mul_mem a3 (mul_mem b3 b3))))
  rw [show _ * α = (φ * α * β) ^ 2 by linear_combination (-α * β ^ 2) * a2 - α ^ 2 * β * b2, map_pow, pow_lt_one_iff two_ne_zero] at q
  have r := W.valuation.map_add_lt (valuation_mul_lt_one_of_mem₈ q (mul_mem n2 m2)) (valuation_mul_lt_one_of_mem₈ a1 (mul_mem (add_mem (add_mem (mul_mem n3 (pow_mem m1 2)) (mul_mem (mul_mem n2 m3) m1)) m4) b3))
  rw [show _ + _ = (1 : Ω) by linear_combination α * β * v + a2 + (x - ξ) * α * b2, map_one] at r
  exact r.false
theorem w2_z (w : IsPlaceTrivialOnConstants k W) {z : k} (h : W.valuation (algebraMap k Ω z) < 1) : z = 0 := place_residue_unique w (x := algebraMap k Ω z) (by simp) (by simpa using h)
section
variable {b c d u v ξ η : k} (e : y ^ 2 = x ^ 3 + algebraMap k Ω b * x ^ 2 + algebraMap k Ω c * x + algebraMap k Ω d)
include e
theorem w2_val (w : IsPlaceTrivialOnConstants k W) (l : W.valuation (x - algebraMap k Ω u) < 1) (l' : W.valuation (y - algebraMap k Ω v) < 1) : v ^ 2 = u ^ 3 + b * u ^ 2 + c * u + d := by
  have z : ∀ c, W.valuation (algebraMap k Ω c - algebraMap k Ω c) < 1 := fun c => by simp
  have := place_valuation_add_sub_lt_one (place_valuation_add_sub_lt_one (place_valuation_add_sub_lt_one (place_valuation_mul_sub_lt_one w l (place_valuation_mul_sub_lt_one w l l)) (place_valuation_mul_sub_lt_one w (z b) (place_valuation_mul_sub_lt_one w l l))) (place_valuation_mul_sub_lt_one w (z c) l)) (z d)
  rw [show _ + _ = y * y by linear_combination -e] at this
  linear_combination place_residue_unique w (place_valuation_mul_sub_lt_one w l' l') this
theorem w2_pole [CharZero k] (nd : ∀ z, z ^ 3 + b * z ^ 2 + c * z + d = 0 → 3 * z ^ 2 + 2 * b * z + c ≠ 0) (e' : η ^ 2 = ξ ^ 3 + b * ξ ^ 2 + c * ξ + d) (n : x - algebraMap k Ω ξ ≠ 0)
    (h : φ * (x - algebraMap k Ω ξ) = y + algebraMap k Ω η) (w : IsPlaceTrivialOnConstants k W) (l : W.valuation (x - algebraMap k Ω u) < 1) (l' : W.valuation (y - algebraMap k Ω v) < 1) :
    (φ ∉ W ↔ u = ξ ∧ v = η) ∧ (φ ^ 2 - x - (algebraMap k Ω ξ + algebraMap k Ω b) ∈ W ↔ φ ∈ W) := by
  obtain ⟨r1, r2, -⟩ := w2_r n h e (by simpa using congrArg (algebraMap k Ω) e')
  have m := mem_place_of_valuation_sub_lt_one₃ w l
  have p := place_algebraMap_mem w
  refine ⟨⟨fun o => ?_, ?_⟩, fun o => w2_sq (by simpa using add_mem (add_mem o (add_mem (p ξ) (p b))) m), fun o => sub_mem (sub_mem (pow_mem o 2) m) (add_mem (p ξ) (p b))⟩
  · obtain ⟨f0, f1⟩ := w2_i o
    have f2 := mul_inv_cancel₀ f0
    refine ⟨place_residue_unique w l ?_, place_residue_unique w l' ?_⟩
    · convert valuation_mul_lt_one_of_mem₈ f1 (add_mem (mem_place_of_valuation_sub_lt_one₃ w l') (p η)) using 2
      rw [← h]; field
    · convert valuation_mul_lt_one_of_mem₈ f1 (add_mem (add_mem (add_mem (mul_mem m (add_mem m (p ξ))) (pow_mem (p ξ) 2)) (mul_mem (p b) (add_mem m (p ξ)))) (p c)) using 2
      rw [r2, r1]; field
  rintro ⟨rfl, rfl⟩ o
  have z : 2 * v = 0 := w2_z w (by
    convert W.valuation.map_sub_lt (valuation_mul_lt_one_of_mem₈ l o) l' using 2
    rw [h, two_mul, map_add]; ring)
  obtain rfl : v = 0 := by simpa using z
  refine nd u (by linear_combination -e') (w2_z w ?_)
  convert W.valuation.map_sub_lt (valuation_mul_lt_one_of_mem₈ l' o) (valuation_mul_lt_one_of_mem₈ l (add_mem (add_mem m (add_mem (p u) (p u))) (p b))) using 2
  simp only [map_add, map_mul, map_pow, map_ofNat]
  rw [r2, r1]; ring
theorem w2_dec (m : a ∈ adjoin k {x, y}) : ∃ r ∈ k⟮x⟯, ∃ s ∈ k⟮x⟯, a = r + s * y := by
  have mx := mem_adjoin_simple_self k x
  have p := k⟮x⟯.algebraMap_mem
  have my : y ^ 2 ∈ k⟮x⟯ := e ▸ add_mem (add_mem (add_mem (pow_mem mx 3) (mul_mem (p b) (pow_mem mx 2))) (mul_mem (p c) mx)) (p d)
  induction m using adjoin_induction with
  | mem z m => exact m.elim (fun e => ⟨x, mx, 0, zero_mem _, by simp [e]⟩) fun e => ⟨0, zero_mem _, 1, one_mem _, by simpa using e⟩
  | algebraMap z => exact ⟨_, p z, 0, zero_mem _, by simp⟩
  | add _ _ _ _ u v =>
    obtain ⟨r, r1, s, s1, rfl⟩ := u
    obtain ⟨r', r2, s', s2, rfl⟩ := v
    exact ⟨_, add_mem r1 r2, _, add_mem s1 s2, by ring⟩
  | inv _ _ u =>
    obtain ⟨r, r1, s, s1, rfl⟩ := u
    by_cases o : r - s * y = 0
    · exact ⟨_, inv_mem (add_mem r1 r1), 0, zero_mem _, by rw [← sub_eq_zero.1 o]; simp⟩
    have q := inv_mem (sub_mem (pow_mem r1 2) (mul_mem (pow_mem s1 2) my))
    refine ⟨_, mul_mem r1 q, _, neg_mem (mul_mem s1 q), ?_⟩
    rw [← mul_pow, sq_sub_sq, mul_inv]
    linear_combination (-(r + s * y)⁻¹) * mul_inv_cancel₀ o
  | mul _ _ _ _ u v =>
    obtain ⟨r, r1, s, s1, rfl⟩ := u
    obtain ⟨r', r2, s', s2, rfl⟩ := v
    exact ⟨_, add_mem (mul_mem r1 r2) (mul_mem (mul_mem s1 s2) my), _, add_mem (mul_mem r1 s2) (mul_mem s1 r2), by ring⟩
theorem w2_y (w : IsPlaceTrivialOnConstants k W) (n : x ∉ W) : W.valuation y ^ 2 = W.valuation x ^ 3 := by
  obtain ⟨x0, x1⟩ := w2_i n
  have m := w2_m x1
  rw [← mul_one (_ ^ 3), ← W.valuation.map_one_add_of_lt (valuation_mul_lt_one_of_mem₈ x1 (add_mem (place_algebraMap_mem w b) (mul_mem m (add_mem (place_algebraMap_mem w c) (mul_mem m (place_algebraMap_mem w d)))))), ← map_pow, ← map_pow, ← map_mul, e]
  congr 1; field
omit e in
theorem w2_o (m : a ∈ k⟮x⟯) (o : a ≠ 0) : ∃ n : ℤ, ∀ W, IsPlaceTrivialOnConstants k W → x ∉ W → W.valuation a = W.valuation x ^ n := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff _ _).1 (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k x⁻¹)) m)
  refine ⟨Q.rootMultiplicity 0 - P.rootMultiplicity 0, fun W w n => ?_⟩
  obtain ⟨x0, x1⟩ := w2_i n
  have l : W.valuation (x⁻¹ - algebraMap k Ω 0) < 1 := by simpa using x1
  rw [map_div₀, FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ W _ 0 (place_algebraMap_mem w) l P (by rintro rfl; simp at o), FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ W _ 0 (place_algebraMap_mem w) l Q (by rintro rfl; simp at o), zpow_sub₀ (by simpa using x0)]
  simp [div_eq_mul_inv, mul_comm]
theorem w2_ord (m : a ∈ adjoin k {x, y}) (o : a ≠ 0) : ∃ n : ℤ, ∀ W, IsPlaceTrivialOnConstants k W → x ∉ W → W.valuation a ^ 2 = W.valuation x ^ n := by
  obtain ⟨r, r1, s, s1, rfl⟩ := w2_dec e m
  have u : r ≠ 0 → ∃ n : ℤ, ∀ W, IsPlaceTrivialOnConstants k W → x ∉ W → W.valuation r ^ 2 = W.valuation x ^ (n * 2) := fun o => (w2_o r1 o).imp fun n h W w q => by rw [h W w q, zpow_mul, zpow_ofNat]
  have v : s ≠ 0 → ∃ n : ℤ, ∀ W, IsPlaceTrivialOnConstants k W → x ∉ W → W.valuation (s * y) ^ 2 = W.valuation x ^ (n * 2 + 3) := fun o => (w2_o s1 o).imp fun n h W w q => by
    rw [map_mul, mul_pow, h W w q, w2_y e w q, zpow_add₀ (by simpa using (w2_i q).1), zpow_mul, zpow_ofNat, zpow_ofNat]
  by_cases s0 : s = 0
  · obtain ⟨n, h⟩ := u (by simpa [s0] using o)
    exact ⟨_, by simpa [s0] using h⟩
  obtain ⟨n', h'⟩ := v s0
  by_cases r0 : r = 0
  · exact ⟨_, by simpa only [r0, zero_add] using h'⟩
  obtain ⟨n, h⟩ := u r0
  have l : ∀ W : ValuationSubring Ω, x ∉ W → 1 < W.valuation x := fun W q => not_le.1 (mt (W.valuation_le_one_iff x).1 q)
  obtain t | t : n * 2 < n' * 2 + 3 ∨ n' * 2 + 3 < n * 2 := by omega
  · exact ⟨_, fun W w q => by rw [W.valuation.map_add_eq_of_lt_right (lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [h W w q, h' W w q]; exact zpow_lt_zpow_right₀ (l W q) t)), h' W w q]⟩
  · exact ⟨_, fun W w q => by rw [W.valuation.map_add_eq_of_lt_left (lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [h W w q, h' W w q]; exact zpow_lt_zpow_right₀ (l W q) t)), h W w q]⟩
theorem w2_same (m : a ∈ adjoin k {x, y}) (w : IsPlaceTrivialOnConstants k W) (w' : IsPlaceTrivialOnConstants k W') (n : x ∉ W) (n' : x ∉ W') : a ∈ W ↔ a ∈ W' := by
  by_cases o : a = 0
  · simp [o]
  obtain ⟨j, h⟩ := w2_ord e m o
  have l : ∀ W, IsPlaceTrivialOnConstants k W → x ∉ W → (a ∈ W ↔ j ≤ 0) := fun W w q => by
    rw [← W.valuation_le_one_iff, ← pow_le_one_iff two_ne_zero, h W w q, zpow_le_one_iff_right₀ (not_le.1 (mt (W.valuation_le_one_iff x).1 q))]
  rw [l W w n, l W' w' n']
theorem w2_alg (h : Algebra.IsAlgebraic (adjoin k {x, y}) Ω) : Algebra.IsAlgebraic k⟮x⟯ Ω := by
  have mx := mem_adjoin_simple_self k x
  have p := k⟮x⟯.algebraMap_mem
  have my : y ^ 2 ∈ k⟮x⟯ := e ▸ add_mem (add_mem (add_mem (pow_mem mx 3) (mul_mem (p b) (pow_mem mx 2))) (mul_mem (p c) mx)) (p d)
  have := isAlgebraic_adjoin_simple (IsIntegral.of_pow two_pos (isIntegral_algebraMap (R := k⟮x⟯) (A := Ω) (x := ⟨_, my⟩)))
  rw [← adjoin_simple_adjoin_simple] at h
  have : Algebra.IsAlgebraic k⟮x⟯⟮y⟯ Ω := h
  exact .trans k⟮x⟯ k⟮x⟯⟮y⟯ Ω
end
theorem w2_ker [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic k⟮x⟯ Ω] (n : D x ≠ 0) (h : D a = 0) : ∃ c, a = algebraMap k Ω c := by
  by_cases t : IsAlgebraic k a
  · exact (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible t.isIntegral))).imp fun _ => Eq.symm
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set Ω)) Ω := isAlgebraic_adjoin_iff_top.1 inferInstance
  have h1 : Algebra.trdeg k Ω ≤ Cardinal.mk Unit := by simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set Ω)
  have h2 : AlgebraicIndependent k (fun _ : Unit => a) := algebraicIndependent_unique_type_iff.2 t
  have al := (h2.isTranscendenceBasis_of_trdeg_le_of_finite h1).isAlgebraic_field
  rw [Set.range_const] at al
  have : CharZero k⟮a⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  let D' : Derivation k⟮a⟯ Ω Ω := .mk' ⟨⟨D, map_add D⟩, fun z w => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff _ _).1 z.2
    change D (z.1 * w) = z.1 * D w
    simp [e, Derivation.leibniz_div, Derivation.map_aeval, h]⟩ D.leibniz
  have := D'.map_aeval (minpoly k⟮a⟯ x) x
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at this
  exact (this.elim ((Algebra.IsSeparable.isSeparable k⟮a⟯ x).aeval_derivative_ne_zero (minpoly.aeval _ _)) n).elim
theorem point_eq_of_common_pole [CharZero Ω] {b c d : k} (ker : ∀ a, D a = 0 → ∃ c, a = algebraMap k Ω c) (s : w2S D (algebraMap k Ω b) (algebraMap k Ω c) (algebraMap k Ω d) x y)
    (s' : w2S D (algebraMap k Ω b) (algebraMap k Ω c) (algebraMap k Ω d) X Y) (w : IsPlaceTrivialOnConstants k W) (n : x ∉ W) (n' : X ∉ W) : x = X ∧ y = Y := by
  obtain rfl : x = X := by_contra fun o => by
    obtain ⟨φ, ξ, η, d1, d2, e, h, rfl⟩ := w2_two s s' (sub_ne_zero.2 o) (D.map_algebraMap b)
    obtain ⟨ξ, rfl⟩ := ker ξ d1
    obtain ⟨η, rfl⟩ := ker η d2
    exact n' (w2_reg n h s.eq e (place_algebraMap_mem w _) (place_algebraMap_mem w _) (place_algebraMap_mem w _) (place_algebraMap_mem w _))
  exact ⟨rfl, mul_left_cancel₀ two_ne_zero (s.dx.symm.trans s'.dx)⟩
theorem w2_on {f : Cubic k} {u v : k} : V.LiesOnCubicCurve f u v ↔ f.a = 1 ∧ f.discr ≠ 0 ∧ v ^ 2 = u ^ 3 + f.b * u ^ 2 + f.c * u + f.d :=
  and_congr_right fun h => by simp [Cubic.toPoly, h]
theorem cubic_deriv_ne_zero_of_discr_ne_zero {f : Cubic k} (h : f.a = 1) (n : f.discr ≠ 0) (z : k) (e : z ^ 3 + f.b * z ^ 2 + f.c * z + f.d = 0) : 3 * z ^ 2 + 2 * f.b * z + f.c ≠ 0 := fun e' => n (by
  rw [Cubic.discr, h, eq_neg_of_add_eq_zero_right e, eq_neg_of_add_eq_zero_right e']; ring)
end ProPGrothendieck.CurveTowers.U

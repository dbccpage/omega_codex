import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.CurveTowers.W.X
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlacesInDistinctOrbits PlaceCondition HasDivisor₂ IsLevelMapOver l3_ev l1_ne)
open scoped Pointwise
section
variable {k E : Type} [Field k] [Field E] [Algebra k E] {W : ValuationSubring E} {s g : E} {r : E →ₗ[k] k} (hL : p2L W s r)
include hL
theorem residue_mul_inv_pow_eq_coeff_zero_and_one {f : PowerSeries k} (h : (g - Polynomial.aeval s (PowerSeries.trunc 2 f)) / s ^ 2 ∈ W) : r (s⁻¹ ^ (0 + 1) * g) = PowerSeries.coeff 0 f ∧ r (s⁻¹ ^ (1 + 1) * g) = PowerSeries.coeff 1 f := by
  have i : s⁻¹ * s = 1 := inv_mul_cancel₀ hL.ne
  have t : Polynomial.aeval s (PowerSeries.trunc 2 f) = algebraMap k E (PowerSeries.coeff 0 f) + algebraMap k E (PowerSeries.coeff 1 f) * s := by
    rw [show (2 : ℕ) = Nat.succ 1 from rfl, PowerSeries.trunc_succ, PowerSeries.trunc_one_left, map_add, Polynomial.aeval_C, Polynomial.aeval_monomial, pow_one]
  rw [t] at h
  generalize PowerSeries.coeff 0 f = A at *
  generalize PowerSeries.coeff 1 f = B at *
  obtain ⟨b, bW, rfl⟩ : ∃ b ∈ W, g = algebraMap k E A + algebraMap k E B * s + s ^ 2 * b := ⟨_, h, by
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hL.ne)]; ring⟩
  constructor
  · rw [show s⁻¹ ^ (0 + 1) * (algebraMap k E A + algebraMap k E B * s + s ^ 2 * b) = A • s⁻¹ + (algebraMap k E B + s * b) by
      rw [Algebra.smul_def]; linear_combination (algebraMap k E B + s * b) * i, map_add, map_smul, hL.r1, hL.r0 _ (add_mem (hL.c B) (mul_mem hL.s1 bW))]
    simp
  · rw [show s⁻¹ ^ (1 + 1) * (algebraMap k E A + algebraMap k E B * s + s ^ 2 * b) = A • s⁻¹ ^ (0 + 2) + B • s⁻¹ + b by
      rw [Algebra.smul_def, Algebra.smul_def]; linear_combination (algebraMap k E B * s⁻¹ + b * (s⁻¹ * s + 1)) * i, map_add, map_add, map_smul, map_smul, hL.r1, hL.r2, hL.r0 _ bW]
    simp
theorem valuation_sub_residue_and_deriv_sub_residue_lt_one {d : Derivation k E E} {K : IntermediateField k E} (sK : s ∈ K) (d0 : d s ≠ 0) (hD : ∀ a ∈ K, a ∈ W → d a / d s ∈ W) (gK : g ∈ K) (gW : g ∈ W) :
    W.valuation (g - algebraMap k E (r (s⁻¹ ^ (0 + 1) * g))) < 1 ∧ W.valuation (d g / d s - algebraMap k E (r (s⁻¹ ^ (1 + 1) * g))) < 1 := by
  have l : W.valuation s < 1 := valuation_lt_one_iff_eq_zero_or_inv_notMem₉.2 (.inr hL.s0)
  have bW := hL.tay 2 gW
  have bK : (g - ∑ i ∈ Finset.range 2, r (s⁻¹ ^ (i + 1) * g) • s ^ i) / s ^ 2 ∈ K := div_mem (sub_mem gK (sum_mem fun _ _ => K.smul_mem (pow_mem sK _))) (pow_mem sK _)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at bW bK
  generalize r (s⁻¹ ^ (0 + 1) * g) = A at *
  generalize r (s⁻¹ ^ (1 + 1) * g) = B at *
  obtain ⟨b, cW, cK, rfl⟩ : ∃ b ∈ W, b ∈ K ∧ g = algebraMap k E A + algebraMap k E B * s + s ^ 2 * b := ⟨_, bW, bK, by
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hL.ne), Algebra.smul_def, Algebra.smul_def]; ring⟩
  constructor
  · rw [show algebraMap k E A + algebraMap k E B * s + s ^ 2 * b - algebraMap k E A = (algebraMap k E B + s * b) * s by ring]
    exact valuation_mul_lt_one_of_mem₈ l (add_mem (hL.c B) (mul_mem hL.s1 cW))
  · rw [show d (algebraMap k E A + algebraMap k E B * s + s ^ 2 * b) / d s - algebraMap k E B = (2 * b + s * (d b / d s)) * s by
      simp only [map_add, Derivation.map_algebraMap, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
      field_simp
      push_cast
      ring]
    exact valuation_mul_lt_one_of_mem₈ l (add_mem (mul_mem (by exact_mod_cast natCast_mem W 2) cW) (mul_mem hL.s1 (hD b cK cW)))
end
theorem wronskian_mul_div_pow_four {k E : Type} [Field k] [Field E] [Algebra k E] (d : Derivation k E E) (g g' D : E) (D0 : D ≠ 0) :
    (g * D) * ((g * D) * d (g' * D) - (g' * D) * d (g * D)) / D ^ 4 = g * (g * (d g' / D) + -(g' * (d g / D))) := by
  simp only [Derivation.leibniz, smul_eq_mul]
  field_simp
  ring
variable {p : ℕ} {X : S.CharPTower p}
theorem x3_u1 {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) {a : X.E} {c : X.k} (h : X.HasValueAtPlace₈ W a c) (c0 : c ≠ 0) : W.valuation a = 1 :=
  (l3_ev w h h).2.2.2.1.eq_of_not_lt fun l => c0 ((l3_ev w h h).2.2.2.2.1 l)
theorem x3_fs {W : ValuationSubring X.E} {s : X.E} (V : Subgroup X.F) (n : ℕ) (h : X.IsParameterAtPlace W s) : X.IsFixedBySubgroup₆ V (s⁻¹ ^ n) := fun γ _ => by rw [smul_pow', smul_inv'', h.2.1 γ trivial]
theorem x3_d1 {W : ValuationSubring X.E} (V : Subgroup X.F) (w : IsPlaceTrivialOnConstants X.k W) : PlacesInDistinctOrbits X V ![W] := distinct_orbits_vecCons (S := ![]) (fun i => i.elim0) ⟨w, fun i => i.elim0⟩
section
variable (p1 : P1) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) (V : OpenSubgroup X.F) {r : ℕ} {S : Fin (r + 1) → ValuationSubring X.E}
  (tor : ∀ n (S : Fin n → ValuationSubring X.E) (d : Fin n → ℤ), PlacesInDistinctOrbits X V S → ∑ i, d i = 0 → ∃ M ≠ (0 : ℕ), ∃ a, HasDivisor₂ X V S (M • d) a)
  (ix : ∃ q1 q2 q3 : X.F ⧸ V.toSubgroup, q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3) (hS : IsPlaceTrivialOnConstants X.k (S 0))
  (h2 : ∀ i j (γ δ : X.F), ∃ m ∈ LogFormsWithPolesInOrbits X V ![γ • S i, δ • S j] V, IsDualToPair X V (γ • S i) (δ • S j) m)
include p1 hp ok tor ix hS h2
theorem x3_a {W W' : ValuationSubring X.E} (g : AreGluedPlaces X V S (.refl _) W W') : ∃ γ ∈ V, W' = γ • W := by
  obtain ⟨oW, oW', s, s', c, -, ps, ps', H⟩ := g
  by_contra no
  replace no : ∀ γ ∈ V, W' ≠ γ • W := fun γ m e => no ⟨γ, m, e⟩
  obtain ⟨P, -, -⟩ := p1 p X V hp ok
  obtain ⟨φ, e, po⟩ := exists_pole_cocycle_of_fixed W p1 hp ok (x3_fs V (0 + 1) ps)
  obtain ⟨φ', e', po'⟩ := exists_pole_cocycle_of_fixed W' p1 hp ok (x3_fs V (0 + 1) ps')
  obtain ⟨⟨v0, ev⟩, mv⟩ := x3_val (fun W w => (P W w).2.1) hS h2 oW oW' ps ps' po po' (-c) 1 fun m mL f1 f2 a1 a2 => by
    have : c * PowerSeries.coeff 0 f1 = PowerSeries.coeff 0 f2 := value_at_place_unique oW'.1 (H m mL _ (p5_e1 ps (a1 1))) (p5_e1 ps' (a2 1))
    linear_combination -this
  have ds : PlacesInDistinctOrbits X V ![W, W'] := distinct_orbits_vecCons (x3_d1 V oW'.1) (off_orbits_vecCons_iff.2 ⟨fun γ m e => no γ⁻¹ (inv_mem m) (by rw [← e, inv_smul_smul]), oW.1, fun i => i.elim0⟩)
  have A : φ - s⁻¹ ^ (0 + 1) ∈ W := (po.1 W oW.1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
  have B : φ' ∈ W := (po'.1 W oW.1).2 fun γ m e => no γ⁻¹ (inv_mem m) (by rw [e, inv_smul_smul])
  have A' : φ' - s'⁻¹ ^ (0 + 1) ∈ W' := (po'.1 W' oW'.1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
  have B' : φ ∈ W' := (po.1 W' oW'.1).2 no
  have i : s⁻¹ * s = 1 := inv_mul_cancel₀ (p5_s0 ps)
  have i' : s'⁻¹ * s' = 1 := inv_mul_cancel₀ (p5_s0 ps')
  have sW : s ∈ W := (W.valuation_le_one_iff _).1 ps.2.2.1.le
  have sW' : s' ∈ W' := (W'.valuation_le_one_iff _).1 ps'.2.2.1.le
  have key := x3_cst (fun W w => (P W w).1) tor ok.2.2.2.2.2.2.2.1 ix hS ds (Fin.forall_fin_two.2 ⟨fun γ => oW.2 0 γ trivial, fun γ => oW'.2 0 γ trivial⟩)
    (fun U q => add_mem (mul_mem (place_algebraMap_mem q.1 _) ((po.1 _ q.1).2 fun γ m e => q.2 0 γ m e.symm)) (mul_mem (place_algebraMap_mem q.1 _) ((po'.1 _ q.1).2 fun γ m e => q.2 1 γ m e.symm)))
    mv ev (k := ![1, 1]) (Fin.forall_fin_two.2 ⟨⟨s, ps, ?_⟩, ⟨s', ps', ?_⟩⟩) (by simp)
  · have t := sub_mem (sub_mem (place_algebraMap_mem oW'.1 v0) (mul_mem (place_algebraMap_mem oW'.1 (-c)) B')) A'
    rw [show algebraMap X.k X.E v0 - algebraMap X.k X.E (-c) * φ - (φ' - s'⁻¹ ^ (0 + 1)) = s'⁻¹ by rw [← key, map_one]; ring] at t
    exact inv_notMem_of_valuation_lt_one ps'.2.2.1 (p5_s0 ps') t
  · change (algebraMap X.k X.E (-c) * φ + algebraMap X.k X.E 1 * φ') * s ^ 1 ∈ W
    rw [show (algebraMap X.k X.E (-c) * φ + algebraMap X.k X.E 1 * φ') * s ^ 1 = (algebraMap X.k X.E (-c) * (φ - s⁻¹ ^ (0 + 1)) + algebraMap X.k X.E 1 * φ') * s + algebraMap X.k X.E (-c) by
      linear_combination algebraMap X.k X.E (-c) * i]
    exact add_mem (mul_mem (add_mem (mul_mem (place_algebraMap_mem oW.1 _) A) (mul_mem (place_algebraMap_mem oW.1 _) B)) sW) (place_algebraMap_mem oW.1 _)
  · change (algebraMap X.k X.E (-c) * φ + algebraMap X.k X.E 1 * φ') * s' ^ 1 ∈ W'
    rw [show (algebraMap X.k X.E (-c) * φ + algebraMap X.k X.E 1 * φ') * s' ^ 1 = (algebraMap X.k X.E (-c) * φ + algebraMap X.k X.E 1 * (φ' - s'⁻¹ ^ (0 + 1))) * s' + algebraMap X.k X.E 1 by
      linear_combination algebraMap X.k X.E 1 * i']
    exact add_mem (mul_mem (add_mem (mul_mem (place_algebraMap_mem oW'.1 _) B') (mul_mem (place_algebraMap_mem oW'.1 _) A')) sW') (place_algebraMap_mem oW'.1 _)
theorem x3_b (p2 : P2) {W : ValuationSubring X.E} {s : X.E} (ps : X.IsParameterAtPlace W s) (oW : PlaceCondition X ⊤ S W) : ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, W.valuation (m * wr X m m' / X.d s ^ 4) = 1 := by
  have := Fact.mk hp
  obtain ⟨P, -, -⟩ := p1 p X V hp ok
  obtain ⟨ρ, hL⟩ := p2_loc ps (P W oW.1).2.1
  obtain ⟨K, hK, _, td⟩ := p2_K X V ok
  have sK : s ∈ K := (hK s).2 fun γ _ => ps.2.1 γ trivial
  obtain ⟨m0, m0M, u0⟩ := (p2 p X V hp ok).2.2 W s ps
  have d0 : X.d s ≠ 0 := fun e => by simp [e] at u0
  have hD : ∀ a ∈ K, a ∈ W → X.d a / X.d s ∈ W := fun a aK aW => hL.reg X.d aW ((exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) K td).2 W ⟨s, sK⟩ ρ hL ⟨a, aK⟩).2
  have dK : ∀ a ∈ K, X.d a ∈ K := fun a o => (hK _).2 fun γ u => by rw [← ok.2.2.2.2.2.1, (hK _).1 o γ u]
  have gK : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, m / X.d s ∈ K := fun m ⟨⟨f, ff, e⟩, _⟩ => e ▸ div_mem (div_mem (dK _ ((hK _).2 ff)) ((hK _).2 ff)) (dK _ sK)
  have gW : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, m / X.d s ∈ W := fun m mL => mL.2 W oW s ps
  have fin : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∀ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, ρ (s⁻¹ ^ (0 + 1) * (m / X.d s)) ≠ 0 →
      ρ (s⁻¹ ^ (0 + 1) * (m / X.d s)) * ρ (s⁻¹ ^ (1 + 1) * (m' / X.d s)) - ρ (s⁻¹ ^ (0 + 1) * (m' / X.d s)) * ρ (s⁻¹ ^ (1 + 1) * (m / X.d s)) ≠ 0 → W.valuation (m * wr X m m' / X.d s ^ 4) = 1 := fun m mL m' mL' c0 dt => by
    obtain ⟨a0, a1⟩ := valuation_sub_residue_and_deriv_sub_residue_lt_one hL sK d0 hD (gK m mL) (gW m mL)
    obtain ⟨b0, b1⟩ := valuation_sub_residue_and_deriv_sub_residue_lt_one hL sK d0 hD (gK m' mL') (gW m' mL')
    have w := oW.1
    have := wronskian_mul_div_pow_four X.d (m / X.d s) (m' / X.d s) (X.d s) d0
    rw [div_mul_cancel₀ _ d0, div_mul_cancel₀ _ d0] at this
    rw [wr, this]
    refine x3_u1 w (l3_ev w a0 (l3_ev w (l3_ev w a0 b1).2.1 (l3_ev w (l3_ev w b0 a1).2.1 a0).2.2.1).1).2.1 (mul_ne_zero c0 ?_)
    rwa [← sub_eq_add_neg]
  obtain ⟨m, mL, m', mL', dt⟩ : ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V S ⊤,
      ρ (s⁻¹ ^ (0 + 1) * (m / X.d s)) * ρ (s⁻¹ ^ (1 + 1) * (m' / X.d s)) - ρ (s⁻¹ ^ (0 + 1) * (m' / X.d s)) * ρ (s⁻¹ ^ (1 + 1) * (m / X.d s)) ≠ 0 := by
    by_contra no
    replace no : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∀ m' ∈ LogFormsWithPolesInOrbits X V S ⊤,
      ρ (s⁻¹ ^ (0 + 1) * (m / X.d s)) * ρ (s⁻¹ ^ (1 + 1) * (m' / X.d s)) - ρ (s⁻¹ ^ (0 + 1) * (m' / X.d s)) * ρ (s⁻¹ ^ (1 + 1) * (m / X.d s)) = 0 := fun m mL m' mL' => by_contra fun c => no ⟨m, mL, m', mL', c⟩
    have m0L : m0 ∈ LogFormsWithPolesInOrbits X V S ⊤ := ⟨m0M.1, fun U _ t g => m0M.2 U t g⟩
    have β0 : ρ (s⁻¹ ^ (0 + 1) * (m0 / X.d s)) ≠ 0 := fun e => by
      have := (valuation_sub_residue_and_deriv_sub_residue_lt_one hL sK d0 hD (gK m0 m0L) (gW m0 m0L)).1
      rw [e, map_zero, sub_zero, u0] at this
      exact lt_irrefl _ this
    replace no := no m0 m0L
    generalize ρ (s⁻¹ ^ (0 + 1) * (m0 / X.d s)) = β at no β0
    generalize ρ (s⁻¹ ^ (1 + 1) * (m0 / X.d s)) = α at no
    obtain ⟨φ, e, po⟩ := exists_pole_cocycle_of_fixed W p1 hp ok (x3_fs V (0 + 1) ps)
    obtain ⟨φ', e', po'⟩ := exists_pole_cocycle_of_fixed W p1 hp ok (x3_fs V (1 + 1) ps)
    obtain ⟨⟨v0, ev⟩, mv⟩ := x3_val (fun W w => (P W w).2.1) hS h2 oW oW ps ps po po' (-α) β fun m mL f1 f2 a1 a2 => by
      rw [← (residue_mul_inv_pow_eq_coeff_zero_and_one hL (a1 2)).1, ← (residue_mul_inv_pow_eq_coeff_zero_and_one hL (a2 2)).2]
      linear_combination no m mL
    have A : φ - s⁻¹ ^ (0 + 1) ∈ W := (po.1 W oW.1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
    have A' : φ' - s⁻¹ ^ (1 + 1) ∈ W := (po'.1 W oW.1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
    have i : s⁻¹ * s = 1 := inv_mul_cancel₀ hL.ne
    have key := x3_cst (fun W w => (P W w).1) tor ok.2.2.2.2.2.2.2.1 ix hS (x3_d1 V oW.1) (Fin.forall_fin_one.2 fun γ => oW.2 0 γ trivial)
      (fun U q => add_mem (mul_mem (place_algebraMap_mem q.1 _) ((po.1 _ q.1).2 fun γ m e => q.2 0 γ m e.symm)) (mul_mem (place_algebraMap_mem q.1 _) ((po'.1 _ q.1).2 fun γ m e => q.2 0 γ m e.symm)))
      mv ev (k := ![2]) (Fin.forall_fin_one.2 ⟨s, ps, ?_⟩) (by simp)
    · have t := mul_mem (sub_mem (mul_mem (sub_mem (sub_mem (place_algebraMap_mem oW.1 v0) (mul_mem (place_algebraMap_mem oW.1 (-α)) A)) (mul_mem (place_algebraMap_mem oW.1 β) A')) hL.s1) (place_algebraMap_mem oW.1 (-α))) (place_algebraMap_mem oW.1 β⁻¹)
      rw [← key, show ((algebraMap X.k X.E (-α) * φ + algebraMap X.k X.E β * φ' - algebraMap X.k X.E (-α) * (φ - s⁻¹ ^ (0 + 1)) - algebraMap X.k X.E β * (φ' - s⁻¹ ^ (1 + 1))) * s - algebraMap X.k X.E (-α)) * algebraMap X.k X.E β⁻¹
        = s⁻¹ by
          have j : algebraMap X.k X.E β * algebraMap X.k X.E β⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ β0, map_one]
          linear_combination (algebraMap X.k X.E (-α) * algebraMap X.k X.E β⁻¹ + algebraMap X.k X.E β * algebraMap X.k X.E β⁻¹ * s⁻¹) * i + s⁻¹ * j] at t
      exact hL.s0 t
    · change (algebraMap X.k X.E (-α) * φ + algebraMap X.k X.E β * φ') * s ^ 2 ∈ W
      rw [show (algebraMap X.k X.E (-α) * φ + algebraMap X.k X.E β * φ') * s ^ 2 = (algebraMap X.k X.E (-α) * (φ - s⁻¹ ^ (0 + 1)) + algebraMap X.k X.E β * (φ' - s⁻¹ ^ (1 + 1))) * s ^ 2 + algebraMap X.k X.E (-α) * s + algebraMap X.k X.E β by
        linear_combination (algebraMap X.k X.E (-α) * s + algebraMap X.k X.E β * (s⁻¹ * s + 1)) * i]
      exact add_mem (add_mem (mul_mem (add_mem (mul_mem (place_algebraMap_mem oW.1 _) A) (mul_mem (place_algebraMap_mem oW.1 _) A')) (pow_mem hL.s1 2)) (mul_mem (place_algebraMap_mem oW.1 _) hL.s1)) (place_algebraMap_mem oW.1 _)
  by_cases c0 : ρ (s⁻¹ ^ (0 + 1) * (m / X.d s)) = 0
  · refine ⟨m', mL', m, mL, fin m' mL' m mL (fun e => dt (by rw [c0, e]; ring)) fun e => dt (by linear_combination -e)⟩
  · exact ⟨m, mL, m', mL', fin m mL m' mL' c0 dt⟩
end
end ProPGrothendieck.CurveTowers.W

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.CurveTowers.W.X Module IntermediateField
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlacesInDistinctOrbits PlaceCondition HasDivisor₂ IsLevelMapOver l3_ev l1_ne)
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p}
theorem x3_w2 {k E : Type} [Field k] [Field E] [Algebra k E] (d : Derivation k E E) (m m' D : E) (m0 : m ≠ 0) (D0 : D ≠ 0) :
    m * (m * d m' - m' * d m) / D ^ 4 = (m / D) ^ 3 * (d (m' / m) / D) := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem x3_c (p1 : P1) (p2 : P2) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) (V : OpenSubgroup X.F) {r : ℕ} {S : Fin (r + 1) → ValuationSubring X.E}
    (tor : ∀ n (S : Fin n → ValuationSubring X.E) (d : Fin n → ℤ), PlacesInDistinctOrbits X V S → ∑ i, d i = 0 → ∃ M ≠ (0 : ℕ), ∃ a, HasDivisor₂ X V S (M • d) a)
    (ix : ∃ q1 q2 q3 : X.F ⧸ V.toSubgroup, q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3) (h2 : ∀ i j (γ δ : X.F), ∃ m ∈ LogFormsWithPolesInOrbits X V ![γ • S i, δ • S j] V, IsDualToPair X V (γ • S i) (δ • S j) m)
    (gv : HasTwoPoleForms X S) (fin : (LogFormsWithPolesInOrbits X V S ⊤).Finite) (vt : V ≠ ⊤) {a : X.E} (fa : X.IsFixedBySubgroup₆ V a) : a ∈ adjoin X.k {z | ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, z = m / m'} := by
  have := Fact.mk hp
  have hS := (gv.1 0).1
  obtain ⟨P, -, -⟩ := p1 p X V hp ok
  obtain ⟨W, oW⟩ := exists_place_off_finite_orbits ok S fun i => (gv.1 i).1
  have w := oW.1
  obtain ⟨s, ps⟩ := (P W w).1
  obtain ⟨ρ, hL⟩ := p2_loc ps (P W w).2.1
  obtain ⟨K, hK, _, td⟩ := p2_K X V ok
  have sK : s ∈ K := (hK s).2 fun γ _ => ps.2.1 γ trivial
  obtain ⟨m, mL, m', mL', u⟩ := x3_b p1 hp ok V tor ix hS h2 p2 ps oW
  have d0 : X.d s ≠ 0 := fun e => by simp [e] at u
  have m0 : m ≠ 0 := fun e => by simp [e] at u
  have hD : ∀ a ∈ K, a ∈ W → X.d a / X.d s ∈ W := fun a aK aW => hL.reg X.d aW ((exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) K td).2 W ⟨s, sK⟩ ρ hL ⟨a, aK⟩).2
  have dK : ∀ a ∈ K, X.d a ∈ K := fun a o => (hK _).2 fun γ u => by rw [← ok.2.2.2.2.2.1, (hK _).1 o γ u]
  have mK : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, m ∈ K := fun m ⟨⟨f, ff, e⟩, _⟩ => e ▸ div_mem (dK _ ((hK _).2 ff)) ((hK _).2 ff)
  have gK : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, m / X.d s ∈ K := fun m mL => div_mem (mK m mL) (dK _ sK)
  have gW : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, m / X.d s ∈ W := fun m mL => mL.2 W oW s ps
  generalize hR : adjoin X.k {z | ∃ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∃ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, z = m / m'} = R
  have rat : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∀ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, m / m' ∈ R := fun m a m' b => hR ▸ subset_adjoin _ _ ⟨m, a, m', b, rfl⟩
  have RK : R ≤ K := hR ▸ adjoin_le_iff.2 (by rintro _ ⟨m, a, m', b, rfl⟩; exact div_mem (mK m a) (mK m' b))
  have fg : R.FG := hR ▸ fg_adjoin_of_finite ((fin.image2 (· / ·) fin).subset (by rintro _ ⟨m, a, m', b, rfl⟩; exact ⟨m, a, m', b, rfl⟩))
  have vg : W.valuation (m / X.d s) = 1 := by
    refine ((W.valuation_le_one_iff _).2 (gW m mL)).eq_of_not_lt fun l => ?_
    have id1 := wronskian_mul_div_pow_four X.d (m / X.d s) (m' / X.d s) (X.d s) d0
    rw [div_mul_cancel₀ _ d0, div_mul_cancel₀ _ d0] at id1
    rw [wr, id1, map_mul] at u
    exact absurd u (ne_of_lt ((mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2
      (add_mem (mul_mem (gW m mL) (hD _ (gK m' mL') (gW m' mL'))) (neg_mem (mul_mem (gW m' mL') (hD _ (gK m mL) (gW m mL))))))).trans_lt l))
  have hW : m' / m ∈ W := by
    rw [← div_div_div_cancel_right₀ d0, ← W.valuation_le_one_iff, map_div₀, vg, div_one]
    exact (W.valuation_le_one_iff _).2 (gW m' mL')
  have vh : W.valuation (X.d (m' / m) / X.d s) = 1 := by
    rwa [wr, x3_w2 X.d m m' _ m0 d0, map_mul, map_pow, vg, one_pow, one_mul] at u
  obtain ⟨A, hA⟩ := exists_valuation_sub_const_eq_of_unit_derivative hL sK d0 hD (div_mem (mK m' mL') (mK m mL)) hW vh
  have tR : m' / m - algebraMap X.k X.E A ∈ R := sub_mem (rat m' mL' m mL) (R.algebraMap_mem A)
  generalize m' / m - algebraMap X.k X.E A = t at hA tR
  have tW : W.valuation t < 1 := hA ▸ ps.2.2.1
  have t0 : t ≠ 0 := fun e => l1_ne ps (by rw [← hA, e, map_zero])
  have tdR : Algebra.trdeg X.k R = 1 := by
    refine le_antisymm (td ▸ trdeg_le_of_injective (inclusion RK) (inclusion_injective RK)) ?_
    have tr : Transcendental X.k (⟨t, tR⟩ : R) := fun al => by
      obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible al.isIntegral))
      have e' : algebraMap X.k X.E c = t := congrArg Subtype.val e
      have : c = 0 := place_residue_unique w (x := t) (by simp [← e']) (by simpa using tW)
      exact t0 (by rw [← e', this, map_zero])
    simpa using ((algebraicIndependent_unique_type_iff (ι := Unit) (x := fun _ => (⟨t, tR⟩ : R))).2 tr).cardinalMk_le_trdeg
  have hT : ∀ (n : ℕ) (u : X.E), u ∈ R → u * t ^ n ∈ W →
      (∀ W' : ValuationSubring X.E, (∀ c, algebraMap X.k X.E c ∈ W') → W'.comap (algebraMap R X.E) ≠ W.comap (algebraMap R X.E) → u ∈ W') → u ∈ boundedPoleOrderFunctions V.toSubgroup w s n := fun n u uR k1 k2 =>
    ⟨(hK u).1 (RK uR), by
      rw [← W.valuation_le_one_iff, map_mul, map_pow, ← hA, ← map_pow, ← map_mul]
      exact (W.valuation_le_one_iff _).2 k1, fun W' w' n' => k2 W' (place_algebraMap_mem w') fun e => by
      obtain ⟨γ, g, eq⟩ := place_mem_orbit_of_same_ring_on_ratio_field p1 p2 hp ok V gv vt (fun W W' g => x3_a p1 hp ok V tor ix hS h2 g) R rat oW w' fun z hz =>
        iff_of_eq (congrArg (fun O : ValuationSubring R => (⟨z, hz⟩ : R) ∈ O) e)
      exact n' γ g eq⟩
  obtain ⟨c, rm⟩ := exists_submodule_subfield_sub_le_finrank R fg tdR (place_algebraMap_mem w) tR t0 tW (boundedPoleOrderFunctions V.toSubgroup w s) hT
  obtain ⟨M, MT, MR, le⟩ := rm (c.toNat + 2)
  obtain ⟨y, yM, yn⟩ : ∃ y ∈ M, ∀ c, y ≠ algebraMap X.k X.E c := by
    by_contra no
    have sub : M ≤ Submodule.span X.k {(1 : X.E)} := fun y yM => by
      obtain ⟨c, hc⟩ : ∃ c, y = algebraMap X.k X.E c := by_contra fun n => no ⟨y, yM, fun c e => n ⟨c, e⟩⟩
      rw [hc, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
    have h1 := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective sub)
    rw [finrank_span_singleton one_ne_zero] at h1
    have h3 := Int.self_le_toNat c
    omega
  obtain ⟨q, qR, q0, m1, hq⟩ := x3_cl w hL hK td sK R (MR y yM) (RK (MR y yM)) (MT yM).2.2 yn ((hK a).2 fa)
  have := x3_fn R (boundedPoleOrderFunctions V.toSubgroup w s) (x3_T1 w hL) (x3_T2 w) (x3_T3 w hL.s1) rm hq
  rw [← mul_div_cancel_left₀ a q0]
  exact div_mem this qR
theorem x3_of (p1 : P1) (p2 : P2) (x2 : X2) (x1 : X1) : X3 := by
  intro p X V hp ok r S pn gv vt
  obtain ⟨fin, h2, -⟩ := x2 p X V hp ok r S pn gv
  have tor : ∀ n (S : Fin n → ValuationSubring X.E) (d : Fin n → ℤ), PlacesInDistinctOrbits X V S → ∑ i, d i = 0 → ∃ M ≠ (0 : ℕ), ∃ a, HasDivisor₂ X V S (M • d) a := fun n T d ds z => ((x1 p X V hp ok).2.1 n T d ds).2 z
  have ix := exists_three_distinct_cosets_of_ne_top hp pn ok vt
  exact ⟨fun W W' g => x3_a p1 hp ok V tor ix (gv.1 0).1 h2 g, fun W s ps oW => x3_b p1 hp ok V tor ix (gv.1 0).1 h2 p2 ps oW, fun a fa => x3_c p1 p2 hp ok V tor ix h2 gv fin vt fa⟩
end ProPGrothendieck.CurveTowers.W

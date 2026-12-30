import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part05
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter Topology PowerSeries
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlacesInDistinctOrbits PlaceCondition HasDivisor₂ IsLevelMapOver)
open scoped Pointwise
theorem x5_B (p1 : P1) {p : ℕ} (X : CharPTower p) (V : OpenSubgroup X.F) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) {W s u χ} (U : Subgroup V.toSubgroup) [Fintype (V.toSubgroup ⧸ U)] (N : ℕ) {φ c} (pa : X.IsParameterAtPlace W s) (tu : X.IsMovingPointTrivialisation V W s u χ) (hU : ∀ γ ∈ U, PowerSeries.X ^ N ∣ χ γ - 1)
    (po : X.HasPolarPartOnOrbit (U.map V.toSubgroup.subtype) W s⁻¹ φ c) : ∃ (e : (PowerSeries X.k)ˣ) (b : _), PowerSeries.X ^ N ∣ u + PowerSeries.map (algebraMap X.k X.E) (PowerSeries.X * e.1) * ∑ q : V.toSubgroup ⧸ U, PowerSeries.map (algebraMap X.k X.E) (χ q.out⁻¹) * C (q.out.1 • φ) - PowerSeries.map (algebraMap X.k X.E) b := by
  obtain ⟨a1, a2, -⟩ := p1 p X V hp ok
  have fr := ok.2.2.2.2.2.2.2.1
  obtain ⟨e, he⟩ := p4_e X pa (a1 W pa.1).2.1 tu.1 fun n => (tu.2.2 W n pa.1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
  set A := PowerSeries.map (algebraMap X.k X.E) with hA
  have gu : ∀ γ : V.toSubgroup, p4_g X γ.1 u = A (χ γ) * u := fun γ => by ext n; rw [p4_co, tu.2.1]
  have iv : ∀ γ, χ γ⁻¹ * χ γ = 1 := fun γ => by rw [← map_mul, inv_mul_cancel, map_one]
  have cg : ∀ a b : V.toSubgroup, a⁻¹ * b ∈ U → PowerSeries.X ^ N ∣ A (χ a⁻¹) - A (χ b⁻¹) := fun a b m => by
    have := map_dvd A ((hU _ m).mul_right (χ b⁻¹))
    rwa [map_pow, hA, map_X, ← hA, sub_mul, ← map_mul, mul_inv_cancel_right, one_mul, map_sub] at this
  set B := u + A (PowerSeries.X * e.1) * ∑ q : V.toSubgroup ⧸ U, A (χ q.out⁻¹) * C (q.out.1 • φ) with hB
  have out : ∀ (W' : ValuationSubring X.E) (h : V.toSubgroup), IsPlaceTrivialOnConstants X.k W' → (∀ γ : V.toSubgroup, h⁻¹ * γ ∈ U → W' ≠ γ.1 • W) → h.1 • φ ∈ W' := fun W' h pl n => by
    rw [← ValuationSubring.mem_inv_pointwise_smul_iff]
    refine (po.1 _ (place_smul_of_place₂ X pl _)).2 ?_
    rintro _ ⟨δ, m, rfl⟩ q
    refine n (h * δ) (by rwa [inv_mul_cancel_left]) ?_
    rw [inv_smul_eq_iff] at q
    rw [q, Subgroup.coe_mul, mul_smul]; rfl
  have rg : ∀ W', IsPlaceTrivialOnConstants X.k W' → B ∈ initialCoeffSubring W' N := fun W' pl => by
    by_cases o : ∃ γ ∈ V.toSubgroup, W' = γ • W
    · obtain ⟨γ, m, rfl⟩ := o
      lift γ to V.toSubgroup using m
      have h1 := mul_mem (p4_k X pl N (χ γ⁻¹)) (p4_gm X γ.1 (he N))
      rw [map_add, map_mul, gu, powerSeriesAction_map_algebraMap, powerSeriesAction_C₂, smul_inv'', pa.2.1 _ trivial, mul_add, ← mul_assoc, ← hA, ← map_mul, iv, map_one, one_mul] at h1
      set q : V.toSubgroup ⧸ U := QuotientGroup.mk γ with hq
      have mq : q.out⁻¹ * γ ∈ U := QuotientGroup.eq.1 q.out_eq
      have h2 : q.out.1 • φ - s⁻¹ ∈ γ.1 • W := by
        have := (po.1 _ (place_smul_of_place₂ X pa.1 (q.out⁻¹ * γ).1)).1 ⟨_, ⟨_, mq, rfl⟩, rfl⟩
        rw [Subgroup.coe_mul, mul_smul, Subgroup.coe_inv, ValuationSubring.mem_inv_pointwise_smul_iff, smul_sub, smul_inv'', pa.2.1 _ trivial] at this
        exact this
      classical
      have h3 : ∑ r ∈ Finset.univ.erase q, A (χ r.out⁻¹) * C (r.out.1 • φ) ∈ initialCoeffSubring (γ.1 • W) N := sum_mem fun r m => mul_mem (p4_k X pl N _) (p4_C N (out _ _ pl fun δ d t => by
        have := fr W (γ.1⁻¹ * δ.1) pa.1 (by rw [mul_smul, ← t, inv_smul_smul])
        rw [inv_mul_eq_one, Subtype.coe_inj] at this
        subst this
        exact Finset.ne_of_mem_erase m (r.out_eq.symm.trans (QuotientGroup.eq.2 d))))
      have h4 := add_mem h1 (mul_mem (p4_k X pl N (PowerSeries.X * e.1)) (add_mem (add_mem h3 (mul_mem (p4_k X pl N (χ q.out⁻¹)) (p4_C N h2))) (mem_initialCoeffSubring_of_X_pow_dvd _ ((cg _ _ mq).mul_right (C s⁻¹)))))
      rw [hB, ← Finset.sum_erase_add _ _ (Finset.mem_univ q)]
      convert h4 using 1
      rw [map_sub, ← hA]; ring
    · push Not at o
      exact add_mem (fun n _ => (tu.2.2 W' n pl).2 o) (mul_mem (p4_k X pl N _) (sum_mem fun r _ => mul_mem (p4_k X pl N _) (p4_C N (out _ _ pl fun δ _ => o _ δ.2))))
  have : ∀ n, ∃ b, (n < N → coeff n B = algebraMap X.k X.E b) ∧ (n = 0 → b = 1) := fun n => by
    rcases n with _ | n
    · refine ⟨1, fun _ => ?_, fun _ => rfl⟩
      simp [hB, hA, tu.1]
    · by_cases l : n + 1 < N
      · obtain ⟨b, h⟩ := a2 _ fun W' pl => rg W' pl _ l
        exact ⟨b, fun _ => h, by simp⟩
      · exact ⟨0, fun h => (l h).elim, by simp⟩
  choose b b1 b2 using this
  have un : IsUnit (PowerSeries.mk b) := by rw [isUnit_iff_constantCoeff]; simp [b2 0 rfl]
  have d1 : PowerSeries.X ^ N ∣ B - A (PowerSeries.mk b) := X_pow_dvd_iff.2 fun n l => by rw [map_sub, b1 n l, hA, coeff_map, coeff_mk, sub_self]
  exact ⟨e, _, d1⟩
variable {p : ℕ} {Y : CharPTower p} {W A : ValuationSubring Y.E} {s : Y.E} {u u' : Y.E⟦X⟧} {f f' : Y.k⟦X⟧}
variable (A u f) in
def CuspidalAuxiliaryCondition : Prop := ∀ n, Y.HasValueAtPlace₈ A (coeff n u) (coeff n f)
theorem ev_add_ev {a b c d} (h : Y.HasValueAtPlace₈ A a c) (k : Y.HasValueAtPlace₈ A b d) : Y.HasValueAtPlace₈ A (a + b) (c + d) := by unfold CharPTower.HasValueAtPlace₈; rw [map_add, add_sub_add_comm]; exact A.valuation.map_add_lt h k
theorem ev_const₂ (c) : Y.HasValueAtPlace₈ A (algebraMap _ _ c) c := by simp [CharPTower.HasValueAtPlace₈]
theorem mem_place_of_ev (v : IsPlaceTrivialOnConstants Y.k A) {a c} (h : Y.HasValueAtPlace₈ A a c) : a ∈ A := by simpa using add_mem ((A.valuation_le_one_iff _).1 h.le) (v.2 _ (isAlgebraic_algebraMap c))
theorem ev_mul_of_place (v : IsPlaceTrivialOnConstants Y.k A) {a b c d} (h : Y.HasValueAtPlace₈ A a c) (k : Y.HasValueAtPlace₈ A b d) : Y.HasValueAtPlace₈ A (a * b) (c * d) := by
  unfold CharPTower.HasValueAtPlace₈; rw [show a * b - algebraMap _ _ (c * d) = a * (b - algebraMap _ _ d) + algebraMap _ _ d * (a - algebraMap _ _ c) by rw [map_mul]; ring]
  exact A.valuation.map_add_lt ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((A.valuation_le_one_iff _).2 (mem_place_of_ev v h))).trans_lt k)) ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' ((A.valuation_le_one_iff _).2 (mem_place_of_ev v (ev_const₂ d)))).trans_lt h))
theorem ev_finset_sum {I : Type} (t : Finset I) {a : I → _} {c : I → _} (h : ∀ i, Y.HasValueAtPlace₈ A (a i) (c i)) : Y.HasValueAtPlace₈ A (∑ i ∈ t, a i) (∑ i ∈ t, c i) :=
  t.cons_induction (by simp [CharPTower.HasValueAtPlace₈]) fun i t n q => by rw [Finset.sum_cons, Finset.sum_cons]; exact ev_add_ev (h i) q
theorem ev_smul₂ (γ : Y.F) {a c} (h : Y.HasValueAtPlace₈ A a c) : Y.HasValueAtPlace₈ (γ • A) (γ • a) c := by
  unfold CharPTower.HasValueAtPlace₈ at *; rwa [← smul_algebraMap γ c, ← smul_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, smul_eq_zero_iff_eq, ← smul_inv'', ValuationSubring.smul_mem_pointwise_smul_iff, ← FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]
theorem CuspidalAuxiliaryCondition.mul (v : IsPlaceTrivialOnConstants Y.k A) (h : CuspidalAuxiliaryCondition A u f) (k : CuspidalAuxiliaryCondition A u' f') : CuspidalAuxiliaryCondition A (u * u') (f * f') := fun n => by rw [coeff_mul, coeff_mul]; exact ev_finset_sum _ fun i => ev_mul_of_place v (h _) (k _)
theorem CuspidalAuxiliaryCondition.k (f) : CuspidalAuxiliaryCondition A (PowerSeries.map (algebraMap _ _) f) f := fun n => ev_const₂ _
theorem CuspidalAuxiliaryCondition.uq (v : IsPlaceTrivialOnConstants Y.k A) (h : CuspidalAuxiliaryCondition A u f) (k : CuspidalAuxiliaryCondition A u f') : f = f' := PowerSeries.ext fun n => value_at_place_unique v (h n) (k n)
theorem exists_polar_part_coeff_neg_derivative (p1 : P1) (hp : p.Prime) (ok : Y.IsUnramifiedOrdinary) {V : OpenSubgroup Y.F} {χ} (pa : Y.IsParameterAtPlace W s) (t : Y.IsMovingPointTrivialisation V W s u χ) (n : ℕ) : ∃ c, Y.HasPolarPartOnOrbit V W (s⁻¹ ^ (n + 1)) (coeff n (-(CompatibilityTheory.PowerSeries.derivative (R := _) u * u⁻¹))) c := by
  obtain ⟨g, hg⟩ : ∃ g, g = PowerSeries.mk fun i => s⁻¹ ^ i := ⟨_, rfl⟩
  have ge := hg ▸ p3_geo s⁻¹
  have w0 : constantCoeff (u * g) = 1 := by simp [hg, t.1]
  have uu := PowerSeries.mul_inv_cancel u (t.1.trans_ne one_ne_zero)
  have ww := PowerSeries.mul_inv_cancel _ (w0.trans_ne one_ne_zero)
  have dg := congrArg (CompatibilityTheory.PowerSeries.derivative Y.E) ge
  simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, derivative_C, derivative_X, smul_eq_mul] at dg
  have D : -(CompatibilityTheory.PowerSeries.derivative Y.E u * u⁻¹) - C s⁻¹ * g = -(CompatibilityTheory.PowerSeries.derivative Y.E (u * g) * (u * g)⁻¹) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination (CompatibilityTheory.PowerSeries.derivative Y.E u * u⁻¹ + C s⁻¹ * g) * ww - (g * CompatibilityTheory.PowerSeries.derivative Y.E u * (u * g)⁻¹) * uu + (u * g * (u * g)⁻¹) * dg - (u * CompatibilityTheory.PowerSeries.derivative Y.E g * (u * g)⁻¹) * ge
  have a : ∀ W', IsPlaceTrivialOnConstants Y.k W' → ((∃ γ ∈ V.toSubgroup, W' = γ • W) → coeff n (-(CompatibilityTheory.PowerSeries.derivative (R := _) u * u⁻¹)) - s⁻¹ ^ (n + 1) ∈ W') ∧ ((∀ γ ∈ V.toSubgroup, W' ≠ γ • W) → coeff n (-(CompatibilityTheory.PowerSeries.derivative (R := _) u * u⁻¹)) ∈ W') := fun W' h => ⟨fun o => by
    have b : coeffsMemValuationSubring W' (u * g) := fun i => hg ▸ (t.2.2 W' i h).1 o
    rw [show s⁻¹ ^ (n + 1) = coeff n (C s⁻¹ * g) by rw [coeff_C_mul, hg, coeff_mk, pow_succ'], ← map_sub, D, map_neg]
    exact neg_mem (p3_mul (p3_der b) (p3_inv b w0) n), fun o => by
    have b : coeffsMemValuationSubring W' u := fun i => (t.2.2 W' i h).2 o
    rw [map_neg]; exact neg_mem (p3_mul (p3_der b) (p3_inv b t.1) n)⟩
  generalize coeff n (-(CompatibilityTheory.PowerSeries.derivative (R := _) u * u⁻¹)) = φ at a
  choose! c hc using fun γ (m : γ ∈ V.toSubgroup) => (p1 p Y V hp ok).2.1 (γ • φ - φ) fun W' v => by
    have b := a _ (place_smul_cover Y γ⁻¹ v)
    simp only [ValuationSubring.mem_inv_pointwise_smul_iff, smul_sub, smul_pow', smul_inv'', pa.2.1 γ trivial] at b
    have e := p3_orb Y (W := W) (W' := W') (inv_mem m)
    by_cases o : ∃ γ ∈ V.toSubgroup, W' = γ • W
    · simpa using sub_mem (b.1 (e.2 o)) ((a W' v).1 o)
    · exact sub_mem (b.2 fun δ d q => o (e.1 ⟨δ, d, q⟩)) ((a W' v).2 fun δ d q => o ⟨δ, d, q⟩)
  exact ⟨c, a, fun γ m => by rw [← hc γ m, add_sub_cancel]⟩
theorem off_orbits_pair_and_logForms_pair_subset {I : Type} {S : I → _} {V : Subgroup Y.F} {i j} {γ δ : Y.F} : (PlaceCondition Y ⊤ S W → PlaceCondition Y V ![γ • S i, δ • S j] W) ∧ LogFormsWithPolesInOrbits Y V ![γ • S i, δ • S j] V ⊆ LogFormsWithPolesInOrbits Y V S ⊤ :=
  have a : ∀ W, PlaceCondition Y ⊤ S W → PlaceCondition Y V ![γ • S i, δ • S j] W := fun _ o => ⟨o.1, Fin.forall_fin_two.2 ⟨fun ε _ e => o.2 i (ε * γ) trivial ((mul_smul ..).trans e), fun ε _ e => o.2 j (ε * δ) trivial ((mul_smul ..).trans e)⟩⟩
  ⟨a W, fun _ m => ⟨m.1, fun W o => m.2 W (a W o)⟩⟩
set_option maxHeartbeats 800000 in
theorem x5_of (p1 : P1) (p2 : P2) (x2 : X2) (p3 : P3) : X5 := by
  intro p Y V hp ok r S o2 gv
  have := Fact.mk hp
  obtain ⟨fin, du, cl⟩ := x2 p Y V hp ok r S o2 gv
  have nz := (p2 p Y V hp ok).2.2
  have := fin.to_subtype
  obtain ⟨T, tf, ht⟩ := p5_gen hp ok.1 (Subtype.val : LogFormsWithPolesInOrbits Y V S ⊤ → Y.E)
  obtain ⟨N, bd⟩ := ((tendsto_add_atTop_nat 1).eventually ((eventually_all_finite tf).2 fun t _ => (eventually_all_finite fin).2 fun m _ =>
    p5_ord ok (MvPolynomial.aeval Subtype.val t.1 / m ^ t.2))).exists
  obtain ⟨U₀, u0, hu⟩ := p5_sub (k := Y.k) (p := p) (fun U => let ⟨_, _, e, _⟩ := ok.2.2.2.2.2.2.2.2 U; Nat.finite_of_card_ne_zero (e.trans_ne (pow_ne_zero _ hp.ne_zero))) V (N + 1)
  obtain ⟨U, u1⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U₀.isOpen U₀.one_mem
  have u2 : U.toSubgroup ≤ V.toSubgroup := fun _ m => u0 (u1 m)
  choose ν n1 n2 using fun i => (x2 p Y U.toOpenSubgroup hp ok r S o2 gv).2.1 i 0
  choose μ m1 m2 using fun γ => du 0 0 γ 1
  rw [one_smul] at m2
  let G := {g : Fin (r + 1) × Y.F × Y.E // IsDualToPair Y V (g.2.1 • S g.1) (S 0) g.2.2}
  have : U.toSubgroup.FiniteIndex := let ⟨_, e⟩ := ok.2.1 U.toOpenSubgroup; ⟨e.trans_ne (pow_ne_zero _ hp.ne_zero)⟩
  let O := U.toSubgroup.subgroupOf V.toSubgroup
  have := Fintype.ofFinite (V.toSubgroup ⧸ O)
  have loc : ∀ W s, Y.IsParameterAtPlace W s → PlaceCondition Y ⊤ S W → ∃ (ψ f : G → Y.k⟦X⟧) (a : G → _ → Y.k) (b e : Y.k⟦X⟧ˣ), (∀ g, constantCoeff (ψ g) = 1) ∧ (∀ g, CompatibilityTheory.PowerSeries.derivative (R := _) (ψ g) = -(ψ g * f g)) ∧
      (∀ g, X ^ (N + 2) ∣ b.1 * (1 - ψ g) - X * e.1 * ∑ q : V.toSubgroup ⧸ O, a g q • ψ ⟨(0, q.out.1, μ q.out.1), m2 _⟩) ∧
      (∀ g n, (g.1.2.2 / Y.d s - Polynomial.aeval s (trunc n (f g))) / s ^ n ∈ W) ∧ ∀ g q, Y.HasValueAtPlace₈ W (ν g.1.1 (q.out.1⁻¹ * g.1.2.1) (q.out.1⁻¹ * 1) / Y.d s) (a g q) := fun W s h o => by
    obtain ⟨u, χ, t, -⟩ := p3 p Y V hp ok W s h
    have pl : ∀ i (γ : Y.F), IsPlaceTrivialOnConstants Y.k (γ • S i) := fun i γ => place_smul_of_place₂ Y (gv.1 i).1 γ
    have ne : ∀ i (γ δ : Y.F), γ • S i ≠ δ • W := fun i γ δ e => o.2 i (δ⁻¹ * γ) trivial (by rw [mul_smul, e, inv_smul_smul])
    have ev := fun i γ => ((p1 p Y V hp ok).1 _ (pl i γ)).2.1
    have es : ∀ i (γ : Y.F) w, coeffsMemValuationSubring (γ • S i) w → ∃ f, CuspidalAuxiliaryCondition (γ • S i) w f := fun i γ w c => ⟨.mk fun n => (ev i γ _ (c n)).choose, fun n => by rw [coeff_mk]; exact (ev i γ _ (c n)).choose_spec⟩
    have cf : ∀ i (γ : Y.F), coeffsMemValuationSubring (γ • S i) u := fun i γ n => (t.2.2 _ n (pl i γ)).2 fun δ _ => ne i γ δ
    choose v hv using fun i γ => es i γ u (cf i γ)
    choose w hw using fun i γ => es i γ u⁻¹ (p3_inv (cf i γ) t.1)
    have vw : ∀ i γ, v i γ * w i γ = 1 := fun i γ => ((hv i γ).mul (pl i γ) (hw i γ)).uq (pl i γ) (by rw [PowerSeries.mul_inv_cancel u (t.1.trans_ne one_ne_zero), ← map_one (PowerSeries.map (algebraMap Y.k Y.E))]; exact .k 1)
    have v0 : ∀ i γ, constantCoeff (v i γ) = 1 := fun i γ => value_at_place_unique (pl i γ) (by simpa [t.1] using hv i γ 0) (map_one (algebraMap Y.k Y.E) ▸ ev_const₂ 1)
    have lg : ∀ i γ, CuspidalAuxiliaryCondition (γ • S i) (-(CompatibilityTheory.PowerSeries.derivative (R := _) u * u⁻¹)) (-(CompatibilityTheory.PowerSeries.derivative (R := _) (v i γ) * w i γ)) := fun i γ => by
      simpa using (CuspidalAuxiliaryCondition.k (-1)).mul (pl i γ) (CuspidalAuxiliaryCondition.mul (u := CompatibilityTheory.PowerSeries.derivative (R := _) u) (f := CompatibilityTheory.PowerSeries.derivative (R := _) (v i γ)) (pl i γ) (fun n => by rw [coeff_derivative, coeff_derivative]; exact ev_mul_of_place (pl i γ) (hv i γ _) (by simpa using ev_const₂ (n + 1 : Y.k))) (hw i γ))
    choose f f1 f2 using fun g : G => g.2 W s h (by simpa only [one_smul] using (off_orbits_pair_and_logForms_pair_subset (δ := 1) (j := 0)).1 o)
    obtain ⟨φ, c, po⟩ := exists_pole_cocycle_inv p1 hp ok U.toOpenSubgroup h
    obtain ⟨t1, t2⟩ := eventually_X_pow_dvd_character_sub_one ok t
    obtain ⟨e, b, B⟩ := x5_B p1 Y V hp ok O (N + 2) h t (fun γ m => hu χ t1 t2 γ (u1 m)) ((Subgroup.map_subgroupOf_eq_of_le u2).symm ▸ po)
    choose z hz using fun i γ => ev i γ φ ((po.1 _ (pl i γ)).2 fun δ _ => ne i γ δ)
    have B' : ∀ i γ, X ^ (N + 2) ∣ v i γ + X * e.1 * ∑ q : V.toSubgroup ⧸ O, χ q.out⁻¹ * C (z i (q.out.1⁻¹ * γ)) - b := fun i γ => X_pow_dvd_iff.2 fun n l => by
      have := X_pow_dvd_iff.1 B n l
      rw [map_sub, sub_eq_zero, map_add] at this ⊢
      refine value_at_place_unique (pl i γ) (ev_add_ev (hv i γ n) ((CuspidalAuxiliaryCondition.k _).mul (pl i γ) (fun n => ?_) n)) (by rw [this]; exact CuspidalAuxiliaryCondition.k b n)
      rw [map_sum, map_sum]
      refine ev_finset_sum _ fun q => ?_
      rw [coeff_mul_C, coeff_mul_C]
      exact ev_mul_of_place (pl i γ) (CuspidalAuxiliaryCondition.k _ n) (by simpa [mul_smul] using ev_smul₂ q.out.1 (hz i (q.out.1⁻¹ * γ)))
    have χv : ∀ q : V.toSubgroup, v 0 q.1 * w 0 1 = χ q⁻¹ := fun q => by
      have := ((CuspidalAuxiliaryCondition.k (χ q)).mul (pl 0 q) (hv 0 q)).uq (pl 0 q) (f' := v 0 1) fun n => by simpa only [one_smul, t.2.1] using ev_smul₂ q.1 (hv 0 1 n)
      have i : χ q⁻¹ * χ q = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      linear_combination χ q⁻¹ * w 0 1 * this + χ q⁻¹ * vw 0 1 - v 0 q.1 * w 0 1 * i
    refine ⟨fun g => v g.1.1 g.1.2.1 * w 0 1, f, fun g q => z g.1.1 (q.out.1⁻¹ * g.1.2.1) - z 0 (q.out.1⁻¹ * 1), Units.mkOfMulEqOne _ _ (vw 0 1), e, fun g => by simpa [v0] using congrArg constantCoeff (vw 0 1), fun g => ?_, fun g => ?_, f1, fun g q => ?_⟩
    · have dw := congrArg (CompatibilityTheory.PowerSeries.derivative Y.k) (vw 0 1)
      rw [show f g = -(CompatibilityTheory.PowerSeries.derivative (R := _) (v g.1.1 g.1.2.1) * w g.1.1 g.1.2.1) - -(CompatibilityTheory.PowerSeries.derivative (R := _) (v 0 1) * w 0 1) from PowerSeries.ext fun n => (exists_polar_part_coeff_neg_derivative p1 hp ok h t n).elim fun c q => (f2 g n _ c _ _ q (lg _ _ n) (by simpa only [one_smul] using lg 0 1 n)).symm.trans (map_sub ..).symm]
      simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul] at dw ⊢
      linear_combination v g.1.1 g.1.2.1 * w 0 1 * dw - v g.1.1 g.1.2.1 * CompatibilityTheory.PowerSeries.derivative Y.k (w 0 1) * vw 0 1 - w 0 1 * CompatibilityTheory.PowerSeries.derivative Y.k (v g.1.1 g.1.2.1) * vw g.1.1 g.1.2.1
    · convert dvd_sub (B' 0 1) (B' g.1.1 g.1.2.1) using 1
      simp only [χv, smul_eq_C_mul, map_sub, sub_mul, Finset.sum_sub_distrib, mul_comm (χ _), Units.val_mkOfMulEqOne]
      linear_combination -v g.1.1 g.1.2.1 * vw 0 1
    obtain ⟨F, F1, F2⟩ := n2 g.1.1 (q.out.1⁻¹ * g.1.2.1) (q.out.1⁻¹ * 1) W s h (off_orbits_pair_and_logForms_pair_subset.1 o)
    have := p5_e1 h (F1 1)
    rwa [← F2 0 φ c _ _ (by simpa using po) (hz _ _) (hz _ _)] at this
  refine ⟨U.toOpenSubgroup, u2, fun σ W W' ⟨o, o', s, s', c, _, h, h', ev⟩ n m P e i j z => ?_⟩
  obtain ⟨χ, f, a, b, y, c1, c2, c3, c4, c5⟩ := loc W s h o
  obtain ⟨χ', f', a', b', y', d1, d2, d3, d4, d5⟩ := loc W' s' h' o'
  obtain ⟨m₀, k1, k2⟩ := nz W' s' h'
  replace k1 : m₀ ∈ LogFormsWithPolesInOrbits Y V S ⊤ := ⟨k1.1, fun W _ => k1.2 W⟩
  have w : ∀ g q, a' g q = c * σ.toRingHom (a g q) := fun g q => value_at_place_unique h'.1 (d5 g q) (ev _ ((off_orbits_pair_and_logForms_pair_subset (W := W)).2 (n1 _ _ _)) _ (c5 g q))
  simp only [w] at d3
  obtain ⟨δ, dδ⟩ : ∃ δ, constantCoeff (f' δ) ≠ 0 := by
    by_contra! q
    refine (AddSubgroup.closure_induction (p := fun m _ => W'.valuation (m / Y.d s') < 1) (by rintro m ⟨i, γ, d, -⟩; simpa [CharPTower.HasValueAtPlace₈, q] using p5_e1 h' (d4 ⟨(i, γ, m), d⟩ 1)) (by simp) (fun a b _ _ u v => by rw [add_div]; exact W'.valuation.map_add_lt u v)
      (fun a _ u => by rwa [neg_div, Valuation.map_neg]) (cl k1)).ne k2
  obtain ⟨θ, t, t1, t2, t3⟩ := p5_ps σ.toRingHom c b y b' y' c1 d1 c2 d2 c3 d3 dδ
  have ad : ∀ {W : ValuationSubring Y.E} {s a b : Y.E} {f g : Y.k⟦X⟧}, isExpansionToOrder W s (N + 1) a f → isExpansionToOrder W s (N + 1) b g → isExpansionToOrder W s (N + 1) (a - b) (f - g) := fun ⟨g, w, h, i, e, e'⟩ ⟨g', w', h', i', q, q'⟩ =>
    ⟨g - g', w - w', h - h', sub_mem i i', by rw [e, q, map_sub]; ring, by rw [e', q', Polynomial.coe_sub]; ring⟩
  have z0 : ∀ {W : ValuationSubring Y.E} {s : Y.E}, isExpansionToOrder W s (N + 1) 0 (0 : Y.k⟦X⟧) := ⟨0, 0, 0, zero_mem _, by simp, by simp⟩
  choose F g1 g2 using fun l : LogFormsWithPolesInOrbits Y V S ⊤ => AddSubgroup.closure_induction (p := fun m _ => ∃ F, isExpansionToOrder W s (N + 1) (m / Y.d s) F ∧ isExpansionToOrder W' s' (N + 1) (m / Y.d s') (t * θ F))
    (by rintro m ⟨i, γ, d, -⟩; exact ⟨_, p5_tr (p5_s0 h) (c4 ⟨(i, γ, m), d⟩ (N + 1)) (by rw [sub_self]; exact dvd_zero _), p5_tr (p5_s0 h') (d4 ⟨(i, γ, m), d⟩ (N + 1)) (t3 _)⟩) ⟨0, by simpa using z0, by simpa using z0⟩
    (fun a b _ _ ⟨F, u, u'⟩ ⟨G, v, v'⟩ => ⟨F + G, by simpa [add_div] using ad u (ad z0 v), by simpa [add_div, mul_add] using ad u' (ad z0 v')⟩) (fun a _ ⟨F, u, u'⟩ => ⟨-F, by simpa [neg_div] using ad z0 u, by simpa [neg_div] using ad z0 u'⟩) (cl l.2)
  have := ht σ.toRingHom (fun P e j z o => ?_) _ e (j.rename_isHomogeneous (f := fun l => ⟨m l, i l⟩)) (by rw [MvPolynomial.aeval_rename]; exact z)
  · rw [MvPolynomial.map_rename, MvPolynomial.aeval_rename] at this
    exact this
  have r := p5_iff h.1 h.2.2.1 (p5_s0 h) (p5_ev h.1 h.2.2.1 g1 P)
  have r' := p5_iff h'.1 h'.2.2.1 (p5_s0 h') (p5_ev h'.1 h'.2.2.1 g2 (P.map σ.toRingHom))
  simp only [div_eq_inv_mul _ (Y.d _), p5_hom j, p5_hom (j.map _)] at r r'
  have x : θ (MvPolynomial.aeval F P) = MvPolynomial.aeval (fun l => θ (F l)) (P.map σ.toRingHom) := by
    rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, show θ.comp (algebraMap _ _) = (algebraMap _ _).comp σ.toRingHom from RingHom.ext t1]
    rfl
  have := map_dvd θ (r.1 (by rw [z]; simp))
  rw [map_pow, x] at this
  have := r'.2 (((pow_dvd_pow_of_dvd t2 _).trans this).mul_left _)
  have m0 : m₀ / Y.d s' ≠ 0 := fun o => by simp [o] at k2
  have k3 : (m₀ / Y.d s')⁻¹ ∈ W' := by rw [← W'.valuation_le_one_iff, map_inv₀, k2, inv_one]
  obtain ⟨m3, m4⟩ := div_ne_zero_iff.1 m0
  refine (div_eq_zero_iff.1 (bd _ o m₀ k1 W' s' h' ?_)).resolve_right (pow_ne_zero _ m3)
  convert mul_mem (pow_mem k3 e) this using 1
  rw [inv_div, div_pow, inv_pow]
  field_simp
end ProPGrothendieck.CurveTowers.W.X

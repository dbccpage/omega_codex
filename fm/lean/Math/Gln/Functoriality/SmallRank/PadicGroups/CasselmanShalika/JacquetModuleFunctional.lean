import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RankOneStatements
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.IwahoriFactorisation
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.OddMatrixIdentities
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
namespace Fr
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {μ ν : Fin n → ℤ}
def W (μ : Fin n → ℤ) : OddUnitaryIndex n → ℤ := wG (wtL μ)
theorem W_add (i : OddUnitaryIndex n) : W (μ + ν) i = W μ i + W ν i := by
  rcases i with (i | i) | i <;> simp [W, wG, wtL, add_comm]
theorem W_neg (i : OddUnitaryIndex n) : W (-μ) i = -W μ i := by
  rcases i with (i | i) | i <;> simp [W, wG, wtL]
theorem W_nsmul (k : ℕ) (i : OddUnitaryIndex n) : W (k • μ) i = k * W μ i := by
  rcases i with (i | i) | i <;> simp [W, wG, wtL]
theorem cocharacterWeight_swap (i : OddUnitaryIndex n) : W μ (sw i) = -W μ i := by
  rcases i with (i | i) | i <;> simp [W, wG, wtL, sw]
theorem cocharacterWeight_borel_eq_position (i : OddUnitaryIndex n) : W (lB n) i = pp i := by
  rcases i with (i | i) | i <;> simp [W, wG, wtL, pp, wtB, lB]
theorem unitaryTorus_add : tU (v := v) (μ + ν) = tU μ * tU ν := by rw [tU, tμ_add, oddLevi_mul]; rfl
theorem torusElement_neg : tU (v := v) (-μ) = (tU μ)⁻¹ := by rw [tU, tμ_neg, oddLevi_inv]; rfl
def e (v : Pl F) [StarRing (Fv F v)] (μ : Fin n → ℤ) : OddUnitaryIndex n → Fv F v :=
  Sum.elim (Sum.elim (fun i => (unif v ^ μ i).val) fun i => star (unif v ^ (-μ i)).val) 1
theorem tμ_inv_val : ((tμ n v μ)⁻¹).val = diagonal fun i => (unif v ^ (-μ i)).val := by
  rw [← tμ_neg]; rfl
theorem mat_torusElement_eq_diagonal : mat (tU (v := v) μ) = diagonal (e v μ) := by
  rw [tU, mat_oddLevi, tμ_inv_val, show (tμ n v μ).val = diagonal fun i => (unif v ^ μ i).val from rfl, diagonal_conjTranspose]
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [e, diagonal_apply, one_apply]
theorem norm_e (i : OddUnitaryIndex n) : ‖e v μ i‖ = qv v ^ (-W μ i) := by
  rcases i with (i | i) | i
  · exact norm_unif_zpow (v := v) (μ i)
  · show ‖star (unif v ^ (-μ i)).val‖ = _
    rw [norm_star, norm_unif_zpow]; rfl
  · show ‖(1 : Fv F v)‖ = qv v ^ (-(0 : ℤ))
    simp
theorem mon_t (μ : Fin n → ℤ) : Mon (tU (v := v) μ) 1 (W μ) :=
  ⟨fun i j => by
    rw [mat_torusElement_eq_diagonal]
    show _ = if j = i then _ else _
    by_cases h : j = i
    · subst h; simp [norm_e]
    · rw [diagonal_apply_ne _ (Ne.symm h), if_neg h, norm_zero], fun i => rfl, fun i => cocharacterWeight_swap i⟩
theorem e_mul (i : OddUnitaryIndex n) : e v (-μ) i * e v μ i = 1 := by
  have := congrFun (congrFun (show mat (tU (v := v) (-μ)) * mat (tU (v := v) μ) = 1 by
    rw [← mat_mul, torusElement_neg, inv_mul_cancel, mat_one]) i) i
  rwa [mat_torusElement_eq_diagonal, mat_torusElement_eq_diagonal, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq] at this
theorem conj_val (w : OddUnitaryAtPlace n v) (i j) : mat ((tU ν)⁻¹ * w * tU ν) i j = e v (-ν) i * mat w i j * e v ν j := by
  rw [← torusElement_neg, mat_mul, mat_mul, mat_torusElement_eq_diagonal, mat_torusElement_eq_diagonal, mul_diagonal, diagonal_mul]
theorem conj_low {w : OddUnitaryAtPlace n v} {m : ℕ} (hK : ∀ i j, ‖mat w i j‖ ≤ 1) (hr : w ∈ unitaryUnipotentRadical (OddFormMatrix n (Fv F v)) (fun i => -pp i))
    (hν : ∀ i j, pp i < pp j → W ν i + ((m + 1 : ℕ) : ℤ) ≤ W ν j) :
    ((tU ν)⁻¹ * w * tU ν : OddUnitaryAtPlace n v).val ∈ PrincipalCongruenceSubgroupGL v (OddUnitaryIndex n) (m + 1) := by
  have R := mem_unipotentRadicalGL.1 (Subgroup.mem_subgroupOf.1 hr)
  refine (mem_principalCongruenceSubgroupGL_pos (Nat.succ_pos m)).2 fun i j => ?_
  show ‖(mat ((tU ν)⁻¹ * w * tU ν : OddUnitaryAtPlace n v) - 1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) i j‖ ≤ (qv v)⁻¹ ^ (m + 1)
  have p0 : 0 ≤ (qv v)⁻¹ ^ (m + 1) := pow_nonneg (inv_nonneg.2 (residueCard_pos₃ v).le) _
  rw [Matrix.sub_apply, conj_val]
  by_cases l : pp i < pp j
  · rw [one_apply_ne (eq_iff_position_eq.not.2 l.ne), sub_zero, norm_mul, norm_mul, norm_e, norm_e, W_neg, neg_neg]
    have c := residueCard_pos₃ v
    calc qv v ^ W ν i * ‖mat w i j‖ * qv v ^ (-W ν j) ≤ qv v ^ W ν i * 1 * qv v ^ (-W ν j) := by
          have := hK i j
          gcongr
      _ = qv v ^ (W ν i - W ν j) := by rw [mul_one, ← zpow_add₀ (residueCard_ne_zero₄ v), sub_eq_add_neg]
      _ ≤ qv v ^ (-((m + 1 : ℕ) : ℤ)) := zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by have := hν i j l; omega)
      _ = _ := by rw [_root_.zpow_neg, zpow_natCast, inv_pow]
  · rw [show mat w i j = _ from R i j (by simpa using not_lt.1 l)]
    by_cases h : i = j
    · subst h; rw [one_apply_eq, mul_one, e_mul, sub_self, norm_zero]; exact p0
    · rw [one_apply_ne h, mul_zero, zero_mul, sub_zero, norm_zero]; exact p0
def D (μ : Fin n → ℤ) : Prop := ∀ i j : OddUnitaryIndex n, pp i < pp j → W μ i ≤ W μ j
theorem D.anti (h : D μ) : Antitone μ := fun i j x => by
  rcases x.eq_or_lt with rfl | x
  · exact le_rfl
  · have y : (i : ℕ) < j := x
    exact h (Sum.inl (Sum.inl j)) (Sum.inl (Sum.inl i)) (by simp [pp, wG, wtB]; omega)
theorem D.last (h : D μ) : 0 ≤ lastZ μ := by
  simp only [lastZ, dotProduct]
  refine Finset.sum_nonneg fun i _ => ?_
  have h0 : (0 : ℤ) ≤ μ i := h (Sum.inr ()) (Sum.inl (Sum.inl i)) (by
    simp [pp, wG, wtB])
  simp only [eA]; split_ifs <;> simp [h0]
theorem eventually_cocharacterWeight_add_le (μ : Fin n → ℤ) (m : ℤ) : ∀ᶠ k : ℕ in atTop, ∀ i j : OddUnitaryIndex n, pp i < pp j →
    W (k • lB n + μ) i + m ≤ W (k • lB n + μ) j := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => (eventually_ge_atTop (W μ i + m - W μ j).toNat).mono
    fun k hk x => ?_
  simp only [W_add, W_nsmul, cocharacterWeight_borel_eq_position]
  have : W μ i + m - W μ j ≤ k := by omega
  nlinarith
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V} (hs : Smooth π)
theorem average_unitaryTorus_apply_eq_of_bound {g : OddUnitaryAtPlace n v} (h : Bd (Pg 1 (W (-μ))) g) (z : V) :
    ej hs I_cpt (π (tU μ) (π g z)) = ej hs I_cpt (π (tU μ) z) := by
  have := (mon_t (v := v) (-μ)).bd h
  rw [torusElement_neg, inv_inv] at this
  rw [← ej_apply_translate hs I_cpt this (π (tU μ) z), ← pi_mul, ← pi_mul, inv_mul_cancel_right]
theorem diag_bd {d : OddUnitaryAtPlace n v} (h : d ∈ OddUnitaryIntegralSubgroup n v) (h0 : (mat d).IsDiag) (P) : Bd P d := bd_of fun i j => by
  by_cases x : i = j
  · exact .inr ⟨0, by simpa using mem_oddUnitaryIntegralSubgroup_iff.1 h i j, by simp [x]⟩
  · exact .inl (h0 x)
theorem kn (h : D μ) {u : OddUnitaryAtPlace n v} (hu : u ∈ OddUnitaryBorelRadical n (Fv F v)) (hI : u ∈ UnitaryIwahori n v) (z : V) :
    (ej hs I_cpt ∘ₗ π (tU μ)) (π u z) = (ej hs I_cpt ∘ₗ π (tU μ)) z := by
  have R := mem_unipotentRadicalGL.1 (Subgroup.mem_subgroupOf.1 hu)
  refine average_unitaryTorus_apply_eq_of_bound hs (bd_of fun i j => ?_) z
  have N : (0 : ℤ) ≤ 2 * n + 1 := by positivity
  rcases lt_trichotomy (pp i) (pp j) with x | x | x
  · exact .inl (by rw [show mat u i j = _ from R i j x.le, one_apply_ne (eq_iff_position_eq.not.2 x.ne)])
  · obtain rfl := eq_iff_position_eq.2 x
    exact .inr ⟨0, by simpa using (mem_I.1 hI).1 i i, by simp⟩
  · exact .inr ⟨0, by simpa using (mem_I.1 hI).1 i j, by
      have := h j i x; simp only [Pg, W_neg, Equiv.Perm.one_apply]
      nlinarith [mul_nonneg N (sub_nonneg.2 this)]⟩
theorem deep (y : V) : ∃ m : ℕ, ∀ ν : Fin n → ℤ, (∀ i j, pp i < pp j → W ν i + (m : ℤ) ≤ W ν j) → ∀ μ, D μ →
    ej hs I_cpt (π (tU μ) (ej hs I_cpt (π (tU ν) y))) = ej hs I_cpt (π (tU μ) (π (tU ν) y)) := by
  have B : (𝓝 (1 : OddUnitaryAtPlace n v)).HasBasis (fun _ : ℕ => True) fun m => Subtype.val ⁻¹' (PrincipalCongruenceSubgroupGL v (OddUnitaryIndex n) m : Set _) := by
    rw [nhds_subtype_eq_comap]; exact principalCongruenceSubgroupGL_basis.comap _
  obtain ⟨m, -, hm⟩ := B.mem_iff.1 (smooth_iff.1 hs y)
  refine ⟨m + 1, fun ν hν μ hμ => master hs I_cpt (ej hs I_cpt ∘ₗ π (tU μ)) _ fun j hj => ?_⟩
  obtain ⟨u, u1, u2, l, l1, l2, rfl⟩ := fact j hj
  rw [pi_mul, kn hs hμ u1 u2]
  obtain ⟨z, zK, zd, zr⟩ := low l l1 l2
  have c := conj_low (ν := ν) (w := z⁻¹ * l) (fun i j => mem_oddUnitaryIntegralSubgroup_iff.1 (mul_mem (inv_mem zK) (I_le l1)) i j) zr hν
  have h3 : π (z⁻¹ * l) (π (tU ν) y) = π (tU ν) y := by
    rw [← pi_mul, show z⁻¹ * l * tU ν = tU ν * ((tU ν)⁻¹ * (z⁻¹ * l) * tU ν) by group, pi_mul,
      hm ((mem_principalCongruenceSubgroupGL.2 ⟨(mem_principalCongruenceSubgroupGL.1 c).1.mono (Nat.le_succ m), (mem_principalCongruenceSubgroupGL.1 c).2.mono (Nat.le_succ m)⟩))]
  rw [show l = z * (z⁻¹ * l) by group, pi_mul, h3]
  exact average_unitaryTorus_apply_eq_of_bound hs (diag_bd zK zd _) _
theorem frob' (l : fx π (UnitaryIwahori n v) →ₗ[ℂ] ℂ) (c : (Fin n → ℤ) → ℂ) (c1 : ∀ μ ν, c (μ + ν) = c μ * c ν) (c0 : ∀ μ, c μ ≠ 0)
    (hl : ∀ μ : Fin n → ℤ, Antitone μ → 0 ≤ lastZ μ → ∀ y : fx π (UnitaryIwahori n v),
      l ⟨_, ej_mem_fx hs I_cpt (π (tU μ) y)⟩ = c μ * l y) :
    ∃ L : V →ₗ[ℂ] ℂ, (∀ y : fx π (UnitaryIwahori n v), L y = l y) ∧ (∀ u ∈ OddUnitaryBorelRadical n (Fv F v), ∀ z, L (π u z) = L z) ∧
      (∀ μ z, L (π (tU μ) z) = c μ * L z) ∧ ∀ d ∈ OddUnitaryIntegralSubgroup n v, (mat d).IsDiag → ∀ z, L (π d z) = L z := by
  have hD : ∀ μ, D μ → ∀ y : fx π (UnitaryIwahori n v), l ⟨_, ej_mem_fx hs I_cpt (π (tU μ) y)⟩ = c μ * l y :=
    fun μ h => hl μ h.anti h.last
  obtain ⟨E, hE⟩ : ∃ E : V →ₗ[ℂ] ℂ, ∀ z, E z = l ⟨_, ej_mem_fx hs I_cpt z⟩ :=
    ⟨l ∘ₗ LinearMap.codRestrict _ (ej hs I_cpt) (ej_mem_fx hs I_cpt), fun _ => rfl⟩
  have Ec : ∀ z z', ej hs I_cpt z = ej hs I_cpt z' → E z = E z' := fun z z' e => by simp only [hE, e]
  have dm : ∀ μ, ∀ᶠ k : ℕ in atTop, D (k • lB n + μ) := fun μ =>
    (eventually_cocharacterWeight_add_le μ 0).mono fun k h i j x => by simpa using h i j x
  have G : ∀ y, ∃ x, ∀ μ, ∀ᶠ k : ℕ in atTop, E (π (tU (k • lB n + μ)) y) = c (k • lB n + μ) * x := fun y => by
    obtain ⟨m, hm⟩ := deep hs y
    obtain ⟨k, hk⟩ := (eventually_cocharacterWeight_add_le (n := n) 0 m).exists
    generalize k • lB n + 0 = ν at hk
    refine ⟨(c ν)⁻¹ * E (π (tU ν) y), fun μ => (dm (μ - ν)).mono fun k h => ?_⟩
    rw [show k • lB n + μ = k • lB n + (μ - ν) + ν by abel, unitaryTorus_add, pi_mul, ← Ec _ _ (hm ν hk _ h), hE,
      hD _ h ⟨_, ej_mem_fx hs I_cpt _⟩, ← hE, c1 _ ν, mul_assoc, mul_inv_cancel_left₀ (c0 _)]
  choose f hf using G
  have U : ∀ y x, (∀ᶠ k : ℕ in atTop, E (π (tU (k • lB n + 0)) y) = c (k • lB n + 0) * x) → f y = x := fun y x h =>
    let ⟨k, a, b⟩ := ((hf y 0).and h).exists; mul_left_cancel₀ (c0 _) (a.symm.trans b)
  obtain ⟨L, hL⟩ : ∃ L : V →ₗ[ℂ] ℂ, ∀ z, L z = f z :=
    ⟨⟨⟨f, fun x y => U _ _ (((hf x 0).and (hf y 0)).mono fun k h => by rw [map_add, map_add, h.1, h.2, mul_add])⟩,
      fun a x => U _ _ ((hf x 0).mono fun k h => by rw [map_smul, map_smul, h]; simp [mul_left_comm])⟩, fun _ => rfl⟩
  have U' : ∀ y x, (∀ᶠ k : ℕ in atTop, E (π (tU (k • lB n + 0)) y) = c (k • lB n + 0) * x) → L y = x :=
    fun y x h => (hL y).trans (U y x h)
  have hf' : ∀ y μ, ∀ᶠ k : ℕ in atTop, E (π (tU (k • lB n + μ)) y) = c (k • lB n + μ) * L y :=
    fun y μ => (hf y μ).mono fun k h => by rw [hL]; exact h
  refine ⟨L, fun y => U' _ _ ((dm 0).mono fun k h => by rw [hE, hD _ h]), fun u hu z => U' _ _ ?_,
    fun μ z => U' _ _ ((hf' z μ).mono fun k h => by
      have t : π (tU (k • lB n + 0)) (π (tU μ) z) = π (tU (k • lB n + μ)) z := by rw [add_zero, unitaryTorus_add, pi_mul]
      rw [t, h, add_zero, c1, mul_assoc]),
    fun d h h0 z => U' _ _ ((hf' z 0).mono fun k e => (Ec _ _ (average_unitaryTorus_apply_eq_of_bound hs (diag_bd h h0 _) z)).trans e)⟩
  have R := mem_unipotentRadicalGL.1 (Subgroup.mem_subgroupOf.1 hu)
  obtain ⟨B, hB⟩ := (Set.finite_range fun x : OddUnitaryIndex n × OddUnitaryIndex n => ‖mat u x.1 x.2‖).bddAbove
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (one_lt_residueCard₇ v)
  refine ((hf' z 0).and (eventually_cocharacterWeight_add_le (n := n) 0 m)).mono fun k e => (Ec _ _ (average_unitaryTorus_apply_eq_of_bound hs (bd_of fun i j => ?_) z)).trans e.1
  have N : (0 : ℤ) ≤ 2 * n + 1 := by positivity
  rcases lt_trichotomy (pp i) (pp j) with x | x | x
  · exact .inl (by rw [show mat u i j = _ from R i j x.le, one_apply_ne (eq_iff_position_eq.not.2 x.ne)])
  · obtain rfl := eq_iff_position_eq.2 x
    exact .inr ⟨0, by rw [show mat u i i = _ from R i i le_rfl, one_apply_eq]; simp, by simp⟩
  · exact .inr ⟨m, by simpa using (hB ⟨(i, j), rfl⟩).trans hm.le, by
      have := e.2 j i x; simp only [Pg, W_neg, Equiv.Perm.one_apply]
      nlinarith [mul_nonneg N (sub_nonneg.2 this)]⟩
end Fr
theorem frob : StFrob := fun F _ _ v _ _ n V _ _ π hs l c c1 c0 hl => Fr.frob' hs l c c1 c0 hl
end UnitaryLift.UnitaryCasselmanShalika₂

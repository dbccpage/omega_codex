import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.DecompositionExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFalseCase
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.NodalCurveReduction ProPGrothendieck.CurveFamilyReduction AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
open scoped Classical
section
variable {k Ω : Type} [Field k] [Field Ω] {V : ValuationSubring Ω} {π : Ω → k}
theorem eq_zero_of_residue_eq_zero_of_unit (v : NodalCurveReduction.IsResidueMap₂ V π) {g : Ω} (a : g ∈ V) (b : g⁻¹ ∈ V) (c : π g = 0) : g = 0 := by
  by_contra n
  have := v.mul _ a _ b
  rw [mul_inv_cancel₀ n, v.one, c, zero_mul] at this
  exact one_ne_zero this
theorem zpow_mem_and_residue_zpow₂ (v : NodalCurveReduction.IsResidueMap₂ V π) {a : Ω} (ha : a ∈ V) (h0 : π a ≠ 0) (m : ℤ) : a ^ m ∈ V ∧ π (a ^ m) = π a ^ m := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using ⟨pow_mem ha n, v.pow ha n⟩
  · have := v.inv (pow_mem ha n) (by rw [v.pow ha]; exact pow_ne_zero _ h0)
    simpa [v.pow ha] using this
theorem mem_and_residue_eq_of_valuation_sub_lt_one (v : NodalCurveReduction.IsResidueMap₂ V π) {a c : Ω} (hc : c ∈ V) (h : V.valuation (a - c) < 1) : a ∈ V ∧ π a = π c :=
  have m : a ∈ V := by simpa using add_mem ((V.valuation_le_one_iff _).1 h.le) hc
  ⟨m, (v.eq_iff m hc).2 h⟩
theorem comap_valuation_le_iff {L : Type} [Field L] [Algebra L Ω] (x y : L) : (V.comap (algebraMap L Ω)).valuation x ≤ (V.comap (algebraMap L Ω)).valuation y ↔
    V.valuation (algebraMap L Ω x) ≤ V.valuation (algebraMap L Ω y) := by
  have : (V.comap (algebraMap L Ω)).valuation.IsEquiv (V.valuation.comap (algebraMap L Ω)) := Valuation.isEquiv_iff_val_le_one.2 fun {z} => by
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]; rfl
  exact this x y
end
theorem dk_holds₂ : DK := by
  intro k Ω _ _ _ _ _ _ _ t ht V π C v vc
  have x0 : Transcendental k (t 0) := ht.1.transcendental 0
  have : Algebra.IsAlgebraic k⟮t 0⟯ Ω := by
    have := ht.isAlgebraic_field
    rwa [Set.range_unique] at this
  obtain ⟨L, hL⟩ : ∃ L, adjoin k ((insert (t 0) C : Finset Ω) : Set Ω) = L := ⟨_, rfl⟩
  have mL : ∀ z ∈ insert (t 0) C, z ∈ L := fun z h => hL ▸ subset_adjoin _ _ (Finset.mem_coe.2 h)
  have x1 := mL _ (Finset.mem_insert_self _ _)
  obtain ⟨g, _, _, _, -⟩ := exists_genus_of_adjoin_finset (t 0) x0 _ L hL x1
  have : Algebra.IsAlgebraic L Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := k⟮t 0⟯) L fun a => adjoin_simple_le_iff.2 x1 a.2
  have : IsGalois L Ω := ProPGrothendieck.SenTheoryCharts.isGalois_of_isAlgClosed_charZero L Ω
  let b : Place k L := ⟨V.comap (algebraMap L Ω), fun a => (vc a).1, fun e => by
    have q : ∀ z ∈ L, z ∈ V := fun z h => (show (⟨z, h⟩ : L) ∈ V.comap (algebraMap L Ω) from e ▸ trivial)
    have m := sub_mem x1 (L.algebraMap_mem (π (t 0)))
    have := eq_zero_of_residue_eq_zero_of_unit v (q _ m) (q _ (inv_mem m)) (by rw [v.sub (q _ x1) (vc _).1, (vc _).2, sub_self])
    exact x0 (sub_eq_zero.1 this ▸ isAlgebraic_algebraMap _)⟩
  obtain ⟨w, hw⟩ := exists_isUnif_thm b
  obtain ⟨ε, e1, e2⟩ := exists_compatible_primitiveRoots₂ k
  obtain ⟨γ, n1, n2⟩ := stab (k := k) Ω {m | m ≠ 0} ε V b w (fun E _ _ d hd => ne_zero_of_dvd_ne_zero Module.finrank_pos.ne' hd) e1 (fun m n _ h => e2 m n h) rfl hw
  have kp := (n1 γ).1 (subset_closure (Subgroup.mem_zpowers γ))
  have sc : ∀ a, γ (algebraMap k Ω a) = algebraMap k Ω a := fun a => γ.commutes (algebraMap k L a)
  have ev : ∀ f ∈ V, π (γ f) = π f := fun f hf => by
    have m := sub_mem hf (vc (π f)).1
    by_contra c
    have h := (v.inv ((kp _).1 m) (by rw [map_sub, sc, v.sub ((kp _).1 hf) (vc _).1, (vc _).2]; exact sub_ne_zero.2 c)).1
    rw [← map_inv₀, ← kp] at h
    have := sub_eq_zero.1 (eq_zero_of_residue_eq_zero_of_unit v m h (by rw [v.sub hf (vc _).1, (vc _).2, sub_self]))
    exact c (by rw [this, sc])
  set u : Ω := algebraMap _ _ w with hu
  have u0 : u ≠ 0 := by simpa [hu] using hw.1
  have u1 : V.valuation u < 1 := by simpa [hu] using (comap_valuation_le_iff (V := V) 1 w).not.1 (not_le.2 hw.2.1)
  have up : 0 < V.valuation u := zero_lt_iff.2 (by simpa using u0)
  have ex : ∀ a : Ω, ∃ (n : ℕ) (m : ℤ), a ≠ 0 → n ≠ 0 ∧ V.valuation a ^ (n : ℤ) = V.valuation u ^ m := fun a => by
    by_cases a0 : a = 0
    · exact ⟨0, 0, fun h => absurd a0 h⟩
    obtain ⟨n, n0, c, c0, h⟩ := exists_valuation_pow_eq_of_isAlgebraic₂ V (Algebra.IsAlgebraic.isAlgebraic (R := L) a) a0
    have := ord_spec b hw c0
    rw [← map_zpow₀] at this
    refine ⟨n, ord b c, fun _ => ⟨n0, ?_⟩⟩
    rw [zpow_natCast, h, ← map_zpow₀, hu, ← map_zpow₀]
    exact le_antisymm ((comap_valuation_le_iff _ _).1 this.le) ((comap_valuation_le_iff _ _).1 this.ge)
  choose n m hn using ex
  have uq : ∀ a ≠ 0, ∀ i j : ℤ, V.valuation a ^ i = V.valuation u ^ j → (i : ℚ) * (m a / n a) = j := fun a a0 i j h => by
    have : V.valuation u ^ (m a * i) = V.valuation u ^ (j * n a) := by rw [zpow_mul, zpow_mul, ← (hn a a0).2, ← h, ← zpow_mul, ← zpow_mul, mul_comm]
    have h2 : ((m a * i : ℤ) : ℚ) = (j * n a : ℤ) := congrArg _ (zpow_right_injective₀ up u1.ne this)
    have : (n a : ℚ) ≠ 0 := by exact_mod_cast (hn a a0).1
    push_cast at h2
    field_simp
    linarith
  have ka : ∀ a ≠ 0, γ a / a ∈ V ∧ π (γ a / a) = ε (n a) ^ m a := fun a a0 => by
    obtain ⟨n0, h⟩ := hn a a0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero n0)
    have r0 : r ≠ 0 := fun c => u0 (by rw [← hr, c, zero_pow n0])
    obtain ⟨a1, a2⟩ := mem_and_residue_eq_of_valuation_sub_lt_one v (vc _).1 (n2 r (n a) (by rw [← map_pow, hr]))
    rw [(vc _).2] at a2
    obtain ⟨a3, a4⟩ := zpow_mem_and_residue_zpow₂ v a1 (by rw [a2]; exact (e1 _ n0).ne_zero n0) (m a)
    have b1 : V.valuation (a / r ^ m a) = 1 := (pow_eq_one_iff_of_nonneg zero_le n0).1 (by
      rw [map_div₀, div_pow, ← zpow_natCast, h, map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← map_pow, hr, div_self (zpow_ne_zero _ up.ne')])
    have b2 := (V.valuation_le_one_iff _).1 b1.le
    have b3 := (v.ne_zero_iff b2).2 b1
    obtain ⟨b4, b5⟩ := v.div ((kp _).1 b2) b2 b3
    have : γ a / a = γ (a / r ^ m a) / (a / r ^ m a) * (γ r / r) ^ m a := by
      have := zpow_ne_zero (m a) r0
      have : γ r ^ m a ≠ 0 := zpow_ne_zero _ (by simpa using r0)
      rw [map_div₀, map_zpow₀, div_zpow]; field_simp
    rw [this]
    exact ⟨mul_mem b4 a3, by rw [v.mul _ b4 _ a3, b5, ev _ b2, div_self b3, one_mul, a4, a2]⟩
  refine ⟨γ.toRingEquiv, fun a => m a / n a, ?_, sc, fun z h => γ.commutes ⟨z, mL z (Finset.mem_insert_of_mem h)⟩⟩
  refine ⟨fun a a0 c c0 => ?_, fun a a0 => ?_, ⟨fun f hf => ?_, fun a => ?_⟩, fun a a0 h => ?_, u, u0, γ.commutes w, by simpa using uq u u0 1 1 rfl⟩
  · have := uq _ (mul_ne_zero a0 c0) (n a * n c) (m a * n c + m c * n a) (by
      rw [map_mul, mul_zpow, zpow_mul, (hn a a0).2, mul_comm (n a : ℤ), zpow_mul, (hn c c0).2, zpow_add₀ up.ne', zpow_mul, zpow_mul])
    have h1 : (n a : ℚ) ≠ 0 := by exact_mod_cast (hn a a0).1
    have h2 : (n c : ℚ) ≠ 0 := by exact_mod_cast (hn c c0).1
    push_cast at this
    generalize (m (a * c) : ℚ) / n (a * c) = z at this ⊢
    field_simp
    linarith
  · obtain ⟨n0, h⟩ := hn a a0
    rw [← pow_lt_one_iff_of_nonneg zero_le n0, ← zpow_natCast, h, zpow_lt_one_iff_right_of_lt_one₀ up u1, div_pos_iff_of_pos_right (by exact_mod_cast Nat.pos_of_ne_zero n0), Int.cast_pos]
  · exact (v.eq_iff ((kp f).1 hf) hf).1 (ev f hf)
  · by_cases a0 : a = 0
    · simp [a0]
    have := (v.ne_zero_iff (ka a a0).1).1 (by rw [(ka a a0).2]; exact zpow_ne_zero _ ((e1 _ (hn a a0).1).ne_zero (hn a a0).1))
    rw [map_div₀, div_eq_one_iff_eq (by simpa using a0)] at this
    exact this
  · have : π (γ a / a) = 1 := (mem_and_residue_eq_of_valuation_sub_lt_one v V.one_mem h).2.trans v.one
    rw [(ka a a0).2, (e1 _ (hn a a0).1).zpow_eq_one_iff_dvd] at this
    obtain ⟨j, hj⟩ := this
    have h1 : (n a : ℚ) ≠ 0 := by exact_mod_cast (hn a a0).1
    exact ⟨j, by rw [hj]; push_cast; field_simp⟩
end ProPGrothendieck.OpenSubgroupCriterionFalseCase

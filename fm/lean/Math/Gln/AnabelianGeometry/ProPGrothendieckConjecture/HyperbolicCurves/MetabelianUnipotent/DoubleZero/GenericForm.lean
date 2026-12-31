import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.DoubleZero.LargeDegreePlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.ValuesOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
theorem exists_coeffs_of_ker_mulVecLin_le {k C : Type} [Field k] [Field C] [Algebra k C] {n : ℕ} (y : Fin 2 → Fin n → k) (φ : (Fin n → k) →ₗ[k] C) (h : LinearMap.ker (Matrix.of y).mulVecLin ≤ LinearMap.ker φ) :
    ∃ κ : Fin 2 → C, ∀ i, φ (Pi.single i 1) = κ 0 * algebraMap k C (y 0 i) + κ 1 * algebraMap k C (y 1 i) := by
  obtain ⟨g0, hg0⟩ := (Matrix.of y).mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, rfl⟩ := g0.exists_extend
  refine ⟨fun j => φ (g (Pi.single j 1)), fun i => ?_⟩
  have := h (x := Pi.single i 1 - g ((Matrix.of y).mulVecLin (Pi.single i 1))) (by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact (congrArg Subtype.val (LinearMap.congr_fun hg0 ⟨_, _, rfl⟩)).symm)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, show (Matrix.of y).mulVecLin (Pi.single i 1) = y 0 i • Pi.single 0 1 + y 1 i • Pi.single 1 1 by ext j; fin_cases j <;> simp] at this
  simp only [this, map_add, map_smul]
  simp only [Algebra.smul_def, mul_comm]
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem valuation_le_free_combination₂ {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {n : ℕ} {a : Fin n → Qb p} {G : Fin n → X.Ω} (h : ∀ j, G j ≠ 0 → (∀ i, G i / G j ∈ V) → ∑ i, a i * X.ev V (G i / G j) ≠ 0) :
    ∀ H ∈ Submodule.span (Qb p) (Set.range G), V.valuation H ≤ V.valuation (∑ i, a i • G i) := by
  classical
  intro H m
  induction m using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => exact V.valuation.map_add_le hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (c_mem_valuationSubring v c))).trans hx
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun i => V.valuation (G i)
    refine (hj i).trans ?_
    by_cases o : G j = 0
    · simp [o]
    have m : ∀ i, G i / G j ∈ V := fun i => (V.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (hj i) zero_le)
    have u := (valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨(sum_smul_mem_and_eval_sum v a m).1, (sum_smul_mem_and_eval_sum v a m).2 ▸ h j o m⟩
    have e : ∑ i, a i • G i = G j * ∑ i, a i • (G i / G j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, mul_div_cancel₀ _ o]
    rw [e, map_mul, u, mul_one]
theorem exists_sum_eval_eq_single_of_wronskian (hp : p ≠ 2) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {n : ℕ} (ι : Fin 3 → Fin n) (F : Fin 3 → Fin n → X.Ω) (m : ∀ e i, F e i ∈ V) (u : V.valuation (Matrix.of fun e i => F e (ι i)).det = 1) :
    ∃ b : Fin n → Qb p, ∀ e, ∑ i, b i * X.ev V (F e i) = (Pi.single 2 1 : Fin 3 → _) e := by
  obtain ⟨r, hr⟩ := ((ev_holds₂ p X hp).1 V v).1
  let N : Matrix (Fin 3) (Fin 3) V := .of fun e i => ⟨_, m e (ι i)⟩
  have d := ((valuation_eq_one_iff_mem_and_ev_ne_zero v).1 u).2
  rw [show (Matrix.of fun e i => F e (ι i)).det = (N.det : X.Ω) from (V.subtype.map_det N).symm, ← (hr _).1, r.map_det] at d
  obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 d.isUnit) (Pi.single 2 1)
  refine ⟨∑ k, Pi.single (ι k) (w k), fun e => Eq.trans ?_ (congrFun hw e)⟩
  simp only [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Pi.single_apply, Matrix.mulVec, dotProduct, N, (hr _).1, mul_comm]
theorem exists_generic_form_one_double_zero (hp : p ≠ 2) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (A : Cu X Q) {O : Subgroup Q} (oO : IsOpen (O : Set Q)) {D : Derivation (Qb p) X.Ω X.Ω} (d : D A.t = 1) {n : ℕ} {G : Fin n → X.Ω} (li : LinearIndependent (Qb p) G) (n4 : 4 ≤ n)
    (sp : ∀ f, A.Lw O f ↔ f ∈ Submodule.span (Qb p) (Set.range G)) (rg : ∀ V, ∃ G, A.Lw O G ∧ A.IsRegularAtPlace O G V) (nh : ∀ V W : A.P, (∀ G, A.Lw O G → X.ev V G = 0 → X.ev W G = 0) → A.AreConjugatePlaces₂ O V W)
    (T : Finset ℂ_[p]) {S : Set (Qb p)} (fS' : S.Finite) : ∃ (V : A.P) (a : Fin n → Qb p) (ω : X.Ω), X.ev V A.t ∉ S ∧ LinearIndependent (IntermediateField.adjoin ℚ_[p] (T : Set ℂ_[p])) (fun i => (a i : ℂ_[p])) ∧
      ω = ∑ i, a i • G i ∧ (∀ W, A.IsRegularAtPlace O ω W) ∧ X.ev V ω = 0 ∧ X.ev V (D ω) = 0 ∧ V.1.valuation ω = V.1.valuation (A.t - X.c (X.ev V A.t)) ^ 2 ∧
      ∀ W : A.P, X.ev W ω = 0 → A.AreConjugatePlaces₂ O V W ∨ W.1.valuation ω = W.1.valuation (A.t - X.c (X.ev W A.t)) := by
  classical
  have : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  obtain ⟨⟨J, hJ, -, mp⟩, -⟩ := co_holds p X hp A.t A.B A.J Q A.π A.mp ⟨O, oO⟩
  replace mp := mp Q id continuousOn_id fun _ _ _ _ => rfl
  replace hJ : ∀ s, s ∈ J ↔ s ∈ A.LayerAutomorphismSet O := hJ
  have ht := mp.rc.1
  have jl := re_le mp.rc mp.ft
  have jg := homomorphismSpace_gm_of_rc mp.rc
  choose Sf fS hf using derivation_eval_cofinite hp d
  have E := ((ev_holds₂ p X hp).2 _ ht).2.2
  have gd := (eventually_all.2 fun i => hf (G i)).and ((eventually_all.2 fun i => hf (D (G i))).and
    (E _ (wronskian_three_ne_zero_of_linearIndependent D (fun _ => exists_eq_algebraMap_of_derivation_eq_zero₂ X.dim d) _ (li.comp _ (Fin.castLE_injective (show 3 ≤ n by omega))))))
  obtain ⟨R, -, fR, hR₁⟩ := exists_finite_place_representatives hp ht jl jg ((mem_cofinite.1 gd).union mp.rc.2.1)
  obtain ⟨R', -, fR', hR'⟩ := exists_finite_place_representatives (t := A.t⁻¹) hp (fun a => ht (IsAlgebraic.inv_iff.1 a)) (fun s m => mem_Fx_insert_Cs_iff.2
    ⟨by rw [map_inv₀, (mem_Fx_insert_Cs_iff.1 (jl m)).1], (mem_Fx_insert_Cs_iff.1 (jl m)).2⟩) jg (Set.finite_singleton 0)
  obtain ⟨C, fC, c1, c2, c3⟩ : ∃ C : Set (Qb p), C.Finite ∧ (∀ i, Sf (G i) ⊆ C) ∧ (∀ i, Sf (D (G i)) ⊆ C) ∧ ∀ W ∈ R ∪ R', ∀ i j, X.ev W (G i / G j) ∈ C :=
    ⟨_, ((Set.finite_iUnion fun i => fS (G i)).union (Set.finite_iUnion fun i => fS (D (G i)))).union ((fR.union fR').image2 X.ev (Set.finite_range fun i : _ × _ => G i.1 / G i.2)),
      fun i _ m => .inl (.inl (Set.mem_iUnion.2 ⟨i, m⟩)), fun i _ m => .inl (.inr (Set.mem_iUnion.2 ⟨i, m⟩)), fun W w i j => .inr ⟨W, w, _, ⟨(i, j), rfl⟩, rfl⟩⟩
  obtain ⟨N, b, c, lb, e, hc⟩ := exists_basis_expansion_values_at_places fun u : Fin n × Fin n => G u.1 * D (G u.2) - G u.2 * D (G u.1)
  obtain ⟨V, v, m, w, δ₀, d1, d2⟩ := exists_place_large_degree_derivation hp (T ∪ Finset.univ.image (algebraMap _ ℂ_[p] ∘ c.uncurry)) ht ((mp.rc.2.1.union fS').union ((mem_cofinite.1 gd).union fC)) lb
  have gV := Set.notMem_compl_iff.1 fun o => v.2.2 (.inr (.inl o))
  have v' : V ∈ X.PP A.t {X.ev V A.t} := ⟨v.1, v.2.1, rfl⟩
  replace d1 : ∀ c ∈ C, δ₀ c = 0 := fun c m => d1 c (.inr (.inr m))
  lift V to A.P using ⟨v.1, v.2.1, fun o => v.2.2 (.inl (.inl o))⟩
  have lg : ∀ i, A.Lw O (G i) := fun i => (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have m0 := fun i => (lg i).2.1 V
  have m1 := fun i => (gV.1 i V v').1
  have m2 := fun i => (gV.2.1 i V v').1
  have y1 : ∀ i, δ₀ (X.ev V (G i)) = X.ev V (D (G i)) := fun i => by rw [(gV.1 i V v').2 (m0 i) δ₀ fun c m => d1 c (c1 i m), d2, mul_one]
  have y2 : ∀ i, δ₀ (X.ev V (D (G i))) = X.ev V (D (D (G i))) := fun i => by rw [(gV.2.1 i V v').2 (m1 i) δ₀ fun c m => d1 c (c2 i m), d2, mul_one]
  obtain ⟨b3, h3⟩ := exists_sum_eval_eq_single_of_wronskian hp v.1 _ (fun e i => D^[e] (G i)) (fun e => by fin_cases e; exacts [m0, m1, m2]) (gV.2.2 V v')
  obtain ⟨r, β, hβ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (LinearMap.ker (Matrix.of fun (e : Fin 2) i => X.ev V (D^[e] (G i))).mulVecLin))
  have kr : ∀ b : Fin n → Qb p, b ∈ Submodule.span (Qb p) (Set.range β) ↔ ∑ i, b i * X.ev V (G i) = 0 ∧ ∑ i, b i * X.ev V (D (G i)) = 0 := fun b => by
    simp [hβ, funext_iff, Matrix.mulVec, dotProduct, mul_comm]
  obtain ⟨ε, le, fe⟩ := exists_linearIndependent_derivationValuesFree placesOfLargeDegree_holds hp ht r (T ∪ Finset.univ.image (algebraMap _ ℂ_[p] ∘ β.uncurry)) ((fC.union (Set.finite_range fun i => X.ev V (D (D (G i))))).union (Set.finite_range β.uncurry))
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ j, ε j • β j := ⟨_, rfl⟩
  obtain ⟨a0, a1⟩ := (kr a).1 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨ε, ha.symm⟩)
  have f1 := fun b (o : b ∈ Submodule.span (Qb p) (Set.range β)) => ((Submodule.mem_span_range_iff_exists_fun _).1 o).elim fun κ k => (fe κ).imp fun δ q =>
    And.intro (fun c m => q.1 c (.inl m)) (show ∀ i, δ (a i) = b i from fun i => by simp [ha, ← k, q.2, fun j => q.1 (β j i) (.inr ⟨(j, i), rfl⟩), mul_comm])
  have lz : ∀ (δ : intDerivation (Qb p)) (y : Fin n → Qb p), ∑ i, a i * y i = 0 → ∑ i, δ (a i) * y i + ∑ i, a i * δ (y i) = 0 := fun δ y o => by
    simpa [Finset.sum_add_distrib, add_comm, mul_comm] using congrArg δ o
  have a2 : ∑ i, a i * X.ev V (D (D (G i))) ≠ 0 := fun o => by
    obtain ⟨δ, q1, q2⟩ := f1 b3 ((kr _).2 ⟨h3 0, h3 1⟩)
    simpa [q2, fun i => q1 _ (.inr ⟨i, rfl⟩), show ∑ i, b3 i * X.ev V (D (D (G i))) = 1 from h3 2] using lz δ _ o
  have b0 : ∑ i, δ₀ (a i) * X.ev V (G i) = 0 := by simpa [y1, a1] using lz δ₀ _ a0
  have b1 : ∑ i, δ₀ (a i) * X.ev V (D (G i)) ≠ 0 := fun o => a2 (by simpa [y2, o] using lz δ₀ _ a1)
  have fa : ∀ b : Fin n → Qb p, ∑ i, b i * X.ev V (G i) = 0 → ∃ δ : intDerivation (Qb p), (∀ c ∈ C, δ c = 0) ∧ ∀ i, δ (a i) = b i := fun b o => by
    obtain ⟨κ, hκ⟩ : ∃ κ, κ * _ = ∑ i, b i * X.ev V (D (G i)) := ⟨_, div_mul_cancel₀ _ b1⟩
    obtain ⟨δ, q1, q2⟩ := f1 (fun i => b i - κ * δ₀ (a i)) ((kr _).2 (by simp [sub_mul, mul_assoc, ← Finset.mul_sum, o, b0, hκ]))
    exact ⟨δ + κ • δ₀, fun c m => by simp [q1 c (.inl m), d1 c m], fun i => by simp [q2]⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ω = ∑ i, a i • G i := ⟨_, rfl⟩
  have lw : A.Lw O ω := (sp _).2 (hω ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have mv : ∀ {f : X.Ω} {s} {W : X.ValuationRings}, s ∈ J → s f = f → IsPlaceTrivialOnConstants ℚ_[p] (s • W) → f ∈ s • W → X.ev (s • W) f = X.ev W f := fun {f s W} m e v k => by
    have := ev_smul_apply_of_fixes_c (by simpa using Pl_smul_valuationSubring v s⁻¹) (mem_Fx_insert_Cs_iff.1 (jl m)).2 (apply_mem_smul_valuationSubring_iff.1 (e.symm ▸ k : s f ∈ s • W))
    rwa [e] at this
  have mx : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → (∃ W ∈ R ∪ R', ∃ s ∈ J, s • W = V) → ∀ H, A.Lw O H → V.valuation H ≤ V.valuation ω := by
    rintro _ v ⟨W, w, s, m, rfl⟩ H h
    refine hω ▸ valuation_le_free_combination₂ v (fun j o k z => b1 ?_) H ((sp _).1 h)
    have q : ∀ i, X.ev (s • W) (G i / G j) ∈ C := fun i => (mv m (by rw [map_div₀, (lg i).1 s ((hJ s).1 m), (lg j).1 s ((hJ s).1 m)]) v (k i)).symm ▸ c3 W w i j
    have q1 : ∀ b : Fin n → Qb p, ∑ i, b i * X.ev V (G i) = 0 → ∑ i, b i * X.ev (s • W) (G i / G j) = 0 := fun b o => by
      obtain ⟨δ, r1, r2⟩ := fa b o
      simpa [r2, fun i => r1 _ (q i)] using lz δ _ z
    have q2 : ∀ i, X.ev V (D (G i)) = X.ev (s • W) (G i / G j) * X.ev V (D (G j)) := fun i => by
      have := q1 (Pi.single j (X.ev V (G i)) - Pi.single i (X.ev V (G j))) (by simp [sub_mul, Pi.single_apply, mul_comm])
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, div_self o, placeValue_one v, mul_one, sub_eq_zero] at this
      simpa [y1, d1 _ (q i)] using congrArg δ₀ this
    rw [Finset.sum_congr rfl fun i _ => by rw [q2 i, ← mul_assoc], ← Finset.sum_mul, q1 _ b0, zero_mul]
  have key := fun (W : A.P) (z : X.ev W ω = 0) (nc : ¬ A.AreConjugatePlaces₂ O V W) => Set.notMem_compl_iff.1 fun b => nc (nh V W fun H h _ => by_contra fun e => by
    obtain ⟨U, m, k⟩ := hR₁ W ⟨W.2.1, W.2.2.1, .inl b⟩
    exact (((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).2 ⟨h.2.1 W, e⟩).ge.trans (mx W W.2.1 ⟨U, .inl m, k⟩ H h)).not_gt ((ev_eq_zero_iff_valuation_lt_one W.2.1 (lw.2.1 W)).1 z))
  have nd : ∀ W : A.P, X.ev W ω = 0 → ¬ A.AreConjugatePlaces₂ O V W → X.ev W (D ω) ≠ 0 := fun W z nc o => nc (nh V W fun H h h0 => by
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 h)
    obtain ⟨δ, r1, r2⟩ := fa b ((sum_smul_mem_and_eval_sum v.1 b m0).2.symm.trans h0)
    have k1 := fun i => (key W z nc).1 i W ⟨W.2.1, W.2.2.1, rfl⟩
    have m := fun i => (lg i).2.1 W
    simp only [hω, map_sum, Derivation.map_smul, (sum_smul_mem_and_eval_sum W.2.1 a fun i => (k1 i).1).2] at o
    simpa [r2, fun i => (k1 i).2 (m i) δ fun c m => r1 c (c1 i m), ← mul_assoc, ← Finset.sum_mul, o, (sum_smul_mem_and_eval_sum W.2.1 b m).2] using lz δ _ ((sum_smul_mem_and_eval_sum W.2.1 a m).2.symm.trans (hω ▸ z)))
  have z0 : X.ev V ω = 0 := hω ▸ (sum_smul_mem_and_eval_sum v.1 a m0).2.trans a0
  have z1 : X.ev V (D ω) = 0 := by simpa only [hω, map_sum, Derivation.map_smul, (sum_smul_mem_and_eval_sum v.1 a m1).2] using a1
  have z2 : X.ev V (D (D ω)) / 2 ≠ 0 := div_ne_zero (by simpa only [hω, map_sum, Derivation.map_smul, (sum_smul_mem_and_eval_sum v.1 a m2).2] using a2) two_ne_zero
  refine ⟨V, a, ω, fun o => v.2.2 (.inl (.inr o)), Fintype.linearIndependent_iff.2 fun ν o i => ?_, hω, fun W w w' pm => ?_, z0, z1, ?_, fun W z => or_iff_not_imp_left.2 fun nc => ?_⟩
  · have sb := fun (T' : Finset ℂ_[p]) i => IntermediateField.adjoin.mono ℚ_[p] _ _ (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := T'))) (ν i).2
    have sc := fun (I : Type) [Fintype I] (f : I → ℂ_[p]) i => IntermediateField.subset_adjoin ℚ_[p] _ (Finset.mem_coe.2 (Finset.mem_union_right T (Finset.mem_image_of_mem f (Finset.mem_univ i))))
    have q := eq_zero_of_dotProduct_eq_zero_of_linearIndependent le (γ := fun j => ∑ i, algebraMap _ _ (β j i) * (ν i).1) (fun j => sum_mem fun i _ => mul_mem (sc _ _ (j, i)) (sb _ i)) (by
      simp only [ha, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PadicComplex.coe_eq, map_sum, map_mul, Finset.smul_sum] at o
      simp only [dotProduct, Finset.sum_mul, PadicComplex.coe_eq]
      rw [Finset.sum_comm, ← o]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [IntermediateField.smul_def, smul_eq_mul]; ring)
    obtain ⟨κ, hκ⟩ := exists_coeffs_of_ker_mulVecLin_le _ (Fintype.linearCombination (Qb p) fun i => (ν i).1) (hβ ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun j => by
      simpa [Fintype.linearCombination_apply, Algebra.smul_def] using congrFun q j))
    simp only [Fintype.linearCombination_apply_single, one_smul] at hκ
    obtain ⟨k1, k2⟩ := coefficients_eq_zero_of_combination_mem_subfield (v := faE V G) (v' := faE V (D ∘ G)) ((Pi.linearIndependent_single_one _ ℂ_[p]).comp _ (Fin.castLE_injective n4))
      (fun i j => by simp only [Function.comp, Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) w (w := fun i j => algebraMap _ ℂ_[p] ∘ c (i, j)) (fun i j m => sc _ _ ((i, j), m)) (fun i j => by
        refine Eq.trans ?_ (hc V v.1 m (i, j)).2
        simp only [faE, Function.comp]
        rw [place_ev_sub v.1 (mul_mem (m0 i) (m1 j)) (mul_mem (m0 j) (m1 i)), place_ev_mul v.1 (m0 i) (m1 j), place_ev_mul v.1 (m0 j) (m1 i), coe_Qb_sub, coe_Qb_mul, coe_Qb_mul])
      (not_linearIndependent_of_wronskian_sum_eq_zero countableConstantsSpecialise_holds D (fun _ => exists_eq_algebraMap_of_derivation_eq_zero₂ X.dim d) li fun i j => e (i, j)) (y := 0) (fun _ => zero_mem _) (c := ![0, κ 0, κ 1]) fun i => by
        convert sb _ (Fin.castLE n4 i) using 1
        simp [hκ, faE, PadicComplex.coe_eq]
    exact Subtype.ext (by simpa [show κ 0 = 0 from k1, show κ 1 = 0 from k2] using hκ i)
  · obtain ⟨H, h, o⟩ := rg W
    have v : IsPlaceTrivialOnConstants ℚ_[p] W := pm.elim (·.1.1) (·.1)
    have l := mul_le_mul_right (mx W v (pm.elim (fun q => (hR₁ W (PP_mono Set.subset_union_right q.1)).imp fun _ k => ⟨.inl k.1, k.2⟩)
      fun q => (hR' W ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v q.2.1⟩).imp fun _ k => ⟨.inr k.1, k.2⟩) H h) (W.valuation w')
    rw [← map_mul, ← map_mul] at l
    have q := lw.2.2 W w w' pm
    refine (o w w' pm).imp (fun o z => (((valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨(h.2.2 W w w' pm).1, o⟩).ge.trans l).not_gt ((ev_eq_zero_iff_valuation_lt_one v q.1).1 z))
      fun o => ⟨o.1, fun s k => ?_, q.2.resolve_left o.1, fun y a b => (o.2.2.2 y a b).trans l⟩
    obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 (jl ((hJ _).2 k))
    rw [map_mul, lw.1 s k]
    rcases pm with ⟨-, rfl, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [a1, a2]
  · have o := taylorPoly_ord hp mp.rc mp.ft V.2 D d 3 (fun s k => lw.1 s ((hJ _).1 k)) (lw.2.1 V)
    have q : V.1.valuation (X.c (X.ev V (D (D ω)) / 2) * (A.t - X.c (X.ev V A.t)) ^ 2) = V.1.valuation (A.t - X.c (X.ev V A.t)) ^ 2 := by
      rw [map_mul, valuation_c_eq_one v.1 z2, one_mul, map_pow]
    refine (Valuation.map_eq_of_sub_lt _ (q ▸ lt_of_le_of_lt (by simpa [derivationTaylorPolynomial, Finset.sum_range_succ, z0, z1, map_ofNat] using o) ?_)).trans q
    exact pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (sub_const_ne_zero_of_transcendental₂ ht _))) (valuation_sub_placeValue_lt_one v.1 v.2.1) (by omega)
  · have o := taylorPoly_ord hp mp.rc mp.ft W.2 D d 2 (fun s k => lw.1 s ((hJ _).1 k)) (lw.2.1 W)
    have q : W.1.valuation (X.c (X.ev W (D ω)) * (A.t - X.c (X.ev W A.t))) = W.1.valuation (A.t - X.c (X.ev W A.t)) := by
      rw [map_mul, valuation_c_eq_one W.2.1 (nd W z nc), one_mul]
    refine (Valuation.map_eq_of_sub_lt _ (q ▸ lt_of_le_of_lt (by simpa [derivationTaylorPolynomial, Finset.sum_range_succ, z] using o) ?_)).trans q
    exact pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (sub_const_ne_zero_of_transcendental₂ ht _))) (valuation_sub_placeValue_lt_one W.2.1 W.2.2.1) one_lt_two
end ProPGrothendieck.HyperbolicCurves

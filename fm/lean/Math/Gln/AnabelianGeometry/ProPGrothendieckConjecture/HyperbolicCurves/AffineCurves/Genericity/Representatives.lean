import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.LeastOrder

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
theorem logDeriv_add_eq_of_pow_mul_eq {k : Type} [Field k] [CharZero k] (δ : intDerivation k) {x α : Fin 4 → k} (h : ∀ i, x i ≠ 0 ∧ δ (x i) = x i * α i) {n : ℕ} (n0 : n ≠ 0)
    (e : (x 0 * x 3) ^ n = (x 1 * x 2) ^ n) : α 0 + α 3 = α 1 + α 2 := by
  have a : ∀ i j, δ ((x i * x j) ^ n) = n * (x i * x j) ^ n * (α i + α j) := fun i j => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
    simp only [Derivation.leibniz_pow, Derivation.leibniz, h, smul_eq_mul, nsmul_eq_mul, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have := congrArg δ e
  rw [a, a, e] at this
  exact mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 n0) (pow_ne_zero _ (mul_ne_zero (h 1).1 (h 2).1))) this
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem exists_linearIndependent_derivationValuesFree (dg : PlacesOfLargeDegree) (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) (n : ℕ) (T : Finset ℂ_[p]) {C : Set (Qb p)} (f : C.Finite) :
    ∃ a : Fin n → Qb p, LinearIndependent (IntermediateField.adjoin ℚ_[p] (T : Set ℂ_[p])) (fun i => (a i : ℂ_[p])) ∧ derivationValuesFree C a := by
  have li := ((Polynomial.basisMonomials (Qb p)).linearIndependent.map' (Polynomial.aeval t).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 ht))).comp _ (Fin.val_injective (n := n))
  obtain ⟨_, V, ⟨-, h⟩, -⟩ := (dg p X hp t ∅ n _ T ht Set.finite_empty li).nonempty
  obtain ⟨θ, h⟩ : ∃ θ : Fin n → Qb p, LinearIndependent (IntermediateField.adjoin ℚ_[p] (T : Set ℂ_[p])) fun i => (θ i : ℂ_[p]) := ⟨_, h⟩
  have : Uncountable ℚ_[p] := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_nontriviallyNormedField _))
  obtain ⟨v, hv⟩ := exists_derivationValuesFree (algebraMap ℚ_[p] (Qb p)) n _ (f.union (Set.finite_range θ))
  have v0 : ∀ i, v i ≠ 0 := fun i z => by
    obtain ⟨δ, -, d⟩ := hv 1
    simpa [z] using d i
  refine ⟨fun i => algebraMap _ _ (v i) * θ i, ?_, fun b => ?_⟩
  · convert h.units_smul fun i => Units.mk0 _ ((map_ne_zero (algebraMap ℚ_[p] _)).2 (v0 i)) using 1
    funext i
    exact coe_Qb_mul _ _
  · obtain ⟨δ, d1, d2⟩ := hv (b / θ)
    refine ⟨δ, fun c m => d1 c (.inl m), fun i => ?_⟩
    have : θ i ≠ 0 := fun z => h.ne_zero i (by rw [z, coe_Qb_eq_algebraMap, map_zero])
    rw [Derivation.leibniz, d1 _ (.inr ⟨i, rfl⟩), show δ (algebraMap _ _ (v i)) = _ from d2 i, smul_zero, zero_add, smul_eq_mul, Pi.div_apply, mul_div_cancel₀ _ this]
theorem exists_fin_representatives_of_equivalence {P : Type} (Z : P → Prop) {r : P → P → Prop} (e : Equivalence r) {R : Set P} (f : R.Finite) (h : ∀ V, Z V → ∃ W ∈ R, r W V) (c : ∀ V W, r V W → Z V → Z W) :
    ∃ (m : ℕ) (V : Fin m → P), (∀ W, Z W ↔ ∃ i, r (V i) W) ∧ ∀ i j, r (V i) (V j) → i = j := by
  let s : Setoid P := ⟨r, e⟩
  obtain ⟨m, q, i, hq⟩ := ((f.image (Quotient.mk s)).subset (t := Quotient.mk s '' {V | Z V}) (by
    rintro _ ⟨V, z, rfl⟩
    obtain ⟨W, m, k⟩ := h V z
    exact ⟨W, m, Quotient.sound k⟩)).fin_param
  refine ⟨m, fun j => (q j).out, fun W => ⟨fun z => ?_, fun ⟨j, k⟩ => ?_⟩, fun a b k => i (Quotient.out_equiv_out.1 k)⟩
  · obtain ⟨j, k⟩ := hq.ge ⟨W, z, rfl⟩
    exact ⟨j, Quotient.eq_mk_iff_out.1 k⟩
  · obtain ⟨V, z, o⟩ := hq.le ⟨j, rfl⟩
    exact c _ _ k (c _ _ (Quotient.mk_eq_iff_out.1 o) z)
theorem gn_of_co_dg_i4 (co : RestrictionCompositionFormRules) (dg : PlacesOfLargeDegree) (i4 : I4) : GenericForm := by
  classical
  intro p _ X hp Q _ _ _ _ _ _ A tg na cs
  obtain ⟨N, hN⟩ := i4 p X hp Q A tg na cs
  refine ⟨N, fun O le r x ch r1 fr u n G T S ⟨Y, hY, hS⟩ un sp => ?_⟩
  obtain ⟨rg, i4⟩ := hN O le r x ch r1 fr
  obtain ⟨⟨J, hJ, -, mp⟩, -⟩ := co p X hp A.t A.B A.J Q A.π A.mp ⟨O, fr.1⟩
  replace mp := mp Q id continuousOn_id fun _ _ _ _ => rfl
  replace hJ : ∀ s, s ∈ J ↔ s ∈ A.LayerAutomorphismSet O := hJ
  have ht := mp.rc.1
  have jl := re_le mp.rc mp.ft
  have jg := homomorphismSpace_gm_of_rc mp.rc
  obtain ⟨D, d⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp ht
  choose Sf fS hf using derivation_eval_cofinite hp d
  have E := ((ev_holds₂ p X hp).2 _ ht).2.2
  have gd := (((eventually_all.2 fun i => hf (G i)).and (hf u)).and (E (D u) fun z => by
    obtain ⟨s, e⟩ := exists_eq_algebraMap_of_derivation_eq_zero₂ X.dim d z
    exact un.1 (e ▸ isAlgebraic_algebraMap s))).and hY
  obtain ⟨R, -, fR, hR⟩ := exists_finite_place_representatives hp ht jl jg ((mem_cofinite.1 gd).union mp.rc.2.1)
  obtain ⟨R', -, fR', hR'⟩ := exists_finite_place_representatives (t := A.t⁻¹) hp (fun a => ht (IsAlgebraic.inv_iff.1 a)) (fun s m => mem_Fx_insert_Cs_iff.2
    ⟨by rw [map_inv₀, (mem_Fx_insert_Cs_iff.1 (jl m)).1], (mem_Fx_insert_Cs_iff.1 (jl m)).2⟩) jg (Set.finite_singleton 0)
  obtain ⟨a, li, fa⟩ := exists_linearIndependent_derivationValuesFree dg hp ht n T (((Set.finite_iUnion fun i => fS (G i)).union (fS u)).union
    ((fR.union fR').image2 X.ev (Set.finite_range fun i : _ × _ => G i.1 / G i.2)))
  have lg : ∀ i, A.Lw O (G i) := fun i => (sp _).2 (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = ∑ i, a i • G i := ⟨_, rfl⟩
  have lw : A.Lw O ω := (sp _).2 (hω ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have mv : ∀ {f : X.Ω} {s} {W : X.ValuationRings}, s ∈ J → s f = f → IsPlaceTrivialOnConstants ℚ_[p] (s • W) → f ∈ s • W → X.ev (s • W) f = X.ev W f := fun {f s W} m e v k => by
    have := ev_smul_apply_of_fixes_c (by simpa using Pl_smul_valuationSubring v s⁻¹) (mem_Fx_insert_Cs_iff.1 (jl m)).2 (apply_mem_smul_valuationSubring_iff.1 (e.symm ▸ k : s f ∈ s • W))
    rwa [e] at this
  have mx : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → (∃ W ∈ R ∪ R', ∃ s ∈ J, s • W = V) → ∀ H, A.Lw O H → V.valuation H ≤ V.valuation ω := by
    rintro _ v ⟨W, w, s, m, rfl⟩ H h
    refine hω ▸ valuation_le_free_combination v fa (fun i j k => .inr ⟨W, w, _, ⟨(i, j), rfl⟩, (mv m ?_ v k).symm⟩) H ((sp _).1 h)
    rw [map_div₀, (lg i).1 s ((hJ s).1 m), (lg j).1 s ((hJ s).1 m)]
  have one : ∀ W : A.P, ∃ H, A.Lw O H ∧ X.ev W H = 1 := fun W => (i4 (fun _ => W) 1 fun _ _ _ => rfl).imp fun _ h => ⟨h.1, h.2 0⟩
  have key := fun (W : A.P) (z : X.ev W ω = 0) => Set.notMem_compl_iff.1 fun b => by
    obtain ⟨H, h, e⟩ := one W
    obtain ⟨U, m, k⟩ := hR W ⟨W.2.1, W.2.2.1, .inl b⟩
    exact (((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).2 ⟨h.2.1 W, e ▸ one_ne_zero⟩).ge.trans (mx W W.2.1 ⟨U, .inl m, k⟩ H h)).not_gt ((ev_eq_zero_iff_valuation_lt_one W.2.1 (lw.2.1 W)).1 z)
  have der : ∀ H, A.Lw O H → ∃ δ : intDerivation (Qb p), ∀ W : A.P, X.ev W ω = 0 → X.ev W H + X.ev W (D ω) * δ (X.ev W A.t) = 0 ∧ δ (X.ev W u) = X.ev W (D u) * δ (X.ev W A.t) := fun H h => by
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp _).1 h)
    obtain ⟨δ, d1, d2⟩ := fa b
    refine ⟨δ, fun W z => ?_⟩
    obtain ⟨⟨⟨k1, k2⟩, -⟩, -⟩ := key W z
    have w : W.1 ∈ X.PP A.t {X.ev W A.t} := ⟨W.2.1, W.2.2.1, rfl⟩
    refine ⟨?_, (k2 W w).2 ((valuation_eq_one_iff_mem_and_ev_ne_zero w.1).1 ((un.2.2 W w.1).resolve_left fun ⟨_, s, m, e, o⟩ => o (A.mp.ur W W.2 s m e))).1 δ fun c m => d1 c (.inl (.inr m))⟩
    have m := fun i => (lg i).2.1 W
    have e := fun i => (k1 i W w).2 (m i) δ fun c m => d1 c (.inl (.inl (Set.mem_iUnion.2 ⟨i, m⟩)))
    have := congrArg δ ((sum_smul_mem_and_eval_sum w.1 a m).2.symm.trans (hω ▸ z))
    simp only [hω, map_sum, Derivation.map_smul, (sum_smul_mem_and_eval_sum w.1 b m).2, (sum_smul_mem_and_eval_sum w.1 a fun i => (k1 i W w).1).2, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [map_sum, Derivation.leibniz, e, d2, map_zero, smul_eq_mul] at this
    exact (Finset.sum_congr rfl fun i _ => by ring).trans this
  have nd : ∀ W : A.P, X.ev W ω = 0 → X.ev W (D ω) ≠ 0 := fun W z o => by
    obtain ⟨H, h, e⟩ := one W
    obtain ⟨δ, k⟩ := der H h
    simpa [e, o] using (k W z).1
  have fz : {z | ∃ W : A.P, X.ev W ω = 0 ∧ X.ev W A.t = z}.Finite := by
    by_cases o : ω = 0
    · exact Set.finite_empty.subset fun _ ⟨W, z, _⟩ => nd W z (by rw [o, map_zero, place_ev_zero W.2.1])
    · exact (mem_cofinite.1 (E ω o)).subset fun _ ⟨W, z, e⟩ h => ((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).1 (h W ⟨W.2.1, W.2.2.1, e⟩)).2 z
  obtain ⟨R₀, s0, f0, h0⟩ := exists_finite_place_representatives hp ht jl jg fz
  obtain ⟨m, V, hV, inj⟩ := exists_fin_representatives_of_equivalence (fun W : A.P => X.ev W ω = 0) (r := A.AreConjugatePlaces₂ O) ⟨fun _ => ⟨1, (hJ _).1 J.one_mem, one_smul _ _⟩,
    fun ⟨s, m, e⟩ => ⟨s⁻¹, (hJ _).1 (inv_mem ((hJ _).2 m)), inv_smul_eq_iff.2 e.symm⟩,
    fun ⟨s, m, e⟩ ⟨s', m', e'⟩ => ⟨s' * s, (hJ _).1 (mul_mem ((hJ _).2 m') ((hJ _).2 m)), by rw [mul_smul, e, e']⟩⟩
    (f0.preimage Subtype.val_injective.injOn) (fun W z => by
      obtain ⟨U, m, s, k, e⟩ := h0 W ⟨W.2.1, W.2.2.1, W, z, rfl⟩
      exact ⟨⟨U, PP_mono (by rintro _ ⟨W, _, rfl⟩; exact W.2.2.2) (s0 m)⟩, m, s, (hJ _).1 k, e⟩) fun U W ⟨s, k, e⟩ z => by
      rw [← e, mv ((hJ _).2 k) (lw.1 s k) (e ▸ W.2.1) (e ▸ lw.2.1 W), z]
  have z : ∀ i, X.ev (V i) ω = 0 := fun i => (hV _).2 ⟨i, 1, (hJ _).1 J.one_mem, one_smul _ _⟩
  refine ⟨a, m, V, li, hω ▸ ⟨lw, fun W w w' pm => ?_, fun W z => ?_⟩, fun i => hS (key _ (z i)).2, hω ▸ hV, fun i k k0 e => ?_⟩
  · obtain ⟨H, h, o⟩ := rg W
    have v : IsPlaceTrivialOnConstants ℚ_[p] W := pm.elim (·.1.1) (·.1)
    have l := mul_le_mul_right (mx W v (pm.elim (fun q => (hR W (PP_mono Set.subset_union_right q.1)).imp fun _ k => ⟨.inl k.1, k.2⟩)
      fun q => (hR' W ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v q.2.1⟩).imp fun _ k => ⟨.inr k.1, k.2⟩) H h) (W.valuation w')
    rw [← map_mul, ← map_mul] at l
    have q := lw.2.2 W w w' pm
    refine (o w w' pm).imp (fun o z => (((valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨(h.2.2 W w w' pm).1, o⟩).ge.trans l).not_gt ((ev_eq_zero_iff_valuation_lt_one v q.1).1 z))
      fun o => ⟨o.1, fun s k => ?_, q.2.resolve_left o.1, fun y a b => (o.2.2.2 y a b).trans l⟩
    obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 (jl ((hJ _).2 k))
    rw [map_mul, lw.1 s k]
    rcases pm with ⟨-, rfl, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [a1, a2]
  · have o := taylorPoly_ord hp mp.rc mp.ft W.2 D d 2 (fun s k => lw.1 s ((hJ _).1 k)) (lw.2.1 W)
    have q : W.1.valuation (X.c (X.ev W (D ω)) * (A.t - X.c (X.ev W A.t))) = W.1.valuation (A.t - X.c (X.ev W A.t)) := by
      rw [map_mul, valuation_c_eq_one W.2.1 (nd W z), one_mul]
    refine (Valuation.map_eq_of_sub_lt _ (q ▸ lt_of_le_of_lt (by simpa [derivationTaylorPolynomial, Finset.sum_range_succ, z] using o) ?_)).trans q
    exact pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (sub_const_ne_zero_of_transcendental₂ ht _))) (valuation_sub_placeValue_lt_one W.2.1 W.2.2.1) one_lt_two
  · have c : ∀ j, (if i 0 = j then 1 else 0) + (if i 3 = j then 1 else 0) = (if i 1 = j then 1 else 0) + (if i 2 = j then 1 else 0 : ℕ) := fun j => by
      obtain ⟨H, h, o⟩ := i4 (V ∘ i) (fun l => if i l = j then 1 else 0) fun _ _ q => by rw [inj _ _ q]
      obtain ⟨δ, q⟩ := der H h
      have u0 := fun l => ((valuation_eq_one_iff_mem_and_ev_ne_zero (V l).2.1).1 ((un.2.2 _ (V l).2.1).resolve_left fun ⟨_, s, m, e, o⟩ => o (A.mp.ur _ (V l).2 s m e))).2
      have u1 := ((valuation_eq_one_iff_mem_and_ev_ne_zero (V j).2.1).1 ((key _ (z j)).1.2 _ ⟨(V j).2.1, (V j).2.2.1, rfl⟩)).2
      have := logDeriv_add_eq_of_pow_mul_eq δ (x := fun l => X.ev (V (i l)) u) (α := fun l => (if i l = j then 1 else 0) * (-X.ev (V j) (D u) / (X.ev (V j) (D ω) * X.ev (V j) u))) (fun l => ⟨u0 _, by
        obtain ⟨q1, q2⟩ := q _ (z (i l))
        have n := nd _ (z (i l))
        have := u0 (i l)
        rw [show X.ev (V (i l)) H = _ from o l] at q1
        rw [q2]
        split_ifs at q1 ⊢ with b
        · subst b
          field_simp
          linear_combination q1
        · simp [n] at q1
          simp [q1]⟩) k0 e
      rw [← add_mul, ← add_mul] at this
      exact_mod_cast mul_right_cancel₀ (div_ne_zero (neg_ne_zero.2 u1) (mul_ne_zero (nd _ (z j)) (u0 j))) this
    have c0 := c (i 0)
    have c3 := c (i 3)
    grind
end ProPGrothendieck.HyperbolicCurves

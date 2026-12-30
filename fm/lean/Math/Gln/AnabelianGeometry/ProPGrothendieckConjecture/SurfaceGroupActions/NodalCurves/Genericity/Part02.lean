import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.LeastOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
theorem jt_sum_smul {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {O : ValuationSubring K} {Y : NodalCurve K} {B : Finset K} {h n : ℕ} (ad : Y.IsAdmissibleNodalCurve B h) (U : Y.Sk (sm O) (sm O) B)
    {ω : Fin n → Y.Fn} (hω : ∀ m, ω m ∈ Y.W) (a : Fin n → K) (e : ℕ) : U.jt e (∑ m, a m • ω m) = ∑ m, a m * U.jt e (ω m) := by
  have o : CoordinatisedFunctionField.LiesOutside U.P.2 B := ⟨U.ok.2.1.1, (U.ok.2.2 _ (by simp [sm])).1⟩
  have x := (xp_eq_some_iff_mem_and_ev_eq U.P.2 _).2 ⟨o.1, rfl⟩
  have w : formOrder₂ U.P.2 (1 : (Y.C U.P.1).F) = 0 := by rw [ordw_one_of_xp_eq_some x, ad.2.2.2.2.1 _ _ o, sub_self]
  have nd : U.P ∉ Set.range Y.nd := by
    rintro ⟨η, q⟩
    obtain ⟨b, b1, b2⟩ := ad.2.2.2.2.2 η
    rw [q, x] at b2
    exact o.2 (Option.some.inj b2 ▸ b1)
  have m : ∀ m, ω m U.P.1 ∈ U.P.2.1 := fun m => (mem_place_iff_ord_nonneg₂ _ _).2 (((hω m).1 U.P).imp_right fun k => by
    rwa [NodalCurve.lo, if_neg nd, add_zero, ordw_eq_ord_of_ordw_one_eq_zero w] at k)
  simp only [NodalCurve.Sk.jt, NodalCurve.ev, iterate_deriv_apply_component, Finset.sum_apply, Pi.smul_apply]
  rw [iterate_dx_sum_smul, eval_place_sum_smul _ _ fun j => iterate_deriv_mem_place w (m j) e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem exists_minor_ne_zero_of_linearIndependent {D : Type} [Field D] {h n : ℕ} {γ : Fin n → Ix h → D} {u v : Fin n → D} {w : ℕ → Ix h → D} (li : LinearIndependent D fun e : Fin 3 => w e)
    (e0 : w 0 = cb γ u) (e1 : w 1 = cb γ v) : ∃ m k, u m * v k - u k * v m ≠ 0 := by
  by_contra! H
  refine li.ne_zero 0 (e0.trans (Finset.sum_eq_zero fun m _ => ?_))
  have := Fintype.linearIndependent_iff.1 li ![-v m, u m, 0] (by
    funext t
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    show -v m * w 0 t + u m * w 1 t + 0 * _ = 0
    simp only [e0, e1, cb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, zero_mul, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ => by linear_combination γ k t * H m k) 1
  rw [show u m = 0 from this, zero_smul]
theorem exists_lift_residue_relations {K D : Type} [Field K] [Field D] {O : ValuationSubring K} {π : K → D} (rs : IsResidueMap₂ O π) {n : ℕ} {u v : Fin n → K} (hu : ∀ m, u m ∈ O) (hv : ∀ m, v m ∈ O)
    (mi : ∃ m k, π (u m) * π (v k) - π (u k) * π (v m) ≠ 0) (s : Fin n → D) (su : ∑ m, s m * π (u m) = 0) (sv : ∑ m, s m * π (v m) = 0) :
    ∃ a : Fin n → K, (∀ m, a m ∈ O ∧ π (a m) = s m) ∧ ∑ m, a m * u m = 0 ∧ ∑ m, a m * v m = 0 := by
  obtain ⟨m, k, mi⟩ := mi
  choose a a1 a2 using fun m => rs.sur (s m)
  have z : ∀ u : Fin n → K, (∀ m, u m ∈ O) → ∑ m, s m * π (u m) = 0 → ∑ m, a m * u m ∈ O ∧ π (∑ m, a m * u m) = 0 := fun u hu su =>
    ⟨sum_mem fun m _ => mul_mem (a1 m) (hu m), by
      rw [rs.sum _ _ fun m _ => mul_mem (a1 m) (hu m), ← su]
      exact Finset.sum_congr rfl fun m _ => by rw [rs.mul _ (a1 m) _ (hu m), a2]⟩
  obtain ⟨A1, A2⟩ := z u hu su
  obtain ⟨C1, C2⟩ := z v hv sv
  rw [← rs.mul _ (hu m) _ (hv k), ← rs.mul _ (hu k) _ (hv m), ← rs.sub (mul_mem (hu m) (hv k)) (mul_mem (hu k) (hv m))] at mi
  have d0 : u m * v k - u k * v m ≠ 0 := fun e => mi (e ▸ rs.zero)
  have q : ∀ i j, (Pi.single i (((∑ m, a m * v m) * u j - (∑ m, a m * u m) * v j) / (u m * v k - u k * v m)) : Fin n → K) ∈ {x : Fin n → K | ∀ t, x t ∈ O ∧ π (x t) = 0} := fun i j t => by
    rw [Pi.single_apply]
    split_ifs
    · have := rs.div (sub_mem (mul_mem C1 (hu j)) (mul_mem A1 (hv j))) (sub_mem (mul_mem (hu m) (hv k)) (mul_mem (hu k) (hv m))) mi
      rw [rs.sub (mul_mem C1 (hu j)) (mul_mem A1 (hv j)), rs.mul _ C1 _ (hu j), rs.mul _ A1 _ (hv j), A2, C2] at this
      simpa using this
    · exact ⟨zero_mem _, rs.zero⟩
  refine ⟨fun t => a t + (_ - _), fun t => ⟨add_mem (a1 t) (sub_mem (q m k t).1 (q k m t).1), ?_⟩, ?_, ?_⟩
  · rw [rs.add _ (a1 t) _ (sub_mem (q m k t).1 (q k m t).1), rs.sub (q m k t).1 (q k m t).1, (q m k t).2, (q k m t).2, a2, sub_zero, add_zero]
  all_goals
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, add_eq_zero_iff_neg_eq, eq_div_iff d0]
    ring
theorem geb_of_overValuationSubring_changeOfScale : FunctionAndNormValues₂ → DualisingSheafSections → LimitsOfRows → ReductionSecondAuxiliaryStatement → ChangeOfScale → GEb := by
  intro _ _ lim ovs sca p h C _ _ _ _ hp hn I C₀ D K _ _ _ _ _ _ _ _ _ _ _ j 𝒰 l ν X B y Φ b κ O π Y B' f q ω γ s c N J hj hl hν hA hD hP gs gl gc v z α α1 α0 tg
  have jn : ∀ x, ‖j x‖ = ‖x‖ := fun x => hj.norm_map_of_map_zero (map_zero j) x
  have : IsUltrametricDist C₀ := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x x' => by
    rw [← jn, ← jn x, ← jn x', map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  obtain ⟨U, hU⟩ := (gc.2.1 ⟨v, z⟩).1 tg.1
  obtain ⟨u1, u2⟩ := gc.2.2.1 _ U hU 0 zero_le_one
  obtain ⟨v1, v2⟩ := gc.2.2.1 _ U hU 1 le_rfl
  have ps : ∀ w : Ix h → D, sy w ((p : D) • α) = p * sy w α := fun w => by
    simp only [sy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨a, a1, a2, a3⟩ := exists_lift_residue_relations gs.rs u1 v1 (exists_minor_ne_zero_of_linearIndependent (gc.1.2.2.2 ⟨v, z⟩ tg.1) u2 v2) (fun m => sy (γ m) ((p : D) • α))
    (by rw [← sy_cb_left_eq_sum, ← u2, ps, tg.2.1, mul_zero]) (by rw [← sy_cb_left_eq_sum, ← v2, ps, tg.2.2, mul_zero])
  rw [← jt_sum_smul gs.ad U (mem_W_of_bs gs.bs)] at a2 a3
  obtain ⟨β, β1, β2, β3⟩ := gl.lf _ a a1
  have β2 := β2 (by
    rw [norm_smul, hD]
    exact (mul_le_of_le_one_right (by positivity) α1).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)))
  generalize ∑ m, a m • ω m = g at a2 a3 β3
  have β0 : ∀ᶠ i in 𝒰, β i ≠ 0 := Ultrafilter.eventually_not.2 fun k => α0 (funext fun t => by
    have := (β1 t).2
    rw [hl.congr (β1 t).1 (b := 0) (k.mono fun i e => congrFun e t), hl.zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 hp.ne_zero))
  obtain ⟨r, hr⟩ := gs.uk.1 U.ρ
  obtain ⟨ε, ε0, η, -, hS⟩ := (ovs I C₀ K 𝒰 κ O ν X B Y B' f q g gs.uk (fun a => (gs.fn a).1) hν gs.ul).2 1 (fun _ => U) (fun _ => r) fun _ => hr
  have e0 := (gs.uk.2 _).1 ((gs.ul.od g U.P).1.trans ((mul_eq_zero.1 a2).resolve_left (pow_ne_zero _ U.ok.1)))
  have e1 := (gs.uk.2 _).1 ((gs.ul.od (NodalCurve.d g) U.P).1.trans ((mul_eq_zero.1 a3).resolve_left (pow_ne_zero _ U.ok.1)))
  obtain ⟨u, hu⟩ := Eventually.choice (l := (𝒰 : Filter I)) (r := fun i (u : C) => ‖u‖ = ‖ε‖ ∧ HasDoubleZeroRow p (β i) (fun t => u * (j (r i) * y i (q U.P i) t)) (Φ i) b) (by
    filter_upwards [hS, e0, e1, β0, β3, gs.ul.hom g 0 0] with i ⟨S, hS, _⟩ e0 e1 β0 β3 hd
    obtain ⟨u, u1, u2⟩ := (hP i).2.db (S 0) _ _ (β2 i) β0 β3 (mul_eq_zero_of_right _ (by rw [(hS 0).1]; exact e0))
      (mul_eq_zero_of_right _ (by rw [(hS 0).1]; rw [hd.2.2.1] at e1; exact e1))
    refine ⟨u * j ε, by rw [norm_mul, u1, one_mul, jn], ?_⟩
    rw [(hS 0).1, (hS 0).2, map_mul] at u2
    convert u2 using 2
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc])
  have fu : Fn 𝒰 u := ⟨_, hu.mono fun _ k => k.1.le⟩
  have lu : l u ≠ 0 := by
    rw [← norm_ne_zero_iff, tendsto_nhds_unique (hl.nrm u fu) (tendsto_const_nhds.congr' (hu.mono fun _ k => k.1.symm)), norm_ne_zero_iff]
    exact ε0
  have pt := (gl.pt U r hr u1).2
  have k := ((lim p h C hp hn I D 𝒰 l Φ β (fun i t => u i * (j (r i) * y i (q U.P i) t)) hl hA).2 β2).1 b (fun t => (fnR C 𝒰).mul_mem fu (pt t).1) (hu.mono fun _ k => k.2)
  rw [show (fun t => l (β · t)) = (p : D) • α from funext fun t => (β1 t).2,
    show (fun t => l fun i => u i * (j (r i) * y i (q U.P i) t)) = l u • (c v).jt z 0 from funext fun t => (hl.mul u _ fu (pt t).1).trans (by rw [(pt t).2, ← u2]; rfl)] at k
  have k := (sca p h D hp hD _ _ _ _).1 (l u)⁻¹ k
  rw [inv_smul_smul₀ lu] at k
  exact ((sca p h D hp hD α _ _ _).2 α1).1 k
end ProPGrothendieck.NodalCurveReduction

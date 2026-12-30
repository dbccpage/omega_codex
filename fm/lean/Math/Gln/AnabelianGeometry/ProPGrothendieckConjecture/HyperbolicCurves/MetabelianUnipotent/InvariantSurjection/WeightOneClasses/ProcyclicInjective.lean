import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.BasePointFree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.Proportionality

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q}
theorem div_mem_constants_of_vanishing_at_zeros (hp : p ≠ 2) {G H : X.Ω} (g : A.Gd ⊤ G) (h : A.Lw ⊤ H) (z : ∀ W : A.P, X.ev W G = 0 → X.ev W H = 0) : H / G ∈ X.ConstantField₃ := isAlgebraic_Qb_iff_mem_Cs.1 (by_contra fun tr => by
  obtain ⟨Z, v, m, e⟩ := PP_singleton_nonempty (X := X) (t := (H / G)⁻¹) (fun a => tr (IsAlgebraic.inv_iff.1 a)) 0
  refine (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one v m).1 e)).elim (fun o => tr (inv_eq_zero.1 o ▸ isAlgebraic_zero)) fun o => o ?_
  rw [inv_inv]
  by_cases y : Z ∈ X.PP A.t A.Bᶜ
  · by_cases o : X.ev Z G = 0
    · exact div_mem_of_valuation_le₄ ((valuation_le_valuation_local_parameter (O := ⊤) hp ⟨Z, y⟩ h.1 ((ev_eq_zero_iff_valuation_lt_one v (h.2.1 ⟨Z, y⟩)).1 (z ⟨Z, y⟩ o))).trans (g.2.2 ⟨Z, y⟩ o).ge)
    · exact (div_mem_and_ev_div v (h.2.1 ⟨Z, y⟩) (g.1.2.1 ⟨Z, y⟩) o).1
  obtain ⟨w, w', k⟩ := exists_pm_iff_pl_and_notMem_PP.2 ⟨v, y⟩
  rw [← mul_div_mul_left H G (c := w') (by
    rcases k with ⟨-, rfl, rfl⟩ | ⟨-, n, -, rfl⟩
    exacts [sub_const_ne_zero_of_transcendental₂ A.mp.rc.1 _, neg_ne_zero.2 fun o => n (o ▸ zero_mem _)])]
  refine (g.2.1 Z w w' k).elim (fun o => (div_mem_and_ev_div v (h.2.2 Z w w' k).1 (g.1.2.2 Z w w' k).1 o).1) fun o => div_mem_of_valuation_le₄ (o.2.2.2 _ (fun s m => ?_) ((h.2.2 Z w w' k).2.resolve_left o.1))
  obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 (mem_fixing_coordinate_of_mem_preimage (O := ⊤) m)
  rw [map_mul, h.1 s m]
  rcases k with ⟨-, rfl, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [a1, a2])
theorem eq_one_of_hom_eq_zero_procyclic [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (pr : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) {w y q : Q}
    (a : y ∈ closure (Set.range fun n : ℕ => w ^ n)) (b : q ∈ closure (Set.range fun n : ℕ => w ^ n)) (c : l y ≠ 0) (d : l q = 0) : q = 1 := by_contra fun n => by
  have k := continuousOn_univ.1 z.2.1
  have w0 : 0 < ‖l w‖ := norm_pos_iff.2 fun o => c (closure_minimal (by rintro _ ⟨i, rfl⟩; simp [trivial_cocycle_map_pow z trivial, o]) (isClosed_eq k continuous_const) a)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := q)) (Ne.symm n)
  obtain ⟨e, he⟩ := pr N.toOpenSubgroup
  obtain ⟨_, ⟨a1, a2⟩, i, rfl⟩ := mem_closure_iff.1 b _ ((N.isOpen.preimage (continuous_const_mul q⁻¹)).inter (isOpen_lt k.norm (continuous_const (y := (p : ℝ) ^ (-e : ℤ) * ‖l w‖))))
    ⟨by simp, by simpa [d] using mul_pos (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-e : ℤ)) w0⟩
  rw [Set.mem_ofPred_eq, trivial_cocycle_map_pow z trivial, norm_mul, ← map_natCast (zC p), norm_zC₂, ← Int.cast_natCast] at a2
  obtain ⟨j, rfl⟩ : p ^ e ∣ i := by exact_mod_cast PadicInt.norm_int_le_pow_iff_dvd.1 (lt_of_mul_lt_mul_right a2 w0.le).le
  have := N.isNormal'
  exact hN (inv_mem_iff.1 ((mul_mem_cancel_right (by beta_reduce; rw [pow_mul, ← he]; exact pow_mem (N.toSubgroup.pow_index_mem w) j)).1 a1)) rfl
end
theorem z5g_holds : Z5G := by
  classical
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg r5 inj
  obtain ⟨h1, h0, h2⟩ := z1_four p X hp Q A _ r x r1 fr rfl tg r5 inj
  have mv : ∀ {V W : A.P} {f}, A.AreConjugatePlaces₂ ⊤ V W → f ∈ A.LayerFunctionSet ⊤ → X.ev W f = X.ev V f := fun ⟨_, a, b⟩ m => b ▸ eval_smul_eq_of_mem_fibreSums a m _
  refine ⟨h1, h0, fun V W h => by_contra fun n => ?_, fun G m V zs => by_contra fun n => ?_, fun V v s m e h => by_contra fun n => ?_⟩
  · obtain ⟨G, a, b⟩ := h2 ![V, W, W, W] (fun i => if A.AreConjugatePlaces₂ ⊤ V (![V, W, W, W] i) then 0 else 1) fun i j ⟨g, c, d⟩ => if_congr ⟨fun ⟨u, a, b⟩ => ⟨_, ⟨mul_mem c.1 a.1, trivial⟩, by rw [mul_smul, b, d]⟩,
      fun ⟨u, a, b⟩ => ⟨_, ⟨mul_mem (inv_mem c.1) a.1, trivial⟩, by rw [mul_smul, b, ← d, inv_smul_smul]⟩⟩ rfl rfl
    exact one_ne_zero (((b 1).trans (if_neg n)).symm.trans (h G a ((b 0).trans (if_pos ⟨1, ⟨one_mem _, trivial⟩, one_smul _ _⟩))))
  · have o := (eventually_places_over_mem_compl hp A.mp.rc.1 A.mp.rc.1 A.mp.rc.2.1).and (eventually_all.2 fun i => eventually_cofinite_ne (X.ev (V i) A.t))
    obtain ⟨z, a1, a2⟩ := o.exists
    obtain ⟨y, ⟨b1, b2⟩, b3⟩ := (o.and (eventually_cofinite_ne z)).exists
    obtain ⟨U, u⟩ := PP_singleton_nonempty A.mp.rc.1 y
    have u2 : X.ev U A.t = y := u.2.2
    obtain ⟨U', u'⟩ := PP_singleton_nonempty A.mp.rc.1 z
    let W : Fin 4 → A.P := fun k => if h : k.1 < m then V ⟨k, h⟩ else if k = 3 then ⟨U', a1 _ u'⟩ else ⟨U, b1 _ u⟩
    obtain ⟨H, a, b⟩ := h2 W (fun k => if X.ev (W k) A.t = z then 1 else 0) fun i j c => by rw [mv c (coordinate_mem_fibreSums (O := ⊤))]
    obtain ⟨c, e⟩ := div_mem_constants_of_vanishing_at_zeros hp zs.1 a fun Y q => by
      obtain ⟨i, d⟩ := (zs.2.2 Y).1 q
      have := b ⟨i, by omega⟩
      rw [show W ⟨i, by omega⟩ = V i from dif_pos i.2, if_neg (a2 i).symm] at this
      rw [mv d a.1, this]
    have g : X.ev U G ≠ 0 := fun q => let ⟨i, d⟩ := (zs.2.2 ⟨U, b1 _ u⟩).1 q; b2 i (u2.symm.trans (mv (V := V i) (W := ⟨U, b1 _ u⟩) d (coordinate_mem_fibreSums (O := ⊤))))
    obtain rfl : X.c c * G = H := (eq_div_iff fun q => g (by rw [q, place_ev_zero u.1])).1 e
    have c2 := b 2
    have c3 := b 3
    rw [show W 2 = ⟨U, b1 _ u⟩ from dif_neg (show ¬ 2 < m by omega), if_neg (fun q => b3 (u2.symm.trans q)), place_ev_c_mul u.1 _ (zs.1.1.2.1 ⟨U, b1 _ u⟩)] at c2
    rw [show W 3 = ⟨U', a1 _ u'⟩ from dif_neg (show ¬ 3 < m by omega), if_pos (show X.ev U' A.t = z from u'.2.2), (mul_eq_zero.1 c2).resolve_right g, map_zero, zero_mul, place_ev_zero u'.1] at c3
    exact zero_ne_one c3
  obtain ⟨α, β, y, ⟨f, pr⟩, -, W, σ, hW, hu⟩ := z1_mc hp tg inj r1 fr
  obtain ⟨j, ⟨g, ⟨a, -⟩, rfl⟩, -⟩ := hu V ⟨v, s, m, e, n⟩
  obtain ⟨M, C, k, G, hJ, hI⟩ := tg
  obtain ⟨L, -, -, -, hO, eL⟩ := mk_fld hJ hI G fr.1
  obtain ⟨w, hw⟩ := image_inertia_procyclic hp G v
  replace hw : ∀ s ∈ A.J, s • g • W j = g • W j → A.π s ∈ closure (Set.range fun n : ℕ => w ^ n) := fun s m e => by
    obtain ⟨u, h1, h2⟩ := hI _ m
    exact h2 ▸ hw u fun x => (smul_valuationSubring_eq_iff₂.1 e x).symm.trans (iff_of_eq (congrArg (· ∈ _) (h1 x)))
  obtain ⟨z, o, -⟩ := (exponentialLogarithm_ec_holds p Q ⊤ (0 + 0 + r) _ hp (by omega) f).2.2.2.1 1 1 ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
  generalize ec (p := p) (⊤ : Subgroup Q) _ _ _ = l at z o
  have b := ((hO _).2 (eL ▸ (hW j).2.1.1)).1
  refine n (eq_one_of_hom_eq_zero_procyclic fr.2.1 z (hw _ (mul_mem (mul_mem a b) (inv_mem a)) (by rw [mul_smul, inv_smul_smul, mul_smul, (hW j).2.1.2.1])) (hw s m e) ?_ (h l z))
  rw [A.mp.mul _ (mul_mem a b) _ (inv_mem a), A.mp.mul _ a _ b, co_inv A.mp a, (hW j).2.2, mv_add z trivial trivial, mv_add z trivial trivial, mv_neg z trivial, add_neg_cancel_comm]
  replace o : ∀ i : Fin (r + 1), l (y i.succ) = 1 := fun i => (congrArg l (Fin.append_right _ (y ∘ .succ) i)).symm.trans (congrFun o (Fin.natAdd (0 + 0) i))
  refine j.cases (fun q => ?_) fun i => (o i).trans_ne one_ne_zero
  have := congrArg (MonoidHom.mk' (fun q => Multiplicative.ofAdd (l q)) fun _ _ => mv_add z trivial trivial) pr
  rw [show rel α β = 1 from rfl, one_mul, map_one, map_list_prod, List.map_ofFn, List.prod_ofFn, Fin.prod_univ_succ] at this
  replace this : l (y 0) + ∑ i : Fin (r + 1), l (y i.succ) = 0 := this
  exact Nat.cast_add_one_ne_zero (R := ℂ_[p]) r (by simpa [o, q] using this)
end ProPGrothendieck.HyperbolicCurves

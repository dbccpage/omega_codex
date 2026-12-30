import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.Flag
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.ZeroCount

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem card_zeros_logForm_le {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) {G : X.Ω} (lw : A.Lw ⊤ G) (G0 : G ≠ 0) {I : Type} [Fintype I] (V : I → A.P) (d : I → ℕ)
    (o : ∀ n, (A.t - X.c (X.ev (V n) A.t)) ^ d n / G ∉ (V n).1) (ij : ∀ n m, A.AreConjugatePlaces₂ ⊤ (V n) (V m) → d n = d m → n = m) : Fintype.card I ≤ Y.r := by
  classical
  have hp := Y.odd
  obtain nc | cs := forall_or_exists_not fun V => ¬ A.IsCuspPlace V
  · obtain ⟨g, a, b, hQ, s, ⟨S⟩⟩ := isProPSurfaceGroup_of_complete_curve hp tg (by
      obtain ⟨ψ, e⟩ := ((exponentialLogarithm_ec_holds p _ _ _ _ hp Y.r1 Y.fr).1 fun _ => p + 1).1 fun _ => by rw [add_sub_cancel_right, mp_norm_p]; exact inv_lt_one_of_one_lt₀ rw_p1
      choose s s1 s2 using (galoisActionAndLayers_holds p X hp _ A tg).1
      refine ⟨_, s1 (Y.x 0), _, s1 (Y.x (Fin.succ ⟨0, Y.r1⟩)), fun c => ?_⟩
      have k := (cocycle_continuous_and_map_mul (rowFlag_U.2 _ (Pi.single 0 1) ψ.2.1).1).2.2.2.2.2
      have := congrArg (ec ⊤ Y.x ψ.1 (Pi.single 0 1)) c
      simp [s2, k, dp_val rowFlag_U ψ.2.1, show ∀ i, ψ.1 (Y.x i) = p + 1 from congrFun e, (Fact.out : p.Prime).ne_zero, -Fin.succ_mk] at this) nc
    let Y' : ClosedProPSurfaceGroup p := ⟨Y.Q, g, a, b, hp, hQ, s⟩
    obtain ⟨h, y, sy⟩ := (systemsCocyclesSecondHomology_holds p Y' ⊤).1 isOpen_univ
    have := card_zeros_add_two_le_two_mul_genus (Y := Y') lw G0 tg nc sy V d o ij
    have := (Fintype.linearCombination ℂ_[p] fun k => ec ⊤ Y.x (1 : Y.Q → ℂ_[p]) (Pi.single k 1) ∘ y).finrank_le_finrank_of_surjective fun α => by
      obtain ⟨z, e⟩ := hm_cocycle_and_comp_eq characterDiscOfFreeGroup_holds (Y := Y') S sy characteristic_top_surfaceGroup α
      exact ⟨_, funext fun i => (congrFun (Fintype.linearCombination_apply ..) i).trans ((Finset.sum_apply _ _ _).trans ((dp_exp rowFlag_U z trivial).symm.trans (congrFun e i)))⟩
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨M, C, k, G', hJ, hI⟩ := tg
  obtain ⟨_, n, a, b, y, ⟨f, -⟩, ⟨L, hL, gn⟩, U, s, hV, hu⟩ := exists_mc_of_normal_of_cusp (O := ⊤) hp G' hJ hI Y.fr.1 (cs.imp fun _ => not_not.1)
  have rk := mk_rk f Y.fr
  clear f hJ
  obtain ⟨J, hJ, -, mp⟩ := (co_holds p X hp A.t A.B A.J _ A.π A.mp ⊤).1
  replace mp := mp _ id continuousOn_id fun _ _ _ _ => rfl
  have ht := A.mp.rc.1
  obtain ⟨S, f, hS⟩ := mp.rc.2.2.2.2.2.1 1 one_pos
  obtain ⟨-, L', -, rfl, e, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 A.t J ht (re_le mp.rc mp.ft) ⟨S, f, fun s m => (hS s m).1⟩
  obtain rfl : L = L' := SetLike.coe_injective (by rw [hL, e]; exact Set.ext fun z => forall_congr' fun s => imp_congr_left (hJ s).symm)
  replace hJ : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet ⊤ := hJ
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn gn
  obtain ⟨_, _, _, rfl⟩ := gn
  obtain ⟨τ, hτ⟩ : ∃ τ : L, τ.1 = A.t := ⟨⟨A.t, hL.ge fun s m => mem_Fx_iff_forall_apply_eq.1 (A.mp.ft m.1) _ rfl⟩, rfl⟩
  have ht' : Transcendental (Qb p) τ.1 := hτ ▸ ht
  have hd : dx (Qb p) L τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => ht' (e ▸ isAlgebraic_algebraMap a)
  have := exists_place (k := Qb p) (F := L)
  choose! pl hpl using fun W : X.ValuationRings => (SurfaceActionWeightCriterion.pl_iff_exists_place_comap_eq₂ (L := L) W).1
  have cj : ∀ {W W' : X.ValuationRings}, IsPlaceTrivialOnConstants ℚ_[p] W → IsPlaceTrivialOnConstants ℚ_[p] W' → (pl W = pl W' ↔ ∃ s ∈ A.LayerAutomorphismSet ⊤, s • W = W') := fun v v' => by
    refine (eq_comm.trans Subtype.ext_iff).trans ?_
    rw [← hpl _ v, ← hpl _ v', SurfaceActionWeightCriterion.comap_eq_comap_iff_exists_smul_eq]
    simp only [hJ]
  let D : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv (Qb p) L := -∑ k, Finsupp.single (pl (U k)) 1
  have dD : deg D = -(n + 1) := by rw [deg_neg, deg_sum_single_one_eq_card]; simp
  have hD : ∀ {W}, IsPlaceTrivialOnConstants ℚ_[p] W → D (pl W) = if A.IsCuspPlace W then -1 else 0 := fun {W} v => by
    simp only [D, Finsupp.neg_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, cj (hV _).1.1 v]
    split_ifs with c
    · obtain ⟨k, a, b⟩ := hu W c
      rw [Finset.sum_eq_single k (fun j _ n => if_neg fun e => n (b j e)) (by simp), if_pos a]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun ⟨s, a, b⟩ => c (b ▸ i4_cs A (hV j).1 a.1), neg_zero]
  have ur : ∀ W : A.P, D (pl W) = 0 ∧ formOrder₂ (pl W) (dx (Qb p) L τ) = 0 := fun W =>
    ⟨(hD W.2.1).trans (if_neg fun ⟨_, s, a, b, c⟩ => c (A.mp.ur _ W.2 s a b)), basePoints_aux (hpl _ W.2.1) hp (hτ ▸ mp.rc) (by rw [hτ]; exact W.2)⟩
  obtain ⟨g, rfl⟩ : ∃ g : L, g.1 = G := ⟨⟨G, hL.ge lw.1⟩, rfl⟩
  have g0 : g ≠ 0 := fun e => G0 (by simp [e])
  have w : ∀ R, D R ≤ formOrder₂ R (g * dx (Qb p) L τ) := fun R => by
    obtain ⟨W, hW⟩ := exists_valuationSubring_extension (algebraMap L X.Ω) R.1
    have v : IsPlaceTrivialOnConstants ℚ_[p] W := (pl_iff_exists_place_comap_eq₂ W).2 ⟨R, hW⟩
    obtain rfl : pl W = R := Subtype.ext ((hpl W v).symm.trans hW)
    rw [ordw_mul_eq_ord_add_ordw _ g0 hd]
    by_cases m : W ∈ X.PP A.t A.Bᶜ
    · have := (i4_mem hW g).1 (lw.2.1 ⟨W, m⟩)
      have := ur ⟨W, m⟩
      dsimp only at this
      omega
    obtain ⟨w, w', k⟩ := exists_pm_iff_pl_and_notMem_PP.2 ⟨v, m⟩
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one hW ht' (hτ ▸ k)
    have a := lw.2.2 W _ _ k
    rw [← IntermediateField.coe_mul, i4_mem hW, i4_lt hW, ord_mul _ u0 g0, or_iff_right (mul_ne_zero u0 g0)] at a
    rw [hD v]
    split_ifs with c
    · omega
    · have := a.2.resolve_left c
      omega
  have lt : ∀ n, d n < formOrder₂ (pl (V n)) (g * dx (Qb p) L τ) - D (pl (V n)) := fun n => by
    obtain ⟨u, a, u0, -, b⟩ := i4_fin (hpl _ (V n).2.1) ht' (V n).2.1 (by rw [hτ]; exact (V n).2.2.1)
    have ur := ur (V n)
    have := mt (i4_mem (hpl _ (V n).2.1) (u ^ d n / g)).2 (by simpa [a, hτ] using o n)
    rw [ord_div _ (pow_ne_zero _ u0) g0, ord_pow, show ord (pl (V n)) u = 1 by omega] at this
    rw [ordw_mul_eq_ord_add_ordw _ g0 hd]
    omega
  have := deg_mono (D := D + ∑ n, Finsupp.single (pl (V n)) 1) (E := dw (Qb p) (g * dx (Qb p) L τ)) fun R => by
    have := Finset.card_le_card_of_injOn (s := {n | pl (V n) = R}) (t := Finset.range (formOrder₂ R (g * dx (Qb p) L τ) - D R).toNat) d
      (fun n m => by have := lt n; rw [(Finset.mem_filter.1 m).2] at this; simp; omega) fun n a m b => ij n m ((cj (V n).2.1 (V m).2.1).1 ((Finset.mem_filter.1 a).2.trans (Finset.mem_filter.1 b).2.symm))
    have w := w R
    rw [Finsupp.add_apply]
    generalize D R = e at *
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, form_divisor_apply_eq_formOrder, Finset.card_range] at this ⊢
    omega
  rw [deg_add, dD, deg_sum_single_one_eq_card, deg_form_divisor_eq_two_genus_sub_two (mul_ne_zero g0 hd), Finset.card_univ] at this
  omega
end ProPGrothendieck.HyperbolicCurves

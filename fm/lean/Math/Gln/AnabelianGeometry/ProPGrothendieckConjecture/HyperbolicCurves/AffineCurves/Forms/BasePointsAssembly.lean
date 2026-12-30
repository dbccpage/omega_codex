import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.BasePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem i4_cs {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q) {V : X.ValuationRings} (h : A.IsCuspPlace V) {g : X.Au} (m : g ∈ A.J) : A.IsCuspPlace (g • V) := by
  obtain ⟨v, s, a, b, c⟩ := h
  have k := mul_mem (mul_mem m a) (inv_mem m)
  refine ⟨Pl_smul_valuationSubring v g, _, k, by rw [smul_smul, inv_mul_cancel_right, mul_smul, b], fun e => c ?_⟩
  have := A.mp.mul _ k _ m
  rw [inv_mul_cancel_right, A.mp.mul _ m _ a, e, one_mul] at this
  simpa using this
theorem i4_of (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (mk : MarkingStatement) : I4 := by
  classical
  intro p _ X hp Q _ _ _ _ _ _ A tg na cs
  obtain ⟨N, hN⟩ := mk p X hp Q A tg na cs
  refine ⟨N, fun O le r x ch r1 fr => ?_⟩
  obtain ⟨g, n, -, -, y, -, -, n4, -, ⟨L, hL, gn⟩, V, s, hV, hu⟩ := hN O le r x ch r1 fr
  obtain ⟨J, hJ, -, mp⟩ := (hP.2.2.2.2.2.2.2.1 p X hp A.t A.B A.J Q A.π A.mp ⟨O, fr.1⟩).1
  replace mp := mp Q id continuousOn_id fun _ _ _ _ => rfl
  have ht := A.mp.rc.1
  obtain ⟨S, f, hS⟩ := mp.rc.2.2.2.2.2.1 1 one_pos
  obtain ⟨-, L', -, rfl, e, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 A.t J ht (re_le mp.rc mp.ft) ⟨S, f, fun s m => (hS s m).1⟩
  obtain rfl : L = L' := SetLike.coe_injective (by rw [hL, e]; exact Set.ext fun z => forall_congr' fun s => imp_congr_left (hJ s).symm)
  replace hJ : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet O := hJ
  have := SurfaceActionWeightCriterion.isAlgebraic_of_gn gn
  obtain ⟨_, _, _, -⟩ := gn
  obtain ⟨τ, hτ⟩ : ∃ τ : L, τ.1 = A.t := ⟨⟨A.t, hL.ge fun s m => mem_Fx_iff_forall_apply_eq.1 (A.mp.ft m.1) _ rfl⟩, rfl⟩
  have ht' : Transcendental (Qb p) τ.1 := hτ ▸ ht
  have hd : dx (Qb p) L τ ≠ 0 := fun e => (exists_const_of_dx_eq_zero e).elim fun a e => ht' (e ▸ isAlgebraic_algebraMap a)
  have := exists_place (k := Qb p) (F := L)
  choose! pl hpl using fun W : X.ValuationRings => (SurfaceActionWeightCriterion.pl_iff_exists_place_comap_eq₂ (L := L) W).1
  have cj : ∀ {W W' : X.ValuationRings}, IsPlaceTrivialOnConstants ℚ_[p] W → IsPlaceTrivialOnConstants ℚ_[p] W' → (pl W = pl W' ↔ ∃ s ∈ A.LayerAutomorphismSet O, s • W = W') := fun v v' => by
    refine (eq_comm.trans Subtype.ext_iff).trans ?_
    rw [← hpl _ v, ← hpl _ v', SurfaceActionWeightCriterion.comap_eq_comap_iff_exists_smul_eq]
    simp only [hJ]
  let D : Dv (Qb p) L := -∑ k, Finsupp.single (pl (V k)) 1
  have dD : deg D = -(n + 1) := by rw [deg_neg, deg_sum_single_one_eq_card]; simp
  have hD : ∀ {W}, IsPlaceTrivialOnConstants ℚ_[p] W → D (pl W) = if A.IsCuspPlace W then -1 else 0 := fun {W} v => by
    simp only [D, Finsupp.neg_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, cj (hV _).1.1 v]
    split_ifs with c
    · obtain ⟨k, a, b⟩ := hu W c
      rw [Finset.sum_eq_single k (fun j _ n => if_neg fun e => n (b j e)) (by simp), if_pos a]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun ⟨s, a, b⟩ => c (b ▸ i4_cs A (hV j).1 a.1), neg_zero]
  have ur : ∀ W : A.P, D (pl W) = 0 ∧ formOrder₂ (pl W) (dx (Qb p) L τ) = 0 := fun W =>
    ⟨(hD W.2.1).trans (if_neg fun ⟨_, s, a, b, c⟩ => c (A.mp.ur _ W.2 s a b)), basePoints_aux (hpl _ W.2.1) hp (hτ ▸ mp.rc) (by rw [hτ]; exact W.2)⟩
  have lw : ∀ f : L, f * dx (Qb p) L τ ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D → A.Lw O f := fun f m => by
    refine ⟨hL.le f.2, ?_⟩
    rcases eq_or_ne f 0 with rfl | f0
    · simp
    have m := ((mem_formSubspaceOfDivisor_iff _ _).1 m).resolve_left (mul_ne_zero f0 hd)
    simp only [ordw_mul_eq_ord_add_ordw _ f0 hd] at m
    refine ⟨fun W => (i4_mem (hpl _ W.2.1) f).2 (by have := m (pl W); have := ur W; omega), fun W w w' k => ?_⟩
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have a := m (pl W)
    rw [← IntermediateField.coe_mul, i4_mem (hpl _ v), i4_lt (hpl _ v), ord_mul _ u0 f0, or_iff_not_imp_left]
    rw [hD v] at a
    refine ⟨by split_ifs at a <;> omega, fun c => .inr ?_⟩
    rw [if_neg c] at a
    omega
  have ws : ∀ {f : L} {E}, f ≠ 0 → D ≤ E → (∀ R, E R ≤ ord R f + formOrder₂ R (dx (Qb p) L τ)) → f * dx (Qb p) L τ ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D := fun f0 l h =>
    (mem_formSubspaceOfDivisor_iff _ _).2 (.inr fun R => by rw [ordw_mul_eq_ord_add_ordw _ f0 hd]; exact (l R).trans (h R))
  have ne : ∀ {W} {f : L}, IsPlaceTrivialOnConstants ℚ_[p] W → f ≠ 0 → ord (pl W) f = 0 → X.ev W f ≠ 0 := fun v f0 o e => by
    rw [ev_eq_zero_iff_valuation_lt_one v ((i4_mem (hpl _ v) _).2 o.ge), i4_lt (hpl _ v)] at e
    exact e.elim f0 (by omega)
  refine ⟨fun W => ?_, fun U a ha => ?_⟩
  · obtain ⟨f, f0, h1, h2⟩ := i4_jump hd D (pl W) (by omega)
    refine ⟨f, lw f (ws f0 le_rfl h1), fun w w' k => ?_⟩
    have v := pl_of_pm_homomorphismSpace k
    obtain ⟨u, rfl, u0, o⟩ := exists_ord_differential_eq_ord_sub_one (hpl _ v) ht' (hτ ▸ k)
    have b := ord_mul (pl W) u0 f0
    rw [hD v] at h2
    rw [← IntermediateField.coe_mul]
    split_ifs at h2 with c
    · exact .inl (ne v (mul_ne_zero u0 f0) (by omega))
    refine .inr ⟨c, hL.le (u * f).2, (i4_lt (hpl _ v) _).2 (.inr (by omega)), fun z m l => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z' : L, z'.1 = z := ⟨⟨z, hL.ge m⟩, rfl⟩
    rcases eq_or_ne z 0 with rfl | z0
    · simp
    have := ((i4_lt (hpl _ v) _).1 l).resolve_left z0
    rw [i4_le (hpl _ v) z0 (mul_ne_zero u0 f0)]
    omega
  have : ∀ i, ∃ f : L, f * dx (Qb p) L τ ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D ∧ X.ev (U i) f ≠ 0 ∧ ∀ j, pl (U j) ≠ pl (U i) → X.ev (U j) f = 0 := fun i => by
    let T := Finset.univ.filter fun j => pl (U j) ≠ pl (U i)
    have c : T.card < 4 := Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, Finset.mem_univ _, by simp⟩)
    have n0 : ∀ R, ∀ j ∈ T, 0 ≤ Finsupp.single (pl (U j)) (1 : ℤ) R := fun R j _ => by rw [Finsupp.single_apply]; split_ifs <;> simp
    obtain ⟨f, f0, h1, h2⟩ := i4_jump hd (D + ∑ j ∈ T, Finsupp.single (pl (U j)) 1) (pl (U i)) (by rw [deg_add, deg_sum_single_one_eq_card]; omega)
    refine ⟨f, ws f0 (fun R => ?_) h1, ne (U i).2.1 f0 ?_, fun j hj => ?_⟩
    · rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (n0 R))
    · rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero fun j m => Finsupp.single_eq_of_ne' (Finset.mem_filter.1 m).2, (ur _).1, (ur _).2] at h2
      omega
    · have a := h1 (pl (U j))
      have b := Finset.single_le_sum (n0 (pl (U j))) (show j ∈ T by simpa [T] using hj)
      rw [Finsupp.add_apply, Finsupp.finsetSum_apply, (ur _).1, (ur _).2] at a
      rw [Finsupp.single_eq_same] at b
      rw [ev_eq_zero_iff_valuation_lt_one (U j).2.1 ((i4_mem (hpl _ (U j).2.1) _).2 (by omega)), i4_lt (hpl _ (U j).2.1)]
      exact .inr (by omega)
  choose f f1 f2 f3 using this
  let ρ : Fin 4 → Fin 4 := fun j => Function.invFun (fun i => pl (U i)) (pl (U j))
  have hρ : ∀ j, pl (U (ρ j)) = pl (U j) := fun j => Function.invFun_eq (f := fun i => pl (U i)) ⟨j, rfl⟩
  have hr : ∀ {i j}, pl (U i) = pl (U j) → ρ i = ρ j := fun e => congrArg (Function.invFun fun i => pl (U i)) e
  let c : Fin 4 → Qb p := fun i => if ρ i = i then a i / X.ev (U i) (f i) else 0
  refine ⟨(∑ i, c i • f i : L), lw _ ?_, fun j => ?_⟩
  · rw [Finset.sum_mul]
    exact Submodule.sum_mem _ fun i _ => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (f1 i)
  have v := (U j).2.1
  have m := fun i (W : A.P) => (lw _ (f1 i)).2.1 W
  have e : ((∑ i, c i • f i : L) : X.Ω) = ∑ i, X.c (c i) * f i := by simp [Algebra.smul_def, c_eq_algebraMap₂]
  obtain ⟨σ, a1, a2⟩ := (cj (U (ρ j)).2.1 v).1 (hρ j)
  have a3 := mem_Fx_iff_forall_apply_eq.1 ((hJ σ).2 a1)
  have a4 := ev_smul_apply_of_fixes_c (U (ρ j)).2.1 (fun z => a3 _ (L.algebraMap_mem z)) (m (ρ j) _)
  rw [a2, a3 _ (f _).2] at a4
  rw [e, place_ev_sum v _ _ fun i _ => mul_mem (c_mem_valuationSubring v _) (m i _), Finset.sum_eq_single (ρ j) (fun i _ n => ?_) (by simp), place_ev_c_mul v _ (m _ _), a4,
    ← ha _ _ ⟨σ, a1, a2⟩]
  · rw [show c (ρ j) = _ from if_pos (hr (hρ j)), div_mul_cancel₀ _ (f2 _)]
  rw [place_ev_c_mul v _ (m _ _)]
  by_cases k : pl (U j) = pl (U i)
  · exact mul_eq_zero_of_left (if_neg fun e => n (e.symm.trans (hr k.symm))) _
  · rw [f3 i j k, mul_zero]
end ProPGrothendieck.HyperbolicCurves

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.SeriesLimit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.LimitConstants

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
theorem map_eval_sumElim_eq_eval_pair_map {R S J : Type} [CommRing R] [Field S] (ψ : R →+* S) (G : MvPolynomial (J ⊕ J) R) (a b : J → R) :
    ψ (MvPolynomial.eval (Sum.elim a b) G) = e2 (G.map ψ) (fun t => ψ (a t)) fun t => ψ (b t) := by
  rw [e2, MvPolynomial.eval_map, ← MvPolynomial.eval₂_id, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  congr 1
  ext t; cases t <;> rfl
theorem exists_forall_sy_ne_zero {D : Type} [Field D] [Infinite D] {h n : ℕ} (y : Fin n → Ix h → D) (hy : ∀ m, y m ≠ 0) : ∃ β, ∀ m, sy (y m) β ≠ 0 := by
  refine Module.Dual.exists_forall_ne_zero_of_forall_exists (K := D) (fun m =>
    { toFun := sy (y m)
      map_add' := fun a b => by simp only [sy, ← Finset.sum_add_distrib, Pi.add_apply]; exact Finset.sum_congr rfl fun _ _ => by ring
      map_smul' := fun a b => by simp only [sy, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; exact Finset.sum_congr rfl fun _ _ => by ring }) fun m => ?_
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (hy m)
  obtain ⟨u, hu⟩ := exists_sy_eq_apply (y m) t
  exact ⟨u, fun e => ht (hu.symm.trans e)⟩
section
variable {I R C D : Type} [CommRing R] [Field C] [Field D] {𝒰 : Filter I} {φ : R →+* D} {ε : I → R →+* C} {h : ℕ} (G : MvPolynomial (Ix h ⊕ Ix h) R)
  (su : Function.Surjective φ) (hz : ∀ a, (∀ᶠ i in 𝒰, ε i a = 0) → φ a = 0)
include su
theorem exists_lift_sy_eq_zero (Y : Ix h → R) (n : (fun t => φ (Y t)) ≠ 0) (α : Ix h → D) (e : sy (fun t => φ (Y t)) α = 0) : ∃ A : Ix h → R, sy Y A = 0 ∧ (fun t => φ (A t)) = α := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 n
  obtain ⟨u, hu⟩ := exists_sy_eq_apply Y t
  obtain ⟨w, hw⟩ := su (φ (Y t))⁻¹
  choose A hA using fun s => su (α s)
  refine ⟨fun s => (w * Y t) * A s - (w * sy Y A) * u s, by rw [sy_mul_sub_mul_right, hu]; ring, funext fun s => ?_⟩
  simp only [map_sub, map_mul, map_symplectic, hA, e, hw, inv_mul_cancel₀ ht, mul_zero, zero_mul, one_mul, sub_zero]
include hz
theorem e2_map_eq_zero_of_eventually (Y : Ix h → R) (n : (fun t => φ (Y t)) ≠ 0) (H : ∀ᶠ i in 𝒰, ∀ α β, sy (fun t => ε i (Y t)) α = 0 → sy (fun t => ε i (Y t)) β = 0 → e2 (G.map (ε i)) α β = 0)
    (α β : Ix h → D) (a : sy (fun t => φ (Y t)) α = 0) (b : sy (fun t => φ (Y t)) β = 0) : e2 (G.map φ) α β = 0 := by
  obtain ⟨A, a', rfl⟩ := exists_lift_sy_eq_zero su Y n α a
  obtain ⟨B, b', rfl⟩ := exists_lift_sy_eq_zero su Y n β b
  rw [← map_eval_sumElim_eq_eval_pair_map]
  refine hz _ (H.mono fun i k => ?_)
  rw [map_eval_sumElim_eq_eval_pair_map]
  exact k _ _ (by rw [← map_symplectic, a', map_zero]) (by rw [← map_symplectic, b', map_zero])
theorem pd_map_of_eventually [Infinite D] {n : ℕ} (Y : Fin n → Ix h → R) (A : Ix h → R) (hn : ∀ m, (fun t => φ (Y m t)) ≠ 0)
    (H : ∀ᶠ i in 𝒰, ∃ (y : Fin n → Ix h → C) (r : Fin n → C), (∀ m t, ε i (Y m t) = r m * y m t) ∧ VectorTupleCondition (G.map (ε i)) (fun t => ε i (A t)) y) :
    VectorTupleCondition (G.map φ) (fun t => φ (A t)) fun m t => φ (Y m t) := by
  obtain ⟨β', hb⟩ := exists_forall_sy_ne_zero _ hn
  choose B' hB' using fun s => su (β' s)
  refine ⟨e2 (G.map φ) (fun t => φ (A t)) β' / ∏ m, sy (fun t => φ (Y m t)) β', fun β => ?_⟩
  choose B hB using fun s => su (β s)
  have := hz (MvPolynomial.eval (Sum.elim A B) G * ∏ m, sy (Y m) B' - MvPolynomial.eval (Sum.elim A B') G * ∏ m, sy (Y m) B) (H.mono fun i ⟨y, r, e, c, hc⟩ => by
    simp only [map_sub, map_mul, map_prod, map_eval_sumElim_eq_eval_pair_map, map_symplectic, hc, e, sy_mul_left_eq_mul_sy, Finset.prod_mul_distrib]; ring)
  simp only [map_sub, map_mul, map_prod, map_eval_sumElim_eq_eval_pair_map, map_symplectic, hB, hB', sub_eq_zero] at this
  rw [div_mul_eq_mul_div, eq_div_iff (Finset.prod_ne_zero_iff.2 fun m _ => hb m)]
  exact this
end
section
variable {I C D J : Type} [NormedField C] [NormedField D] [Finite J] {𝒰 : Ultrafilter I} {l : (I → C) → D} (H : IsStandardPartMap 𝒰 l) {r : ℕ} {F : I → MvPolynomial (J ⊕ J) C} {F' : MvPolynomial (J ⊕ J) D}
theorem bi_limit_and_exists_mvPolynomial_lift (b : ∀ i, IsSymmetricBihomogeneous r (F i)) (L : IsPolynomialLimit 𝒰 l F F') : IsSymmetricBihomogeneous r F' ∧ ∃ G : MvPolynomial (J ⊕ J) (fnR C 𝒰), (∀ i, G.map (fnEv 𝒰 i) = F i) ∧ G.map H.hom = F' := by
  have w : F'.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (r, r) := fun d hd => by_contra fun n => hd <| by
    rw [← (L.2 d).2, ← H.zero]
    exact congrArg l (funext fun i => by_contra fun k => n ((b i).2.1 k))
  have fi : {d : J ⊕ J →₀ ℕ | Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d = (r, r)}.Finite := by
    refine (Finsupp.finite_of_nat_weight_eq (fun _ => 1) (fun _ => one_ne_zero) (r + r)).subset fun d hd => ?_
    have := congrArg (AddMonoidHom.fst ℕ ℕ + AddMonoidHom.snd ℕ ℕ) hd
    rw [Finsupp.weight_apply, Finsupp.sum, map_sum] at this
    refine Eq.trans ?_ this
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun t _ => by cases t <;> simp
  refine ⟨⟨L.1, w, ?_⟩, ∑ d ∈ fi.toFinset, MvPolynomial.monomial d ⟨_, (L.2 d).1⟩, fun i => ?_, ?_⟩
  · ext d
    obtain ⟨e, rfl⟩ := Finsupp.mapDomain_surjective (M := ℕ) (Equiv.sumComm J J).surjective d
    have q : Function.Injective (Sum.swap : J ⊕ J → J ⊕ J) := (Equiv.sumComm J J).injective
    refine (MvPolynomial.coeff_rename_mapDomain _ q _ e).trans ?_
    rw [← (L.2 _).2, ← (L.2 _).2]
    refine congrArg l (funext fun i => ?_)
    rw [← MvPolynomial.coeff_rename_mapDomain _ q (F i) e, (b i).2.2]; rfl
  · ext d
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset]
    split_ifs with k
    · rfl
    · rw [map_zero, eq_comm]; exact by_contra fun n => k ((b i).2.1 n)
  · ext d
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset]
    split_ifs with k
    · exact (L.2 d).2
    · rw [map_zero, eq_comm]; exact by_contra fun n => k (w n)
end
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {X : NodalCurve k} {B : Finset k} {h : ℕ}
theorem zr_iff_ev_eq_zero_of_mem_W (ad : X.IsAdmissibleNodalCurve B h) {f : X.Fn} (hf : f ∈ X.W) {z : X.Pt} (o : CoordinatisedFunctionField.LiesOutside z.2 B) : NodalCurve.NodalVanishesAt f z ↔ NodalCurve.ev f z = 0 := by
  have xp : CoordinatisedFunctionField.xp z.2 = some (CoordinatisedFunctionField.ev z.2 (X.C z.1).x) := (xp_eq_some_iff_mem_and_ev_eq _ _).2 ⟨o.1, rfl⟩
  have n : z ∉ Set.range X.nd := by
    rintro ⟨η, rfl⟩
    obtain ⟨b, hb, e⟩ := ad.2.2.2.2.2 η
    exact o.2 (((xp_eq_some_iff_mem_and_ev_eq _ _).1 e).2 ▸ hb)
  have w := hf.1 z
  have := place_ev_ne_zero_iff z.2 (f z.1)
  by_cases f0 : f z.1 = 0
  · simp [NodalCurve.NodalVanishesAt, NodalCurve.ev, f0, place_ev_zero₂]
  · have e : NodalCurve.lo f z = ord z.2 (f z.1) := by rw [NodalCurve.lo, if_neg n, ordw_eq_ord_add_ordw_one _ f0, ordw_one_of_xp_eq_some xp, ad.2.2.2.2.1 _ _ o]; simp
    rw [NodalCurve.NodalVanishesAt, NodalCurve.ev, ← not_iff_not, ← Ne, this]
    rw [e] at w ⊢
    simp only [f0, false_or, ne_eq, not_false_eq_true, true_and] at w ⊢
    omega
theorem exists_place_notMem_finite (B : Finset k) (v : X.V) {S : Set X.Pt} (hS : S.Finite) : ∃ P : (X.C v).FunctionFieldPlace, CoordinatisedFunctionField.LiesOutside P B ∧ (⟨v, P⟩ : X.Pt) ∉ S := by
  have := infinite_places₂ (M := X.C v)
  obtain ⟨P, hP⟩ := (((finite_places_over_point (M := X.C v) none).union (B.finite_toSet.biUnion fun b _ => finite_places_over_point (some b))).union
    (hS.preimage (sigma_mk_injective (β := fun v => (X.C v).FunctionFieldPlace) (i := v)).injOn)).exists_notMem
  have m : (X.C v).x ∈ P.1 := by_contra fun n => hP (.inl (.inl ((xp_eq_none_iff_x_not_mem P).2 n)))
  exact ⟨P, ⟨m, fun b => hP (.inl (.inr (Set.mem_biUnion b ((xp_eq_some_iff_mem_and_ev_eq _ _).2 ⟨m, rfl⟩))))⟩, fun n => hP (.inr n)⟩
end
theorem symplectic_eq_zero_and_product {C₀ C : Type} [NormedField C₀] [CharZero C₀] [IsAlgClosed C₀] [NormedField C] {h : ℕ} {j : C₀ →+* C} {X : NodalCurve C₀} {B : Finset C₀} {y : X.Pt → Ix h → C} {F f α T}
    (ad : X.IsAdmissibleNodalCurve B h) (cx : DoubledVariablePolynomialCondition X B y F) (fo : FunctionVectorRelation j X B y f α) {S : Fin (2 * h - 2) → NodalSheet X B} (al : NodalCurve.SectionFamilyCondition S f T) (o : ∀ m, CoordinatisedFunctionField.LiesOutside (S m).P.2 B) :
    (∀ m, sy (y (S m).P) α = 0) ∧ VectorTupleCondition F α fun m => y (S m).P := by
  have a : ∀ m, sy (y (S m).P) α = 0 := fun m => by rw [fo.2 _ (o m), (zr_iff_ev_eq_zero_of_mem_W ad fo.1 (o m)).1 ((al.1 _).2 ⟨m, rfl⟩), map_zero]
  have u : ∀ m, (S m).P ∈ (S m).U := fun m => ⟨_, (S m).ok.2.1, rfl⟩
  refine ⟨a, cx.2 α (fun m => ⟨(S m).P, o m⟩) a (fun m n e => by_contra fun k => Set.disjoint_left.1 (al.2.2 k) (u m) ?_) fun w => ?_⟩
  · rw [show (S m).P = (S n).P from congrArg Subtype.val e]; exact u n
  · obtain ⟨P, p1, p2⟩ := exists_place_notMem_finite B w.1.1 (Set.finite_range fun m => (S m).P)
    refine ⟨⟨⟨_, P⟩, p1⟩, rfl, fun e => p2 ?_⟩
    rw [fo.2 _ p1, map_eq_zero] at e
    exact ((al.1 _).1 ((zr_iff_ev_eq_zero_of_mem_W ad fo.1 p1).2 e)).imp fun _ => Eq.symm
theorem genericityPartFour_of_overValuationSubring (ov : ReductionSecondAuxiliaryStatement) : GEd := by
  intro p h C _ _ _ _ _ _ I C₀ D K _ _ _ _ _ _ _ _ _ _ _ j 𝒰 l ν X B y Φ b κ O π Y B' f q ω γ s c N J hj H hν _ _ hX gs gl gc F F' cx L
  obtain ⟨bi, G, g1, rfl⟩ := bi_limit_and_exists_mvPolynomial_lift H (fun i => (cx i).1.1) L
  have su := li_hom_surjective H
  have hz : ∀ a, (∀ᶠ i in 𝒰, fnEv 𝒰 i a = 0) → H.hom a = 0 := fun a e => (H.congr (b := 0) a.2 e).trans H.zero
  have ul : IsUltrametricDist C₀ := ⟨fun a b c => by rw [← hj.dist_eq, ← hj.dist_eq, ← hj.dist_eq]; exact IsUltrametricDist.dist_triangle_max _ _ _⟩
  choose r hr using gs.uk.1
  have pt : ∀ z U, J z U → ∃ W : Ix h → fnR C 𝒰, (∀ i t, fnEv 𝒰 i (W t) = j (r U.ρ i) * y i (q U.P i) t) ∧ (c z.1).jt z.2 0 = (fun t => H.hom (W t)) ∧ ∀ᶠ i in 𝒰, CoordinatisedFunctionField.LiesOutside (q U.P i).2 (B i) := fun z U k => by
    obtain ⟨a1, a2⟩ := gc.2.2.1 z U k 0 zero_le_one
    obtain ⟨b1, b2⟩ := gl.pt U _ (hr _) a1
    exact ⟨fun t => ⟨_, (b2 t).1⟩, fun _ _ => rfl, a2.trans (funext fun t => (b2 t).2.symm), b1⟩
  refine ⟨⟨bi, ?_⟩, ?_⟩
  · rintro _ ⟨z, hz', rfl⟩
    obtain ⟨U, k⟩ := (gc.2.1 z).1 hz'
    obtain ⟨W, w1, w2, w3⟩ := pt z U k
    have n := ((gc.1.1 z.1).1 _ hz').2.1
    rw [w2] at n ⊢
    have r0 : ∀ᶠ i in 𝒰, r U.ρ i ≠ 0 := Ultrafilter.eventually_not.2 fun e => U.ok.1 ((hr _).symm.trans ((gs.uk.2 _).2 e))
    refine e2_map_eq_zero_of_eventually G su hz W n ((w3.and r0).mono fun i ⟨o, e⟩ α β a1 a2 => ?_)
    simp only [w1, sy_mul_left_eq_mul_sy, mul_eq_zero, map_eq_zero, e, false_or] at a1 a2
    rw [g1]
    exact (cx i).1.2 _ ⟨⟨_, o⟩, rfl⟩ α β a1 a2
  · obtain ⟨M, m1, m2⟩ := gc.1.2.2.1
    refine ⟨M, m1, fun u hu => (m2 u hu).imp fun M' m => ⟨m.1, fun v hv => (m.2 v hv).mono fun t go => ?_⟩⟩
    generalize v + t • u = α at go
    choose a a1 a2 using fun m => gs.rs.sur (sy (γ m) α)
    obtain ⟨z, U, k, lg, al⟩ := gc.2.2.2 α a go fun m => ⟨a1 m, a2 m⟩
    obtain ⟨α', c1, -, c2⟩ := gl.lf α a fun m => ⟨a1 m, a2 m⟩
    obtain ⟨_, -, η, -, e⟩ := (ov I C₀ K 𝒰 κ O ν X B Y B' f q (∑ m, a m • ω m) gs.uk (fun a => (gs.fn a).1) hν gs.ul).2 _ U (fun m => r (U m).ρ) fun _ => hr _
    choose W w1 w2 w3 using fun m => pt _ _ (k m)
    let A : Ix h → fnR C 𝒰 := fun t => ⟨_, (c1 t).1⟩
    have hA : α = fun t => H.hom (A t) := funext fun t => (c1 t).2.symm
    have ev : ∀ᶠ i in 𝒰, (∀ m, sy (y i (q (U m).P i)) (α' i) = 0) ∧ VectorTupleCondition (F i) (α' i) fun m => y i (q (U m).P i) :=
      ((c2.and e).and (eventually_all.2 w3)).mono fun i ⟨⟨fo, S, s1, s2⟩, o⟩ => by
        simp only [← fun m => (s1 m).1]
        exact symplectic_eq_zero_and_product (hX i).1 (cx i) fo (s2 al) fun m => by rw [(s1 m).1]; exact o m
    refine ⟨_, fun m => ⟨⟨z m, (gc.2.1 _).2 ⟨_, k m⟩, rfl⟩, ?_⟩, lg, ?_⟩
    · rw [w2, hA, ← map_symplectic]
      refine hz _ (ev.mono fun i e => ?_)
      simp only [map_symplectic, w1, sy_mul_left_eq_mul_sy]
      exact mul_eq_zero_of_right _ (e.1 m)
    · have n := lg.1
      simp only [w2] at n ⊢
      rw [hA]
      exact pd_map_of_eventually G su hz W A n (ev.mono fun i e => ⟨_, _, fun m => w1 m i, g1 i ▸ e.2⟩)
theorem ged_of_nrm_gen_overValuationSubring : FunctionAndNormValues₂ → DualisingSheafSections → ReductionSecondAuxiliaryStatement → GEd := fun _ _ => genericityPartFour_of_overValuationSubring
end ProPGrothendieck.NodalCurveReduction

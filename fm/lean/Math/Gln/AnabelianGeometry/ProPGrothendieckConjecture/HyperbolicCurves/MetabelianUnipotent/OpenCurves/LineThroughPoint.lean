import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Subdisc.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q) (O : Subgroup Q) {r : ℕ} (x : Fin (r + 1) → Q)
  [IsDomain (subdiscRing A O)] (σ : A.E → subdiscFractionField A O ≃+* subdiscFractionField A O) (m : A.E → GL (Fin r) (subdiscFractionField A O))
def subdiscGaloisCompatibleAction : Prop := ∀ g, (∀ φ : AnalyticFunctionAlgebra₂ p O, ∃ φ' : AnalyticFunctionAlgebra₂ p O, σ g (toSubdiscFractionField A O φ) = toSubdiscFractionField A O φ' ∧ ∀ ψ ψ' : CharacterSpace₂ p O, (∀ u, ψ'.1 (g.1.2 u) = X.res g.1.1 • ψ.1 u) → φ'.1 ψ' = X.res g.1.1 • φ.1 ψ) ∧
  ∃ a : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O), (m g).1 = a.map (toSubdiscFractionField A O) ∧ ∀ ψ j k, (a j k).1 ψ = mx O x g.1.2 ψ.1 j k
def subdiscEvaluationSystem : DichotomyData ℂ_[p] r :=
  { Λ := subdiscRing A O, F := subdiscFractionField A O, T := {ζ : CharacterSpace₂ p O // Tr ζ ∧ memCharacterSubdisc A O ζ}, Z := A.P, E := A.E,
    ev := fun ζ => subdiscRingLift A O ((Pi.evalAlgHom _ _ ζ.1).comp (AnalyticFunctionAlgebra₂ p O).val) fun _ a => a _ ζ.2.2,
    y := fun ζ V j => A.yv O x ζ.1.1 V j.succ, 𝓩 := A.𝓩, 𝓔 := ⨅ S : Finset X.Ω, principal {g | g.1.1 ∈ X.PointwiseFixingSubgroup S}, σ := σ, m := m }
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] (A : Cu X Q) {O : Subgroup Q}
theorem weight_one_galois_twist {s : X.Au} {κ : MulAut Q} (ch : SubgroupLayerCondition O) (g : A.IsCompatibleAutomorphismPair s κ) {l} (w : A.HasWeight₂ O 1 l) : A.HasWeight₂ O 1 fun u => galoisExtendCompletion (X.res s)⁻¹ (l (κ u)) := by
  obtain ⟨z, S, f, h⟩ := w
  refine ⟨d1_mono le_rfl (dp_gal (galoisExtendCompletion_continuous _) (dp_comp ch g.1 z)) fun u _ => by simp, s.symm '' S, f.image _, fun s' m κ' g' u o => ?_⟩
  have := h (s * s' * s⁻¹) (mem_Fx_iff_forall_apply_eq.2 fun x a => (congrArg s (mem_Fx_iff_forall_apply_eq.1 m _ ⟨x, a, rfl⟩)).trans (s.apply_symm_apply x)) _ (galoisAction_mul (galoisAction_mul g g') (galois_action_graph_inv g)) _ ((ch κ g.1 u).2 o)
  rw [show (κ * κ' * κ⁻¹) (κ u) = κ (κ' u) by simp, map_mul X.χ, map_mul X.χ, map_inv, mul_inv_cancel_comm, map_mul, map_mul, map_inv] at this
  change (X.res s)⁻¹ • l (κ (κ' u)) = _ * X.res s' • (X.res s)⁻¹ • l (κ u)
  rw [this, k2_m, pow_one, galois_smul_zC, ← galois_mul_smul_complex, ← galois_mul_smul_complex, mul_assoc, inv_mul_cancel_left]
theorem memCharacterSubdisc_galois_transform (ch : SubgroupLayerCondition O) (D : k1_D p O) {s} (g : A.IsCompatibleAutomorphismPair s D.κ) {ψ} (d : memCharacterSubdisc A O ψ) : memCharacterSubdisc A O (D.T ψ) := fun u m =>
  (congrArg D.ρ.symm (d _ ⟨(ch _ g.1 u).2 m.1, fun _ w _ => (_root_.map_eq_zero _).1 (m.2 _ (weight_one_galois_twist A ch g w) (weight_one_galois_twist A ch g w).1)⟩)).trans (map_one _)
end
theorem exists_subdiscGaloisCompatibleAction : AL' fun _ _ _ _ _ _ A O _ x => SubgroupLayerCondition O → ∀ [IsDomain (subdiscRing A O)], (∃ ψ, memCharacterSubdisc A O ψ ∧ ψ.1 (x 0) ≠ 1) → ∃ σ m, subdiscGaloisCompatibleAction A O x σ m := by
  intro p _ X hp Q _ _ _ _ _ _ A O r x r1 fr ch _ d0
  have H := dp_h exponentialLogarithm_ec_holds ringLawsAndGerms_holds proTwoSectionsEllipticCurve_holds hp ch r1 fr (rowsStatement_holds p X hp Q A O r x r1 fr).1
  have := H.dm
  have wa := H.W
  obtain ⟨_, _, km⟩ := k1_of j_P rowsStatement_holds p X hp Q A O r x r1 fr ch
  choose a _ ha using fun g => (km g).2
  let D : A.E → k1_D p O := fun e => ⟨MulSemiringAction.toRingEquiv (padicAbsGaloisGroup p) ℂ_[p] (X.res e.1.1), e.1.2, norm_padicAbsGalois_smul _, e.2.1,
    e.2.1.continuous_symm_of_equiv_compact_to_t2 (f := e.1.2.toEquiv), ch _ e.2.1⟩
  let t : Q → AnalyticFunctionAlgebra₂ p O := fun u => ⟨_, wa u⟩ - 1
  obtain ⟨ξ, d1, d2⟩ := d0
  have hd : ∀ g, ((a g).map (toSubdiscFractionField A O)).det ≠ 0 := fun g h => by
    have h1 := (toSubdiscFractionField_eq A O _).1 (((toSubdiscFractionField A O).map_det _).trans h)
    refine mul_ne_zero (a := toSubdiscFractionField A O (t (x 0))) (b := toSubdiscFractionField A O (t (g.1.2 (x 0)))) (fun o => d2 (sub_eq_zero.1 ((toSubdiscFractionField_eq A O _).1 o ξ d1))) (fun o => d2 ?_)
      ((map_mul _ _ _).symm.trans ((toSubdiscFractionField_eq A O _).2 fun ψ d => ?_))
    · have : ξ.1 (g.1.2.symm (g.1.2 (x 0))) - 1 = 0 := (toSubdiscFractionField_eq A O _).1 o _ (memCharacterSubdisc_galois_transform A ch (D g).one.inv (galois_action_graph_inv g.2) d1)
      simpa [sub_eq_zero] using this
    by_contra hn
    obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 (show (ψ.1 (x 0) - 1) * (ψ.1 (g.1.2 (x 0)) - 1) ≠ 0 from hn)
    refine k1_det (D g) H.U.1 H.U.2 ψ n1 n2 ?_
    have := (((Pi.evalAlgHom ℂ_[p] _ ψ).comp (AnalyticFunctionAlgebra₂ p O).val).map_det (a g)).symm.trans (h1 ψ d)
    refine Eq.trans ?_ this
    exact congrArg Matrix.det (Matrix.ext fun j k => (ha g ψ j k).symm)
  have hI : ∀ g, subdiscIdeal A O = (subdiscIdeal A O).map ((D g).S : AnalyticFunctionAlgebra₂ p O →+* AnalyticFunctionAlgebra₂ p O) := fun g => le_antisymm (fun φ o => (D g).S.apply_symm_apply φ ▸ Ideal.mem_map_of_mem _
    (show (D g).S.symm φ ∈ subdiscIdeal A O from fun ψ d => (congrArg (D g).inv.ρ (o _ (memCharacterSubdisc_galois_transform A ch (D g).inv (galois_action_graph_inv g.2) d))).trans (map_zero _)))
    (Ideal.map_le_iff_le_comap.2 fun φ o ψ d => (congrArg (D g).ρ (o _ (memCharacterSubdisc_galois_transform A ch (D g) g.2 d))).trans (map_zero _))
  let τ : A.E → subdiscRing A O ≃+* subdiscRing A O := fun g => Ideal.quotientEquiv _ _ (D g).S (hI g)
  refine ⟨fun g => IsFractionRing.ringEquivOfRingEquiv (τ g), fun g => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hd g),
    fun g => ⟨fun φ => ⟨(D g).S φ, IsFractionRing.ringEquivOfRingEquiv_algebraMap (τ g) (subdiscQuotientMap A O φ), fun ψ ψ' h => ?_⟩, a g, rfl, ha g⟩⟩
  have : (D g).T ψ' = ψ := Subtype.ext (funext fun u => (RingEquiv.symm_apply_eq _).2 (h u))
  rw [← this]; rfl
theorem exists_line_through_subdisc_point : AL' fun _ _ _ _ _ _ A O _ x => A.IsProPGroupOfCurve₂ → SubgroupLayerCondition O → ∀ [IsDomain (subdiscRing A O)] σ m (ζ : (subdiscEvaluationSystem A O x σ m).T) l n (V : Fin n → A.P), subdiscGaloisCompatibleAction A O x σ m → ζ.1.1 (x 0) ≠ 1 → A.StableLineWithZeros O l V →
    ∃ (γ : _) (P : _) (i : _ → Fin n), (subdiscEvaluationSystem A O x σ m).IsLineWithRows ζ γ P (V ∘ i) := by
  intro p _ X hp Q _ _ _ _ _ _ A O r x r1 fr tg ch _ σ m ⟨ζ, ⟨μ, tζ⟩, kζ⟩ l n V km x0 lf
  obtain ⟨ec', wa, fx, -, -, -, -, -, -, -, -, -, -, -, gl⟩ := j_P
  have ec4 := (ec' p Q O r x hp r1 fr).2.2.2.1
  obtain ⟨hl, wv, zo⟩ := lf.hb
  obtain ⟨w0, w1⟩ := (wa p Q O r x hp r1 fr).2 l hl
  obtain ⟨-, ri2, -, ri4⟩ := rowsStatement_holds p X hp Q A O r x r1 fr
  obtain ⟨ri4, ri5⟩ := ri4 l hl
  have xO : ∀ i, x i ∈ O := fun i => fr.2.2.elim fun z o => o.1 i ▸ (z i).2
  have la : ∀ a ∈ O, ∀ b ∈ O, l (a * b) = l a + l b := fun a u b v => by simpa using (hl.1.2.2.2 a u b v).2
  have l0 : l 1 = 0 := by simpa using la 1 (one_mem _) 1 (one_mem _)
  let L : AddSubgroup ℂ_[p] :=
    { carrier := l '' O
      zero_mem' := ⟨1, one_mem _, l0⟩
      add_mem' := by rintro _ _ ⟨a, u, rfl⟩ ⟨b, v, rfl⟩; exact ⟨_, mul_mem u v, la a u b v⟩
      neg_mem' := by rintro _ ⟨a, u, rfl⟩; exact ⟨_, inv_mem u, eq_neg_of_add_eq_zero_left (by rw [← la _ (inv_mem u) _ u, inv_mul_cancel, l0])⟩ }
  have rx : ∀ a ∈ L, ex a ∈ ExponentialSumRing (l '' O) := fun a o => by simpa using exp_mul_C_mem_exponentialRing (L := l '' O) o 1
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p O, ‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ O, ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · exact (k2_pt hp hl ζ o).imp fun _ a _ => a
    · exact ⟨ζ, fun a => (o a).elim⟩
  choose Ψ hΨ using this
  have ow := fun z o => isExponentialOnLine_and_eq_one hp hl ζ o tζ (Ψ z) (hΨ z o)
  have gm : ∀ θ φ, IsAnalyticAlongLineWithGrowth l θ φ → ∃ f ∈ ExponentialSumRing (l '' O), coeff 0 f = φ ζ ∧ (f, φ ∘ Ψ) ∈ k2T p := fun θ φ o => by
    obtain ⟨⟨f, a, -⟩, b⟩ := (w1 θ φ o).2.2 ζ ⟨μ, tζ⟩
    exact ⟨f, (b f a).1, (b f a).2.1, a.1, fun z o => (a.2 z _ o (hΨ z o)).symm⟩
  choose γ0 g1 g2 g3 using fun φ : AnalyticFunctionAlgebra₂ p O => gm 0 φ (w0 φ φ.2)
  choose R R1 R2 R3 using fun i (j : Fin r) => gm _ _ (ri5 (V i) 1 j.succ one_pos (zo i))
  let γ : AnalyticFunctionAlgebra₂ p O →ₐ[ℂ_[p]] ℂ_[p]⟦X⟧ :=
    { toFun := γ0
      map_one' := seriesOnDisc_fst_eq (g3 1) (one_mem _) fun _ _ => rfl
      map_zero' := seriesOnDisc_fst_eq (g3 0) (zero_mem _) fun _ _ => rfl
      map_mul' := fun a b => seriesOnDisc_fst_eq (g3 _) (mul_mem (g3 a) (g3 b)) fun _ _ => rfl
      map_add' := fun a b => seriesOnDisc_fst_eq (g3 _) (add_mem (g3 a) (g3 b)) fun _ _ => rfl
      commutes' := fun c => seriesOnDisc_fst_eq (g3 _) (C_mem_seriesOnDisc c) fun _ _ => rfl }
  let γ' : subdiscRing A O →ₐ[ℂ_[p]] ℂ_[p]⟦X⟧ := subdiscRingLift A O γ fun φ a => seriesOnDisc_fst_eq (g3 φ) (zero_mem _) fun z o => a _ fun u b => by
    rw [hΨ z o u b.1, kζ u b, b.2 l wv wv.1]; simp
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  obtain ⟨ι, hι⟩ := k2_rows (Matrix.of fun i (j : Fin r) => A.yv O x (Ψ z0).1 (V i) j.succ) fun w o => by
    have a := ec4 _ (Fin.cons 0 w) (Ψ z0).2.1
    obtain ⟨b, e⟩ := lf.bb _ _ _ _ (ow z0 z2).1 (norm_pos_iff.1 z1) a.1 fun i => by
      rw [ri2 _ _ _ a.1, a.2.1, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, mul_zero, zero_add]
      exact congrFun o i
    have b0 : b = 0 := (mul_eq_zero.1 ((e _ (xO 0)).symm.trans (congrFun a.2.1 0))).resolve_right fun v => x0 ((ow z0 z2).2 _ (xO 0) (sub_eq_zero.1 v))
    funext j
    exact (congrFun a.2.1 j.succ).symm.trans ((e _ (xO _)).trans (by rw [b0, zero_mul]; rfl))
  have iι : Function.Injective ι := fun i j e => by_contra fun o => hι (Matrix.det_zero_of_row_eq o (funext fun k => by simp [e]))
  have : ∀ (s : X.Au) i, ∃ u ∈ O, ∀ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1 → A.π g = u := fun s i => by
    by_cases o : ∃ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1
    · obtain ⟨g, a, b⟩ := o
      exact ⟨_, a.2, fun g' a' b' => k2_pi A a'.1 a.1 (b'.symm.trans b)⟩
    · exact ⟨1, one_mem _, fun g a b => (o ⟨g, a, b⟩).elim⟩
  choose q qO hq using this
  obtain ⟨_, _, _, N, NO, -, hN⟩ := fx p Q O r x hp r1 fr l 0 μ hl
  have ζN : ∀ u ∈ N, ζ.1 u = 1 := fun u o => by
    simpa using ((hN u (NO o)).2.2 0 ζ (isExponentialOnLine_and_eq_one hp hl ζ (z := 0) (by simpa using (Fact.out : p.Prime).pos) tζ ζ (by simp)).1).1 o
  obtain ⟨-, uq, gN, -⟩ := gl p X hp Q A tg
  obtain ⟨n1, -, n2⟩ := gN N
  have n0 : HoldsNearIdentity₃ X fun s => s A.t = A.t := ⟨{A.t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩
  have he : ∀ a : ℂ_[p], ex (-a) * ex a = 1 := fun a => by rw [← expSeries_add₂, neg_add_cancel, expSeries_zero₃]
  refine ⟨γ', .of fun i j => R (ι i) j, ι, k2_le kl_holds (subdiscEvaluationSystem A O x σ m) (ExponentialSumRing (l '' O)) (fun e => seriesGaloisRingEquiv (X.res e.1.1)) (fun e i => ex (-l (q e.1.1 (ι i)))) (fun e i => ex (l (q e.1.1 (ι i)))) _ γ' _ _
    ⟨(subdiscQuotientMap_on A O).forall.2 g2, fun i j => R2 _ j⟩ (fun d => hι (det_eq_zero_on_disc_of_series_det _ (fun z => .of fun i (j : Fin r) => A.yv O x (Ψ z).1 (V (ι i)) j.succ) (fun i j => R3 _ j) d z0 z2)) ((subdiscQuotientMap_on A O).forall.2 g1) (fun i j => R1 _ j)
    (fun e i => ⟨rx _ (neg_mem ⟨_, qO _ _, rfl⟩), rx _ ⟨_, qO _ _, rfl⟩, he _⟩) ?_ fun i j i' j' f mf h mh f0 h0 ev => ?_⟩
  · refine (k2_fil A).le ((((((k2_nr.1 n0).and (k2_nr.1 n1)).and (k2_nr.1 wv.2)).and (k2_nr.1 (k2_root X μ))).and (eventually_all.2 fun i => k2_nr.1 (n2 (V i)))).comap _ |>.mono ?_)
    rintro ⟨⟨s, κ⟩, G⟩ ⟨⟨⟨⟨st, κ', G', a⟩, b⟩, c⟩, d⟩
    obtain rfl := uq s κ κ' G G'
    have b : ∀ u ∈ O, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u := fun u o => by rw [b κ G u o, pow_one]; rfl
    have kO := ch κ G.1
    have key : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 (κ u) = X.res s • (Ψ ((X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z))).1 u := fun z o u => by
      by_cases v : u ∈ O
      · rw [hΨ z o _ ((kO u).2 v), hΨ _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ o) u v, k2_m, k2_exp, b u v, c _ (tζ u v), ← mul_inv_cancel_left u (κ u), (ζ.2.1.2.2.2 _ v _ (NO (a u))).1, ζN _ (a u), mul_one]
      · rw [(Ψ _).2.2 _ v, (Ψ _).2.2 _ (mt (kO u).1 v)]; exact (map_zero (galoisExtendCompletion _)).symm
    obtain ⟨k1, M, k2, k3⟩ := km ⟨⟨s, κ⟩, G⟩
    refine ⟨fun f => k2_rr' _ ?_ ?_, (subdiscQuotientMap_on A O).forall.2 fun φ => (k1 φ).elim fun φ' o => ⟨subdiscQuotientMap A O φ', o.1, seriesOnDisc_fst_eq (g3 φ') (galoisSeries_mem_seriesOnDisc _ (g3 φ)) fun z v => o.2 _ _ (key z v)⟩, M.map (subdiscQuotientMap A O),
      C (cyclotomicScalar (X.res s))⁻¹ * (ex (l (x 0)) * C (ζ.1 (x 0)) - 1), mul_mem (by simpa [expSeries_zero₃] using exp_mul_C_mem_exponentialRing (L := l '' O) L.zero_mem (cyclotomicScalar (X.res s))⁻¹) (sub_mem (exp_mul_C_mem_exponentialRing (Set.mem_image_of_mem l (xO 0)) _) (one_mem _)),
      fun o => ?_, k2, fun i k => ?_⟩
    · rintro _ ⟨u, v, rfl⟩
      exact ⟨_, (kO u).2 v, b u v⟩
    · rintro _ ⟨u, v, rfl⟩
      have w : κ.symm u ∈ O := (kO _).1 ((κ.apply_symm_apply u).symm ▸ v)
      exact ⟨_, ⟨_, w, rfl⟩, by rw [← b _ w, κ.apply_symm_apply]⟩
    · have t := congrArg (coeff 0) o
      rw [coeff_C_mul, map_sub, coeff_mul_C, ex, coeff_rescale] at t
      simp [cyclotomicScalar_ne_zero, sub_eq_zero] at t
      exact x0 t
    · obtain ⟨g, u, v⟩ := d (ι i)
      have u' : g ∈ A.LayerAutomorphismSet O := ⟨u.1, NO u.2⟩
      have y := seriesOnDisc_fst_eq (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (X.res s))) (exp_mem_seriesOnDisc (hl.2 _ (qO s (ι i))))) (sum_mem (t := Finset.univ) fun j _ => mul_mem (R3 (ι i) j) (g3 (M j k))))
        (mul_mem (sub_mem (mul_mem (exp_mem_seriesOnDisc (hl.2 _ (xO 0))) (C_mem_seriesOnDisc (ζ.1 (x 0)))) (one_mem _)) (galoisSeries_mem_seriesOnDisc (X.res s) (R3 (ι i) k))) fun z o => by
          have w := k2_row A hp fr.1 G st (V (ι i)) u' v x ch ec4 ri2 (Ψ _).2.1 (Ψ z).2.1 (key z o) (by rw [ri4 _ _ _ (ow z o).1, Pi.smul_apply, form_eq_zero_of_zero_order_one A (zo _), smul_zero]) k
          rw [hΨ z o _ u'.2, hΨ z o _ (xO 0), ζN _ u.2, one_mul, hq s _ g u' v, mul_comm (ζ.1 _)] at w
          simpa only [Prod.snd_mul, Prod.snd_sum, Prod.snd_sub, Prod.snd_one, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply, k3] using w
      simp only [Prod.fst_mul, Prod.fst_sum, Prod.fst_sub, Prod.fst_one] at y
      have hC : C (cyclotomicScalar (X.res s))⁻¹ * C (cyclotomicScalar (X.res s)) = 1 := by rw [← map_mul, inv_mul_cancel₀ (cyclotomicScalar_ne_zero _), map_one]
      show ∑ j, R (ι i) j * γ0 (M j k) = _ * ex (-l (q s (ι i))) * ga (X.res s) (R (ι i) k)
      generalize ∑ j, R (ι i) j * γ0 (M j k) = S at y
      linear_combination C (cyclotomicScalar (X.res s))⁻¹ * ex (-l (q s (ι i))) * y - S * ex (-l (q s (ι i))) * ex (l (q s (ι i))) * hC - S * he (l (q s (ι i)))
  · obtain ⟨c, o, e⟩ := k2_ind j_l1 hp (V (ι i)).2.1 L ((O.isClosed_of_isOpen fr.1).isCompact.image_of_continuousOn hl.1.2.1) mf mh f0 h0
      (fun s => l (q s (ι i)) + -l (q s (ι j)) + -l (q s (ι i')) + l (q s (ι j'))) (k2_nr.2 (((k2_nr.1 n1).and (eventually_comap.1 ((k2_fil A).ge ev))).mono fun s ⟨⟨κ, G, _⟩, y⟩ => by
        have y : ex (-l (q s (ι i))) * ex (l (q s (ι j))) * ga (X.res s) f * h = ex (-l (q s (ι i'))) * ex (l (q s (ι j'))) * f * ga (X.res s) h := y ⟨⟨s, κ⟩, G⟩ rfl
        simp only [expSeries_add₂]
        linear_combination ex (l (q s (ι i))) * ex (-l (q s (ι j))) * y - ga (X.res s) f * h * he (l (q s (ι i))) - ga (X.res s) f * h * ex (-l (q s (ι i))) * ex (l (q s (ι i))) * he (l (q s (ι j)))))
    refine (lf.key (ι ∘ ![i, j, i', j']) c o (k2_nr.2 ((k2_nr.1 e).mono fun s y g v => ?_))).imp (fun a => ⟨iι a.1, iι a.2⟩) fun a => ⟨iι a.1, iι a.2⟩
    rw [hq s _ _ (v 0).1 (v 0).2, hq s _ _ (v 1).1 (v 1).2, hq s _ _ (v 2).1 (v 2).2, hq s _ _ (v 3).1 (v 3).2, ← y, sub_eq_add_neg, sub_eq_add_neg]
    rfl
end ProPGrothendieck.HyperbolicCurves

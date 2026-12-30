import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem subgroup_map_conj_map_conj {Q : Type} [Group Q] (A : Subgroup Q) (a b : Q) : (A.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom = A.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [Subgroup.map_map]; congr 1; ext; simp [mul_assoc]
theorem genusBasicProperties_of_hypotheses (lv : CurvesOverTowers.LevelsRanksParameters) (ev : CurvesOverTowers.CuspOrbitProperty) (cu : K.InertiaNontrivialAtCusp) (br : CurvesOfLayer) (rp : FinitelyManyGraphClasses) (xz : GraphClassExtensionByZero) (cl : LevelsConjugatesClasses) (dp : SecondGraphReductionStatement) (gs : ZerosAreSplit) (n0 : N0) : ThirdGraphReductionStatement := by
  intro p hp Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α a1 a2 a3 a4 N
  classical
  have p2 := Y.odd
  replace cl := cl p Y k G k0 gd rg K Ω E X ι α a1 a2 a3 a4
  replace br := br p Y k G k0 gd rg K Ω E X ι α a1 a2 a3 a4
  obtain ⟨N', dp⟩ := dp p Y k G k0 gd rg K Ω E X ι α a1 a2 a3 a4
  generalize MotivicMarkedExtensions.PairsOverPlace X.π.toMonoidHom ι = P at *
  obtain ⟨U, le, l, c, ne⟩ := n0 p Y k G.c (N ⊓ N')
  have vl : ∀ {O : Subgroup Y.Q} {A}, A ∈ LayerVertexGroups G O → A ≤ O := fun ⟨_, _, e⟩ => e.le.trans inf_le_left
  obtain ⟨T, t1, t2, t3⟩ := rp p Y k G k0 gd rg U
  have := t2.to_subtype
  choose F W h e M c1 c2 c3 using fun B : T => show ∃ (F : ClosedCurveField p) (W : CurveWithCusps F) (h : _) (e : _) (M : OpenSubgroup Y.Q), IsProPGroupOfCurve G α P W h B ∧ (∀ s ∈ W.J, ∀ y : U.toSubgroup, y = h s → e s = (l y).toAdd) ∧ ∀ D, W.IsCoveringWithSameCusps D → (∀ s ∈ D.J, h s ∈ M) →
      ∃ r c b, D.RankCuspCondition r c ∧ V.IsResidueFree D b ∧ ∃ d : Fin r → _, CurvesOverTowers.IsZeroFamilyOffCusps D (Set.indicator D.J e + b) d by
    obtain ⟨F, W, h, w⟩ := br U _ (t1 B.2)
    have hA : ∀ s ∈ W.J, h s ∈ U.toSubgroup := fun s m => vl (t1 B.2) (w.2.2.1.le ⟨s, m, rfl⟩)
    obtain ⟨e, e1, e2⟩ : ∃ e : F.Au → ℤ_[p], (∀ s ∈ W.J, ∀ y : U.toSubgroup, y = h s → e s = (l y).toAdd) ∧ ∀ s ∉ W.J, e s = 0 :=
      ⟨fun s => if m : s ∈ W.J then (l ⟨_, hA s m⟩).toAdd else 0, fun s m y o => (dif_pos m).trans (congrArg (fun y => (l y).toAdd) (Subtype.ext o.symm)), fun s m => dif_neg m⟩
    obtain ⟨r, j, -, er⟩ := (ev p F p2 W).1 w.1
    obtain ⟨x, y⟩ := dp U (le.trans inf_le_right) _ (t1 B.2) F W h w
    obtain ⟨A, a, b, d⟩ := gs p F p2 W e r j w.1 x y er (((cl _ _ _ _ w).2.2.2 _).2 ⟨e2, l.comp (Subgroup.inclusion (vl (t1 B.2))), c.comp (continuous_subtype_val.subtype_mk _), fun s m y u => e1 s m _ u⟩) fun V v z => by
      obtain ⟨s, m, q, n⟩ := cu p F p2 W W w.1 le_rfl V v
      obtain ⟨i, g, t⟩ := (w.2.2.2.2.1 _ (w.2.2.1.le ⟨s, m, rfl⟩)).2 ⟨V, v, s, m, q, rfl⟩
      exact n ((w.2.1 s m).1.1 (congrArg Subtype.val (ne i g ⟨_, hA s m⟩ t ((e1 s m _ rfl).symm.trans (z s m q)))))
    obtain ⟨M, u⟩ := (cl _ _ _ _ w).2.2.1 _ a.1 b
    exact ⟨F, W, h, e, M, w, e1, fun D i t => (d D ⟨(((lv p F p2 W).2.1 A a).2.2.2.2 _).2 ⟨i.1, fun s m => u s (i.1.1 m) (t s m)⟩, i.2.trans a.2.symm⟩).elim fun b o => ⟨_, j, b, (ev p F p2 W).2 r j D er i, o⟩⟩
  obtain ⟨O, o⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U.isOpen.inter (isOpen_iInter_of_finite fun B => (M B).isOpen)) ⟨U.one_mem, Set.mem_iInter.2 fun B => (M B).one_mem⟩
  have ou : O.toSubgroup ≤ U.toSubgroup := fun y m => (o m).1
  choose μ m1 m2 m3 m4 using fun A : LayerVertexGroups G O.toSubgroup => show ∃ μ : O.toSubgroup →* Multiplicative ℤ_[p], Continuous μ ∧ (∀ i g (y : O.toSubgroup), y.1 ∈ A.1 → g * y.1 * g⁻¹ ∈ Cyc (G.c i) → μ y = 1) ∧ (∀ B ∈ OtherVertexGroups G O.toSubgroup A, ∀ z : O.toSubgroup, z.1 ∈ B → μ z = 1) ∧
      ∀ l' : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l' → (∀ y : O.toSubgroup, y.1 ∈ A.1 → l' y = l ⟨y, ou y.2⟩ * μ y) → ∀ q ∈ O.toSubgroup, A.1.map (MulAut.conj q).toMonoidHom ∈ LayerVertexGroups G O.toSubgroup → V.HasSimpleZerosOnCurveWithGroup G α P l' (A.1.map (MulAut.conj q).toMonoidHom) fun _ W _ _ => V.SecondAutomorphismAuxCondition W by
    obtain ⟨A, av⟩ := A
    obtain ⟨v, g, a⟩ := id av
    obtain ⟨B, b, q, u, t⟩ := t3 _ ⟨v, g, rfl⟩
    rw [← inf_eq_left.2 ou, inf_assoc, t] at a
    have w := (cl _ _ _ _ (c1 ⟨B, b⟩)).2.1 q
    obtain ⟨H, x, y⟩ := w.2.2.2.1 O.toOpenSubgroup
    obtain ⟨D, i, rfl⟩ := (lv p _ p2 _).1 H x
    obtain ⟨r, j, β, er, rf, d, z⟩ := c3 ⟨B, b⟩ D i fun s m => Set.mem_iInter.1 (o (Set.mem_of_eq_of_mem (by simp) (O.isNormal'.mem_comm_iff.1 ((y s).1 m).2))).2 ⟨B, b⟩
    have w' := (cl _ _ _ _ w).1 _ D i y
    rw [← a] at w'
    have k2 : ∀ s ∈ D.J, ∀ y : U.toSubgroup, y = (MulAut.conj q ∘ h ⟨B, b⟩) s → e ⟨B, b⟩ s = (l y).toAdd := fun s m y o => by
      rw [c2 _ s (i.1.1 m) ((⟨q, u⟩ : U.toSubgroup)⁻¹ * y * ⟨q, u⟩) (by simp [o, mul_assoc])]; simp
    generalize MulAut.conj q ∘ h ⟨B, b⟩ = h at w' k2
    obtain ⟨f0, f, f1, f2⟩ := ((cl _ _ _ _ w').2.2.2 _).1 rf.1
    have f3 : ∀ i g (z : A), g * z.1 * g⁻¹ ∈ Cyc (G.c i) → f z = 1 := fun i g z o => by
      obtain ⟨V, w, s, m, q, a⟩ := (w'.2.2.2.2.1 _ z.2).1 ⟨i, g, o⟩
      exact (f2 s m z a.symm).symm.trans (rf.2 V w s m q)
    obtain ⟨μ, i1, i2, i3⟩ := xz p Y k G k0 gd rg O.toOpenSubgroup A av f f1 f3
    refine ⟨μ, i1, fun i g y m o => (i2 ⟨_, m⟩ y rfl).trans (f3 i g _ o), i3, fun l' c' t' q u av' => ?_⟩
    have w2 := (cl _ _ _ _ w').2.1 q
    have k3 : ∀ s ∈ D.J, ∀ y : O.toSubgroup, y = (MulAut.conj q ∘ h) s → (Set.indicator D.J (e ⟨B, b⟩) + β) s = (l' y).toAdd := fun s m y o => by
      have n : h s ∈ A := w'.2.2.1.le ⟨s, m, rfl⟩
      rw [Pi.add_apply, Set.indicator_of_mem m, k2 s m ⟨_, ou (vl av n)⟩ rfl, f2 s m ⟨_, n⟩ rfl, ← i2 _ ⟨_, vl av n⟩ rfl, ← toAdd_mul, ← t' ⟨_, vl av n⟩ n, show y = ⟨q, u⟩ * ⟨_, vl av n⟩ * ⟨q, u⟩⁻¹ from Subtype.ext o, map_mul l', map_mul l', map_inv l', mul_inv_cancel_comm]
    exact ⟨_, D, _, r, j, _, d, w2, er, ((cl _ _ _ _ w2).2.2.2 _).2 ⟨fun s m => by simp [m, f0 s m], l'.comp (Subgroup.inclusion (vl av')), c'.comp (continuous_subtype_val.subtype_mk _), fun s m y u => k3 s m _ u⟩, k3, z,
      (dp O.toOpenSubgroup (ou.trans (le.trans inf_le_right)) _ av' _ D _ w2).2⟩
  let S : Setoid (LayerVertexGroups G O.toSubgroup) := ⟨fun A B => ∃ q ∈ O.toSubgroup, B.1 = A.1.map (MulAut.conj q).toMonoidHom, fun A => ⟨1, one_mem _, by ext; simp⟩, fun ⟨q, a, b⟩ => ⟨_, inv_mem a, by rw [b, subgroup_map_conj_map_conj]; ext; simp⟩,
    fun ⟨q, a, b⟩ ⟨r, c, d⟩ => ⟨_, mul_mem c a, by rw [d, b, subgroup_map_conj_map_conj]⟩⟩
  obtain ⟨T', u1, u2, u3⟩ := rp p Y k G k0 gd rg O.toOpenSubgroup
  have := u2.to_subtype
  have : Finite (Quotient S) := .of_surjective (fun B : T' => Quotient.mk S ⟨B, u1 B.2⟩) (Quotient.ind fun A => let ⟨B, b, q⟩ := u3 _ A.2; ⟨⟨B, b⟩, Quotient.sound q⟩)
  have := Fintype.ofFinite (Quotient S)
  have key : ∀ (i : Quotient S) (y : O.toSubgroup), y.1 ∈ i.out.1 → (l.comp (Subgroup.inclusion ou) * ∏ j : Quotient S, μ j.out) y = l ⟨y, ou y.2⟩ * μ i.out y := fun i y m => by
    rw [MonoidHom.mul_apply, MonoidHom.finsetProd_apply, Finset.prod_eq_single i (fun j _ n => m3 _ _ ⟨i.out.2, fun q a b => n (Quotient.out_equiv_out.1 ⟨q, a, b⟩)⟩ y m) (by simp)]; rfl
  have ct : Continuous (l.comp (Subgroup.inclusion ou) * ∏ j : Quotient S, μ j.out) := ((c.comp (continuous_subtype_val.subtype_mk _)).mul (continuous_finsetProd _ fun (j : Quotient S) _ => m1 j.out)).congr fun y => by rw [MonoidHom.mul_apply, MonoidHom.finsetProd_apply]; rfl
  refine ⟨O.toOpenSubgroup, ou.trans (le.trans inf_le_left), _, ⟨ct, fun i g y t z => ?_⟩, fun A a => ?_⟩
  · obtain ⟨q, a, b⟩ := Quotient.mk_out (s := S) ⟨_, G.vt i, g⁻¹, rfl⟩
    obtain ⟨x, m, e⟩ := b.le ⟨y.2, _, Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (G.hy (.inl (i, true)))) (gd.1.1 _).1 t, by simp [mul_assoc]⟩
    have n := vl (Subtype.prop _) m
    obtain rfl : y = ⟨q, a⟩ * ⟨x, n⟩ * ⟨q, a⟩⁻¹ := Subtype.ext e.symm
    have t' : g * q * x * (g * q)⁻¹ ∈ Cyc (G.c i) := by simpa [mul_assoc] using t
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, key _ _ m, m2 _ i _ _ m t', mul_one] at z
    rw [show (⟨x, n⟩ : O.toSubgroup) = 1 from Subtype.ext (congrArg Subtype.val (ne i _ _ t' z) :), mul_one, mul_inv_cancel]
  obtain ⟨q, u, b⟩ := Quotient.mk_out (s := S) ⟨A, a⟩
  replace b : A = _ := b
  have := m4 _ _ ct (key _) q u (by rwa [← b])
  rwa [← b] at this
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V

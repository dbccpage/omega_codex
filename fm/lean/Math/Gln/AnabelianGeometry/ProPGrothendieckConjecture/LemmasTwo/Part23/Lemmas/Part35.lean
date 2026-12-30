import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part33
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part36

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
def S2 : Prop := CurveAtEachPlace.ForallTailData fun p _ Y _ _ _ _ G α P _ => ∀ η (N : OpenSubgroup Y.Q) v, CurvesOverTowers.IsCompatibleRootsOfUnity₃ 2 η → ∃ O ≤ N, ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], V.FirstGraphReductionCondition G l ∧ ∀ A ∈ LayerVertexGroups G O.toSubgroup, V.HasSimpleZerosOnCurveWithGroup G α P l A fun _ W e r => e.Surjective ∧ (A = O.toSubgroup ⊓ G.D v → ValuesMoveOnLevel W η e r)
theorem s2_of (lv : CurvesOverTowers.LevelsRanksParameters) (eV : CurvesOverTowers.CuspOrbitProperty) (lf : CurvesOverTowers.LF) (ku : CurvesOverTowers.K.InertiaNontrivialAtCusp) (rp : V.FinitelyManyGraphClasses) (cl : V.LevelsConjugatesClasses) (gn : V.ThirdGraphReductionStatement) (nv : ValuesMoveOnDeeperLevels) : S2 := by
  intro p _ Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α h1 h2 h3 h4 η N v zs
  have p2 := Y.odd
  have CLr := cl p Y k G k0 gd rg K Ω E X ι α h1 h2 h3 h4
  obtain ⟨O₀, le₀, l₀, ne₀, gn₀⟩ := gn p Y k G k0 gd rg K Ω E X ι α h1 h2 h3 h4 N
  have mv : ∀ O' : OpenSubgroup Y.Q, O'.toSubgroup ⊓ G.D v ∈ LayerVertexGroups G O'.toSubgroup := fun O' => ⟨v, 1, congrArg _ (by ext; simp)⟩
  obtain ⟨Fv, Wv, hv, rv, cv, ev, dv, cuv, evv, hzv, cov, zfv, ccv⟩ := gn₀ _ (mv O₀)
  have nz : ∀ V ∈ Wv.C, ¬ Wv.Z0 V ev := fun V hV z => by
    obtain ⟨s, sJ, sV, sK⟩ := ku p Fv p2 Wv Wv cuv.1 le_rfl V hV
    have hA : hv s ∈ ((O₀.toSubgroup ⊓ G.D v : Subgroup Y.Q) : Set Y.Q) := cuv.2.2.1 ▸ Set.mem_image_of_mem hv sJ
    obtain ⟨i, g, hg⟩ := (cuv.2.2.2.2.1 _ hA).2 ⟨V, hV, s, sJ, sV, rfl⟩
    have e0 := z s sJ sV
    rw [cov s sJ ⟨hv s, hA.1⟩ rfl] at e0
    have := ne₀.2 i g ⟨hv s, hA.1⟩ hg (toAdd_eq_zero.1 e0)
    exact sK ((cuv.2.1 s sJ).1.1 (congrArg Subtype.val this))
  obtain ⟨A₁, le₁, kp₁, nv₁⟩ := nv p Fv p2 Wv η ev rv dv zs cuv.1 ccv zfv nz
  obtain ⟨O₁, ho₁⟩ := (CLr Fv Wv hv _ cuv).2.2.1 A₁.J le₁.1 kp₁
  obtain ⟨O₂, le₂, le₂₁⟩ : ∃ O₂ : OpenSubgroup Y.Q, O₂ ≤ O₀ ∧ O₂ ≤ O₁ := ⟨O₀ ⊓ O₁, inf_le_left, inf_le_right⟩
  obtain ⟨H₂, oH₂, hH₂⟩ := cuv.2.2.2.1 O₂
  obtain ⟨A₂, lA₂, rfl⟩ := (lv p Fv p2 Wv).1 H₂ oH₂
  have l12 : A₁.IsCoveringWithSameCusps A₂ := ⟨(((lv p Fv p2 Wv).2.1 A₁ le₁).2.2.2.2 A₂.J).2 ⟨lA₂.1, fun s hs => ho₁ s ((hH₂ s).1 hs).1 (le₂₁ ((hH₂ s).1 hs).2)⟩, lA₂.2.trans le₁.2.symm⟩
  have w1 : ∀ B ∈ LayerVertexGroups G O₂.toSubgroup, ∃ (a : ℕ) (y : O₀.toSubgroup), y.1 ∈ B ∧ (l₀ y).toAdd = (p : ℤ_[p]) ^ a := by
    rintro _ ⟨w, g, rfl⟩
    obtain ⟨F, W, h, r, c, e, d, cu, ev, -, co, zf, -⟩ := gn₀ _ ⟨w, g, rfl⟩
    obtain ⟨a, y, y2, yA, ya⟩ := exists_value_eq_pow_on_inter p2 lv eV lf cu inf_le_left ev co zf O₂
    exact ⟨a, y, ⟨y2, yA.2⟩, ya⟩
  choose! a ha using w1
  obtain ⟨T, TV, Tf, Tr⟩ := rp p Y k G k0 gd rg O₂
  obtain ⟨M, hM⟩ := (Tf.image a).bddAbove
  have w2 : ∀ B ∈ LayerVertexGroups G O₂.toSubgroup, ∃ b ≤ M, ∃ y : O₀.toSubgroup, y.1 ∈ B ∧ (l₀ y).toAdd = (p : ℤ_[p]) ^ b := fun B hB => by
    obtain ⟨B₀, hB₀, q, hq, rfl⟩ := Tr B hB
    obtain ⟨y, yB, ya⟩ := ha B₀ (TV hB₀)
    refine ⟨a B₀, hM (Set.mem_image_of_mem a hB₀), ⟨q, le₂ hq⟩ * y * ⟨q, le₂ hq⟩⁻¹, ⟨y.1, yB, rfl⟩, ?_⟩
    have e : l₀ (⟨q, le₂ hq⟩ * y * ⟨q, le₂ hq⟩⁻¹) = l₀ y := by
      rw [map_mul l₀, map_mul l₀, map_inv l₀, mul_comm (l₀ _) (l₀ y), mul_inv_cancel_right]
    rw [e]
    exact ya
  obtain ⟨m, hm, mM⟩ := ((nv₁ A₂ l12).and (eventually_ge_atTop M)).exists
  obtain ⟨O, l, leO, cl', mem, dvl⟩ := st_div O₀ O₂ le₂ l₀ ne₀.1 m
  have eqA : ∀ D : Subgroup Y.Q, O.toSubgroup ⊓ (O₀.toSubgroup ⊓ D) = O.toSubgroup ⊓ D := fun D => by
    rw [← inf_assoc, inf_eq_left.2 (show O.toSubgroup ≤ O₀.toSubgroup from leO.trans le₂)]
  have wt : ∀ D : Subgroup Y.Q, O₂.toSubgroup ⊓ D ∈ LayerVertexGroups G O₂.toSubgroup → ∃ b ≤ m, ∃ y : O₀.toSubgroup, y.1 ∈ O₂ ∧ y.1 ∈ O₀.toSubgroup ⊓ D ∧ (l₀ y).toAdd = (p : ℤ_[p]) ^ b := fun D hD => by
    obtain ⟨b, bM, y, yB, yb⟩ := w2 _ hD
    exact ⟨b, bM.trans mM, y, yB.1, ⟨y.2, yB.2⟩, yb⟩
  refine ⟨O, (leO.trans le₂).trans le₀, l, ⟨cl', fun i g y hg hy => ?_⟩, fun A hA => ?_⟩
  · have := ne₀.2 i g ⟨y.1, le₂ (leO y.2)⟩ hg (toAdd_eq_zero.1 (by rw [dvl y _ rfl, hy]; simp))
    exact Subtype.ext (congrArg (Subtype.val : O₀.toSubgroup → Y.Q) this)
  by_cases hAv : A = O.toSubgroup ⊓ G.D v
  · subst hAv
    obtain ⟨U, e₁, d₁, le, hU, cuU, evU, hzU, coU, zfU, su, ind⟩ := st_up p2 lv eV lf cuv inf_le_left evv cov zfv (CLr Fv Wv hv _ cuv).1 le₂ leO mem dvl (wt _ (mv O₂))
    refine ⟨Fv, U, hv, _, cv, e₁, d₁, eqA _ ▸ cuU, evU, hzU, coU, zfU, su, fun _ => hm U e₁ ?_ (fun u => ?_) hzU ind⟩
    · exact ⟨(((lv p Fv p2 Wv).2.1 A₂ lA₂).2.2.2.2 U.J).2 ⟨le.1, fun s hs => (hH₂ s).2 ⟨((hU s).1 hs).1, leO ((hU s).1 hs).2⟩⟩, le.2.trans lA₂.2.symm⟩
    · rw [hU, hH₂, and_assoc]
      refine and_congr_right fun uW => ⟨fun uO => ⟨leO uO, ?_⟩, fun ⟨u2, dd⟩ => (mem _ u2).2 ?_⟩
      · rw [cov u uW ⟨hv u, le₂ (leO uO)⟩ rfl]
        exact (mem _ (leO uO)).1 uO
      · rwa [cov u uW ⟨hv u, le₂ u2⟩ rfl] at dd
  · obtain ⟨w, g, rfl⟩ := hA
    obtain ⟨F, W, h, r, c, e, d, cu, ev, -, co, zf, -⟩ := gn₀ _ ⟨w, g, rfl⟩
    obtain ⟨U, e₁, d₁, le, hU, cuU, evU, hzU, coU, zfU, su, ind⟩ := st_up p2 lv eV lf cu inf_le_left ev co zf (CLr F W h _ cu).1 le₂ leO mem dvl (wt _ ⟨w, g, rfl⟩)
    exact ⟨F, U, h, _, c, e₁, d₁, eqA _ ▸ cuU, evU, hzU, coU, zfU, su, fun x => absurd x hAv⟩
theorem startsAndBallsOnLayers_of_hypotheses (lv : CurvesOverTowers.LevelsRanksParameters) (eV : CurvesOverTowers.CuspOrbitProperty) (lf : CurvesOverTowers.LF) (cl : V.LevelsConjugatesClasses) (s2 : S2) : StartsAndBallsOnLayers := by
  intro p _ Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α h1 h2 h3 h4 η N v zs
  obtain ⟨U, le, l₀, ne, gn⟩ := s2 p Y k G k0 gd rg K Ω E X ι α h1 h2 h3 h4 η N v zs
  refine ⟨U, le, fun O₂ ⟨a, m, b, c⟩ => ?_⟩
  obtain ⟨O, l, lo, cl', mem, dv⟩ := st_div U O₂ a l₀ ne.1 m
  obtain rfl : O = O₂ := le_antisymm lo fun y o => (mem y o).2 (c l₀ ne.1 _ o)
  have H : ∀ D, U.toSubgroup ⊓ D ∈ LayerVertexGroups G U.toSubgroup → V.HasSimpleZerosOnCurveWithGroup G α (PairsOverPlace X.π.toMonoidHom ι) l (O.toSubgroup ⊓ D) fun _ W e r => e.Surjective ∧ (D = G.D v → V.ZeroValuesNotAffine W η e r) := fun D o => by
    obtain ⟨F, W, h, r, j, e, d, cu, ev, hz, co, zf, su, nw⟩ := gn _ o
    obtain ⟨s, t⟩ := su 1
    have q := cu.2.2.1.le ⟨s, st_in hz t, rfl⟩
    obtain ⟨W', e', d', u1, -, u3, u4, u5, u6, u7, u8, u9⟩ := st_up Y.odd lv eV lf cu inf_le_left ev co zf (cl p Y k G k0 gd rg K Ω E X ι α h1 h2 h3 h4 F W h _ cu).1 a le_rfl mem dv
      ⟨m, le_rfl, ⟨h s, q.1⟩ ^ p ^ m, b _ q.1, pow_mem q _, by rw [map_pow, toAdd_pow, ← co s (st_in hz t) _ rfl, t]; simp⟩
    rw [← inf_assoc, inf_eq_left.2 a] at u3
    exact ⟨F, W', h, _, j, e', d', u3, u4, u5, u6, u7, u8, fun x => nw (congrArg _ x) W' m e' u1 u5 u9⟩
  refine ⟨l, ⟨cl', fun i g y hg hy => Subtype.ext (congrArg Subtype.val (ne.2 i g ⟨y.1, a y.2⟩ hg (toAdd_eq_zero.1 (by rw [dv y _ rfl, hy]; simp))) :)⟩, fun A o => ?_⟩
  obtain rfl | n := eq_or_ne A (O.toSubgroup ⊓ G.D v)
  · obtain ⟨F, W, h, r, j, e, d, u1, u2, u3, u4, u5, u6, u7⟩ := H (G.D v) ⟨v, 1, congrArg _ (by ext; simp)⟩
    exact ⟨F, W, h, r, j, e, d, u1, u2, u3, u4, u5, u6, fun _ => u7 rfl⟩
  obtain ⟨w, g, rfl⟩ := o
  obtain ⟨F, W, h, r, j, e, d, u1, u2, u3, u4, u5, u6, -⟩ := H _ ⟨w, g, rfl⟩
  exact ⟨F, W, h, r, j, e, d, u1, u2, u3, u4, u5, u6, fun x => (n x).elim⟩
set_option maxHeartbeats 800000 in
theorem firstMarkedMotiveStatement_of_lemmas (ze : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ η : ℕ → Qb p, CurvesOverTowers.IsCompatibleRootsOfUnity₃ 2 η) (vh : CurvesOverTowers.VH) (rp : V.FinitelyManyGraphClasses) (xz : V.GraphClassExtensionByZero) (nb : V.GraphAuxiliaryStatement) (cl : V.LevelsConjugatesClasses) (hh : V.SmallGroupLiftsToVertices) (ve : V.ValuesExistUnitValueOnto) (ov : V.ValuesVaryContinuously) (tw : V.TailsForPower) (st : StartsAndBallsOnLayers) : FirstMarkedMotiveStatement := by
  intro p hp Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α a1 a2 a3 a4 N v
  classical
  have p2 := Y.odd
  obtain ⟨η, hη⟩ := ze p p2
  refine (st p Y k G k0 gd rg K Ω E X ι α a1 a2 a3 a4 η N v hη).imp fun _ => And.imp_right fun gn O fk => ?_
  obtain ⟨l₀, n₀, gn⟩ := gn O fk
  replace cl := cl p Y k G k0 gd rg K Ω E X ι α a1 a2 a3 a4
  obtain ⟨pm, hh⟩ := hh p Y k G k0 gd rg K Ω E X ι α a1 a2 a3 a4
  generalize MotivicMarkedExtensions.PairsOverPlace X.π.toMonoidHom ι = P at *
  obtain ⟨T, t1, t2, t3⟩ := rp p Y k G k0 gd rg O
  have dv : O.toSubgroup ⊓ G.D v ∈ LayerVertexGroups G O.toSubgroup := ⟨v, 1, congrArg _ (by ext; simp)⟩
  generalize O.toSubgroup ⊓ G.D v = D at *
  have := (t2.inter_of_left (OtherVertexGroups G O.toSubgroup D)).to_subtype
  obtain ⟨A, A0, A1⟩ : ∃ A : Option ↥(T ∩ OtherVertexGroups G O.toSubgroup D) → Subgroup Y.Q, A none = D ∧ ∀ b, A (some b) = b := ⟨(·.elim D (·.1)), rfl, fun _ => rfl⟩
  have Av : ∀ b, A b ∈ LayerVertexGroups G O.toSubgroup := fun b => b.rec (by rwa [A0]) fun b => by rw [A1]; exact b.2.2.1
  have AO : ∀ b, A b ≤ O.toSubgroup := fun b => let ⟨_, _, e⟩ := Av b; e.le.trans inf_le_left
  choose F W h r c e₀ d₀ cu ev z₀ k₀ f₀ s₀ nv using fun b => gn _ (Av b)
  have hA : ∀ b, ∀ s ∈ (W b).J, h b s ∈ A b := fun b s m => (cu b).2.2.1.le ⟨s, m, rfl⟩
  obtain ⟨e, e1, e2⟩ : ∃ e : (O.toSubgroup →* Multiplicative ℤ_[p]) → ∀ b, (F b).Au → ℤ_[p], (∀ l b, ∀ s ∈ (W b).J, ∀ y : O.toSubgroup, y = h b s → e l b s = (l y).toAdd) ∧ ∀ l b, ∀ s ∉ (W b).J, e l b s = 0 :=
    ⟨fun l b s => if m : s ∈ (W b).J then (l ⟨_, AO b (hA b s m)⟩).toAdd else 0, fun l b s m y o => (dif_pos m).trans (congrArg (fun y => (l y).toAdd) (Subtype.ext o.symm)), fun l b s m => dif_neg m⟩
  have ez : ∀ (l : _ →* _) b, Continuous l → (W b).IsPadicClass p (e l b) := fun l b o => ((cl _ _ _ _ (cu b)).2.2.2 _).2 ⟨e2 l b, l.comp (Subgroup.inclusion (AO b)), o.comp (continuous_subtype_val.subtype_mk _), fun s m y u => e1 l b s m _ u⟩
  have eu : ∀ (l : _ →* _) b (x : (F b).Au → ℤ_[p]), (∀ s ∉ (W b).J, x s = 0) → (∀ s (m : s ∈ (W b).J), x s = (l ⟨_, AO b (hA b s m)⟩).toAdd) → x = e l b := fun l b x u w => funext fun s => (em _).elim (fun m => (w s m).trans (e1 l b s m _ rfl).symm) fun m => (u s m).trans (e2 l b s m).symm
  have ed : ∀ (l l' : _ →* _) b (a : ℤ_[p]), (∀ y, a ∣ (l y).toAdd - (l' y).toAdd) → ∀ u, a ∣ e l b u - e l' b u := fun l l' b a o u => (em _).elim (fun m => by rw [e1 l b u m ⟨_, AO b (hA b u m)⟩ rfl, e1 l' b u m ⟨_, AO b (hA b u m)⟩ rfl]; exact o _) fun m => by simp [e2 _ b u m]
  obtain rfl : e₀ = e l₀ := funext fun b => eu _ b _ (z₀ b).2.1 fun s m => k₀ b s m _ rfl
  obtain ⟨j, β, S₀, K₀, b1, b2, b3, nv⟩ := nv none A0
  choose μ m1 m2 m3 using fun t => show ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l ∧ β t = e l none ∧ ∀ b, 0 = e l (some b) by
    obtain ⟨u, f, x, y⟩ := ((cl _ _ _ _ (cu none)).2.2.2 _).1 (b1 t).1
    obtain ⟨l, i1, i2, i3⟩ := xz p Y k G k0 gd rg O _ (Av none) f x fun i g z o => by
      obtain ⟨V, w, s, m, q, a⟩ := ((cu none).2.2.2.2.1 _ z.2).1 ⟨i, g, o⟩
      exact (y s m z a.symm).symm.trans ((b1 t).2 V w s m q)
    exact ⟨l, i1, eu _ _ _ u fun s m => (y s m ⟨_, hA _ s m⟩ rfl).trans (congrArg toAdd (i2 _ _ rfl).symm), fun b => eu _ _ _ (fun _ _ => rfl) fun s m => (congrArg toAdd (i3 b.1 (by rw [A0]; exact b.2.2) _ (A1 b ▸ hA _ s m))).symm⟩
  choose S K' s1 s2 s3 using fun (z : Σ b, Fin (r b)) => (ve p _ p2 (W z.1)).1 η _ _ hη (f₀ z.1 z.2).1
  obtain ⟨L, l1, l2⟩ := exists_sk_le_of_finite (K := fun o : Option (Σ b, Fin (r b)) => o.elim K₀ K') fun o => o.rec b3 s2
  choose θ θ1 θ2 using fun b => show ∃ t, Transcendental (Qb p) t ∧ (W b).J ≤ (F b).PointwiseFixingSubgroup {t} from let ⟨_, _, e, t, m, a⟩ := (W b).lv; ⟨t, a, e.le.trans (Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 (.inl m)))⟩
  obtain ⟨N₀, n1, n2, n3⟩ := hh O _ F W h A (fun b => {θ b} ∪ b.rec S₀ fun b => ⋃ i, S ⟨some b, i⟩) fun b => ⟨cu b, (Set.finite_singleton _).union (b.rec b2 fun b => Set.finite_iUnion fun i => s1 ⟨some b, i⟩)⟩
  choose s w0 g w1 q w2 w3 w4 w5 using fun σ : (N₀ ⊓ L :) => n3 σ σ.2.1
  choose x hx using fun σ (z : Σ b : ↥(T ∩ OtherVertexGroups G O.toSubgroup D), Fin (r (some b))) => s3 ⟨some z.1, z.2⟩ (g σ _) (Fx_le_Fx_of_subset (X := F (some z.1)) (fun _ m => .inr (Set.mem_iUnion.2 ⟨z.2, m⟩)) (w1 σ (some z.1))) (w4 σ _) ((w3 σ _).symm ▸ l2 (some _) σ.2.2)
  obtain ⟨n, nn⟩ := nb p Y k G k0 gd rg O l₀ n₀
  obtain ⟨a, ⟨d₁, x₁, f₁, y₁⟩, sa⟩ := ((nv _ _ (g · none) _ (fun σ z => x σ z + (l₀ ⟨_, w2 σ none⟩).toAdd - (l₀ ⟨_, w2 σ (some z.1)⟩).toAdd) (fun σ z t => (μ t ⟨_, w2 σ none⟩).toAdd - (μ t ⟨_, w2 σ (some z.1)⟩).toAdd) (l1.2 _ n1 n2)
    (fun σ m => ⟨⟨σ, m⟩, w3 _ _⟩) fun σ => ⟨w4 σ _, Fx_le_Fx_of_subset Set.subset_union_right (w1 σ none), (w3 σ _).symm ▸ l2 none σ.2.2⟩).and_eventually (eventually_all.2 fun t => ((continuous_apply t).tendsto 0).eventually
      (mem_of_superset (Metric.closedBall_mem_nhds 0 (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-(n + 1 : ℕ) : ℤ))) fun y o => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow ..).1 (mem_closedBall_zero_iff.1 o))))).exists
  obtain ⟨l₁, c₁, u₁⟩ : ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l ∧ ∀ y, (l y).toAdd = (l₀ y).toAdd + ∑ t, a t * (μ t y).toAdd := ⟨.mk' (fun y => ofAdd ((l₀ y).toAdd + ∑ t, a t * (μ t y).toAdd)) fun y z => by
    simp only [map_mul, toAdd_mul, mul_add, Finset.sum_add_distrib, ← ofAdd_add, add_add_add_comm], (continuous_toAdd.comp n₀.1).add (continuous_finsetSum _ fun t _ => continuous_const.mul (continuous_toAdd.comp (m1 t))), fun _ => rfl⟩
  have e3 : ∀ b, e l₀ b + ∑ t, a t • e (μ t) b = e l₁ b := fun b => eu _ _ _ (fun s m => by simp [e2 _ b s m]) fun s m => by simp [u₁, e1 _ b s m ⟨_, AO b (hA b s m)⟩ rfl]
  simp only [m2, e3] at f₁ y₁
  have e4 : ∀ b, e l₀ (some b) = e l₁ (some b) := fun b => by simp [← e3, ← m3]
  obtain ⟨d, z, f, y, σ, ne⟩ : ∃ (d : ∀ b, Fin (r b) → _) (z : ∀ b, Fin (r b) → _ → ℤ_[p]), (∀ b, CurvesOverTowers.IsZeroFamilyOffCusps (W b) (e l₁ b) (d b)) ∧ (∀ b i σ, CurvesOverTowers.HasValuesAtZero (W b) η (e l₁ b) 0 (d b i) (g σ b) (z b i σ) 0) ∧ ∃ σ : Option (Fin (r none) × Σ b, Fin (r (some b))) → _, ∀ u,
      z none u.1 (σ (some u)) - (l₁ ⟨_, w2 (σ (some u)) none⟩).toAdd - (z _ u.2.2 (σ (some u)) - (l₁ ⟨_, w2 (σ (some u)) (some u.2.1)⟩).toAdd) ≠ 0 := by
    choose τ t using fun i => (y₁ i).2
    exact ⟨fun b => b.rec d₁ fun b => d₀ _, fun b => b.rec x₁ fun b i σ => x σ ⟨b, i⟩, fun b => b.rec f₁ fun b => e4 b ▸ f₀ _, fun b => b.rec (fun i => (y₁ i).1) fun b i σ => e4 b ▸ hx σ ⟨b, i⟩, (·.elim 1 fun u => τ u.1 u.2), fun u o => t u.1 u.2 (by
      simp only [u₁, mul_sub, Finset.sum_sub_distrib, Option.elim] at o ⊢; linear_combination o)⟩
  obtain ⟨κ, hκ⟩ := (eventually_all.2 fun u => eventually_not_pow_dvd_of_ne_zero₂ (ne u)).exists
  choose ν hν using fun b => ov p _ p2 (W b) η _ _ (d b) _ (fun u => g (σ u) b) (fun i u => z b i (σ u)) κ hη (f b) fun u => ⟨w4 _ b, fun i => y b i _⟩
  obtain ⟨M, hM⟩ := ((eventually_all.2 fun b => eventually_ge_atTop (ν b)).and ((eventually_ge_atTop κ).and (eventually_ge_atTop (n + 1)))).exists
  refine ⟨l₁, M, c₁, fun l c₂ u₂ => ?_⟩
  have u₃ : ∀ y, (p : ℤ_[p]) ^ (n + 1) ∣ (l y).toAdd - (l₀ y).toAdd := fun y => by
    convert dvd_add ((pow_dvd_pow _ hM.2.2).trans (u₂ y)) (Finset.dvd_sum fun t (_ : t ∈ Finset.univ) => Dvd.dvd.mul_right (sa t) (μ t y).toAdd) using 1
    rw [u₁]; ring
  refine ⟨(nn l c₂ fun y => (pow_dvd_pow _ n.le_succ).trans (u₃ y)).2, fun B B0 => ?_⟩
  have sj : ∀ b, (e l b).Surjective := fun b => (s₀ b 1).elim fun u o => (ve p _ p2 _).2 _ u (ez l b c₂) (by_contra fun i => PadicInt.prime_p.not_dvd_one (by
    simpa [o] using dvd_sub ((PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 i)) ((dvd_pow_self _ n.succ_ne_zero).trans (ed l l₀ b _ u₃ u))))
  choose d' f' z' y' x' using fun b => hν b _ (ez l b c₂) (ed l l₁ b _ fun y => (pow_dvd_pow _ (hM.1 b)).trans (u₂ y))
  have tr : ∀ σ, V.Tr α P W h (s σ) (g σ) fun b => (⟨_, w2 σ b⟩ : O.toSubgroup) := fun σ => ⟨(exists_mem_to_iff_tq α).1 (w0 σ), fun b => ⟨w4 σ b, w5 σ b⟩⟩
  have iw : ∀ {b g}, AutomorphismAuxCondition (W b) g → CurvesOverTowers.IsInertiaFixingClasses (W b) (e l b) (l := 2) 0 g := fun o => ⟨o.1, o.2.1, o.2.2.1, o.2.2.2 _ (ez l _ c₂), map_zero _⟩
  obtain ⟨_, ⟨s, g, q, x, ⟨tr, fx⟩, y, rfl⟩, ne⟩ := exists_mem_forall_ne_zero_of_add_closed (S := {w | ∃ s g, ∃ (q : _ → O.toSubgroup) (x : ∀ b, Fin (r b) → ℤ_[p]), (V.Tr α P W h s g q ∧ ∀ b, g b ∈ (F b).PointwiseFixingSubgroup {θ b}) ∧ (∀ b i, CurvesOverTowers.HasValuesAtZero (W b) η (e l b) 0 (d' b i) (g b) (x b i) 0) ∧
      w = fun u : Fin (r none) × Σ b, Fin (r (some b)) => x none u.1 - (l (q none)).toAdd - (x _ u.2.2 - (l (q (some u.2.1))).toAdd)}) ⟨_, _, _, _, _, ⟨tr (σ none), fun b => Fx_le_Fx_of_subset Set.subset_union_left (w1 _ b)⟩, fun b i => y' b i none, rfl⟩ (by
      rintro _ ⟨s, g, q, x, ⟨t, j⟩, y, rfl⟩ _ ⟨s', g', q', x', ⟨t', j'⟩, y', rfl⟩
      obtain ⟨u, a, b⟩ := exists_transport_mul_padic_hom_add pm c₂ t t'
      exact ⟨_, _, u, x + x', ⟨a, fun b => mul_mem (j b) (j' b)⟩, fun b i => by simpa using ((vh p _ p2 (W b) 2 η _ 0 _ p2.symm hη ((f' b i).1.1 η hη)).2 _ _ _ _ _ _ (iw (t.2 b).1) (iw (t'.2 b).1) (y b i) (y' b i)).1, funext fun u => by simp [b]; ring⟩)
    fun u => ⟨_, ⟨_, _, _, _, ⟨tr (σ (some u)), fun b => Fx_le_Fx_of_subset Set.subset_union_left (w1 _ b)⟩, fun b i => y' b i (some u), rfl⟩, fun o => hκ u (by
      have i := fun y => (pow_dvd_pow _ hM.2.1).trans (u₂ y)
      convert dvd_sub (dvd_sub (x' _ u.2.2 (some u)) (i ⟨_, w2 (σ (some u)) (some u.2.1)⟩)) (dvd_sub (x' _ u.1 (some u)) (i ⟨_, w2 (σ (some u)) none⟩)) using 1
      linear_combination o)⟩
  choose ξ ξ0 hξ using fun b => tw p _ p2 (W b) η _ _ (d' b) (g b) (x b) hη (f' b) (tr.2 b).1 (y b)
  have := Fintype.ofFinite (Option ↥(T ∩ OtherVertexGroups G O.toSubgroup D))
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.prod_ne_zero_iff.2 fun b (_ : b ∈ Finset.univ) => ξ0 b)
  obtain ⟨q', tr', u'⟩ := exists_transport_pow_padic_hom_mul pm c₂ tr i
  filter_upwards [eventually_all.2 fun b => hξ b (i + 1) (hi ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ b) :), eventually_all.2 fun u => eventually_not_pow_dvd_of_ne_zero₂ (mul_ne_zero (Nat.cast_ne_zero.2 B0) (mul_ne_zero (Nat.cast_ne_zero.2 i.succ_ne_zero) (ne u)))] with m H nd
  have key : ∀ b (w : O.toSubgroup) S, (∀ j, (i + 1 : ℕ) * (x b j - (l (q b)).toAdd) ∈ S) → AllTailsMovedAsDeckMaps α P (W b) (MulAut.conj w.1 ∘ h b) l m (s ^ (i + 1)) S := fun b w S o => by
    let ρ := (ZMod.ringEquivCongr (pow_succ p m)).toRingHom.comp (PadicInt.toZModPow (m + 1))
    have r1 : ∀ (u : ℤ_[p]) (a : ℤ), ρ u = a ↔ (p : ℤ_[p]) ^ (m + 1) ∣ u - a := fun u a => by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, ← map_intCast ρ, ← sub_eq_zero, ← map_sub]; exact map_eq_zero_iff _ (RingEquiv.injective _)
    have r2 : ∀ s ∈ (W b).J, ∀ y : O.toSubgroup, y = (MulAut.conj w.1 ∘ h b) s → e l b s = (l y).toAdd := fun s m y o => by
      rw [e1 l b s m (w⁻¹ * y * w) (by simp [o, mul_assoc])]; simp
    have r3 : ∀ y, ∃ u ∈ (W b).J, e l b u = y := fun y => (sj b y).elim fun u o => (em _).elim (fun m => ⟨u, m, o⟩) fun m => ⟨1, one_mem _, by simpa [← o, e2 l b u m] using (ez l b c₂).1 1 (one_mem _) 1 (one_mem _)⟩
    obtain ⟨v, t⟩ := H b (ρ ∘ e l b) fun s _ => r1 _
    obtain ⟨m', t'⟩ := tr'.1 w
    refine ⟨_, _, _, w * q' b * (⟨_, m'⟩ : O.toSubgroup)⁻¹, ρ ∘ e l b, v, ev b, ⟨(tr'.2 b).2.1, (tr'.2 b).2.2.1, fun s m => by rw [Function.comp, (tr'.2 b).2.2.2 s m]; simp [-map_pow, mul_assoc]⟩, (tr'.2 b).1.2.1, (r3 1).imp fun u a => ⟨a.1, (congrArg ρ a.2).trans (map_one ρ)⟩, ⟨_, θ1 b, θ2 b, mem_Fx_iff_forall_apply_eq.1 (pow_mem (fx b) (i + 1)) _ rfl⟩,
      fun s m y a o => r2 s m y o ▸ r1 _ a, fun j => ⟨(t j).1, fun j' s m V a c => (f' b j).2 j' s m V ((t j).2.1 a) ((t j').2.1 c), (r3 _).imp fun u a => ⟨a.1, (t j).2.2 u a.1 a.2, fun y c => ?_⟩⟩⟩
    convert o j using 1
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, t' l c₂, u', ← r2 u a.1 y c, a.2]; ring
  refine ⟨_, Set.range fun j => (i + 1 : ℕ) * (x none j - (l (q none)).toAdd), Set.range fun u : Σ b, Fin (r (some b)) => (i + 1 : ℕ) * (x _ u.2 - (l (q (some u.1))).toAdd), (exists_mem_to_iff_tq α).2 tr'.1, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩ _ ⟨u, rfl⟩ o
    exact nd (j, u) ((pow_dvd_pow _ m.le_succ).trans (by rwa [mul_sub]))
  rintro C _ (⟨rfl, rfl⟩ | ⟨o, rfl⟩)
  · exact ⟨_, _, _, by rw [← A0]; exact cu none, by simpa [Function.comp_def] using key none 1 _ fun j => Set.mem_range_self j⟩
  obtain ⟨C', a, w, b, rfl⟩ := t3 C o.1
  have : C' ∈ T ∩ OtherVertexGroups G O.toSubgroup D := ⟨a, t1 a, fun u c t => o.2 _ (mul_mem b c) (by rw [t, Subgroup.map_map]; congr 1; ext; simp [mul_assoc])⟩
  exact ⟨_, _, _, (cl _ _ _ _ (A1 ⟨_, this⟩ ▸ cu (some ⟨_, this⟩))).2.1 w, key _ ⟨w, b⟩ _ fun j => ⟨⟨_, j⟩, rfl⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve

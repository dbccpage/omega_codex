import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SenTheoryCharts (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
theorem exists_local_graph_with_action : AA fun p _ Q _ _ _ _ _ _ _ κ r => ∀ g n (a b : Fin g → Q) (y : Fin (n + 1) → Q), IsHyperbolicProPPresentation p a b y → SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (κ ·) r Set.univ → MarksRaisedToCyclotomicPower p κ r y → (∀ e, Continuous (κ e)) →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q k (n + 1)), G.Good p y g ∧ G.Rig ∧ (∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) ∧ ∀ v, ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧
      SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (VertexEdgeMarkGroups G v) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ _ j κ r p2 h1 h2 h3 h4 h5 h6 h7 g n a b y pp wg mp kc
  obtain ⟨k, G, gd, ed, vx⟩ := localMarkedGraph_holds p Q E j κ r p2 h1 h2 h3 h4 h5 h6 h7 g _ a b y pp wg mp fun o => by omega
  have kp : ∀ e c, ∃ q, Cyc (κ e (y c)) = Cyc (q * y c * q⁻¹) := fun e c => by
    obtain ⟨t, w, a, b⟩ := mp e c
    exact ⟨t, (congrArg Cyc b).trans (MarkedGraphOfGroups.cyc_eq_of_padicPower_unit (MarkedGraphOfGroups.padicPower_conj t a))⟩
  have pe : ∀ e i, ∃ l, ConjCyc (G.c l) (κ e (G.c i)) := fun e i => by
    obtain ⟨m, c⟩ := gd.2.1.1 i
    obtain ⟨V, f⟩ := (ed _ m c).2 ⟨i, conjCyc_refl _⟩
    refine (ed _ (maxCyc_map_mulEquiv (κ e) (kc e) (by simpa using kc e⁻¹) m) fun ⟨l, t, o⟩ => ?_).1 ⟨V.comap (MulAut.conj e⁻¹).toMonoidHom (continuous_mulAut_conj₅ _), fun s hs _ => ?_⟩
    · obtain ⟨q, hq⟩ := kp e⁻¹ l
      have := cyc_le_cyc_of_mem₄ (map_mem_cyc_map₄ (MulAut.conj (κ e⁻¹ t)) (continuous_mulAut_conj₅ _) (hq.le (self_mem_cyc₇ _))) (by simpa using map_mem_cyc_map₄ (κ e⁻¹) (kc _) o : G.c i ∈ _)
      exact c ⟨l, κ e⁻¹ t * q, by simpa [mul_assoc] using this⟩
    · obtain ⟨q, hq⟩ := f _ hs trivial
      exact ⟨κ e q, by simpa using map_mem_cyc_map₄ (κ e) (kc e) hq⟩
  obtain ⟨rg, na⟩ := graphOfGroups_holds p Q g _ k a b y G p2 pp gd
  exact ⟨k, G, gd, rg, fun e => na (κ e) (kc e) (kp e) fun i => ⟨pe e i, map_inv κ e ▸ pe e⁻¹ i⟩, vx⟩
section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K Ω P E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  (X : CuspidalExtension.Mx (cy p K Ω) 0 (n + 3) P E)
theorem exists_local_curve_action_at_vertex (p2 : p ≠ 2) (w : LayersHodgeTateAtPlace p X.j.toMonoidHom X.π.toMonoidHom) : ∃ (ι : Ω →+* PadicAlgCl p) (A : Subgroup (E × padicAbsGaloisGroup p)) (κ : A →* MulAut P) (k : ℕ) (G : CuspidalGraphOfGroups P k (n + 3)),
    IsClosed (A : Set (E × padicAbsGaloisGroup p)) ∧ ↑A ⊆ PairsOverPlace X.π.toMonoidHom ι ∧ IsOpen (Prod.snd '' (A : Set (E × padicAbsGaloisGroup p))) ∧ (∀ q, (X.j q, 1) ∈ A) ∧ (∀ z q, X.j (κ z q) = z.1.1 * X.j q * z.1.1⁻¹) ∧
    G.Good p (fun i => X.S.c i (ofAdd 1)) 0 ∧ G.Rig ∧ (∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) ∧ ∀ v, ∃ k₀ : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k₀ ∧
      SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (VertexEdgeMarkGroups G v) fun (σ : Qb p ≃ₐ[k₀] Qb p) c => ∃ e : A, ⇑σ = e.1.2 ∧ ∀ d, (c d).1 = κ e d := by
  obtain ⟨ι, κ₀, h₀, wg⟩ := w
  obtain ⟨A, κ', cl, sb, op, jA, hκ, kc', mp⟩ := exists_cusp_class_preserving_pairs_over_place X p2 ι
  have e₀ : (fun z : E × padicAbsGaloisGroup p => κ₀ z.1) = fun z => ⇑(κ' z) := funext fun z => funext fun q => X.inj ((h₀ _ _).trans (hκ _ _).symm)
  rw [e₀] at wg
  have : CompactSpace A := isCompact_iff_compactSpace.1 cl.isCompact
  have pp : IsHyperbolicProPPresentation p X.S.a X.S.b fun i => X.S.c i (ofAdd 1) := ⟨fun U o _ => X.S.pro ⟨U, o⟩, .inr ⟨by omega, by omega, X.S.one, X.S.univ⟩⟩
  let j := (X.j.toMonoidHom.prod 1).codRestrict A jA
  let r := (MonoidHom.snd E (padicAbsGaloisGroup p)).comp A.subtype
  have ji : Injective j := fun _ _ e => X.inj (congrArg (·.1.1) e)
  have jκ : ∀ e q, j (κ'.comp A.subtype e q) = e * j q * e⁻¹ := fun e q => Subtype.ext (Prod.ext (hκ e q) (by simp [j]))
  have ro : IsOpen (r.range : Set (padicAbsGaloisGroup p)) := by rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.coe_map]; exact op
  have inn : ∀ e, r e = 1 → ∃ q, κ'.comp A.subtype e = MulAut.conj q := fun e o => (exists_eq_mk_one_of_mem_pairsOverPlace X (sb e.2) o).imp fun q hq =>
    MulEquiv.ext fun y => X.inj ((hκ e.1 y).trans (by rw [hq, MulAut.conj_apply, map_mul, map_mul, map_inv]))
  have wA : SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (κ'.comp A.subtype ·) r Set.univ := weights_comp_hom (κ := κ') (r := Prod.snd) (S := PairsOverPlace X.π.toMonoidHom ι) (S' := Set.univ) A.subtype continuous_subtype_val (fun e _ => sb e.2) wg
  obtain ⟨k, G, h⟩ := exists_local_graph_with_action p P A j (κ'.comp A.subtype) r p2 ((X.j.continuous.prodMk continuous_const).subtype_mk _) ji (continuous_snd.comp continuous_subtype_val) ro
    (MonoidHom.ext fun _ => rfl) jκ inn 0 (n + 2) X.S.a X.S.b _ pp wA mp fun e => kc' e
  exact ⟨ι, A, κ'.comp A.subtype, k, G, cl, sb, op, jA, fun z => hκ z, h⟩
end
section
variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {P : Type} [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p 0 (n + 3) P) (G : CuspidalGraphOfGroups P k (n + 3)) (gd : G.Good p (fun i => S.c i (ofAdd 1)) 0)
include gd
theorem cuspGroups_eq_image_of_single_vertex (k0 : k = 0) (r0 : G.r = 0) (t : G.D 0 = ⊤) : CuspGroups₄ S = (Subtype.val '' ·) '' VertexEdgeMarkGroups G 0 := by
  have su : Surjective (Subtype.val : G.D 0 → P) := fun q => ⟨⟨q, t.ge trivial⟩, rfl⟩
  rw [VertexEdgeMarkGroups, Set.image_insert_eq, Set.image_singleton]
  refine congrArg (insert _) (Set.ext fun H => ⟨?_, ?_⟩)
  · rintro ⟨i, q, rfl⟩
    obtain ⟨c, hc⟩ := isConj_iff.1 (gd.2.2.2.2.2.2 i)
    refine ⟨_, ⟨.inr i, Fin.ext (by have := (G.vx (.inr i)).2; simp; omega), q * c, t.ge trivial, rfl⟩, ?_⟩
    rw [range_conj_eq_cyc_conj, show S.c i (ofAdd 1) = _ from hc.symm]
    simp only [Set.image_preimage_eq _ su, mul_inv_rev, mul_assoc]
  · rintro ⟨_, ⟨⟨e, _⟩ | i, -, d, -, rfl⟩, rfl⟩
    · exact (e.cast k0).elim0
    obtain ⟨c, hc⟩ := isConj_iff.1 (gd.2.2.2.2.2.2 i).symm
    refine ⟨i, d * c, ?_⟩
    rw [range_conj_eq_cyc_conj]
    simp only [Set.image_preimage_eq _ su, ← hc, mul_inv_rev, mul_assoc]
theorem exists_leafData_at_vertex (v) [Pf (G.D v)] (g0 : G.gv v = 0) {b i i'} (hb : ∀ b', G.vx (.inl b') = v ↔ b' = b) (ne : i ≠ i') (hi : G.vx (.inr i) ≠ v) (hi' : G.vx (.inr i') ≠ v) :
    ∃ (l : ℕ) (Y : LeafData₃ S (l + 2) (G.D v)), Y.LeafInLayer ⊤ ∧ ⇑Y.i = Subtype.val ∧ CuspGroups₄ Y.T = VertexEdgeMarkGroups G v := by
  obtain ⟨-, ms, cy⟩ := gd.1.1 v
  obtain ⟨l, hm⟩ : ∃ l, l + 2 + 1 = G.nv v := ⟨G.nv v - 3, by have := ms.2.1; omega⟩
  obtain ⟨T, hT⟩ := exists_genus_zero_surfaceGroup_of_markSys ms (proP_subgroup₂ (fun U o _ => S.pro ⟨U, o⟩) _) g0 hm
  obtain ⟨⟨u, hu⟩, lg⟩ := gd.2.2.2.2.2
  let ε := (finCongr hm).trans (G.ev v)
  obtain ⟨z, hz⟩ := ε.surjective ⟨.inl b, (hb b).2 rfl⟩
  have : ∀ j : Fin (l + 2), ∃ s q, (ε (z.succAbove j)).1 = .inr s ∧ q * S.c s (ofAdd 1) * q⁻¹ = (T.c (z.succAbove j) (ofAdd ((u v)⁻¹ : ℤ_[p]ˣ).1)).1 := fun j => by
    obtain ⟨d, -, pw⟩ := hu v ((z.succAbove j).cast hm)
    have a := MarkedGraphOfGroups.padicPower_conj d (MarkedGraphOfGroups.padicPower_symm pw)
    rw [show ∀ x : P, d * (d⁻¹ * x * d) * d⁻¹ = x from fun x => by group] at a
    replace a := MarkedGraphOfGroups.padicPower_unique a ⟨(G.D v).subtype.comp (T.c _).toMonoidHom, continuous_subtype_val.comp (T.c _).continuous, congrArg Subtype.val (hT _), rfl⟩
    rcases h : (ε (z.succAbove j)).1 with b' | s
    · refine (Fin.succAbove_ne z j (ε.injective (Subtype.ext ?_))).elim
      rw [hz, h, (hb b').1 (h ▸ (ε (z.succAbove j)).2)]
    obtain ⟨c, hc⟩ := isConj_iff.1 (lg s).symm
    refine ⟨s, d * c, rfl, Eq.trans ?_ a⟩
    rw [show (G.ev v ((z.succAbove j).cast hm)).1 = .inr s from h, ← hc]
    group
  choose s q hs hq using this
  have cl : ∀ j, AbsoluteGenusZero.SameCuspClass ⊤ (q j • AbsoluteGenusZero.standardCusp S (s j)) (AbsoluteGenusZero.standardCusp S (s j)) := fun j => ⟨q j, trivial, rfl⟩
  have off : ∀ i, G.vx (.inr i) ≠ v → ∀ j, ¬ AbsoluteGenusZero.SameCuspClass ⊤ (AbsoluteGenusZero.standardCusp S i) (q j • AbsoluteGenusZero.standardCusp S (s j)) := fun i h j c =>
    h (AbsoluteGenusZero.l0_sep S _ _ (c.trans (cl j)) ▸ hs j ▸ (ε (z.succAbove j)).2)
  refine ⟨l, ⟨T, ⟨(G.D v).subtype, continuous_subtype_val⟩, Subtype.val_injective, z, fun j => q j • AbsoluteGenusZero.standardCusp S (s j), (u v)⁻¹⟩, ⟨.top, fun _ => trivial, fun j => ?_, fun j j' c => ?_,
    _, _, fun c => ne (AbsoluteGenusZero.l0_sep S _ _ c), off i hi, off i' hi'⟩, rfl, ?_⟩
  · rw [AbsoluteGenusZero.gn, Subgroup.relIndex_top_left, pow_one]
    exact hq j
  · refine Fin.succAbove_right_injective (p := z) (ε.injective (Subtype.ext ?_))
    rw [hs, hs, AbsoluteGenusZero.l0_sep S _ _ (((cl j).symm.trans c).trans (cl j'))]
  have key : ∀ j, ∃ d : G.D v, ∀ y : G.D v, (Set.range fun t => y * T.c j t * y⁻¹) = Subtype.val ⁻¹' Cyc ((y * d).1 * G.y (ε j).1 * (y * d).1⁻¹) := fun j => by
    obtain ⟨d, m, e⟩ := cy (j.cast hm)
    refine ⟨⟨d, m⟩, fun y => ?_⟩
    rw [range_conj_eq_cyc_conj, cyc_subtype_eq_preimage, hT]
    refine congrArg (fun H : Subgroup P => (Subtype.val : G.D v → P) ⁻¹' H) ((cyc_map_eq_of_cyc_eq (MulAut.conj y.1) (continuous_mulAut_conj₅ _) e).trans (congrArg Cyc ?_))
    show y.1 * (d * G.y (ε j).1 * d⁻¹) * y.1⁻¹ = y.1 * d * _ * (y.1 * d)⁻¹
    group
  refine congrArg (insert _) (Set.ext fun H => ⟨?_, ?_⟩)
  · rintro ⟨j, y, rfl⟩
    obtain ⟨d, h⟩ := key j
    exact ⟨_, (ε j).2, _, (y * d).2, h y⟩
  · rintro ⟨f, hf, y, m, rfl⟩
    obtain ⟨j, hj⟩ := ε.surjective ⟨f, hf⟩
    obtain ⟨d, h⟩ := key j
    refine ⟨j, ⟨y, m⟩ * d⁻¹, Eq.trans ?_ (h _).symm⟩
    rw [inv_mul_cancel_right, hj]
end
theorem lf_of (lg : ProPGrothendieck.MotivicMarkedExtensions.GenusZeroGraphDichotomy) : ProPGrothendieck.MotivicMarkedExtensions.LF := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 w
  obtain ⟨ι, A, κ, k, G, cl, sb, op, jA, hκ, gd, rg, nat, vx⟩ := exists_local_curve_action_at_vertex X p2 w
  obtain ⟨g0, ⟨k0, r0, t⟩ | ⟨v, b, i, i', hb, ne, hi, hi'⟩⟩ := lg p P k _ _ G gd
  · obtain ⟨k₀, fd, F, _, _, _, M, C, θ, h, ⟨m1, m2, m3, m4, m5, m6⟩, H⟩ := vx 0
    refine ⟨ι, .inl ⟨A, κ, cl, sb, op, fun z => ⟨fun o => exists_eq_mk_one_of_mem_pairsOverPlace X (sb o.1) o.2, by rintro ⟨q, rfl⟩; exact ⟨jA q, rfl⟩⟩, hκ, k₀, fd, F, _, _, ‹_›, M, C, θ, (G.D 0).subtype.comp h,
      ⟨m1, continuous_subtype_val.comp m2, fun q => (m3 ⟨q, t.ge trivial⟩).imp fun _ e => congrArg Subtype.val e, Eq.trans (Subgroup.ext fun s => ?_) m4, m5, ?_⟩, ?_⟩⟩
    · simp
    · rw [cuspGroups_eq_image_of_single_vertex X.S G gd k0 r0 t, m6]
      exact Set.ext fun _ => ⟨by rintro ⟨_, ⟨V, a, rfl⟩, rfl⟩; exact ⟨V, a, Set.image_image _ _ _⟩, by rintro ⟨V, a, rfl⟩; exact ⟨_, ⟨V, a, rfl⟩, Set.image_image _ _ _⟩⟩
    · rintro s σ _ a ⟨e, -, b, rfl⟩
      obtain ⟨q, hq⟩ := H s σ (fun d => ⟨κ e d, t.ge trivial⟩) a ⟨e, b, fun _ => rfl⟩
      exact ⟨q, fun u v o => congrArg Subtype.val (hq u v o)⟩
  have hD := (gd.1.1 v).1
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 hD.isCompact
  have : Pf (G.D v) := {}
  obtain ⟨l, Y, a, e, f⟩ := exists_leafData_at_vertex X.S G gd v (g0 v) hb ne hi hi'
  obtain ⟨k₀, fd, cm⟩ := vx v
  refine ⟨ι, .inr ⟨l, G.D v, _, _, this, Y, a, ?_⟩⟩
  rw [e, f]
  exact lc_vertex_group_of_cm X G cl sb op jA hκ rg nat v hD k₀ fd cm
end ProPGrothendieck.MotivicMarkedExtensions

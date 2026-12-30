import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Steps.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SenTheoryCharts (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
theorem exists_local_graph_of_preserved_class : AA fun p _ Q _ _ _ _ _ _ _ κ r => ∀ g (a b : Fin g → Q), IsHyperbolicProPPresentation p a b (NodalSurfaceGroup.nl Q) → SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (κ ·) r Set.univ → (∀ e, Continuous (κ e)) →
    (∀ e, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp a) (tp b) (κ e) (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) → (∃ z, MaxCyc z ∧ HasFiniteOrbitUnder κ Set.univ z) →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q k 0), 0 < k ∧ G.Good p (NodalSurfaceGroup.nl Q) g ∧ G.Rig ∧ (∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) ∧
      ∀ v, ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (VertexEdgeMarkGroups G v) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ _ j κ r p2 h1 h2 h3 h4 h5 h6 h7 g a b pp wg kc hh nd
  obtain ⟨k, G, gd, ed, vx⟩ := localMarkedGraph_holds p Q E j κ r p2 h1 h2 h3 h4 h5 h6 h7 g 0 a b (NodalSurfaceGroup.nl Q) pp wg (fun _ c => c.elim0) fun _ => ⟨hh, nd⟩
  have nc : ∀ z : Q, z ∉ CuspedSurfaceGroupWeights.Cusp (NodalSurfaceGroup.nl Q) := fun _ ⟨c, _⟩ => c.elim0
  have pe : ∀ e i, ∃ l, ConjCyc (G.c l) (κ e (G.c i)) := fun e i => by
    obtain ⟨m, c⟩ := gd.2.1.1 i
    obtain ⟨V, f⟩ := (ed _ m c).2 ⟨i, conjCyc_refl _⟩
    refine (ed _ (maxCyc_map_mulEquiv (κ e) (kc e) (by simpa using kc e⁻¹) m) (nc _)).1 ⟨V.comap (MulAut.conj e⁻¹).toMonoidHom (continuous_mulAut_conj₅ _), fun s hs _ => ?_⟩
    obtain ⟨q, hq⟩ := f _ hs trivial
    exact ⟨κ e q, by simpa using map_mem_cyc_map₄ (κ e) (kc e) hq⟩
  obtain ⟨rg, na⟩ := graphOfGroups_holds p Q g 0 k a b (NodalSurfaceGroup.nl Q) G p2 pp gd
  obtain ⟨z, m, f⟩ := nd
  obtain ⟨i, -⟩ := (ed z m (nc z)).1 f
  exact ⟨k, G, i.pos, gd, rg, fun e => na (κ e) (kc e) (fun c => c.elim0) fun i => ⟨pe e i, map_inv κ e ▸ pe e⁻¹ i⟩, vx⟩
theorem gc_holds : GraphOfClosedGroup := by
  intro p _ Y K Ω E _ _ _ _ _ _ _ _ X ι ea eb wi y y1 ke
  have : Pf Y.Q := {}
  obtain ⟨α, hα'⟩ := exists_mulAut_hom_of_conj_stable X.j.toMonoidHom X.inj (MonoidHom.id E) fun z d => (X.ex _).1 (show X.π (z * X.j d * z⁻¹) = 1 by
    rw [map_mul, map_mul, (X.ex _).2 ⟨d, rfl⟩, mul_one, map_inv, mul_inv_cancel])
  have hα : ∀ e q, X.j (α e q) = e * X.j q * e⁻¹ := hα'
  have c : Continuous fun z : E × Y.Q => α z.1 z.2 := (X.j.continuous.isClosedEmbedding X.inj).isInducing.continuous_iff.2
    (((continuous_fst.mul (X.j.continuous.comp continuous_snd)).mul continuous_fst.inv).congr fun z => (hα _ _).symm)
  have kc : ∀ e, Continuous (α e) := fun e => c.comp (Continuous.prodMk_right e)
  have hm : ∀ e, SO.HasMultiplier₂ (α e) (cy p K Ω (X.π e)) := fun e => ⟨kc e, fun l m a b => by
    rw [← ea, ← eb]; exact (X.mark e _ (hα e)).2 ⟨l, a⟩ ⟨m, b⟩ (·.elim0) (·.elim0)⟩
  have h2 : ∀ e, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (α e) (cy p K Ω (X.π e) : ℤ_[p]ˣ) := fun e => by
    obtain ⟨u, hu⟩ := SO.H.exists_actsOnSecondHomologyBy (kc e)
    exact SO.N.multiplier_unique₂ (hm e) hu ▸ hu
  obtain ⟨κ₁, h₁, wg⟩ := wi
  have : CharZero Ω := ι.charZero
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  obtain ⟨A, cl, sb, -, op, jA, -⟩ := G.c1_A hα ι (Eventually.of_forall fun _ i => i.elim0)
  let κ' : E × padicAbsGaloisGroup p →* MulAut Y.Q := α.comp (MonoidHom.fst _ _)
  have e₀ : (fun z : E × padicAbsGaloisGroup p => κ₁ z.1) = fun z => ⇑(κ' z) := funext fun z => funext fun q => X.inj ((h₁ _ _).trans (hα _ _).symm)
  rw [e₀] at wg
  have : CompactSpace A := isCompact_iff_compactSpace.1 cl.isCompact
  let j := (X.j.toMonoidHom.prod 1).codRestrict A jA
  let r := (MonoidHom.snd E (padicAbsGaloisGroup p)).comp A.subtype
  have ji : Injective j := fun _ _ e => X.inj (congrArg (·.1.1) e)
  have hκ' : ∀ (z : A) q, X.j (κ'.comp A.subtype z q) = z.1.1 * X.j q * z.1.1⁻¹ := fun z q => hα z.1.1 q
  have jκ : ∀ e q, j (κ'.comp A.subtype e q) = e * j q * e⁻¹ := fun e q => Subtype.ext (Prod.ext (hκ' e q) (by simp [j]))
  have ro : IsOpen (r.range : Set (padicAbsGaloisGroup p)) := by rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.coe_map]; exact op
  have inn : ∀ e, r e = 1 → ∃ q, κ'.comp A.subtype e = MulAut.conj q := fun e o => (G.c1_ker X (sb e.2) o).imp fun q hq =>
    MulEquiv.ext fun y => X.inj ((hκ' e y).trans (by rw [hq, MulAut.conj_apply, map_mul, map_mul, map_inv]))
  have wA : SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (κ'.comp A.subtype ·) r Set.univ := weights_comp_hom (κ := κ') (r := Prod.snd) (S := PairsOverPlace X.π.toMonoidHom ι) (S' := Set.univ) A.subtype continuous_subtype_val (fun e _ => sb e.2) wg
  have hA : ∀ e : A, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (κ'.comp A.subtype e) (padicCyclotomicChar (r e) : ℤ_[p]ˣ) := fun e => by
    have ch : cy p K Ω (X.π e.1.1) = padicCyclotomicChar e.1.2 := (CurvesBelowTowersStatements.chi_eq p ι (MulSemiringAction.toRingAut _ Ω (X.π e.1.1)) e.1.2.toRingEquiv fun y => sb e.2 y).symm
    exact ch ▸ h2 e.1.1
  have nd : ∃ z, MaxCyc z ∧ HasFiniteOrbitUnder (κ'.comp A.subtype) Set.univ z := by
    obtain ⟨z, m, -, h⟩ := G.exists_maxCyc_root X.S (by have := Y.sf.1; omega) y1
    obtain ⟨s, hs, so, s1⟩ := mem_nhds_iff.1 ke
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := A) (so.preimage continuous_subtype_val) s1
    refine ⟨z, m, U.toOpenSubgroup, fun e he _ => (hs (hU he) (sb e.2)).imp fun q hq => h _ q ?_⟩
    rw [← hα] at hq
    exact (Subgroup.mem_map_iff_mem X.inj).1 hq
  obtain ⟨k, G, k0, gd, rg, nat, vx⟩ := exists_local_graph_of_preserved_class p Y.Q A j (κ'.comp A.subtype) r Y.odd ((X.j.continuous.prodMk continuous_const).subtype_mk _) ji (continuous_snd.comp continuous_subtype_val) ro
    (MonoidHom.ext fun _ => rfl) jκ inn Y.g Y.a Y.b ⟨fun U o _ => Y.pro ⟨U, o⟩, .inl ⟨rfl, Y.sf⟩⟩ wA (fun e => kc e.1.1) hA nd
  refine ⟨k, G, α, k0, gd, rg, hα, fun v => ?_⟩
  obtain ⟨k₀, fd, cm⟩ := vx v
  exact ProPGrothendieck.MotivicMarkedExtensions.G.isLocalCurveAction_vertexGroup X G cl sb op jA hκ' rg nat v (gd.1.1 v).1 k₀ fd cm
theorem gc_of : GraphOfClosedGroup := gc_holds
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace

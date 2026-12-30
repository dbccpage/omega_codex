import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SenTheoryCharts (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
theorem exists_local_graph_with_action₂ : AA fun p _ Q _ _ _ _ _ _ _ κ r => ∀ g n (a b : Fin g → Q) (y : Fin (n + 1) → Q), IsHyperbolicProPPresentation p a b y → SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (κ ·) r Set.univ → MarksRaisedToCyclotomicPower p κ r y → (∀ e, Continuous (κ e)) →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q k (n + 1)), G.Good p y g ∧ G.Rig ∧ (∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) ∧ (∀ z, MaxCyc z → z ∉ CuspedSurfaceGroupWeights.Cusp y → (HasFiniteOrbitUnder κ Set.univ z ↔ ∃ i, ConjCyc (G.c i) z)) ∧
      ∀ v, ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (VertexEdgeMarkGroups G v) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d := by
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
  exact ⟨k, G, gd, rg, fun e => na (κ e) (kc e) (kp e) fun i => ⟨pe e i, map_inv κ e ▸ pe e⁻¹ i⟩, ed, vx⟩
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  (X : CuspidalExtension.Mx (cy p K Ω) g (n + 1) P E)
theorem c1_gr (p2 : p ≠ 2) (h3 : 2 ≤ 2 * g + n) {κ₀ : E →* MulAut P} (hκ : ∀ e q, X.j (κ₀ e q) = e * X.j q * e⁻¹) (kc : ∀ e, Continuous (κ₀ e))
    (mk : ∀ᶠ e in 𝓝 1, ∀ i, IsConj (X.S.c i (ofAdd (cy p K Ω (X.π e) : ℤ_[p]))) (κ₀ e (X.S.c i (ofAdd 1)))) (ι : Ω →+* PadicAlgCl p) (wi : TripodAuxCondition X ι) :
    ∃ (A : Subgroup (E × padicAbsGaloisGroup p)) (k : ℕ) (G : CuspidalGraphOfGroups P k (n + 1)), IsClosed (A : Set (E × padicAbsGaloisGroup p)) ∧ ↑A ⊆ PairsOverPlace X.π.toMonoidHom ι ∧ (∀ᶠ z in 𝓝 1, z ∈ PairsOverPlace X.π.toMonoidHom ι → z ∈ A) ∧
      IsOpen (Prod.snd '' (A : Set (E × padicAbsGaloisGroup p))) ∧ (∀ q, (X.j q, 1) ∈ A) ∧ MarksRaisedToCyclotomicPower p ((κ₀.comp (MonoidHom.fst _ _)).comp A.subtype) (·.1.2) (fun i => X.S.c i (ofAdd 1)) ∧
      G.Good p (fun i => X.S.c i (ofAdd 1)) g ∧ G.Rig ∧ (∀ z ∈ A, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ₀ z.1) u I) ∧
      (∀ z, MaxCyc z → z ∉ CuspedSurfaceGroupWeights.Cusp (fun i => X.S.c i (ofAdd 1)) → (ClassPreservedAt X ι z ↔ ∃ i, ConjCyc (G.c i) z)) ∧ (∀ e, ClassPreservedAt X ι (G.c e)) ∧ ∀ v, IsLocalCurveAction X ι (VertexEdgeMarkGroups G v) Subtype.val := by
  obtain ⟨κ₁, h₁, wg⟩ := wi
  obtain ⟨A, cl, sb, ev, op, jA, mp⟩ := c1_A hκ ι mk
  let κ' : E × padicAbsGaloisGroup p →* MulAut P := κ₀.comp (MonoidHom.fst _ _)
  have e₀ : (fun z : E × padicAbsGaloisGroup p => κ₁ z.1) = fun z => ⇑(κ' z) := funext fun z => funext fun q => X.inj ((h₁ _ _).trans (hκ _ _).symm)
  rw [e₀] at wg
  have : CompactSpace A := isCompact_iff_compactSpace.1 cl.isCompact
  have pp : IsHyperbolicProPPresentation p X.S.a X.S.b fun i => X.S.c i (ofAdd 1) := ⟨fun U o _ => X.S.pro ⟨U, o⟩, .inr ⟨by omega, by omega, X.S.one, X.S.univ⟩⟩
  let j := (X.j.toMonoidHom.prod 1).codRestrict A jA
  let r := (MonoidHom.snd E (padicAbsGaloisGroup p)).comp A.subtype
  have ji : Injective j := fun _ _ e => X.inj (congrArg (·.1.1) e)
  have hκ' : ∀ (z : A) q, X.j (κ'.comp A.subtype z q) = z.1.1 * X.j q * z.1.1⁻¹ := fun z q => hκ z.1.1 q
  have jκ : ∀ e q, j (κ'.comp A.subtype e q) = e * j q * e⁻¹ := fun e q => Subtype.ext (Prod.ext (hκ' e q) (by simp [j]))
  have ro : IsOpen (r.range : Set (padicAbsGaloisGroup p)) := by rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.coe_map]; exact op
  have inn : ∀ e, r e = 1 → ∃ q, κ'.comp A.subtype e = MulAut.conj q := fun e o => (c1_ker X (sb e.2) o).imp fun q hq =>
    MulEquiv.ext fun y => X.inj ((hκ' e y).trans (by rw [hq, MulAut.conj_apply, map_mul, map_mul, map_inv]))
  have wA : SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (κ'.comp A.subtype ·) r Set.univ := weights_comp_hom (κ := κ') (r := Prod.snd) (S := PairsOverPlace X.π.toMonoidHom ι) (S' := Set.univ) A.subtype continuous_subtype_val (fun e _ => sb e.2) wg
  obtain ⟨k, G, gd, rg, nat, ed, vx⟩ := exists_local_graph_with_action₂ p P A j (κ'.comp A.subtype) r p2 ((X.j.continuous.prodMk continuous_const).subtype_mk _) ji (continuous_snd.comp continuous_subtype_val) ro
    (MonoidHom.ext fun _ => rfl) jκ inn g n X.S.a X.S.b _ pp wA mp fun e => kc e.1.1
  have ke : ∀ z, ClassPreservedAt X ι z ↔ HasFiniteOrbitUnder (κ'.comp A.subtype) Set.univ z := fun z => by
    refine ⟨fun h => ?_, fun ⟨U, hU⟩ => ?_⟩
    · obtain ⟨s, hs, so, s1⟩ := mem_nhds_iff.1 h
      obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := A) (so.preimage continuous_subtype_val) s1
      refine ⟨U.toOpenSubgroup, fun e he _ => (hs (hU he) (sb e.2)).imp fun q hq => ?_⟩
      rw [← hκ] at hq
      exact (Subgroup.mem_map_iff_mem X.inj).1 hq
    · obtain ⟨W, Wo, hW⟩ := isOpen_induced_iff.1 U.isOpen
      filter_upwards [ev, Wo.mem_nhds (hW.ge (one_mem U) : (1 : A) ∈ Subtype.val ⁻¹' W)] with z' a b m
      refine (hU ⟨z', a m⟩ (hW.le b) trivial).imp fun q hq => ?_
      rw [← hκ]
      exact (Subgroup.mem_map_iff_mem X.inj).2 hq
  refine ⟨A, k, G, cl, sb, ev, op, jA, mp, gd, rg, fun z hz => nat ⟨z, hz⟩, fun z m c => (ke z).trans (ed z m c), fun e => ?_, fun v => ?_⟩
  · obtain ⟨m, c⟩ := gd.2.1.1 e
    exact (ke _).2 ((ed _ m c).2 ⟨e, conjCyc_refl _⟩)
  · obtain ⟨k₀, fd, cm⟩ := vx v
    exact isLocalCurveAction_vertexGroup X G cl sb op jA hκ' rg nat v (gd.1.1 v).1 k₀ fd cm
end ProPGrothendieck.MotivicMarkedExtensions.G

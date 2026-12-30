import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SenTheoryCharts (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  (X : CuspidalExtension.Mx (cy p K Ω) g n P E)
omit [NumberField K] [IsAlgClosure K Ω] [Pf P] [Pf E] in
theorem c1_ker {ι : Ω →+* PadicAlgCl p} {z} (m : z ∈ PairsOverPlace X.π.toMonoidHom ι) (o : z.2 = 1) : ∃ q, z = (X.j q, 1) :=
  ((X.ex z.1).1 (AlgEquiv.ext fun y => ι.injective ((m y).trans (congrArg (fun s : padicAbsGaloisGroup p => s (ι y)) o)))).imp fun _ h => Prod.ext h.symm o
omit [NumberField K] [IsAlgClosure K Ω] in
theorem isLocalCurveAction_vertexGroup {ι : Ω →+* PadicAlgCl p} {A : Subgroup (E × padicAbsGaloisGroup p)} {κ : A →* MulAut P} {k : ℕ} (G : CuspidalGraphOfGroups P k n) (cl : IsClosed (A : Set (E × padicAbsGaloisGroup p))) (sb : ↑A ⊆ PairsOverPlace X.π.toMonoidHom ι)
    (op : IsOpen (Prod.snd '' (A : Set (E × padicAbsGaloisGroup p)))) (jA : ∀ q, (X.j q, 1) ∈ A) (hκ : ∀ z q, X.j (κ z q) = z.1.1 * X.j q * z.1.1⁻¹) (rg : G.Rig)
    (nat : ∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) (v) (hD : IsClosed (G.D v : Set P)) {𝓙} (k₀ : IntermediateField ℚ_[p] (Qb p)) (fd : FiniteDimensional ℚ_[p] k₀)
    (cm : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} 𝓙 fun (σ : Qb p ≃ₐ[k₀] Qb p) (c : G.D v → G.D v) => ∃ e : A, ⇑σ = e.1.2 ∧ ∀ d, (c d).1 = κ e d) : IsLocalCurveAction X ι 𝓙 Subtype.val := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 cl.isCompact
  let j := (X.j.toMonoidHom.prod 1).codRestrict A jA
  let r := (MonoidHom.snd E (padicAbsGaloisGroup p)).comp A.subtype
  have ji : Injective j := fun _ _ e => X.inj (congrArg (·.1.1) e)
  have jκ : ∀ e q, j (κ e q) = e * j q * e⁻¹ := fun e q => Subtype.ext (Prod.ext (hκ e q) (by simp [j]))
  obtain ⟨c1, c2, c3, -⟩ := vertexGroup_normalizer_spec ji jκ ((X.j.continuous.prodMk continuous_const).subtype_mk _) G v hD rg nat _ rfl
  have nm := mem_normalizer_map_iff ji jκ (G.D v)
  generalize Subgroup.normalizer ((G.D v).map j : Set A) = N at c1 c2 c3 nm
  obtain ⟨κ', h'⟩ := exists_mulAut_hom_of_conj_stable (X.j.toMonoidHom.comp (G.D v).subtype) (X.inj.comp Subtype.val_injective) ((MonoidHom.fst _ _).comp (N.map A.subtype).subtype)
    (by rintro ⟨_, e, m, rfl⟩ d; exact ⟨⟨κ e d, ((nm e).1 m d).1 d.2⟩, hκ e d⟩)
  obtain ⟨F, _, _, _, M, C, θ, h, mc, H⟩ := cm
  refine ⟨N.map A.subtype, κ', cl.isClosedEmbedding_subtypeVal.isClosedMap _ c1, by rintro _ ⟨e, -, rfl⟩; exact sb e.2, ?_, fun z => ⟨?_, ?_⟩, h', k₀, fd, F, _, _, ‹_›, M, C, θ, h, mc, ?_⟩
  · have := isOpen_image_inter_of_isOpen_map (f := r) (continuous_snd.comp continuous_subtype_val) (A := ⊤) isClosed_univ
      (by rw [← MonoidHom.range_eq_map, MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.coe_map]; exact op) c3
    rw [Subgroup.coe_top, Set.univ_inter] at this
    exact Subgroup.isOpen_mono (H₁ := (N ⊔ j.range).map r) (H₂ := (N.map A.subtype).map (MonoidHom.snd _ _))
      (Subgroup.map_le_iff_le_comap.2 (sup_le (fun e m => ⟨_, ⟨e, m, rfl⟩, rfl⟩) (by rintro _ ⟨q, rfl⟩; exact one_mem ((N.map A.subtype).map (MonoidHom.snd _ _))))) this
  · rintro ⟨⟨e, m, rfl⟩, o⟩
    obtain ⟨q, hq⟩ := c1_ker X (sb e.2) o
    exact ⟨⟨q, (c2 q).1 ((Subtype.ext hq : e = j q) ▸ m)⟩, hq⟩
  · rintro ⟨d, rfl⟩
    exact ⟨⟨j d, (c2 _).2 d.2, rfl⟩, rfl⟩
  · rintro s σ _ a ⟨⟨_, e, m, rfl⟩, -, b, rfl⟩
    exact H s σ _ a ⟨e, b, fun d => X.inj ((h' _ d).trans (hκ e d).symm)⟩
variable {X} {κ₀ : E →* MulAut P} (hκ : ∀ e q, X.j (κ₀ e q) = e * X.j q * e⁻¹)
include hκ
omit [NumberField K] [IsAlgClosure K Ω] [Pf P] [Pf E] in
theorem kappa_j_eq_conj₂ (q : P) : κ₀ (X.j q) = MulAut.conj q := MulEquiv.ext fun c => X.inj (by rw [hκ]; simp)
omit [Pf P] in
theorem c1_A (ι : Ω →+* PadicAlgCl p) (mk : ∀ᶠ e in 𝓝 1, ∀ i, IsConj (X.S.c i (ofAdd (cy p K Ω (X.π e) : ℤ_[p]))) (κ₀ e (X.S.c i (ofAdd 1)))) :
    ∃ A : Subgroup (E × padicAbsGaloisGroup p), IsClosed (A : Set (E × padicAbsGaloisGroup p)) ∧ ↑A ⊆ PairsOverPlace X.π.toMonoidHom ι ∧ (∀ᶠ z in 𝓝 1, z ∈ PairsOverPlace X.π.toMonoidHom ι → z ∈ A) ∧
      IsOpen (Prod.snd '' (A : Set (E × padicAbsGaloisGroup p))) ∧ (∀ q, (X.j q, 1) ∈ A) ∧ MarksRaisedToCyclotomicPower p ((κ₀.comp (MonoidHom.fst _ _)).comp A.subtype) (·.1.2) fun i => X.S.c i (ofAdd 1) := by
  obtain ⟨s, hs, so, s1⟩ := mem_nhds_iff.1 mk
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one so s1
  let V : Subgroup E := U.toSubgroup ⊔ X.j.toMonoidHom.range
  have Vo : IsOpen (V : Set E) := Subgroup.isOpen_mono le_sup_left U.isOpen
  have pj : ∀ q, X.π (X.j q) = 1 := fun q => (X.ex _).2 ⟨q, rfl⟩
  have hV : ∀ e ∈ V, ∀ i, IsConj (X.S.c i (ofAdd (cy p K Ω (X.π e) : ℤ_[p]))) (κ₀ e (X.S.c i (ofAdd 1))) := fun e he i => by
    obtain ⟨u, hu, _, ⟨q, rfl⟩, rfl⟩ := (Subgroup.normal_mul U.toSubgroup X.j.toMonoidHom.range).le he
    have := hs (hU hu) i
    show IsConj (X.S.c i (ofAdd (cy p K Ω (X.π (u * X.j q)) : ℤ_[p]))) (κ₀ (u * X.j q) (X.S.c i (ofAdd 1)))
    rw [map_mul, pj, mul_one, map_mul, kappa_j_eq_conj₂ hκ]
    exact this.trans (isConj_iff.2 ⟨κ₀ u q, by simp⟩)
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := ι.charZero
  have cl := isClosed_pairsOverPlace X.π.toMonoidHom ι X.π.continuous
  refine ⟨lfP X.π.toMonoidHom ι ⊓ V.comap (MonoidHom.fst _ _), cl.inter ((V.isClosed_of_isOpen Vo).preimage continuous_fst), fun _ h => h.1, ?_,
    isOpen_image_inter_of_isOpen_map (f := MonoidHom.snd E (padicAbsGaloisGroup p)) continuous_snd cl (isOpen_map_snd_pairsOverPlace _ ι X.surj) (Vo.preimage continuous_fst), fun q => ⟨fun y => ?_, Subgroup.mem_sup_right ⟨q, rfl⟩⟩, fun e c => ?_⟩
  · filter_upwards [(Vo.preimage continuous_fst).mem_nhds (one_mem V)] with z hz m
    exact ⟨m, hz⟩
  · exact congrArg (fun s : Ω ≃ₐ[K] Ω => ι (s y)) (pj q)
  · obtain ⟨t, ht⟩ := isConj_iff.1 (hV e.1.1 e.2.2 c)
    have ch : cy p K Ω (X.π e.1.1) = padicCyclotomicChar e.1.2 := (CurvesBelowTowersStatements.chi_eq p ι (MulSemiringAction.toRingAut _ Ω (X.π e.1.1)) e.1.2.toRingEquiv fun y => e.2.1 y).symm
    rw [ch] at ht
    exact ⟨t, _, ⟨(X.S.c c).toMonoidHom, (X.S.c c).continuous, rfl, rfl⟩, ht.symm⟩
end ProPGrothendieck.MotivicMarkedExtensions.G

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Reduction

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem index_ne_zero_of_map_to_finite {G T : Type} [Group G] [Finite T] (H : Subgroup G) (f : G → T) (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) : H.index ≠ 0 := by
  have : Finite (G ⧸ H) := Finite.of_injective (fun q : G ⧸ H => f q.out) fun x y e => by
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]; exact QuotientGroup.eq.2 (h _ _ e)
  exact Subgroup.index_ne_zero_of_finite
theorem finite_orbit_of_fixing_transcendenceBasis {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {t : ι → Ω} (tb : IsTranscendenceBasis k t) (z : Ω) :
    {w | ∃ s : Ω ≃ₐ[k] Ω, (∀ l, s (t l) = t l) ∧ w = s z}.Finite := by
  obtain ⟨P, h0, hP⟩ := tb.isAlgebraic.isAlgebraic z
  refine (P.rootSet_finite Ω).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  have k1 : Algebra.adjoin k (Set.range t) ≤ AlgHom.equalizer (s : Ω →ₐ[k] Ω) (AlgHom.id k Ω) := Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hs l)
  let u : Ω →ₐ[Algebra.adjoin k (Set.range t)] Ω := { (s : Ω →+* Ω) with commutes' := fun a => k1 a.2 }
  exact Polynomial.mem_rootSet.2 ⟨h0, (Polynomial.aeval_algHom_apply u z P).trans (by rw [hP, map_zero])⟩
theorem continuous_action_of_conj_embedding {Q E : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : Q →* E} {κ : E →* MulAut Q}
    (cj : Continuous j) (ij : Function.Injective j) (h : ∀ e q, j (κ e q) = e * j q * e⁻¹) : Continuous fun x : E × Q => κ x.1 x.2 :=
  (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, h]; fun_prop)
theorem bo_of_oq_ge : OpenQuotientStatement → OpenSubgroupCriterionFirstCase.GeometricElementsLift → BaseChangeOpenImage := by
  intro oq ge p _ Y E _ _ _ _ _ _ j κ W cj ij inn ι Z V i y bc ⟨cl, h2, og⟩
  have := charZero_ambient_field V
  have : CharZero W.N := i.charZero
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨a, a1, a2⟩ := bc.2.2.2 e
    have c1 := CurvesBelowTowersStatements.chi_eq p i (W.Φ a).toRingEquiv (V.π e).toRingEquiv fun c => (a1 c).symm
    have c2 : cyclotomicCharacter V.Ω p (V.π e).toRingEquiv = padicCyclotomicChar (Z.pr e) :=
      CurvesBelowTowersStatements.chi_eq p (algebraMap (Qb p) V.Ω) (Z.pr e).toRingEquiv _ fun c => (V.pr e c).symm
    unfold Ac.H2
    rw [a2, ← c2, c1]; exact h2 a
  let st : W.N → Subgroup E := fun z => (MulAction.stabilizer _ z).comap W.Φ
  let G : Subgroup E := ⨅ z : {z : W.N // IsAlgebraic W.K z}, st z
  have mG : ∀ e, e ∈ G ↔ ∀ z, IsAlgebraic W.K z → W.Φ e z = z := fun e => by
    rw [Subgroup.mem_iInf, Subtype.forall]; rfl
  have cG : IsClosed (G : Set E) := by
    rw [Subgroup.coe_iInf]; exact isClosed_iInter fun z => (st z).isClosed_of_isOpen (W.opn z)
  let H : Subgroup E := (Z.pr.ker.map Z.κ).comap κ
  have ck := continuous_action_of_conj_embedding cj ij inn
  have cz := continuous_action_of_conj_embedding Z.con.1 Z.con.2.1 fun e q => (Z.inn e q).1
  have cH : IsClosed (H : Set E) := by
    have : (H : Set E) = Prod.snd '' ({x : Z.E × E | Z.pr x.1 = 1} ∩ ⋂ q, {x | Z.κ x.1 q = κ x.2 q}) := by
      ext a
      constructor
      · rintro ⟨e, e1, e2⟩; exact ⟨(e, a), ⟨e1, Set.mem_iInter.2 fun q => DFunLike.congr_fun e2 q⟩, rfl⟩
      · rintro ⟨⟨e, _⟩, ⟨e1, e2⟩, rfl⟩; exact ⟨e, e1, MulEquiv.ext (Set.mem_iInter.1 e2)⟩
    rw [this]
    exact isClosedMap_snd_of_compactSpace _ ((isClosed_eq (Z.con.2.2.comp continuous_fst) continuous_const).inter (isClosed_iInter fun q =>
      isClosed_eq (cz.comp (continuous_fst.prodMk continuous_const)) (ck.comp (continuous_snd.prodMk continuous_const))))
  have ft : ∀ (s : V.Ω ≃ₐ[Qb p] V.Ω) a, (∀ z, s (i z) = i (W.Φ a z)) → ∀ l, s (V.t l) = V.t l := fun s a h l => by
    obtain ⟨_, ⟨m, rfl⟩, e⟩ : V.t l ∈ i '' Set.range W.t := bc.2.1 ▸ ⟨l, rfl⟩
    rw [← e, h, (W.fix _).2 (IntermediateField.subset_adjoin _ _ (.inl ⟨m, rfl⟩))]
  have lift : ∀ (s : V.Ω ≃ₐ[Qb p] V.Ω) a, (∀ z, s (i z) = i (W.Φ a z)) → (∀ z ∈ V.S, s z = z) → a ∈ H := fun s a h hS => by
    obtain ⟨e, e1, e2⟩ := m_lift V s hS (ft s a h)
    obtain ⟨b, b1, b2⟩ := bc.2.2.2 e
    have eq : W.Φ b = W.Φ a := AlgEquiv.ext fun z => i.injective (by rw [← b1, e1, h])
    obtain ⟨q, hq⟩ := W.un ⊥ bot_ne_top (b⁻¹ * a) fun u v h => by
      rw [map_mul, map_inv, eq, inv_mul_cancel] at h
      exact sub_eq_zero.2 (Subtype.ext h)
    have k : Z.κ (Z.j q) = MulAut.conj q := MulEquiv.ext fun u => Z.con.2.1 (by rw [(Z.inn _ _).1]; simp)
    refine ⟨e * Z.j q, by simp [e2, (Z.inn e q).2], ?_⟩
    rw [map_mul, k, ← hq, b2, ← map_mul, mul_inv_cancel_left]
  choose s hs using fun a : G => ge p Y E j κ W cj ij inn ι Z V i y bc cl a ((mG a).1 a.2)
  have := fun z : V.S => (finite_orbit_of_fixing_transcendenceBasis V.tb z.1).to_subtype
  have ix : (H ⊓ G).relIndex G ≠ 0 := index_ne_zero_of_map_to_finite _ (fun (a : G) (z : V.S) => (⟨s a z, s a, ft _ _ (hs a), rfl⟩ : {w | ∃ s : V.Ω ≃ₐ[Qb p] V.Ω, (∀ l, s (V.t l) = V.t l) ∧ w = s z.1})) fun a b h => by
    refine ⟨lift ((s a)⁻¹ * s b) _ (fun z => ?_) fun z hz => ?_, (a⁻¹ * b).2⟩
    · refine (s a).symm_apply_eq.2 ((hs b z).trans ?_)
      rw [hs, ← AlgEquiv.mul_apply, ← map_mul]; simp
    · exact (s a).symm_apply_eq.2 (congrArg Subtype.val (congrFun h ⟨z, hz⟩)).symm
  obtain ⟨N, hN⟩ := oq p Y E κ G (H ⊓ G) ck cG (cH.inter cG) inf_le_right ix (by convert og using 1; exact Set.ext mG)
  refine ⟨N, fun u v h1 h3 => ?_⟩
  obtain ⟨a, ⟨⟨e, e1, e2⟩, -⟩, ha⟩ := hN u v h1 h3
  exact ⟨e, e1, e2 ▸ ha⟩
end ProPGrothendieck.OpenSubgroupCriterionFirstCase

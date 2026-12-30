import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ExtensionOfConstants

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase ProPGrothendieck.OpenSubgroupCriterionFirstCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem by_mono {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g n : ℕ} {a b : Fin g → Q} {x : Fin (n + 1) → Q} {G G' : Set (Q → Q)} (h : G ⊆ G') : MovesEnough p a b x G → MovesEnough p a b x G' := by
  rintro (⟨a, b, c⟩ | ⟨a, ⟨N, b⟩, c⟩)
  · exact .inl ⟨a, b, fun i o => (c i o).imp fun _ k => ⟨h k.1, k.2⟩⟩
  · exact .inr ⟨a, ⟨N, fun v w e o => (b v w e o).imp fun _ k => ⟨h k.1, k.2⟩⟩, fun i j o => (c i j o).imp fun _ k => ⟨h k.1, k.2⟩⟩
theorem by_key (cn : DoubleOfMapProperties) {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p} {a b : MulAut M.Q} {u v φ ψ d} (x : M.IsDoubleOfAut a u φ) (y : M.IsDoubleOfAut b v ψ) (e : φ = MulAut.conj d * ψ) : u = v ∧ ∃ q, d = M.i q := by
  have z := (((cn p M).2 _ _).2 _ x).2.2.1 _ _ _ (((cn p M).2 _ _).2 _ y).2.1
  obtain ⟨q, k, h⟩ := (((cn p M).2 _ _).2 _ z).2.2.2.1 d (by rw [e, mul_inv_cancel_right])
  obtain ⟨-, τ, -, t, -⟩ := (cn p M).1 q
  obtain ⟨-, τ', -, t', -⟩ := z
  rw [h] at t'
  exact ⟨mul_inv_eq_one.1 ((((cn p M).2 _ _).1 _ t).2 _ _ t'), q, k⟩
theorem by_idx : OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun p _ Y E _ _ _ κ W => ∀ ι (Z : Ac Y) (V : HigherBaseExtension Z) i y, W.IsPadicBaseChange ι V i y → IsAlgClosed W.N →
    (∀ e, ∃ a, Z.κ e = κ a ∧ padicCyclotomicChar (Z.pr e) = cyclotomicCharacter W.N p (W.Φ a).toRingEquiv) ∧ ∃ G H : Subgroup E, (∀ e, e ∈ G ↔ ∀ z, IsAlgebraic W.K z → W.Φ e z = z) ∧
      IsClosed (G : Set E) ∧ IsClosed (H : Set E) ∧ H ≤ G ∧ H.relIndex G ≠ 0 ∧ ∀ a ∈ H, ∃ e, Z.pr e = 1 ∧ Z.κ e = κ a := by
  intro p _ Y E _ _ _ _ _ _ j κ W cj ij inn ι Z V i y bc cl
  have := charZero_ambient_field V
  have : CharZero W.N := i.charZero
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨a, a1, a2⟩ := bc.2.2.2 e
    have c1 := CurvesBelowTowersStatements.chi_eq p i (W.Φ a).toRingEquiv (V.π e).toRingEquiv fun c => (a1 c).symm
    have c2 : cyclotomicCharacter V.Ω p (V.π e).toRingEquiv = padicCyclotomicChar (Z.pr e) :=
      CurvesBelowTowersStatements.chi_eq p (algebraMap (Qb p) V.Ω) (Z.pr e).toRingEquiv _ fun c => (V.pr e c).symm
    exact ⟨a, a2, by rw [← c2, c1]⟩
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
  choose s hs using fun a : G => geometricElementsLift_holds p Y E j κ W cj ij inn ι Z V i y bc cl a ((mG a).1 a.2)
  have := fun z : V.S => (finite_orbit_of_fixing_transcendenceBasis V.tb z.1).to_subtype
  have ix : (H ⊓ G).relIndex G ≠ 0 := index_ne_zero_of_map_to_finite _ (fun (a : G) (z : V.S) => (⟨s a z, s a, ft _ _ (hs a), rfl⟩ : {w | ∃ s : V.Ω ≃ₐ[Qb p] V.Ω, (∀ l, s (V.t l) = V.t l) ∧ w = s z.1})) fun a b h => by
    refine ⟨lift ((s a)⁻¹ * s b) _ (fun z => ?_) fun z hz => ?_, (a⁻¹ * b).2⟩
    · refine (s a).symm_apply_eq.2 ((hs b z).trans ?_)
      rw [hs, ← AlgEquiv.mul_apply, ← map_mul]; simp
    · exact (s a).symm_apply_eq.2 (congrArg Subtype.val (congrFun h ⟨z, hz⟩)).symm
  exact ⟨G, H ⊓ G, mG, cG, cH.inter cG, inf_le_right, ix, fun a o => o.1⟩
theorem by_of (cn : DoubleOfMapProperties) (moy : SurfaceGroupOuterActions.K.Y.MotionFiniteIndexNotInner) : MarkedGroupOverPadics := by
  intro p _ M E E' _ _ _ _ _ _ _ _ _ _ _ j' κ' W j κ m cj' ij' inn' ⟨cl, ⟨cj, ij, cm, inn, mj, cn', sp, _⟩, mo⟩ ι Z V i y bc
  obtain ⟨ch, G, H, mG, cG, cH, le, ix, hH⟩ := by_idx p M.Y E' j' κ' W cj' ij' inn' ι Z V i y bc cl
  have ii : Function.Injective M.i := Function.LeftInverse.injective M.dbl.2.2.2.2.2.1
  have ki : ∀ e q, κ' (m e) (M.i q) = M.i (κ e q) := fun e q => by
    obtain ⟨-, _, _, -, -, o, -⟩ := cn' e
    exact (o q).1
  have k1 : ∀ d, Z.κ (Z.j d) = MulAut.conj d := fun d => MulEquiv.ext fun u => Z.con.2.1 (by rw [(Z.inn _ _).1]; simp)
  have k2 : ∀ d, κ' (j' d) = MulAut.conj d := fun d => MulEquiv.ext fun u => ij' (by rw [inn']; simp)
  have sz : ∀ z, ∃ d e, Z.κ z = MulAut.conj d * κ' (m e) ∧ padicCyclotomicChar (Z.pr z) = cyclotomicCharacter W.N p (W.Φ (m e)).toRingEquiv := fun z => by
    obtain ⟨a, a1, a2⟩ := ch z
    obtain ⟨d, e, rfl⟩ := sp a
    exact ⟨d, e, by rw [a1, map_mul, k2], by rw [a2, map_mul, W.trivialOnSurfaceGroup, one_mul]⟩
  let D : Subgroup Z.E := (κ'.comp m).range.comap Z.κ
  have ck := continuous_action_of_conj_embedding cj' ij' inn'
  have cz := continuous_action_of_conj_embedding Z.con.1 Z.con.2.1 fun e q => (Z.inn e q).1
  have cD : IsClosed (D : Set Z.E) := by
    have : (D : Set Z.E) = Prod.snd '' ⋂ q, {x : E × Z.E | κ' (m x.1) q = Z.κ x.2 q} := by
      ext a
      constructor
      · rintro ⟨e, e2⟩; exact ⟨(e, a), Set.mem_iInter.2 fun q => DFunLike.congr_fun e2 q, rfl⟩
      · rintro ⟨⟨e, _⟩, e2, rfl⟩; exact ⟨e, MulEquiv.ext (Set.mem_iInter.1 e2)⟩
    rw [this]
    exact isClosedMap_snd_of_compactSpace _ (isClosed_iInter fun q =>
      isClosed_eq (ck.comp ((cm.comp continuous_fst).prodMk continuous_const)) (cz.comp (continuous_snd.prodMk continuous_const)))
  choose f hf using fun z : D => show ∃ e, κ' (m e) = Z.κ z from z.2
  have uq : ∀ (z : D) e, κ' (m e) = Z.κ z → κ (f z) = κ e := fun z e o => MulEquiv.ext fun q => ii (by rw [← ki, ← ki, hf, o])
  let κ₂ : D →* MulAut M.Q := MonoidHom.mk' (fun z => κ (f z)) fun a b => (uq _ (f a * f b) (by simp [hf])).trans (map_mul _ _ _)
  let j₂ : M.Q →* D := (Z.j.comp M.i).codRestrict D fun q => ⟨j q, show κ' (m.comp j q) = Z.κ (Z.j (M.i q)) by rw [mj, k1]; exact k2 _⟩
  refine ⟨D, inferInstance, inferInstance, inferInstance, isCompact_iff_compactSpace.1 cD.isCompact, inferInstance, j₂, κ₂, D.subtype,
    ⟨(Z.con.1.comp M.dbl.2.2.1).subtype_mk _, fun a b o => ii (Z.con.2.1 (congrArg Subtype.val o)), continuous_subtype_val, fun z q => Subtype.ext ?_, rfl, fun z => ?_, fun z => ?_, ?_⟩, ?_, ?_⟩
  · exact (show Z.j (M.i (κ (f z) q)) = Z.j (Z.κ z (M.i q)) by rw [← ki, hf]).trans (Z.inn _ _).1
  · obtain ⟨d, e, e1, e2⟩ := sz z
    show M.IsDoubleOfAut (κ (f z)) (padicCyclotomicChar (Z.pr z)) (Z.κ z)
    rw [e2.trans (by_key cn (cn' (f z)) (cn' e) ((hf z).trans e1)).1.symm, ← hf]
    exact cn' _
  · obtain ⟨d, e, e1, -⟩ := sz z
    exact ⟨d, ⟨(Z.j d)⁻¹ * z, e, by rw [map_mul, map_inv, k1, e1, inv_mul_cancel_left]; rfl⟩, (mul_inv_cancel_left _ _).symm⟩
  · refine le_antisymm ?_ ?_
    · rintro z ⟨d, o⟩
      obtain ⟨q, rfl⟩ := (by_key cn (d := d) (cn' (f z)) (cn' 1) (by rw [hf, map_one, map_one, mul_one, ← k1, o]; rfl)).2
      exact ⟨q, Subtype.ext o⟩
    · rintro _ ⟨q, rfl⟩
      exact ⟨_, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, rfl⟩
  refine by_mono ?_ (((moy p M).2 E κ _ (continuous_action_of_conj_embedding cj ij inn) fun e => (cn' e).2.imp fun _ o => o.choose_spec.1).1 (G.comap m) (H.comap m) (cG.preimage cm) (cH.preimage cm)
    (Subgroup.comap_mono le) (Subgroup.relIndex_comap_ne_zero m ix) (by convert mo using 2; exact Set.ext fun e => mG (m e)))
  rintro _ ⟨e, o, rfl⟩
  obtain ⟨z, z1, z2⟩ := hH _ o
  exact ⟨⟨z, e, z2.symm⟩, z1, congrArg DFunLike.coe (uq _ e z2.symm)⟩
end ProPGrothendieck.MarkedSurfaceGroups

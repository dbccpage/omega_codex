import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.EquivarianceExtension

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

example : (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (K k : Type) [Field K] [Field k] [CharZero k] [IsAlgClosed k] [Algebra K k] [Algebra.IsAlgebraic K k]
    (p : ℕ) [Fact p.Prime], IsSubPadic p K → ∀ r, Fr p G r → ∀ (D : OpenSubgroup G) (A : BranchedGaloisCover k D.toSubgroup), Max A (D.toSubgroup.index * (r - 1) + 1) →
    (∀ (d : G) (N : OpenSubgroup G) (B : Finset A.KK), ∃ c : Finset k, ∀ σ : k ≃ₐ[K] k, (∀ x ∈ c, σ x = x) →
      ∃ (κ : MulAut G) (μ : MulAut D.toSubgroup), D.toSubgroup.subtype.comp μ = (κ : G →* G).comp D.toSubgroup.subtype ∧
        (∃ u ∈ N, u * κ d = d) ∧ ∃ τ, A.LiesOverWithActionFixing σ τ μ B) →
    ∃ T : BranchedGaloisCover k G, Max T r ∧ ∃ e : A.KK ≃ₐ[k] T.KK, ∀ v, e ∘ A.af v = T.af v ∘ e) ↔ allActionExtension := by
  constructor
  · intro h p _ k _ _ _ G _ _ _ _ _ _ r K _ _ _ fr sp D T1 hD mx hst
    obtain ⟨T, a, e, b⟩ := h G K k p sp r fr ⟨D, hD⟩ T1 mx fun d N B => by
      obtain ⟨c, hc⟩ := hst B N d N.isOpen
      refine ⟨c, fun σ hσ => ?_⟩
      obtain ⟨τ, κ, μ, o, x, y⟩ := hc σ hσ
      exact ⟨κ, μ, MonoidHom.ext x, ⟨_, y, by simp⟩, τ, o⟩
    exact ⟨T, e, a, fun v z => congrFun (b v) z⟩
  · intro h G _ _ _ _ _ _ K k _ _ _ _ _ _ p _ sp r fr D A mx hst
    obtain ⟨T, e, a, b⟩ := h p k G r K fr sp D A D.isOpen mx fun B N d hN => by
      obtain ⟨c, hc⟩ := hst d ⟨N, hN⟩ B
      refine ⟨c, fun σ hσ => ?_⟩
      obtain ⟨κ, μ, x, ⟨u, y, z⟩, τ, o⟩ := hc σ hσ
      exact ⟨τ, κ, μ, o, fun v => DFunLike.congr_fun x v, by rw [← eq_mul_inv_of_mul_eq z]; exact y⟩
    exact ⟨T, a, e, fun v => funext (b v)⟩

variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem exists_tower_of_linear_action_extension (tf : ∀ d : Q, IsOfFinOrder d → d = 1) (D : Subgroup Q) (hD : IsOpen (D : Set Q)) (T1 : BranchedGaloisCover k D)
    (af : Q →* RingAut T1.KK) (hc : ∀ d c, af d (algebraMap k _ c) = algebraMap k _ c) (hv : ∀ v : D, af v = T1.af v) :
    ∃ (T0 : BranchedGaloisCover k Q) (e : T1.KK ≃ₐ[k] T0.KK), ∀ (v : D) z, e (T1.af v z) = T0.af v (e z) := by
  have : Finite (Q ⧸ D) := D.quotient_finite_of_isOpen hD
  have hi : D.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have key : ∀ d : Q, (∀ (m : ℕ) (v : D), (v : Q) = d ^ m → v = 1) → d = 1 := fun d h => by
    obtain ⟨m, h0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi d
    exact tf d (isOfFinOrder_iff_pow_eq_one.2 ⟨m, h0, congrArg Subtype.val (h m ⟨_, hm⟩ rfl)⟩)
  have hO : ∀ z, IsOpen {f : Q | af f z = z} := fun z => by
    refine Subgroup.isOpen_mono (H₁ := (towerStabilizer T1 z).map D.subtype)
      (H₂ := (MulAction.stabilizer (RingAut T1.KK) z).comap af) ?_ (hD.isOpenMap_subtype_val _ (T1.lin.2 z))
    rintro _ ⟨v, h, rfl⟩
    show af v z = z
    rw [hv]; exact h
  obtain ⟨S, hS⟩ := T1.ram
  have hf : ∀ (O : Place k T1.KK) (d : Q), d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O0 O := fun O d hd h => by
    by_contra hn
    refine hd (key d fun m v e => by_contra fun h1 => hn ?_)
    have : ∀ m : ℕ, ProfiniteSurfaceGroupLocal.MapsPlaceTo af (d ^ m) O O := fun m => by
      induction m with
      | zero => intro z; simp
      | succ m ih => rw [pow_succ]; exact quo_mul h ih
    obtain ⟨O0, a, f, b⟩ := hS O v h1 fun z => by rw [← hv, e]; exact this m z
    exact ⟨O0, a, f, fun z => by rw [hv]; exact b z⟩
  have hj : Function.Injective af := (injective_iff_map_eq_one af).2 fun d h => key d fun m v e => T1.inj (by
    rw [← hv, e, map_pow, h, one_pow, map_one])
  have hle : fx k af ⊤ ≤ fx k T1.af ⊤ := adjoin.mono _ _ _ fun z hz v _ => by rw [← hv]; exact hz _ trivial
  obtain ⟨n, hn⟩ := T1.curveCondition
  obtain ⟨m, -, hm, -⟩ := (inF.gn k _ (fx k af ⊤) n hn).2 (inclusion hle) fun hb => by
    have hG : IsGalois k T1.KK := ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser hO fun z hz => by
      have h1 : z ∈ fx k af ⊤ := subset_adjoin _ _ fun d _ => hz d
      have h2 : inclusion hle ⟨z, h1⟩ ∈ (inclusion hle).fieldRange := ⟨_, rfl⟩
      rw [hb, mem_bot] at h2
      obtain ⟨c, h3⟩ := h2
      exact ⟨c, congrArg Subtype.val h3⟩
    obtain ⟨_, _, _, -⟩ := hn
    have h4 : Algebra.IsAlgebraic k (RatFunc k) := Algebra.IsAlgebraic.tower_bot k (RatFunc k) (fx k T1.af ⊤)
    exact RatFunc.transcendental_X (h4.isAlgebraic _)
  exact ⟨{ KK := T1.KK, af := af, lin := ⟨hc, hO⟩, inj := hj, curveCondition := ⟨m, hm⟩, ram := ⟨S, hf⟩ }, AlgEquiv.refl, fun v z => by
    show T1.af v z = af v z
    rw [hv]⟩

section
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
  (T : BranchedGaloisCover k Q) (φ : V →* Q) (hc : Continuous φ) (hi : Function.Injective φ) (ho : IsOpen (φ.range : Set Q))

omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [IsTopologicalGroup V] [T2Space V] [TotallyDisconnectedSpace V] in
include hc hi in
theorem exists_bijective_range_hom_pullbackTower : ∃ q : φ.range →* V, Continuous q ∧ Function.Bijective q ∧ (∀ v z, T.af.comp φ (q v) z = T.af v z) ∧
    ∀ y, y ∈ Set.range (AlgHom.id k T.KK) ↔ ∀ v ∈ q.ker, T.af v y = y := by
  let u := MonoidHom.ofInjective hi
  refine ⟨u.symm, (Continuous.homeoOfEquivCompactToT2 (f := u.toEquiv) (hc.subtype_mk _)).symm.continuous, u.symm.bijective,
    fun v z => ?_, fun y => ⟨fun _ v hv => ?_, fun _ => ⟨y, rfl⟩⟩⟩
  · have : φ (u.symm v) = v := congrArg Subtype.val (u.apply_symm_apply v)
    show T.af (φ (u.symm v)) z = _
    rw [this]
  · rw [show v = 1 from u.symm.injective (Eq.trans hv (map_one _).symm), Subgroup.coe_one, map_one]; rfl

def pullbackTower : BranchedGaloisCover k V where
  KK := T.KK
  af := T.af.comp φ
  lin := ⟨fun _ c => T.lin.1 _ c, fun z => (T.lin.2 z).preimage hc⟩
  inj := T.inj.comp hi
  curveCondition := by rw [fx_comp_top_eq_range]; exact ((inF.ga k Q T).2.1 _ ho).1
  ram := by
    obtain ⟨q, a, b, c, d⟩ := exists_bijective_range_hom_pullbackTower T φ hc hi
    exact quo_ram (i := AlgHom.id k T.KK) b.2 c d ho a

theorem cofinal_pullbackTower (h : Cof p T) : Cof p (pullbackTower T φ hc hi ho) := by
  obtain ⟨q, a, b, c, d⟩ := exists_bijective_range_hom_pullbackTower T φ hc hi
  exact allOpenSubgroupTowerLevels_holds p k V Q T _ q _ (AlgHom.id k T.KK) ho a b ⟨c, d⟩ h
end

theorem exists_algHom_intertwining_conj {K : Type} [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] (D : Subgroup Q)
    (T1 : BranchedGaloisCover k D) (sp : IsSubPadic p K) (hD : IsOpen (D : Set Q)) (hT : Cof p T1) (d : Q)
    (hst : ∀ (B : Finset T1.KK) (N : Subgroup Q), IsOpen (N : Set Q) → ∃ c : Finset k, ∀ σ : k ≃ₐ[K] k, (∀ x ∈ c, σ x = x) →
      ∃ (τ : RingAut T1.KK) (κ : MulAut Q) (κ' : MulAut D), T1.LiesOverWithActionFixing σ τ κ' B ∧ (∀ v : D, (κ' v : Q) = κ v) ∧ d * (κ d)⁻¹ ∈ N) :
    ∃ θ : T1.KK →ₐ[k] T1.KK, ∀ v z, θ (T1.af (normalCoreConjHom D 1 v) z) = T1.af (normalCoreConjHom D d v) (θ z) := by
  classical
  have hV := isOpen_normalCore_of_isOpen₆ D hD
  have : CompactSpace D := isCompact_iff_compactSpace.1 (D.isClosed_of_isOpen hD).isCompact
  have : CompactSpace D.normalCore := isCompact_iff_compactSpace.1 (D.normalCore.isClosed_of_isOpen hV).isCompact
  have hW : IsOpen (D.normalCore.subgroupOf D : Set D) := hV.preimage continuous_subtype_val
  have hc : ∀ e, Continuous (normalCoreConjHom D e) := fun e =>
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hi : ∀ e, Function.Injective (normalCoreConjHom D e) := fun e =>
    (Subgroup.inclusion_injective D.normalCore_le).comp (MulAut.conjNormal e : MulAut D.normalCore).injective
  have ho : ∀ e, IsOpen ((normalCoreConjHom D e).range : Set D) := fun e => by rw [normalCoreConjHom_range]; exact hW
  let A : Q → BranchedGaloisCover k D.normalCore := fun e => pullbackTower T1 _ (hc e) (hi e) (ho e)
  refine (allUniqueTowerMorphism_holds inQ inH p k _ K sp (A d) (A 1) (cofinal_pullbackTower T1 _ (hc 1) (hi 1) (ho 1) hT) ?_).exists
  intro (B : Finset T1.KK) (B' : Finset T1.KK)
  obtain ⟨B0, hB0⟩ := exists_finset_mem_openSubgroup_iff_fixes (inF.ga k D) T1 hW
  obtain ⟨c, hc⟩ := hst (B ∪ B' ∪ B0) ((⨅ z ∈ B, towerStabilizer T1 z).map D.subtype) (hD.isOpenMap_subtype_val _ (by
    simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun z _ => T1.lin.2 z))
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨τ, κ, κ', o, hκ, u, hu, eu⟩ := hc σ hσ
  replace eu : (u : Q) = d * (κ d)⁻¹ := eu
  have kV : ∀ x : D, κ x ∈ D.normalCore ↔ (x : Q) ∈ D.normalCore := fun x => by
    rw [← hκ, ← Subgroup.mem_subgroupOf, ← Subgroup.mem_subgroupOf, hB0, hB0]
    refine forall₂_congr fun z hz => ?_
    have e := o.2.2 z (Finset.mem_union_right _ hz)
    conv_lhs => rw [← e, ← o.2.1]
    exact τ.injective.eq_iff
  let κV : D.normalCore →* D.normalCore := ((κ : Q →* Q).comp D.normalCore.subtype).codRestrict _
    fun w => (kV ⟨w, D.normalCore_le w.2⟩).2 w.2
  have hκV : ∀ v, (κV v : Q) = κ v := fun _ => rfl
  let μ : MulAut D.normalCore := MulEquiv.ofBijective κV ⟨fun x y e => Subtype.ext (κ.injective (congrArg Subtype.val e)), fun v => by
    obtain ⟨x, hx⟩ := κ'.surjective ⟨v, D.normalCore_le v.2⟩
    have e : κ x = v := by rw [← hκ, hx]
    exact ⟨⟨x, (kV x).1 (e ▸ v.2)⟩, Subtype.ext e⟩⟩
  have hμ : ∀ v, (μ v : Q) = κ v := fun _ => rfl
  refine ⟨T1.af u * τ, τ, μ, ⟨fun c => ?_, fun v (z : T1.KK) => ?_, fun z hz => ?_⟩, ⟨o.1, fun v (z : T1.KK) => ?_, fun z hz => ?_⟩, trivial⟩
  · exact (congrArg (T1.af u) (o.1 c)).trans (T1.lin.1 _ _)
  · show T1.af u (τ (T1.af (normalCoreConjHom D d v) z)) = T1.af (normalCoreConjHom D d (μ v)) (T1.af u (τ z))
    have : u * κ' (normalCoreConjHom D d v) = normalCoreConjHom D d (μ v) * u := Subtype.ext (by
      simp only [Subgroup.coe_mul, hκ, coe_normalCoreConjHom_apply, hμ, eu, map_mul, map_inv]
      group)
    rw [o.2.1, ← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul, this]
  · show T1.af u (τ z) = z
    rw [o.2.2 z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))]
    exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hu z) hz
  · show τ (T1.af (normalCoreConjHom D 1 v) z) = T1.af (normalCoreConjHom D 1 (μ v)) (τ z)
    have : κ' (normalCoreConjHom D 1 v) = normalCoreConjHom D 1 (μ v) := Subtype.ext (by simp [hκ, coe_normalCoreConjHom_apply, hμ])
    rw [o.2.1, this]
  · exact o.2.2 z (Finset.mem_union_left _ (Finset.mem_union_right _ hz))

theorem allActionExtension_of_schreier (sch : allFreeProPSchreier) (res : allTowerRestriction) (cfx : allFreeTowerIsLargest) : allActionExtension := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ r K _ _ _ fr sp D T1 hD mx hst
  have hι := (inH.emb p k K sp).1
  have hV := isOpen_normalCore_of_isOpen₆ D hD
  have : CompactSpace D := isCompact_iff_compactSpace.1 (D.isClosed_of_isOpen hD).isCompact
  have hW : IsOpen (D.normalCore.subgroupOf D : Set D) := hV.preimage continuous_subtype_val
  obtain ⟨tf, -, sr⟩ := sch p Q r fr
  have hT := (cfx p k D _ (sr D hD) hι T1 mx).1
  choose θ hθ using fun d => exists_algHom_intertwining_conj D T1 sp hD hT d fun B N => hst B N d
  have cp : ∀ d e (η : T1.KK →ₐ[k] T1.KK), (∀ v z, η (T1.af (normalCoreConjHom D 1 v) z) = T1.af (normalCoreConjHom D e v) (η z)) →
      ∀ v z, (θ d).comp η (T1.af (normalCoreConjHom D 1 v) z) = T1.af (normalCoreConjHom D (d * e) v) ((θ d).comp η z) := fun d e η h v z => by
    show θ d (η _) = T1.af _ (θ d (η z))
    have h1 : normalCoreConjHom D e v = normalCoreConjHom D 1 (MulAut.conjNormal e v) := Subtype.ext (by simp [coe_normalCoreConjHom_apply])
    have h2 : normalCoreConjHom D (d * e) v = normalCoreConjHom D d (MulAut.conjNormal e v) := Subtype.ext (by simp [coe_normalCoreConjHom_apply, mul_assoc])
    rw [h, h1, hθ, h2]
  have iv : ∀ d (η : T1.KK →ₐ[k] T1.KK), (∀ v z, η (T1.af (normalCoreConjHom D 1 v) z) = T1.af (normalCoreConjHom D d v) (η z)) →
      ∀ z, θ d⁻¹ (η z) = z := fun d η h => eq_self_of_commutes_openSubgroup hι T1 hT hW ((θ d⁻¹).comp η) fun v hv z => by
    obtain ⟨w, rfl⟩ : v ∈ (normalCoreConjHom D 1).range := by rw [normalCoreConjHom_range]; exact hv
    rw [cp _ _ _ h, inv_mul_cancel]
  have uq : ∀ d (η : T1.KK →ₐ[k] T1.KK), (∀ v z, η (T1.af (normalCoreConjHom D 1 v) z) = T1.af (normalCoreConjHom D d v) (η z)) →
      ∀ z, θ d z = η z := fun d η h z => (θ d⁻¹).injective ((iv d _ (hθ d) z).trans (iv d η h z).symm)
  have bj : ∀ d, Function.Bijective (θ d : T1.KK →+* T1.KK) := fun d => ⟨RingHom.injective _, fun z => ⟨θ d⁻¹ z, by
    have := iv d⁻¹ _ (hθ _) z
    rwa [inv_inv] at this⟩⟩
  let af : Q →* RingAut T1.KK := MonoidHom.mk' (fun d => RingEquiv.ofBijective _ (bj d)) fun d e =>
    RingEquiv.ext (uq _ _ (cp d e _ (hθ e)))
  obtain ⟨T0, e, he⟩ := exists_tower_of_linear_action_extension tf D hD T1 af (fun d => (θ d).commutes) fun d => RingEquiv.ext
    (uq d { (T1.af d).toRingHom with commutes' := T1.lin.1 d } fun v z => by
      have h1 : d * normalCoreConjHom D 1 v = normalCoreConjHom D d v * d := Subtype.ext (by simp [coe_normalCoreConjHom_apply])
      show T1.af d (T1.af _ z) = T1.af _ (T1.af d z)
      rw [← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul, h1])
  exact ⟨T0, e, ((res p k Q r fr hι D T0 hD).2 T1 e he).2 mx, he⟩

end ProPGrothendieck.FreeGroupTowers

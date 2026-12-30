import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.LevelGenerators

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {T : BranchedGaloisCover (Qb p) G} {X : Base p}

def actsOnTowerThrough (A : Arith X) (q : X.F →* G) (R : TowerInAlgebraicClosure₂ T) (σ : A.G1) (τ : RingAut (AlgebraicClosure R.M)) (u : X.F) : Prop :=
  (∀ c, τ (algebraMap (Qb p) _ c) = algebraMap (Qb p) _ ((σ : padicAbsGaloisGroup p) c)) ∧ ∃ t : RingAut T.KK, (∀ z, R.ι (t z) = τ (R.ι z)) ∧
    ∀ v z, t (T.af (q v) z) = T.af (q (u * A.ρ1 σ v * u⁻¹)) (t z)

theorem tower_embedding_algebraMap (R : TowerInAlgebraicClosure₂ T) (c : Qb p) : R.ι (algebraMap (Qb p) _ c) = algebraMap (Qb p) _ c := by
  rw [← R.j.commutes, R.ovr, ← IsScalarTower.algebraMap_apply]

theorem constant_action_unique (R : TowerInAlgebraicClosure₂ T) {τ : RingAut (AlgebraicClosure R.M)} {σ σ' : padicAbsGaloisGroup p}
    (h : ∀ c, τ (algebraMap (Qb p) _ c) = algebraMap (Qb p) _ (σ c)) (h' : ∀ c, τ (algebraMap (Qb p) _ c) = algebraMap (Qb p) _ (σ' c)) :
    σ = σ' := AlgEquiv.ext fun c => (algebraMap (Qb p) (AlgebraicClosure R.M)).injective ((h c).symm.trans (h' c))

variable {A : Arith X} {q : X.F →* G} {R : TowerInAlgebraicClosure₂ T}

theorem towerCocycle_inv_mul_mem (hk : q.ker ≤ D2 ⊤) {σ σ' : A.G1} {τ u u'} (h : actsOnTowerThrough A q R σ τ u) (h' : actsOnTowerThrough A q R σ' τ u') :
    u⁻¹ * u' ∈ Z2 X.F := by
  obtain rfl : σ = σ' := Subtype.ext (constant_action_unique R h.1 h'.1)
  obtain ⟨-, t, h1, h2⟩ := h
  obtain ⟨-, t', h1', h2'⟩ := h'
  obtain rfl : t = t' := RingEquiv.ext fun z => R.ι.injective ((h1 z).trans (h1' z).symm)
  intro y
  obtain ⟨v, rfl⟩ := (A.ρ1 σ).surjective y
  have e : q (u * A.ρ1 σ v * u⁻¹) = q (u' * A.ρ1 σ v * u'⁻¹) := T.inj (RingEquiv.ext fun z => by
    obtain ⟨z, rfl⟩ := t.surjective z
    rw [← h2, ← h2'])
  refine hk ?_
  have e' : u⁻¹ * u' * A.ρ1 σ v * (u⁻¹ * u')⁻¹ * (A.ρ1 σ v)⁻¹ =
      u⁻¹ * ((u' * A.ρ1 σ v * u'⁻¹) * (u * A.ρ1 σ v * u⁻¹)⁻¹) * u := by group
  rw [MonoidHom.mem_ker, e', map_mul, map_mul, map_mul, ← e, map_inv, map_inv, mul_inv_cancel, mul_one, inv_mul_cancel]

theorem actsOnTowerThrough_mul {σ σ' : A.G1} {τ τ' u u'} (h : actsOnTowerThrough A q R σ τ u) (h' : actsOnTowerThrough A q R σ' τ' u') :
    actsOnTowerThrough A q R (σ * σ') (τ * τ') (u * A.ρ1 σ u') := by
  obtain ⟨h0, t, h1, h2⟩ := h
  obtain ⟨h0', t', h1', h2'⟩ := h'
  refine ⟨fun c => ?_, t * t', fun z => ?_, fun v z => ?_⟩
  · show τ (τ' _) = _
    rw [h0', h0]; rfl
  · show R.ι (t (t' z)) = τ (τ' _)
    rw [h1, h1']
  · show t (t' _) = T.af _ (t (t' z))
    rw [h2', h2]
    congr 3
    simp only [map_mul, map_inv, MulAut.mul_apply]
    group

theorem actsOnTowerThrough_one (γ : GaM R.M) {u : X.F} (hu : q u = R.π γ) : actsOnTowerThrough A q R 1 γ.toRingEquiv u := by
  refine ⟨fun c => ?_, T.af (q u), fun z => ?_, fun v z => ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Qb p) R.M (AlgebraicClosure R.M) c]
    exact (γ.commutes _).trans (IsScalarTower.algebraMap_apply _ _ _ c).symm
  · rw [hu, R.eqv]; rfl
  · show (T.af (q u) * T.af (q v)) z = (T.af _ * T.af (q u)) z
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, map_one, MulAut.one_apply, inv_mul_cancel_right]

theorem exists_towerCocycle_mem_open [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {T' : BranchedGaloisCover (Qb p) G}
    (hM : Mea p T' A q) (hS : T.SmallAutomorphismsLiftToTowers p T' ℚ_[p] (Tr p)) (R : TowerInAlgebraicClosure₂ T) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) (hk : q.ker ≤ W) :
    ∃ B, ∀ σ τ, LiesOverAndFixes₂ p σ τ B → ∃ hσ : σ ∈ A.G1, ∃ u ∈ W, actsOnTowerThrough A q R ⟨σ, hσ⟩ τ u := by
  classical
  obtain ⟨hg, -, hc, hq, -, U, i, r, hU, hi, hr, hs, ho⟩ := hM
  have hV : IsOpen (W.map q : Set G) := by
    rw [← (hc.isClosedMap.isQuotientMap hc hq).isOpen_preimage, ← Subgroup.coe_comap, Subgroup.comap_map_eq_self hk]
    exact hW
  obtain ⟨B1, -, b2, b3⟩ := exists_finset_determining_map_up_to_subgroup T _ hV
  obtain ⟨BU, u1, -, u3⟩ := exists_finset_determining_map_up_to_subgroup U W hW
  have hj : Function.Injective i := i.toRingHom.injective
  obtain ⟨c, hcs⟩ := hS B1 (BU.preimage i hj.injOn)
  choose O hO hOr using ho
  obtain ⟨c', hc'⟩ := (openSubgroupsFiniteConstants_holds p).2 (A.G1 ⊓ ⨅ z ∈ BU, O z) (by
    simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact A.G1_open.inter (isOpen_biInter_finset fun z _ => hO z))
  refine ⟨B1.image R.ι ∪ (c ∪ c').image (algebraMap (Qb p) _), fun σ τ h => ?_⟩
  have hx : ∀ x ∈ c ∪ c', σ x = x := fun x hx => (algebraMap (Qb p) (AlgebraicClosure R.M)).injective
    ((h.1 x).symm.trans (h.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
  have hb : ∀ z ∈ B1, τ (R.ι z) = R.ι z := fun z hz => h.2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
  obtain ⟨hσ, hσ'⟩ := Subgroup.mem_inf.1 (hc' σ fun x m => hx x (Finset.mem_union_right _ m))
  simp only [Subgroup.mem_iInf] at hσ'
  obtain ⟨τ0, τ1, κ, o0, o1, -⟩ := hcs σ fun x m => hx x (Finset.mem_union_left _ m)
  obtain ⟨s, hsi⟩ := exists_ringAut_extending_to_full_tower p hg T' U hU q hq i hi hr σ.toRingEquiv τ1 κ _ o1
  obtain ⟨u, hu, eu⟩ := u3 σ (r ⟨σ, hσ⟩) s σ.surjective (hs ⟨σ, hσ⟩).1
    (fun x => by rw [← i.commutes, hsi, o1.1, i.commutes]) (fun z hz => hOr z _ (hσ' z hz)) fun y hy => by
      obtain ⟨z, rfl⟩ := (hr y).2 fun v hv => u1 y hy v (hk hv)
      rw [hsi, o1.2.2 z (Finset.mem_preimage.2 hy)]
  have hκ : ∀ v, κ (q v) = q (u * A.ρ1 ⟨σ, hσ⟩ v * u⁻¹) := fun v => T'.inj (RingEquiv.ext fun z => hj (by
    obtain ⟨z, rfl⟩ := τ1.surjective z
    rw [← o1.2.1, hi, ← hsi, ← hsi, hi, eu, eu, (hs ⟨σ, hσ⟩).2.1]
    show (U.af _ * U.af _) _ = (U.af _ * U.af u) _
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]))
  obtain ⟨t, ht⟩ := exists_ringAut_restrict_range R.ι τ ((towerMapsRestrictExtend_holds (Qb p) G T T R R).2.1 τ τ0 κ o0.2.1 fun m =>
    b2 _ (τ.toRingHom.comp R.ι) (R.ι.comp τ0.toRingHom) (fun x => by
      show τ (R.ι _) = R.ι (τ0 _)
      rw [o0.1, tower_embedding_algebraMap, tower_embedding_algebraMap, h.1]) (fun z hz => by
      show τ (R.ι _) = R.ι (τ0 _)
      rw [o0.2.2 z hz, hb z hz]) _ fun d _ => (R.fix _).1 ⟨m, rfl⟩ d)
  obtain ⟨_, ⟨w, hw, rfl⟩, ew⟩ := b3 σ τ0 t σ.surjective o0.1
    (fun x => R.ι.injective (by rw [ht, tower_embedding_algebraMap, tower_embedding_algebraMap, h.1])) o0.2.2 fun z hz => R.ι.injective (by rw [ht, hb z hz])
  refine ⟨hσ, w * u, W.mul_mem hw hu, h.1, t, ht, fun v z => ?_⟩
  rw [ew, ew, o0.2.1, hκ]
  show (T.af _ * T.af _) _ = (T.af _ * T.af (q w)) _
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
  congr 3
  group

theorem sr_main : compactGroupFourthProperty := by
  intro p _ G _ _ _ _ _ _ T T' X A q R hM hS
  have hk : q.ker ≤ D2 ⊤ := hM.2.2.2.2.1
  have hq : Function.Surjective q := hM.2.2.2.1
  have ch : ∀ τ : RingAut (AlgebraicClosure R.M), ∃ u : X.F, (∀ σ u', actsOnTowerThrough A q R σ τ u' → actsOnTowerThrough A q R σ τ u) ∧
      ∀ γ : GaM R.M, γ.toRingEquiv = τ → q u = R.π γ := fun τ => by
    have e : ∀ σ σ' u u', actsOnTowerThrough A q R σ τ u → actsOnTowerThrough A q R σ' τ u' → actsOnTowerThrough A q R σ' τ u := fun σ σ' u u' h h' => by
      obtain rfl : σ = σ' := Subtype.ext (constant_action_unique R h.1 h'.1)
      exact h
    by_cases h : ∃ γ : GaM R.M, γ.toRingEquiv = τ
    · obtain ⟨γ, rfl⟩ := h
      obtain ⟨u, hu⟩ := hq (R.π γ)
      refine ⟨u, fun σ u' => e _ _ _ _ (actsOnTowerThrough_one γ hu), fun γ' h => ?_⟩
      obtain rfl : γ' = γ := AlgEquiv.ext fun z => RingEquiv.congr_fun h z
      exact hu
    by_cases h' : ∃ σ u, actsOnTowerThrough A q R σ τ u
    · obtain ⟨σ, u, hu⟩ := h'
      exact ⟨u, fun σ u' => e _ _ _ _ hu, fun γ' h2 => (h ⟨γ', h2⟩).elim⟩
    · exact ⟨1, fun σ u' h2 => (h' ⟨σ, u', h2⟩).elim, fun γ' h2 => (h ⟨γ', h2⟩).elim⟩
  choose Φ h1 h2 using ch
  obtain ⟨B, hB⟩ := exists_towerCocycle_mem_open hM hS R ⊤ (by simp) le_top
  refine ⟨Φ, B, ⟨fun σ σ' τ τ' h h' => ?_, fun W hW hZ => ?_⟩, fun γ => h2 _ γ rfl⟩
  · obtain ⟨_, u, -, hu⟩ := hB _ _ h
    obtain ⟨_, u', -, hu'⟩ := hB _ _ h'
    have m := actsOnTowerThrough_mul (h1 _ _ _ hu) (h1 _ _ _ hu')
    exact ⟨_, towerCocycle_inv_mul_mem hk m (h1 _ _ _ m), (mul_inv_cancel_left _ _).symm⟩
  · obtain ⟨B', hB'⟩ := exists_towerCocycle_mem_open hM hS R W hW fun n hn => hZ fun y => hk (by
      rw [MonoidHom.mem_ker] at hn ⊢
      simp [hn])
    refine ⟨B', fun σ τ h => ?_⟩
    obtain ⟨_, u, hu, g⟩ := hB' _ _ h
    have := W.mul_mem hu (hZ (towerCocycle_inv_mul_mem hk g (h1 _ _ _ g)))
    rwa [mul_inv_cancel_left] at this
end ProPGrothendieck.MetabelianQuotients

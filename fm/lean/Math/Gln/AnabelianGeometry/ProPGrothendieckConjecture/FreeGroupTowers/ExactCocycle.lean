import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.TowerCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.TowerRestriction

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb chi form)
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {T : BranchedGaloisCover (Qb p) G} {G1 : Subgroup (padicAbsGaloisGroup p)}

def actsBySection (s : G1 →* RingAut T.KK) (R : TowerInAlgebraicClosure₂ T) (σ : G1) (τ : RingAut (AlgebraicClosure R.M)) (u : G) : Prop :=
  (∀ c, τ (algebraMap (Qb p) _ c) = algebraMap (Qb p) _ ((σ : padicAbsGaloisGroup p) c)) ∧ ∀ z, τ (R.ι z) = R.ι (T.af u (s σ z))

variable {ρ1 : G1 →* MulAut G} {s : G1 →* RingAut T.KK} {R : TowerInAlgebraicClosure₂ T} {B : Finset T.KK}

theorem actsBySection_unique {σ σ' τ u u'} (h : actsBySection s R σ τ u) (h' : actsBySection s R σ' τ u') : u = u' := by
  obtain rfl : σ = σ' := Subtype.ext (constant_action_unique R h.1 h'.1)
  refine T.inj (RingEquiv.ext fun z => R.ι.injective ?_)
  obtain ⟨z, rfl⟩ := (s σ).surjective z
  rw [← h.2, h'.2]

theorem actsBySection_mul (hs : IsContinuousActionFixing p T ρ1 s B) {σ σ' τ τ' u u'} (h : actsBySection s R σ τ u) (h' : actsBySection s R σ' τ' u') :
    actsBySection s R (σ * σ') (τ * τ') (u * ρ1 σ u') := by
  refine ⟨fun c => ?_, fun z => ?_⟩
  · show τ (τ' _) = _
    rw [h'.1, h.1]; rfl
  · show τ (τ' _) = _
    rw [h'.2, h.2, (hs.1 σ).2.1, map_mul, map_mul]; rfl

theorem actsBySection_one_galois (γ : GaM R.M) : actsBySection s R 1 γ.toRingEquiv (R.π γ) := by
  refine ⟨fun c => ?_, fun z => ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Qb p) R.M (AlgebraicClosure R.M) c]
    exact (γ.commutes _).trans (IsScalarTower.algebraMap_apply _ _ _ c).symm
  · rw [R.eqv, map_one]; rfl

theorem weightOne_add_algebraMap_mul {V : Subgroup G} {w w' : G → ℂ_[p]} (a : Qb p) (h : HasWeightOneOn p T V w) (h' : HasWeightOneOn p T V w') :
    HasWeightOneOn p T V fun v => w v + algebraMap (Qb p) ℂ_[p] a * w' v := by
  classical
  obtain ⟨h1, h2, B, h3⟩ := h
  obtain ⟨h1', h2', B', h3'⟩ := h'
  refine ⟨h1.add (continuousOn_const.mul h1'), fun v hv v' hv' => ?_, insert (algebraMap (Qb p) T.KK a) (B ∪ B'), fun σ τ κ o v hv => ?_⟩
  · simp only [h2 v hv v' hv', h2' v hv v' hv']; ring
  · have e : σ a = a := (algebraMap (Qb p) T.KK).injective ((o.1 a).symm.trans (o.2.2 _ (Finset.mem_insert_self _ _)))
    have e1 := h3 σ τ κ ⟨o.1, o.2.1, fun z hz => o.2.2 z (by simp [hz])⟩ v hv
    have e2 := h3' σ τ κ ⟨o.1, o.2.1, fun z hz => o.2.2 z (by simp [hz])⟩ v hv
    have e3 : σ • algebraMap (Qb p) ℂ_[p] a = algebraMap (Qb p) ℂ_[p] (σ a) := (CrossedProductTowers.OM.algebraMap_galois_apply_eq_smul σ a).symm
    have e4 : ∀ x y z : ℂ_[p], σ • (x + y * z) = σ • x + σ • y * σ • z := fun x y z =>
      (smul_add σ x _).trans (congrArg _ (smul_mul' σ y z))
    simp only [e1, e2, e4, e3, e]; ring

theorem form_eq_sum_smul_of_eq_sum {δ} (hD : Del p T δ) {V : Subgroup G} (hV : IsOpen (V : Set G)) {m : ℕ} {w : Fin m → G → ℂ_[p]} (hw : ∀ j, HasWeightOneOn p T V (w j))
    {u : G → ℂ_[p]} (hu : HasWeightOneOn p T V u) (a : Fin m → Qb p) (e : ∀ v ∈ V, u v = ∑ j, algebraMap (Qb p) ℂ_[p] (a j) * w j v) :
    δ V u = ∑ j, a j • δ V (w j) := by
  have k : ∀ S : Finset (Fin m), HasWeightOneOn p T V (fun v => u v - ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) ∧
      δ V (fun v => u v - ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) = δ V u - ∑ j ∈ S, a j • δ V (w j) := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using hu
    | insert j S hj ih =>
      have f : (fun v => u v - ∑ j ∈ insert j S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) = fun v =>
          (u v - ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) + algebraMap (Qb p) ℂ_[p] (-a j) * w j v := funext fun v => by
        rw [Finset.sum_insert hj, map_neg]; ring
      rw [f]
      refine ⟨weightOne_add_algebraMap_mul _ ih.1 (hw j), ?_⟩
      rw [((hD V hV).1 _ ih.1).2.2.1 _ _ (hw j), ih.2, Finset.sum_insert hj, neg_smul]; ring
  exact sub_eq_zero.1 ((k .univ).2.symm.trans (((hD V hV).1 _ (k .univ).1).2.1.2 fun v hv => sub_eq_zero.2 (e v hv)))

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem exists_actsBySection_mem_open (hG : IsOpen (G1 : Set (padicAbsGaloisGroup p))) (hs : IsContinuousActionFixing p T ρ1 s B) (R : TowerInAlgebraicClosure₂ T) (W : Subgroup G) (hW : IsOpen (W : Set G)) :
    ∃ B', ∀ σ τ, LiesOverAndFixes₂ p σ τ B' → ∃ hσ : σ ∈ G1, ∃ u ∈ W, actsBySection s R ⟨σ, hσ⟩ τ u := by
  classical
  obtain ⟨B1, -, b2, b3⟩ := exists_finset_determining_map_up_to_subgroup T _ hW
  choose O hO hOr using hs.2
  obtain ⟨c, hc⟩ := (openSubgroupsFiniteConstants_holds p).2 (G1 ⊓ ⨅ z ∈ B1, O z) (by
    simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hG.inter (isOpen_biInter_finset fun z _ => hO z))
  refine ⟨B1.image R.ι ∪ c.image (algebraMap (Qb p) _), fun σ τ h => ?_⟩
  have hb : ∀ z ∈ B1, τ (R.ι z) = R.ι z := fun z hz => h.2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
  obtain ⟨hσ, hσ'⟩ := Subgroup.mem_inf.1 (hc σ fun x hx => (algebraMap (Qb p) (AlgebraicClosure R.M)).injective
    ((h.1 x).symm.trans (h.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))))
  simp only [Subgroup.mem_iInf] at hσ'
  have o := hs.1 ⟨σ, hσ⟩
  have o2 : ∀ z ∈ B1, s ⟨σ, hσ⟩ z = z := fun z hz => hOr z _ (hσ' z hz)
  obtain ⟨t, ht⟩ := exists_ringAut_restrict_range R.ι τ ((towerMapsRestrictExtend_holds (Qb p) G T T R R).2.1 τ _ _ o.2.1 fun m =>
    b2 _ (τ.toRingHom.comp R.ι) (R.ι.comp (s ⟨σ, hσ⟩).toRingHom) (fun x => by
      show τ (R.ι _) = R.ι (s _ _)
      rw [o.1, tower_embedding_algebraMap, tower_embedding_algebraMap, h.1]) (fun z hz => by
      show τ (R.ι _) = R.ι (s _ _)
      rw [o2 z hz, hb z hz]) _ fun d _ => (R.fix _).1 ⟨m, rfl⟩ d)
  obtain ⟨w, hw, ew⟩ := b3 σ _ t σ.surjective o.1
    (fun x => R.ι.injective (by rw [ht, tower_embedding_algebraMap, tower_embedding_algebraMap, h.1])) o2 fun z hz => R.ι.injective (by rw [ht, hb z hz])
  exact ⟨hσ, w, hw, h.1, fun z => by rw [← ew, ht]⟩

theorem exists_exact_cocycle (hG : IsOpen (G1 : Set (padicAbsGaloisGroup p))) (hs : IsContinuousActionFixing p T ρ1 s B) (R : TowerInAlgebraicClosure₂ T) :
    ∃ (Φ : RingAut (AlgebraicClosure R.M) → G) (B' : Finset (AlgebraicClosure R.M)),
      (∀ (σ : G1) σ' τ τ', LiesOverAndFixes₂ p σ τ B' → LiesOverAndFixes₂ p σ' τ' B' → Φ (τ * τ') = Φ τ * ρ1 σ (Φ τ')) ∧
      (∀ W : Subgroup G, IsOpen (W : Set G) → ∃ B', ∀ σ τ, LiesOverAndFixes₂ p σ τ B' → Φ τ ∈ W) ∧ ∀ γ : GaM R.M, Φ γ.toRingEquiv = R.π γ := by
  have ch : ∀ τ : RingAut (AlgebraicClosure R.M), ∃ u : G, ∀ σ u', actsBySection s R σ τ u' → u = u' := fun τ => by
    by_cases h : ∃ σ u, actsBySection s R σ τ u
    · obtain ⟨σ, u, hu⟩ := h
      exact ⟨u, fun _ _ => actsBySection_unique hu⟩
    · exact ⟨1, fun σ u' h2 => (h ⟨σ, u', h2⟩).elim⟩
  choose Φ h1 using ch
  obtain ⟨B', hB⟩ := exists_actsBySection_mem_open hG hs R ⊤ (by simp)
  refine ⟨Φ, B', fun σ σ' τ τ' h h' => ?_, fun W hW => ?_, fun γ => h1 _ _ _ (actsBySection_one_galois γ)⟩
  · obtain ⟨_, u, -, hu⟩ := hB _ _ h
    obtain ⟨_, u', -, hu'⟩ := hB _ _ h'
    rw [h1 _ _ _ hu, h1 _ _ _ hu', h1 _ _ _ (actsBySection_mul hs hu hu')]
  · obtain ⟨B', hB'⟩ := exists_actsBySection_mem_open hG hs R W hW
    refine ⟨B', fun σ τ h => ?_⟩
    obtain ⟨_, u, hu, g⟩ := hB' _ _ h
    rwa [h1 _ _ _ g]

def transportPresentation {T' : BranchedGaloisCover (Qb p) G} (R : TowerInAlgebraicClosure₂ T) (e : T.KK ≃ₐ[Qb p] T'.KK) (he : ∀ d z, e (T.af d z) = T'.af d (e z)) : TowerInAlgebraicClosure₂ T' :=
  have fix : ∀ z, z ∈ Set.range (e.toAlgHom.comp R.j) ↔ ∀ d, T'.af d z = z := fun z => by
    obtain ⟨z, rfl⟩ := e.surjective z
    simp only [← he, e.injective.eq_iff, ← R.fix]
    exact exists_congr fun _ => e.injective.eq_iff
  { M := R.M
    j := e.toAlgHom.comp R.j
    ι := R.ι.comp e.symm.toRingEquiv.toRingHom
    π := R.π
    rng := IntermediateField.ext fun z => ((fix z).trans (by simp)).trans ((ga_holds₂ (Qb p) G T').1 ⊤ z).symm
    fix := fix
    ovr := fun m => (congrArg R.ι (e.symm_apply_apply _)).trans (R.ovr m)
    cont := R.cont
    surj := R.surj
    eqv := fun γ z => by
      obtain ⟨z, rfl⟩ := e.surjective z
      show R.ι (e.symm _) = γ (R.ι (e.symm _))
      rw [← he, e.symm_apply_apply, e.symm_apply_apply, R.eqv]
    img := fun w => Iff.trans ⟨fun ⟨z, h⟩ => ⟨_, h⟩, fun ⟨z, h⟩ => ⟨e z, (congrArg R.ι (e.symm_apply_apply _)).trans h⟩⟩ (R.img w) }
end ProPGrothendieck.FreeGroupTowers

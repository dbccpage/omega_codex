import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.IntegralElements

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
theorem isAlgebraic_of_transcendenceBasis_mem {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {d : ℕ} {t : Fin d → Ω} (tb : IsTranscendenceBasis (Qb p) t) (F : Subfield Ω)
    (h1 : ∀ l, t l ∈ F) (h2 : ∀ c : ℚ_[p], algebraMap (Qb p) Ω (algebraMap _ _ c) ∈ F) : Algebra.IsAlgebraic F Ω := by
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have tb := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ_[p] (Qb p)).2 tb
  have st : ∀ z ∈ Algebra.adjoin ℚ_[p] (Set.range t), RingHom.id Ω z ∈ F := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem x m => obtain ⟨l, rfl⟩ := m; exact h1 l
    | algebraMap c => exact h2 c
    | add x y _ _ a b => exact add_mem a b
    | mul x y _ _ a b => exact mul_mem a b
  exact ⟨fun z => (tb.isAlgebraic.1 z).ringHom_of_comp_eq ((RingHom.id Ω).restrict _ F st) (RingHom.id Ω)
    (fun a b e => Subtype.ext (congrArg Subtype.val e :)) (RingHom.ext fun _ => rfl)⟩
theorem BC_of_B0 : B0 → BaseChangeOfConstants := by
  classical
  intro h0 p _ Y E _ _ _ _ _ _ j κ W hc hi hn ι hf
  obtain ⟨Ω, _, _, _, i, y, tb, b1, b2, b3⟩ := h0 p Y E j κ W hc hi hn ι
  obtain ⟨G, hG⟩ : (adjoin ℚ_[p] (Set.range fun c : W.K => ι (algebraMap _ _ c))).FG := essFiniteType_iff.1 inferInstance
  let S : Finset Ω := W.S.image i ∪ G.image (algebraMap _ Ω)
  let F : Subfield Ω := Subfield.closure (Set.range (i ∘ W.t) ∪ S ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) Ω (algebraMap _ _ c))
  have f1 : ∀ l, (i ∘ W.t) l ∈ F := fun l => Subfield.subset_closure (.inl (.inl ⟨l, rfl⟩))
  have f2 : ∀ c : ℚ_[p], algebraMap (Qb p) Ω (algebraMap _ _ c) ∈ F := fun c => Subfield.subset_closure (.inr ⟨c, rfl⟩)
  have f3 : ∀ c : W.K, i (algebraMap _ _ c) ∈ F := fun c => by
    have : ι (algebraMap _ _ c) ∈ adjoin ℚ_[p] (G : Set (Qb p)) := hG ▸ subset_adjoin _ _ ⟨c, rfl⟩
    rw [b1]
    refine (Subfield.closure_le (t := F.comap (algebraMap (Qb p) Ω))).2 ?_ this
    rintro z (⟨a, rfl⟩ | hz)
    · exact f2 a
    · exact Subfield.subset_closure (.inl (.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))))
  have f4 : ∀ z ∈ adjoin W.K (Set.range W.t ∪ W.S), i z ∈ F := fun z hz => by
    refine (Subfield.closure_le (t := F.comap i)).2 ?_ hz
    rintro z (⟨a, rfl⟩ | ⟨l, rfl⟩ | hz)
    · exact f3 a
    · exact f1 l
    · exact Subfield.subset_closure (.inl (.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))))
  have al := isAlgebraic_of_transcendenceBasis_mem tb F f1 f2
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) Ω).injective
  have : IsAlgClosure F Ω := ⟨inferInstance, al⟩
  obtain ⟨r, r1, r2⟩ := exists_continuous_restriction_to_constants₃ (p := p) (F := F) (Ω := Ω) fun c => ⟨⟨_, f2 c⟩, rfl⟩
  let H : Subgroup ((Ω ≃ₐ[F] Ω) × E) :=
    { carrier := {g | ∀ z, g.1 (i z) = i (W.Φ g.2 z)}
      one_mem' := fun z => by simp
      mul_mem' := fun {a b} ha hb z => by
        rw [Prod.fst_mul, Prod.snd_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hb, ha]
      inv_mem' := fun {a} ha z => a.1.injective (by
        rw [ha, Prod.fst_inv, Prod.snd_inv, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one]; rfl) }
  have lc : ∀ z, IsLocallyConstant fun e => W.Φ e z := fun z => by
    refine (IsLocallyConstant.iff_exists_open _).2 fun e => ⟨(fun a => e⁻¹ * a) ⁻¹' {a | W.Φ a z = z}, (W.opn z).preimage (by fun_prop), by simp, fun a ha => ?_⟩
    have : W.Φ e (W.Φ (e⁻¹ * a) z) = W.Φ e z := congrArg _ ha
    rwa [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left] at this
  have cl : IsClosed (H : Set ((Ω ≃ₐ[F] Ω) × E)) := by
    have : (H : Set ((Ω ≃ₐ[F] Ω) × E)) = ⋂ z, (fun g => (g.1 (i z), W.Φ g.2 z)) ⁻¹' {q | q.1 = i q.2} := by
      ext g
      simp only [Set.mem_iInter]
      rfl
    rw [this]
    refine isClosed_iInter fun z => ⟨?_⟩
    exact (((isLocallyConstant_algEquiv_apply₂ (i z)).comp_continuous continuous_fst).prodMk ((lc z).comp_continuous continuous_snd)) _ᶜ
  obtain ⟨Z, π, z1, z2, z3⟩ := exists_action_of_closed_correspondence j κ hc hi hn r r1 H cl (fun q z => by simp [W.trivialOnSurfaceGroup]) (fun s => b3 s.toRingEquiv fun z hz => s.commutes ⟨_, f4 z hz⟩)
    fun a ha => W.un ⊥ bot_ne_top a fun u v e => by
      have : v = u := Subtype.ext (e.trans (i.injective (ha u)).symm)
      rw [this, sub_self]; exact zero_mem _
  have pr : ∀ e c, π e (algebraMap (Qb p) Ω c) = algebraMap _ Ω (Z.pr e c) := fun e c => by rw [z2, r2]
  have hA : ∀ e, ∀ a ∈ CoordinateIntegralClosure (Qb p) (i ∘ W.t), π e a ∈ CoordinateIntegralClosure (Qb p) (i ∘ W.t) := fun e a ha => by
    have := map_mem_integralElements_comp (i ∘ W.t) (π e : Ω →+* Ω) (Z.pr e) (pr e) a ha
    rwa [show (π e : Ω →+* Ω) ∘ (i ∘ W.t) = i ∘ W.t from funext fun l => (π e).commutes ⟨_, f1 l⟩] at this
  have iA := map_mem_integralElements_comp W.t i _ b1
  let V : HigherBaseExtension Z :=
    { Ω := Ω, F := F, d := W.d, t := i ∘ W.t, S := S, π := π
      De := fun x =>
        { carrier := {e | MovesPointTo₃ (π e) (Z.pr e) x x}
          one_mem' := fun a b e => by rw [show b = a from Subtype.ext (by simpa using e)]; simp
          mul_mem' := fun {a b} ha hb => mv_comp₂ (hA b) hb ha (by simp) (by simp)
          inv_mem' := fun {a} ha => mv_symm₂ ha (by simp) (by simp) }
      tb := tb
      con := z1
      gen := F.fieldRange_subtype
      pr := pr
      de := fun _ _ => Iff.rfl
      unr := fun x e he h1 => by
        obtain ⟨a, ha, hk⟩ := z3 e
        rw [hk]
        refine W.un (RingHom.ker ((x : CoordinateIntegralClosure (Qb p) (i ∘ W.t) →+* Qb p).comp (i.restrict _ _ iA))) (RingHom.ker_ne_top _) a fun u v h => ?_
        rw [RingHom.sub_mem_ker_iff]
        have := he ⟨_, iA _ u.2⟩ ⟨_, iA _ v.2⟩ ((congrArg i h).trans (ha u).symm)
        rw [h1] at this
        exact this }
  exact ⟨Z, V, i, y, b1, Set.range_comp i W.t, b2, z3⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase

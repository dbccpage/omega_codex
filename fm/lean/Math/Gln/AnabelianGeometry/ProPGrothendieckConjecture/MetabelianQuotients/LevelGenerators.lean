import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)

theorem exists_finset_determining_map_up_to_subgroup {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (T : BranchedGaloisCover k Q) (V : Subgroup Q) (hV : IsOpen (V : Set Q)) :
    ∃ B : Finset T.KK, (∀ z ∈ B, ∀ d ∈ V, T.af d z = z) ∧
      (∀ (Ω : Type) [Field Ω] (f f' : T.KK →+* Ω), (∀ c, f (algebraMap k _ c) = f' (algebraMap k _ c)) → (∀ z ∈ B, f z = f' z) →
        ∀ z, (∀ d ∈ V, T.af d z = z) → f z = f' z) ∧
      ∀ (σ : k → k) (τ τ' : RingAut T.KK), Function.Surjective σ → (∀ c, τ (algebraMap k _ c) = algebraMap k _ (σ c)) →
        (∀ c, τ' (algebraMap k _ c) = algebraMap k _ (σ c)) → (∀ z ∈ B, τ z = z) → (∀ z ∈ B, τ' z = z) →
        ∃ d ∈ V, ∀ z, τ' z = T.af d (τ z) := by
  obtain ⟨hm, hG, -, -⟩ := ga_holds₂ k Q T
  obtain ⟨⟨n, _, _, _, -⟩, -, hg⟩ := hG V hV
  have h1 : Algebra.EssFiniteType k (RatFunc k) :=
    IntermediateField.fg_top_iff.1 ⟨{RatFunc.X}, by rw [Finset.coe_singleton]; exact RatFunc.adjoin_X⟩
  obtain ⟨B, hB⟩ := IntermediateField.essFiniteType_iff.1
    (Algebra.EssFiniteType.comp k (RatFunc k) (fx k T.af V))
  have e : ∀ (Ω : Type) [Field Ω] (f f' : T.KK →+* Ω), (∀ c, f (algebraMap k _ c) = f' (algebraMap k _ c)) →
      (∀ z ∈ B, f z = f' z) → ∀ z, (∀ d ∈ V, T.af d z = z) → f z = f' z := by
    intro Ω _ f f' h h' z hz
    rw [← hm, ← hB] at hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => exact h' x hx
    | algebraMap x => exact h x
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  refine ⟨B, fun z hz => (hm V z).1 (hB ▸ IntermediateField.subset_adjoin _ _ hz), e, fun σ τ τ' hs h h' hb hb' => ?_⟩
  obtain ⟨d, hd, hu⟩ := hg (τ.symm.trans τ') fun z hz =>
    e _ (τ.symm.trans τ' : T.KK ≃+* T.KK) (RingHom.id _) (fun c => by
      obtain ⟨c, rfl⟩ := hs c
      show τ' (τ.symm _) = _
      rw [← h, τ.symm_apply_apply, h', h]; rfl) (fun z hz => by
      show τ' (τ.symm z) = z
      conv_lhs => rw [← hb z hz, τ.symm_apply_apply, hb' z hz]) z ((hm _ _).1 hz)
  refine ⟨d, hd, fun z => ?_⟩
  rw [← hu]
  show _ = τ' (τ.symm (τ z))
  rw [τ.symm_apply_apply]

theorem exists_ringAut_extending_to_full_tower (p : ℕ) [Fact p.Prime] {G Q : Type} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)} (hS : IsOddProPSurfaceGroup p a b)
    (T : BranchedGaloisCover (Qb p) G) (U : BranchedGaloisCover (Qb p) Q) (hU : U.IsFreeOnPlacesWithGenus g) (q : Q →* G) (hq : Function.Surjective q) (i : T.KK →ₐ[Qb p] U.KK)
    (hi : ∀ v z, i (T.af (q v) z) = U.af v (i z)) (hr : ∀ y, y ∈ Set.range i ↔ ∀ v ∈ q.ker, U.af v y = y)
    (σ : Qb p ≃+* Qb p) (τ : RingAut T.KK) (κ : MulAut G) (B : Finset T.KK) (h : T.LiesOverWithActionFixing σ τ κ B) :
    ∃ s : RingAut U.KK, ∀ z, s (i z) = i (τ z) := by
  obtain ⟨R⟩ := (rep_of p (Qb p) Q U).1
  have hj : Function.Injective i := i.toRingHom.injective
  let e : T.KK →+* AlgebraicClosure R.M := R.ι.comp i
  let _ : Algebra T.KK (AlgebraicClosure R.M) := e.toAlgebra
  choose t ht using fun m : R.M => (hr (R.j m)).2 fun v _ => (R.fix _).1 ⟨m, rfl⟩ v
  let j : R.M →+* T.KK :=
    { toFun := t
      map_one' := hj (by rw [ht, map_one, map_one])
      map_mul' := fun x y => hj (by rw [ht, map_mul, map_mul, ht, ht])
      map_zero' := hj (by rw [ht, map_zero, map_zero])
      map_add' := fun x y => hj (by rw [ht, map_add, map_add, ht, ht]) }
  let _ : Algebra R.M T.KK := j.toAlgebra
  have : IsScalarTower R.M T.KK (AlgebraicClosure R.M) := IsScalarTower.of_algebraMap_eq fun m => by
    show _ = R.ι (i (t m))
    rw [ht, R.ovr]
  have : IsAlgClosure T.KK (AlgebraicClosure R.M) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := R.M) T.KK⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : RingAut (AlgebraicClosure R.M), ∀ z, Ψ (R.ι (i z)) = R.ι (i (τ z)) :=
    ⟨IsAlgClosure.equivOfEquiv _ _ τ, IsAlgClosure.equivOfEquiv_algebraMap _ _ τ⟩
  have hm := (ga_holds₂ (Qb p) Q U).1 ⊤
  have hf : ∀ w, w ∈ R.ι '' fx (Qb p) U.af ⊤ ↔ ∃ z, (∀ d, T.af d z = z) ∧ R.ι (i z) = w := fun w => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, rfl⟩ := (hr y).2 fun v _ => (hm y).1 hy v (Subgroup.mem_top _)
      refine ⟨z, fun d => hj ?_, rfl⟩
      obtain ⟨v, rfl⟩ := hq d
      exact (hi v z).trans ((hm _).1 hy v (Subgroup.mem_top _))
    · rintro ⟨z, hz, rfl⟩
      exact ⟨i z, (hm _).2 fun v _ => by rw [← hi, hz], rfl⟩
  have hk := fullTowerSemilinearStable_of p Q a b (rep_of p (Qb p) Q) hS U _ R.ι Ψ σ hU (fun c => by
    rw [← i.commutes, hΨ, h.1, i.commutes]) fun w => by
    rw [hf, hf]
    constructor
    · rintro ⟨z, hz, e⟩
      obtain ⟨z, rfl⟩ := τ.surjective z
      exact ⟨z, fun d => τ.injective (by rw [h.2.1, hz]), Ψ.injective (by rw [hΨ, e])⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨τ z, fun d => ?_, (hΨ z).symm⟩
      obtain ⟨d, rfl⟩ := κ.surjective d
      rw [← h.2.1, hz]
  obtain ⟨s, hs⟩ := exists_ringAut_restrict_range R.ι Ψ hk
  exact ⟨s, fun z => R.ι.injective (by rw [hs, hΨ])⟩
end ProPGrothendieck.MetabelianQuotients

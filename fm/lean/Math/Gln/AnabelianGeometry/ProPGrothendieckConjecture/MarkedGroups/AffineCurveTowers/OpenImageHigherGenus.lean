import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Existence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Defs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion Polynomial
open scoped Pointwise Classical
theorem hasOpenSymplecticImage_of_two_le_genus {p : ℕ} [Fact p.Prime] {X : SenTheoryCharts.ClosedCurveField p} {t : X.Ω} (hp : p ≠ 2) (ht : Transcendental (Qb p) t) {g : ℕ}
    {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {a b : Fin g → Q} {u : Multiplicative ℤ_[p] →* Q}
    {T : BranchedGaloisCover X.Ω Q} {P} {x y : fx X.Ω T.af ⊤} {B : Finset X.Ω} (hB : B = insert t (Finset.univ.image fun i : Fin (2 * g) => X.c ((i : ℕ) + 1))) (pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e)
    (f1 : SurfaceActionLimitTower.F1 p a b) (cu : Continuous u) (u1 : u (.ofAdd 1) = rel a b) (pu : IsRamifiedOnlyAtPuncture T g (rel a b) P) (y0 : y ≠ 0) (ey : y ^ 2 = ∏ b ∈ B, (x - algebraMap _ _ b)) (tp : X.Ω⟮x, y⟯ = ⊤)
    (rk : Module.finrank X.Ω⟮x⟯ (fx X.Ω T.af ⊤) = 2) (e1 : IsUnramifiedOutside₄ x B) (e2 : IsUnramifiedOutside₄ x⁻¹ (insert 0 (B.image (·⁻¹))))
    (lf : ∀ (σ : X.Ω ≃+* X.Ω) (u : ℤˣ), (∀ b ∈ B, σ b = b) → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ τ x = x ∧ τ y = (u : ℤ) • y.1)
    {E : Type} [Group E] {κ : E →* MulAut Q} {π : E →* X.Au} (rg : π.range = X.PointwiseFixingSubgroup {t}) (he : ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) {x.1, y.1}) :
    HasOpenSymplecticImage₂ p a b ![1] ((κ ·) '' {e | X.res (π e) = 1}) := by
  have hg := f1.1
  have cp := SurfaceGroupOuterActions.K.onePunctureCurves_CP_holds
  have qc := cappedTower_holds
  obtain ⟨-, -, -, oc, R, _, _, _, _, _, _, q, cq, sq, kq, pR, sf, fac, -⟩ := cp p Q g a b u hp (fun N h _ => pro ⟨N, h⟩) f1 cu u1
  obtain ⟨l, hl, -⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p R g _ _ (fun N h _ => pR ⟨N, h⟩) sf
  obtain ⟨l, m, cl, cm, o1⟩ : ∃ l m : R →* Multiplicative ℤ_[p], Continuous l ∧ Continuous m ∧ om p a b (l.comp q) (m.comp q) = 1 :=
    ⟨l (.inl ⟨0, by omega⟩), l (.inr ⟨0, by omega⟩), (hl _).1, (hl _).1, by
      have h1 := fun i k => (hl i).2 (.inl k)
      have h2 := fun i k => (hl i).2 (.inr k)
      simp only [Sum.elim_inl, Sum.elim_inr, Function.comp] at h1 h2
      simp [om, h1, h2]⟩
  obtain ⟨T₁, i, auxiliaryFullCondition, mp, lift⟩ := qc _ Q T R g _ P q (fun h => by simpa [o1] using (oc (.id _) 1 0 continuous_id (by simp [h])).2 (l.comp q) (m.comp q) (cl.comp cq) (cm.comp cq)) pu cq sq kq
  obtain ⟨ν, hν⟩ : ∃ ν : fx X.Ω T.af ⊤ ≃ₐ[X.Ω] fx X.Ω T₁.af ⊤, ∀ z, i (ν z) = z := ⟨((equivMap _ i).trans (equivOfEq mp)).symm, fun z => congrArg Subtype.val (((equivMap _ i).trans (equivOfEq mp)).apply_symm_apply _)⟩
  obtain ⟨ι₁, hι₁, ht2⟩ := exists_algHom_map_top_eq_fixedField T₁ ν
  have xy₁ : X.Ω⟮(ν x).1, (ν y).1⟯ = fx X.Ω T₁.af ⊤ := by rw [hι₁, hι₁, ← ht2, ← tp, adjoin_map, Set.image_pair]
  let Y : ClosedProPSurfaceGroup p := { Q := R, g := g, a := q ∘ a, b := q ∘ b, odd := hp, pro := pR, sf := sf }
  obtain ⟨Z, π₁, Φ, ta, rg₁, fz, N, oq⟩ := goodReduction_QO_holds p X Y T₁ t B (ν x) (ν y) ht hB auxiliaryFullCondition (by simpa using y0) (by simpa [hι₁] using congrArg ι₁ ey) xy₁
    (by rw [hι₁, ← ht2, ← Set.image_singleton, ← adjoin_map, relfinrank_map_map, relfinrank_top_right, rk]) (openImage_eo_holds p Y _ T₁ auxiliaryFullCondition _ _ (eo_map_algEquiv ν e1))
    (by simpa using openImage_eo_holds p Y _ T₁ auxiliaryFullCondition _ _ (eo_map_algEquiv ν e2)) fun σ w h => by
      obtain ⟨τ, κ, ov, t2, t3⟩ := lf σ w h
      obtain ⟨τ₁, κ₁, o, h'⟩ := (lift σ τ κ ov).2.2.1
      exact ⟨τ₁, κ₁, o, i.injective (by simp [h', hν, t2]), i.injective (by simp [h', hν, t3, -zsmul_eq_mul])⟩
  have lk := fun e => (he e).imp fun τ o => And.intro o (lift (π e).toRingEquiv τ (κ e) ⟨o.1, o.2.1, by simp⟩)
  have cmp : ∀ e e₁, π₁ e₁ = π e → ∀ (l : R →* Multiplicative ℤ_[p]) y, l (q (κ e y)) = l (Z.κ e₁ (q y)) := fun e e₁ h l w => by
    obtain ⟨τ, o, -, -, -, c⟩ := lk e
    have o₁ := ta.2.1 e₁
    rw [h] at o₁
    obtain ⟨d, hd⟩ := c _ _ o₁ fun z hz => (show _ ≤ (((i : T₁.KK →+* T.KK).comp (Φ e₁ : T₁.KK →+* T₁.KK)).eqLocusField ((τ : T.KK →+* T.KK).comp i)).toIntermediateField fun c => by simp [o.1, o₁.1] from
      adjoin_le_iff.2 (Set.pair_subset (show i (Φ e₁ _) = τ (i _) by rw [(fz _).1, hν, o.2.2 _ (by simp)]) (show i (Φ e₁ _) = τ (i _) by rw [(fz _).2, hν, o.2.2 _ (by simp)]))) (xy₁.ge hz)
    simp [hd]
  have hb : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → l ∈ ClosedSurfaceCharacters p ![(1 : Q)] := fun l c => ⟨c, by simp⟩
  refine ⟨N, fun v w h1 h2 => ?_⟩
  obtain ⟨e₁, k1, k2⟩ := oq (q ∘ v) (q ∘ w) (fun l m => h1 (l.1.comp q) (hb _ (l.2.comp cq)) (m.1.comp q) (hb _ (m.2.comp cq))) fun l i => by simpa [Y] using h2 (l.1.comp q) (hb _ (l.2.comp cq)) i
  obtain ⟨e, h⟩ := rg.ge (rg₁.le ⟨e₁, rfl⟩)
  refine ⟨_, ⟨e, show X.res (π e) = 1 by rwa [h, ← MonoidHom.comp_apply, ← ta.2.2.2.2.2], rfl⟩, fun l cl i => ?_⟩
  obtain ⟨l', cl', rfl⟩ := fac l cl.1
  simpa [cmp e e₁ h.symm, Y] using k2 ⟨l', cl'⟩ i
end ProPGrothendieck.MarkedSurfaceGroups

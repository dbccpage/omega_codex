import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart10.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part16

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.X
open ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open Subgroup Function
theorem levelsAreCurvesNearOne_of_padicSubfieldFreeCriterion {S} (hS : MonotoneInFirstFourClauses S) (cp : ForallGeneralSurfaceExtensions S) (fl : K.FilledLayersClosedSurfaces) : X.LevelsAreCurvesNearOneFiveClauses S := by
  intro l _ K κ P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π hl xt keep rf inf _ _ c hc v
  obtain ⟨P', _, _, _, r, g, a, b, fi, pa⟩ := fl l K κ P E 𝓘 j π hl xt keep rf v.O.toOpenSubgroup
  obtain ⟨k, E', _, _, _, j', π', R, m, fk, xt', mc, m1, m2, m3, sub⟩ := exists_extension_layerTraceConditions l K κ P E 𝓘 j π hl xt keep v.O.toOpenSubgroup P' r fi
  have : Pf v.Y.Q := {}
  have : CompactSpace v.O.toSubgroup := isCompact_iff_compactSpace.1 (v.O.toSubgroup.isClosed_of_isOpen v.O.isOpen').isCompact
  obtain ⟨q', qc, qs, hq, kq⟩ := exists_lift_ker_eq_primeSetResidualKernel Fact.out v.Y.pro r fi.1 fi.2.1 fi.2.2 v.q v.con v.sur v.ker
  have : NumberField k := NumberField.of_module_finite K k
  have aK : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic k κ := Algebra.IsAlgebraic.tower_top (K := K) k
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have hg : 2 ≤ g := by
    by_contra n
    obtain ⟨x, y, ne⟩ := mvN v.Y.sf
    obtain ⟨x', rfl⟩ := qs x
    obtain ⟨y', rfl⟩ := qs y
    exact ne (by rw [← map_mul, sq_ab pa (by omega) x' y', map_mul])
  obtain ⟨p₀, -, gm⟩ := (cp k κ P' E' j' π' xt' inferInstance g a b hg pa).2 (Set.Infinite.mono (by rintro q ⟨_, h⟩; exact ⟨‹_›, sub q S hS h⟩) inf)
  obtain ⟨κa, k1, k2⟩ := k_act xt'
  have nm : (q'.ker.map j').Normal := ⟨by
    rintro _ ⟨x, hx, rfl⟩ e
    refine ⟨κa e x, ?_, k1 e x⟩
    rw [SetLike.mem_coe, kq] at hx ⊢
    exact klA (κa e).toMonoidHom (k2.comp (continuous_const.prodMk continuous_id)) (fun w hw => by simp [Set.mem_singleton_iff.1 hw]) hx⟩
  obtain ⟨E'', _, _, _, j'', π'', φ, xt'', φc, φs, h1, h2, h3⟩ := exists_quotient_extension_of_surjective xt' q' qc qs nm
  have gc := complete_curve_group_quotient (l := l) xt' gm q' kq φc φs h1 h2 h3
  obtain ⟨κ'', k1'', -⟩ := k_act xt''
  have : Algebra.IsAlgebraic ℚ κ := Algebra.IsAlgebraic.trans ℚ K κ
  obtain ⟨T, auxiliaryFullCondition, ov⟩ := TowerLevels₃.familyTower_holds l v.Y κ k E'' j'' π'' κ'' ⟨(IsAlgClosed.lift : κ →ₐ[ℚ] AbsoluteGrothendieck.L0.Qb l).toRingHom⟩
    ⟨xt''.1, xt''.2.1, xt''.2.2.1, by rw [MonoidHom.range_eq_top.2 xt''.2.2.2.1]; exact isOpen_univ, xt''.2.2.2.2, k1''⟩ gc
  refine ⟨T, auxiliaryFullCondition, fun B => ?_⟩
  obtain ⟨U, hU⟩ := ov B
  refine ⟨⟨(U.toSubgroup.comap (φ.comp m)).map (SubgroupClass.subtype R), R.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage (φc.comp mc))⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨τ, hτ⟩ := hU (φ (m e)) he
  refine ⟨τ, κ'' (φ (m e)), ?_, fun u w e' => xt''.2.1 ?_⟩
  · have : (⇑(π'' (φ (m e))) : κ → κ) = ⇑(π e.1) := funext fun y => by rw [h2, m3]
    exact this ▸ hτ
  · rw [k1'', ← hq, ← hq, ← h1, ← h1, ← m1 w ⟨j w, m2 w w.2⟩ rfl, ← m1 u ⟨j u, m2 u u.2⟩ rfl, ← map_mul, ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul]
    exact congrArg (fun z => φ (m z)) (Subtype.ext (by simp [e', hc]))
end ProPGrothendieck.MonodromyTensorLemmas.X

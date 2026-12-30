import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobeniusEigenpart.Statement
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.SpecializationFunctorial
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section C
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F)

def ComponentResidueAlgEquiv (e : F ≃+* F) (he : PreservesIntegralConstants b M.t e)
    (hκ : ∀ c c' : b.O, e (algebraMap Ω F c.1) = algebraMap Ω F c'.1 → b.r c = b.r c') (i j : Fin M.n)
    (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V i) : M.Fb i ≃ₐ[κ] M.Fb j :=
  { ComponentResidueFieldEquiv M e i j h with
    commutes' := fun c => by
      obtain ⟨c0, rfl⟩ := b.ok.2.1 c
      obtain ⟨c', h1, h2⟩ := he.1 c0.1
      have h3 := componentResidueFieldEquiv_algebraMap_r M e i j h c0 ⟨c', h2.1 c0.2⟩ h1
      change ComponentResidueFieldEquiv M e i j h _ = _
      rw [h3, hκ c0 ⟨c', h2.1 c0.2⟩ h1] }

theorem componentResidueAlgEquiv_apply (e : F ≃+* F) (he : PreservesIntegralConstants b M.t e)
    (hκ : ∀ c c' : b.O, e (algebraMap Ω F c.1) = algebraMap Ω F c'.1 → b.r c = b.r c') (i j : Fin M.n)
    (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V i) (x : M.Fb i) :
    ComponentResidueAlgEquiv M e he hκ i j h x = ComponentResidueFieldEquiv M e i j h x := rfl

theorem push_mem_Pm_of_preservesIntegralConstants (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) : ∀ x ∈ M.SameComponentClasses, Pic.push s x ∈ M.SameComponentClasses :=
  push_mem_Pm b M s he.1 he.2.2

theorem residueMap_placeTransport_difference (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (φ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i))
    (hφ : ∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → φ ⟨df Q Q', h⟩ = Pi.single i (df W W'))
    (Q Q' : HPlace Ω F) (i : Fin M.n) (W W' : HPlace κ (M.Fb i)) (hw : M.Gd ⟨i, W⟩) (hw' : M.Gd ⟨i, W'⟩)
    (hQ : M.PlaceReducesTo₂ Q ⟨i, W⟩) (hQ' : M.PlaceReducesTo₂ Q' ⟨i, W'⟩) (hm : df Q Q' ∈ M.SameComponentClasses) (j : Fin M.n)
    (hj : ∀ z, z ∈ M.V j ↔ s.σ.symm z ∈ M.V i) :
    φ ⟨Pic.push s (df Q Q'), push_mem_Pm_of_preservesIntegralConstants M s he _ hm⟩ =
      Pi.single j (df (PlaceTransport (ComponentResidueFieldEquiv M s.σ i j hj) (exists_componentResidueFieldEquiv_symm_algebraMap M he i j hj) W)
        (PlaceTransport (ComponentResidueFieldEquiv M s.σ i j hj) (exists_componentResidueFieldEquiv_symm_algebraMap M he i j hj) W')) := by
  have hQp := ov_push_discTransport M s he ⟨i, W⟩ j hj Q hQ
  have hQ'p := ov_push_discTransport M s he ⟨i, W'⟩ j hj Q' hQ'
  have hwp := gd_discTransport M he ⟨i, W⟩ j hj hw
  have hw'p := gd_discTransport M he ⟨i, W'⟩ j hj hw'
  have hm' : df (HPlace.push s Q) (HPlace.push s Q') ∈ M.SameComponentClasses :=
    AddSubgroup.subset_closure ⟨_, _, _, _, hwp, hw'p, hQp, hQ'p, rfl, rfl⟩
  have e1 : (⟨Pic.push s (df Q Q'), push_mem_Pm_of_preservesIntegralConstants M s he _ hm⟩ : M.SameComponentClasses) =
      ⟨df (HPlace.push s Q) (HPlace.push s Q'), hm'⟩ := Subtype.ext (push_df _ Q Q')
  rw [e1]
  exact hφ _ _ j _ _ hm' hwp hw'p hQp hQ'p

theorem pu_df_eq_vp_sub {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) (u : PtL a L) (h : IsPointPushforward a u (pu a u))
    (W W' : HPlace K L) : pu a u (df W W') = vp a u W - vp a u W' := by
  unfold df
  rw [QuotientAddGroup.mk_sub, map_sub, h W, h W']

theorem index_eq_of_mem_V_iff (e : F ≃+* F) {i i' j : Fin M.n} (h : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V i)
    (h' : ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V i') : i = i' := by
  apply M.ff.2.2.1
  ext z
  have := (h (e z)).symm.trans (h' (e z))
  simpa using this

theorem pu_push_eq_pu_mp_componentResidueAlgEquiv_symm (hE2 : E2) [IsAlgClosed κ] (a : κ) (ha : IsLegendreParameter a) (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ)
    (hκ : ∀ c c' : b.O, s.σ (algebraMap Ω F c.1) = algebraMap Ω F c'.1 → b.r c = b.r c')
    (φ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i))
    (hφ : ∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → φ ⟨df Q Q', h⟩ = Pi.single i (df W W'))
    (i j : Fin M.n) (hj : ∀ z, z ∈ M.V j ↔ s.σ.symm z ∈ M.V i) (u : PtL a (M.Fb j)) (y : Pic Ω F) (hy : y ∈ M.SameComponentClasses) :
    pu a u (φ ⟨Pic.push s y, push_mem_Pm_of_preservesIntegralConstants M s he y hy⟩ j) =
      pu a (H.mp a (ComponentResidueAlgEquiv M s.σ he hκ i j hj).symm.toAlgHom u) (φ ⟨y, hy⟩ i) := by
  set u₁ := H.mp a (ComponentResidueAlgEquiv M s.σ he hκ i j hj).symm.toAlgHom u
  have hPu : ∀ i' (w : PtL a (M.Fb i')), IsPointPushforward a w (pu a w) := fun i' w => (hE2 κ (M.Fb i') a (M.rd i').1 ha w).1
  let SPm : M.SameComponentClasses →+ M.SameComponentClasses := ((Pic.push s).comp M.SameComponentClasses.subtype).codRestrict M.SameComponentClasses (fun y => push_mem_Pm_of_preservesIntegralConstants M s he y.1 y.2)
  let A : M.SameComponentClasses →+ Pt a := (pu a u).comp ((Pi.evalAddMonoidHom (fun i => Pic κ (M.Fb i)) j).comp (φ.comp SPm))
  let Bm : M.SameComponentClasses →+ Pt a := (pu a u₁).comp ((Pi.evalAddMonoidHom (fun i => Pic κ (M.Fb i)) i).comp φ)
  have hle : M.SameComponentClasses ≤ (A - Bm).ker.map M.SameComponentClasses.subtype := (AddSubgroup.closure_le ((A - Bm).ker.map M.SameComponentClasses.subtype)).2 (by
    rintro _ ⟨Q, Q', ⟨i', W⟩, ⟨i'', W'⟩, hw, hw', hQ, hQ', hii, rfl⟩
    change i' = i'' at hii
    subst hii
    have hm : df Q Q' ∈ M.SameComponentClasses := AddSubgroup.subset_closure ⟨Q, Q', ⟨i', W⟩, ⟨i', W'⟩, hw, hw', hQ, hQ', rfl, rfl⟩
    refine ⟨⟨df Q Q', hm⟩, ?_, rfl⟩
    change A ⟨df Q Q', hm⟩ - Bm ⟨df Q Q', hm⟩ = 0
    rw [sub_eq_zero]
    change pu a u (φ ⟨Pic.push s (df Q Q'), push_mem_Pm_of_preservesIntegralConstants M s he _ hm⟩ j) = pu a u₁ (φ ⟨df Q Q', hm⟩ i)
    rw [hφ Q Q' i' W W' hm hw hw' hQ hQ']
    by_cases hi : i' = i
    · subst hi
      rw [residueMap_placeTransport_difference M s he φ hφ Q Q' i' W W' hw hw' hQ hQ' hm j hj, Pi.single_eq_same, Pi.single_eq_same,
        pu_df_eq_vp_sub a u (hPu j u), pu_df_eq_vp_sub a u₁ (hPu i' u₁)]
      rw [LegendreSpecialization.vp_mp_eq_of_comap_eq (ComponentResidueAlgEquiv M s.σ he hκ i' j hj).symm.toAlgHom ha u (PlaceTransport (ComponentResidueFieldEquiv M s.σ i' j hj) (exists_componentResidueFieldEquiv_symm_algebraMap M he i' j hj) W) W (by ext x; rfl),
        LegendreSpecialization.vp_mp_eq_of_comap_eq (ComponentResidueAlgEquiv M s.σ he hκ i' j hj).symm.toAlgHom ha u (PlaceTransport (ComponentResidueFieldEquiv M s.σ i' j hj) (exists_componentResidueFieldEquiv_symm_algebraMap M he i' j hj) W') W' (by ext x; rfl)]
    · obtain ⟨j'', hj''⟩ := exists_index_mem_V_iff_symm M he i'
      have hjj : j'' ≠ j := fun h => hi (index_eq_of_mem_V_iff M s.σ (h ▸ hj'') hj)
      rw [residueMap_placeTransport_difference M s he φ hφ Q Q' i' W W' hw hw' hQ hQ' hm j'' hj'', Pi.single_eq_of_ne (Ne.symm hjj),
        Pi.single_eq_of_ne (Ne.symm hi), map_zero, map_zero])
  obtain ⟨y', hy', hyy⟩ := hle hy
  have e0 : y' = ⟨y, hy⟩ := Subtype.ext hyy
  have h2 : (A - Bm) y' = 0 := hy'
  rw [AddMonoidHom.sub_apply, sub_eq_zero, e0] at h2
  exact h2

theorem exists_component_mem_iff_symm_mem (e : F ≃+* F) (he : PreservesIntegralConstants b M.t e) (j : Fin M.n) :
    ∃ i, ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V i := by
  obtain ⟨i, hi⟩ := exists_index_mem_V_iff_symm M (preservesIntegralConstants_symm he) j
  refine ⟨i, fun z => ?_⟩
  have := hi (e.symm z)
  rw [RingEquiv.symm_symm, RingEquiv.apply_symm_apply] at this
  exact this.symm

def SourceComponent (e : F ≃+* F) (he : PreservesIntegralConstants b M.t e) (j : Fin M.n) : Fin M.n :=
  (exists_component_mem_iff_symm_mem M e he j).choose

theorem sourceComponent_spec (e : F ≃+* F) (he : PreservesIntegralConstants b M.t e) (j : Fin M.n) :
    ∀ z, z ∈ M.V j ↔ e.symm z ∈ M.V (SourceComponent M e he j) :=
  (exists_component_mem_iff_symm_mem M e he j).choose_spec

def ComponentPointTransport (a : κ) (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ)
    (hκ : ∀ c c' : b.O, s.σ (algebraMap Ω F c.1) = algebraMap Ω F c'.1 → b.r c = b.r c')
    (p : Σ i, PtL a (M.Fb i)) : Σ i, PtL a (M.Fb i) :=
  ⟨SourceComponent M s.σ he p.1, H.mp a (ComponentResidueAlgEquiv M s.σ he hκ _ p.1 (sourceComponent_spec M s.σ he p.1)).symm.toAlgHom p.2⟩

theorem pu_push_eq_pu_tr (hE2 : E2) [IsAlgClosed κ] (a : κ) (ha : IsLegendreParameter a) (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ)
    (hκ : ∀ c c' : b.O, s.σ (algebraMap Ω F c.1) = algebraMap Ω F c'.1 → b.r c = b.r c')
    (φ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i))
    (hφ : ∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → φ ⟨df Q Q', h⟩ = Pi.single i (df W W'))
    (p : Σ i, PtL a (M.Fb i)) (y : Pic Ω F) (hy : y ∈ M.SameComponentClasses) (hsy : Pic.push s y ∈ M.SameComponentClasses) :
    pu a p.2 (φ ⟨Pic.push s y, hsy⟩ p.1) = pu a (ComponentPointTransport M a s he hκ p).2 (φ ⟨y, hy⟩ (ComponentPointTransport M a s he hκ p).1) :=
  pu_push_eq_pu_mp_componentResidueAlgEquiv_symm M hE2 a ha s he hκ φ hφ _ p.1 (sourceComponent_spec M s.σ he p.1) p.2 y hy

theorem push_pow_mem_Pm (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) :
    ∀ (n : ℕ) (y : Pic Ω F), y ∈ M.SameComponentClasses → (((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) ^ n) y ∈ M.SameComponentClasses := by
  intro n; induction n with
  | zero => intro y hy; simpa using hy
  | succ n ih => intro y hy; rw [pow_succ', Module.End.mul_apply]; exact push_mem_Pm_of_preservesIntegralConstants M s he _ (ih y hy)

theorem pu_push_pow_eq_pu_iterate_tr (hE2 : E2) [IsAlgClosed κ] (a : κ) (ha : IsLegendreParameter a) (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ)
    (hκ : ∀ c c' : b.O, s.σ (algebraMap Ω F c.1) = algebraMap Ω F c'.1 → b.r c = b.r c')
    (φ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i))
    (hφ : ∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → φ ⟨df Q Q', h⟩ = Pi.single i (df W W')) :
    ∀ (n : ℕ) (p : Σ i, PtL a (M.Fb i)) (y : Pic Ω F) (hy : y ∈ M.SameComponentClasses)
      (hny : (((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) ^ n) y ∈ M.SameComponentClasses),
      pu a p.2 (φ ⟨_, hny⟩ p.1) = pu a ((ComponentPointTransport M a s he hκ)^[n] p).2 (φ ⟨y, hy⟩ ((ComponentPointTransport M a s he hκ)^[n] p).1) := by
  intro n
  induction n with
  | zero => intro p y hy hny; rfl
  | succ n ih =>
    intro p y hy hny
    have h1 : (((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) ^ n) y ∈ M.SameComponentClasses := push_pow_mem_Pm M s he n y hy
    have e : (⟨_, hny⟩ : M.SameComponentClasses) = ⟨Pic.push s ((((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) ^ n) y),
        push_mem_Pm_of_preservesIntegralConstants M s he _ h1⟩ := Subtype.ext (by
      show (((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) ^ (n + 1)) y = Pic.push s _
      rw [pow_succ', Module.End.mul_apply]; rfl)
    rw [e, pu_push_eq_pu_tr M hE2 a ha s he hκ φ hφ p _ h1, ih _ y hy h1, Function.iterate_succ_apply]
end C
end PadicSections.G.LocalCurveModels

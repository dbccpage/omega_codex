import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Uniqueness
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingCurve
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Schemes
import Gln.AnabelianGeometry.ProPReciprocityLaw.PuncturedCurves.PuncturedModels
import Gln.AnabelianGeometry.ProPReciprocityLaw.PuncturedCurves.CurvesOfGivenType
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Punctured
open Function AnabelianReciprocityLaw ProPGrothendieck.TowerLevels₃

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Extension K}

variable (p X) in
def FillingsAreCurves : Prop :=
  ∀ (Y : X.Level) (X' : Extension Y.L) (g : ℕ), Y.Filling X' → 2 ≤ g → IsProSurfaceGroup p g X'.Δ →
    Nonempty (ProModel p X' Y.L)

theorem isProSurfaceGroup_of_equiv (S : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {P : Type} [Group P] [TopologicalSpace P] [ProPGrothendieck.MeasureValuedCocycles.Pf P]
    (e : S.Q ≃ₜ* P) : IsProSurfaceGroup p S.g P := by
  have word {G : Type} [Group G] (a b : Fin S.g → G) : surfaceWord a b ![] = ProPGrothendieck.rel a b := mul_one _
  have pro : Forms.Rigidity.IsProPGroup p S.Q := fun N => (S.pro N.toOpenSubgroup).elim fun _ h => .of_card h
  refine ⟨pro.of_surjective (e : S.Q →ₜ* P) e.surjective, e ∘ S.a, e ∘ S.b,
    Forms.Rigidity.surfaceWord_comp_eq_one ((word _ _).trans S.sf.2.1) (e : S.Q →* P), fun Q _ _ a b hQ hw => ?_⟩
  obtain ⟨f, ⟨hf, rfl, rfl⟩, unique⟩ := S.sf.2.2 Q hQ a b ((word a b).symm.trans hw)
  refine ⟨f.comp (e.symm : P →* S.Q), ⟨hf.comp_continuous e.symm.continuous, ?_⟩, fun f' hf' => ?_⟩
  · simp [comp_def]
  · rw [← unique (f'.comp (e : S.Q →* P)) ⟨hf'.1.comp_continuous e.continuous, hf'.2⟩]
    ext
    simp

omit [Fact p.Prime] in
theorem conjNormal_mem (hX : IsProHyperbolic p X) (e : X.E) (x : X.Δ) (hx : x ∈ ⋃₀ X.inertiaSets) :
    MulAut.conjNormal e x ∈ ⋃₀ X.inertiaSets := by
  rw [Extension.mem_sUnion_inertiaSets] at hx ⊢
  exact hx.imp (fun h => by rw [h, map_one]) (hX.conj_mem e x)

theorem fills (hX : IsProHyperbolic p X) (l : ProPLevel p (⋃₀ X.inertiaSets)) : ProPGrothendieck.MotivicMarkedExtensions.T1.K.FillsCusps X.inertiaSets l.q := by
  let S := Subgroup.closure {u : l.O.toSubgroup | u.1 ∈ ⋃₀ X.inertiaSets}
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have : S.Normal := ⟨fun _ hx u => (Subgroup.closure_le (S.comap (MulAut.conj u).toMonoidHom)).2
    (fun x h => Subgroup.subset_closure (conjNormal_mem hX u.1.1 x.1 h)) hx⟩
  have := S.is_normal_topologicalClosure
  refine ⟨l.con, l.sur, subset_antisymm (fun u hu => ?_) (closure_minimal ((Subgroup.closure_le l.q.ker).2 fun u hu =>
    l.ker.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 hu)) (isClosed_singleton.preimage l.con))⟩
  refine mem_of_forall_openNormal S.isClosed_topologicalClosure fun N le => ?_
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 (Descent.Levels.isProPGroup_subgroup hX.isProPGroup _ N)
  exact Subgroup.mem_sInf.1 (l.ker.le hu) N.toSubgroup ⟨N.isNormal', N.isOpen,
    fun q hq dvd => Nat.prime_eq_prime_of_dvd_pow hq Fact.out (dvd.trans hm.dvd),
    fun v hv => le (subset_closure (Subgroup.subset_closure hv))⟩

omit [Fact p.Prime] in
theorem ker_eq_closure (hX : IsProHyperbolic p X) {P E : Type} [Group P] [TopologicalSpace P] [Group E]
    [TopologicalSpace E] [T1Space E] {O : OpenSubgroup X.Δ} {R : OpenSubgroup X.E} {r : O.toSubgroup →* P} {j : P →* E}
    {m : R →* E} (hr : ProPGrothendieck.MotivicMarkedExtensions.T1.K.FillsCusps X.inertiaSets r) (hj : Injective j) (hm : Continuous m)
    (hO : ∀ q : X.Δ, (q : X.E) ∈ R ↔ q ∈ O) (hmr : ∀ (u : O) (e : R), e.1 = u.1.1 → m e = j (r u))
    (hΔ : ∀ e, m e = 1 → e.1 ∈ X.Δ) : (m.ker : Set R) = closure (Subgroup.closure {e : R | (e : X.E) ∈ X.cuspidal}) := by
  let i : O.toSubgroup →* R := .mk' (fun u => ⟨u.1.1, (hO _).2 u.2⟩) fun _ _ => rfl
  have hi : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have onto (e : R) (h : e.1 ∈ X.Δ) : ∃ u, i u = e := ⟨⟨⟨e.1, h⟩, (hO _).1 e.2⟩, rfl⟩
  have ker (u : O.toSubgroup) : m (i u) = 1 ↔ u ∈ (r.ker : Set O.toSubgroup) := by
    rw [hmr u (i u) rfl]
    exact map_eq_one_iff j hj
  rw [hr.2.2] at ker
  refine subset_antisymm (fun e he => ?_)
    (closure_minimal ((Subgroup.closure_le m.ker).2 fun e he => ?_) (isClosed_singleton.preimage hm))
  · obtain ⟨u, rfl⟩ := onto e (hΔ e he)
    suffices h : Subgroup.closure {u : O.toSubgroup | u.1 ∈ ⋃₀ X.inertiaSets} ≤
        (Subgroup.closure {e : R | (e : X.E) ∈ X.cuspidal}).comap i from
      map_mem_closure hi ((ker u).1 he) fun _ hv => h hv
    refine (Subgroup.closure_le _).2 fun v hv => ?_
    rcases (Extension.mem_sUnion_inertiaSets v.1).1 hv with h | h
    · rw [show v = 1 from Subtype.ext h]
      exact Subgroup.one_mem _
    · exact Subgroup.mem_comap.2 (Subgroup.subset_closure h)
  · obtain ⟨u, rfl⟩ := onto e (hX.cuspidal_subset he)
    exact (ker u).2 (subset_closure (Subgroup.subset_closure ((Extension.mem_sUnion_inertiaSets u.1).2 (.inr he))))

namespace FillingsAreCurves

theorem completeCurve (H : FillingsAreCurves p X) (S : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {L E : Type} [Field L] [NumberField L] [Algebra K L]
    [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)] [IsAlgClosure L (AlgebraicClosure K)]
    [Group E] [TopologicalSpace E] [ProPGrothendieck.MeasureValuedCocycles.Pf E] {j : S.Q →* E} {π : E →* Gal(AlgebraicClosure K/L)}
    (hE : ProPGrothendieck.MotivicMarkedExtensions.T1.IsGaloisExtensionByGroup j π) {R : OpenSubgroup X.E} {m : R →* E} (hc : Continuous m) (hs : Surjective m)
    (hπ : ∀ e y, π (m e) y = X.proj e.1 y)
    (hk : (m.ker : Set R) = closure (Subgroup.closure {e : R | (e : X.E) ∈ X.cuspidal})) : ProPGrothendieck.SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π := by
  obtain ⟨jc, ji, -, πs, ker⟩ := hE
  have τ : AlgebraicClosure K ≃ₐ[L] AlgebraicClosure L := IsAlgClosure.equiv L _ _
  let proj : E →* GaloisGroup L := τ.autCongr.toMonoidHom.comp π
  have onto : Surjective proj := τ.autCongr.surjective.comp πs
  let Y : X.Level :=
    { R, L, τ := τ.symm.restrictScalars K, proj := proj.comp m, surjective := onto.comp hs
      proj_apply := fun r x => (τ.symm_apply_apply _).trans (hπ r _) }
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  let X' : Extension L :=
    { E, proj, surjective := onto, cuspGroups := ∅
      continuous := (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.2 Y.continuous_proj }
  obtain ⟨e, -⟩ := Weights.FillingCurve.exists_equiv_of_range jc ji (N := proj.ker)
    ((MonoidHom.ker_comp_of_injective π _ τ.autCongr.injective).trans ker)
  have surface (Z : Extension L) (e : S.Q ≃ₜ* Z.Δ) : IsProSurfaceGroup p S.g Z.Δ := isProSurfaceGroup_of_equiv S e
  obtain ⟨M⟩ := H Y X' S.g ⟨m, hc, hs, fun _ => rfl, hk, rfl⟩ S.sf.1 (surface X' e)
  exact completeCurve_of_proModel (X := X') M τ.toAlgHom fun x y =>
    congrArg (fun z => τ (π x z)) (τ.symm_apply_apply y).symm

variable [NumberField K]

variable (p K) in
theorem nonempty_embedding : Nonempty (AlgebraicClosure K →+* PadicAlgCl p) :=
  let _ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := PadicAlgCl p)).toAlgebra
  ⟨(IsAlgClosed.lift (R := K)).toRingHom⟩

theorem exists_tower (H : FillingsAreCurves p X) (hX : IsProHyperbolic p X) (l : ProPLevel p (⋃₀ X.inertiaSets)) :
    ∃ T, l.ActsOnLevelTowerNearOne X.proj MulAut.conjNormal T := by
  have : ProPGrothendieck.MeasureValuedCocycles.Pf l.Y.Q := {}
  obtain ⟨L, E, _, _, _, j, π, R, m, _, hE, hc, hs, hO, hm, hπ⟩ := ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.Q.exists_open_subextension_continuous_surjective (j := X.Δ.subtype) (π := X.proj)
    X.exact (fun e x hx => ⟨_, conjNormal_mem hX e x hx, rfl⟩) l.O.toOpenSubgroup l.q (fills hX l)
  have : NumberField L := .of_module_finite K L
  have : IsAlgClosure L (AlgebraicClosure K) := ⟨inferInstance, .tower_top (K := K) L⟩
  have curve := H.completeCurve l.Y hE hc hs hπ <| ker_eq_closure hX (fills hX l) hE.2.1 hc hO hm fun e he =>
    AlgEquiv.ext fun y => by rw [← hπ, he, map_one]; rfl
  obtain ⟨κ, hκ, -⟩ := ProPGrothendieck.MotivicMarkedExtensions.T1.K.k_act hE
  obtain ⟨T, full, near⟩ := familyTower_holds p l.Y (AlgebraicClosure K) L E j π κ (nonempty_embedding p K)
    ⟨hE.1, hE.2.1, hE.2.2.1, by rw [π.range_eq_top.2 hE.2.2.2.1]; exact isOpen_univ, hE.2.2.2.2, hκ⟩ curve
  refine ⟨T, full, fun B => ?_⟩
  obtain ⟨U, hU⟩ := near B
  refine ⟨⟨(U.toSubgroup.comap m).map (SubgroupClass.subtype R),
    R.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage hc)⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨τ, hτ⟩ := hU (m e) he
  rw [show ⇑(π (m e)) = X.proj e.1 from funext (hπ e)] at hτ
  refine ⟨τ, κ (m e), hτ, fun u v conj => hE.2.1 ?_⟩
  have value (w : l.O.toSubgroup) : j (l.q w) = m ⟨w.1.1, (hO w.1).2 w.2⟩ := (hm w _ rfl).symm
  rw [hκ, value, value, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg m (Subtype.ext (congrArg Subtype.val conj :))

theorem isPuncturedCurve (H : FillingsAreCurves p X) (odd : p ≠ 2) (hX : IsProHyperbolic p X) : IsPuncturedCurve p X := by
  refine Cusps.isPuncturedCurve_iff.2 (nonempty_puncturedModel hX ?_)
  obtain ⟨k, _, _, C, h, geometric⟩ := exists_geometric hX
  obtain ⟨-, k₀, _, _, _, T₀, embeds, type, inertia⟩ := exists_tower_placeStabilizers_eq (k := k) (κ := AlgebraicClosure k) (P := {p})
    (𝓘 := X.inertiaSets) (R := fun _ _ => False) curveTower_F0 odd rfl (nonempty_embedding p k)
    ⟨C.Ω, _, _, inferInstance, C.F, C.cusps, IsAlgClosed.lift, h, geometric, fun _ _ _ _ => False.elim⟩
  have subpadic : ProPGrothendieck.IsSubPadic p K := Complements.Uniqueness.exists_embedding_padic K p
  have exact : IsGaloisExtensionBy X.Δ.subtype X.proj MulAut.conjNormal := ⟨X.exact.1, X.exact.2.1, X.continuous,
    by rw [X.proj.range_eq_top.2 X.surjective]; exact isOpen_univ, X.exact.2.2.2.2, fun _ _ => rfl⟩
  have kept := conjNormal_mem hX
  have towers := H.exists_tower hX
  rw [inertia] at kept towers ⊢
  obtain ⟨T, Φ, type', inertia', semilinear, hΦ⟩ :=
    levelsBind_of_towerHasLevels (curveTower_CM fx_holds₂ gs_holds₂) (gu_of_rk curveTower_RK) (lv_of_f0 curveTower_F0) (xt_of_hm hm_holds) curveTower_LM p _ X.Δ odd (nonempty_embedding p K) K X.E
      _ _ _ subpadic exact {p} k₀ T₀ embeds type kept fun l _ => towers l
  rw [← inertia']
  exact curveTower_FN curveTower_F0 p _ X.Δ odd (nonempty_embedding p K) K X.E _ _ _ subpadic exact X.surjective {p} T Φ type'
    semilinear hΦ

end FillingsAreCurves
end MainClauses.AnabelianReciprocity.ProP.Punctured

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Isomorphism

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

theorem exists_conj_galois_of_map_mem_iff {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω] (M : IntermediateField ℚ_[p] Ω)
    (s : Ω ≃ₐ[ℚ_[p]] Ω) (s1 : ∀ x, IsAlgebraic ℚ_[p] x → s x = x) (s2 : ∀ x, s x ∈ M ↔ x ∈ M)
    (t : ProPGrothendieck.Ge M) : ∃ v : ProPGrothendieck.Ge M, ∀ x, v.1 (s x) = s (t.1 x) := by
  let f : Ω ≃+* Ω := (s.symm.toRingEquiv.trans t.1.toRingEquiv).trans s.toRingEquiv
  have hf : ∀ x : M, f (algebraMap M Ω x) = algebraMap M Ω x := by
    intro x
    have h1 : s.symm (x : Ω) ∈ M := by rw [← s2 (s.symm (x : Ω)), s.apply_symm_apply]; exact x.2
    have h2 : t.1 (s.symm (x : Ω)) = s.symm (x : Ω) := t.1.commutes ⟨_, h1⟩
    show s (t.1 (s.symm (x : Ω))) = (x : Ω)
    rw [h2, s.apply_symm_apply]
  refine ⟨⟨AlgEquiv.ofRingEquiv hf, ?_⟩, fun x => ?_⟩
  · rw [ProPGrothendieck.mem_Ge_iff_fixes_algebraic]
    intro y hy
    have h3 : s.symm y = y := s.symm_apply_eq.2 (s1 y hy).symm
    have h4 : t.1 y = y := (ProPGrothendieck.mem_Ge_iff_fixes_algebraic M t.1).1 t.2 y hy
    show s (t.1 (s.symm y)) = y
    rw [h3, h4, s1 y hy]
  · show s (t.1 (s.symm (s x))) = s (t.1 x)
    rw [s.symm_apply_apply]

theorem forall_mem_fixed_of_conj_invariant (p : ℕ) [Fact p.Prime] (Ω Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [IsAlgClosed Ω] (M : IntermediateField ℚ_[p] Ω) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {g : ℕ} (a b : Fin g → Q) (h : ProPGrothendieck.Ge M →* Q) (hp : p ≠ 2) (cv : Cv M ∅) (sf : IsProPSurfaceGroup p a b) (h1 : Continuous h) (h2 : Function.Surjective h) (h3 : h.ker = MaxProPUnramifiedKernel M ∅ p) (s : Ω ≃ₐ[ℚ_[p]] Ω) (s1 : ∀ x, IsAlgebraic ℚ_[p] x → s x = x) (s2 : ∀ x, s x ∈ M ↔ x ∈ M) (s3 : ∀ u v : ProPGrothendieck.Ge M, (∀ x, v.1 (s x) = s (u.1 x)) → h v = h u) : ∀ x ∈ M, s x = x := by
  classical
  have hq : IsStableUnramifiedProPQuotient M ∅ p h := ⟨h1, h2, h3.ge, by rw [h3]; exact normal_map_Nu M ∅ p⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  obtain ⟨hc, htd, hSg⟩ := surfaceQuotientIsProfinite_holds p ℚ_[p] Ω Q M ∅ g a b h hp cv sf hq
  have : IsAlgClosed (algebraicClosure ℚ_[p] Ω) := IsAlgClosure.isAlgClosed ℚ_[p]
  obtain ⟨⟨T, e, hT⟩, -⟩ := rep_holds_curvesBelowTowers p ℚ_[p] Ω M ∅ cv Q h hq
  have hI : IsAlgClosure ℚ_[p] (algebraicClosure ℚ_[p] Ω) := ⟨inferInstance, inferInstance⟩
  let ι : algebraicClosure ℚ_[p] Ω ≃ₐ[ℚ_[p]] AbsoluteGrothendieck.L0.Qb p := IsAlgClosure.equiv ℚ_[p] _ _
  have hF : T.IsFreeOnPlacesWithGenus g := (gk_holds p ℚ_[p] Ω Q M ∅ g a b h hp cv sf hq ⟨ι.toRingEquiv.toRingHom⟩ T e hT).2 h3
  let sk : Ω →ₐ[algebraicClosure ℚ_[p] Ω] Ω :=
    { s.toRingEquiv.toRingHom with commutes' := fun c => s1 _ (mem_algebraicClosure_iff.1 c.2) }
  have s1' : ∀ x, IsAlgebraic ℚ_[p] x → s.symm x = x := fun x hx => s.symm_apply_eq.2 (s1 x hx).symm
  have s2' : ∀ x, s.symm x ∈ M ↔ x ∈ M := fun x => by rw [← s2 (s.symm x), s.apply_symm_apply]
  have hker : ∀ t ∈ h.ker, ∀ z, t.1 (e z) = e z := fun t ht z => (hT.1 (e z)).1 ⟨z, rfl⟩ t ht
  have hf : ∀ z, sk (e z) ∈ e.range := fun z => by
    obtain ⟨w, hw⟩ := (hT.1 (s (e z))).2 (fun t ht => by
      obtain ⟨v, hv⟩ := exists_conj_galois_of_map_mem_iff M s.symm s1' s2' t
      have hv' : ∀ x, t.1 (s x) = s (v.1 x) := fun x => by
        have := hv (s x)
        rw [s.symm_apply_apply] at this
        rw [this, s.apply_symm_apply]
      have hvt : h t = h v := s3 v t hv'
      have hv1 : v ∈ h.ker := by rw [MonoidHom.mem_ker, ← hvt]; exact ht
      rw [hv', hker v hv1 z])
    exact ⟨w, hw⟩
  let ek := AlgEquiv.ofInjectiveField e
  let τ : T.KK →ₐ[algebraicClosure ℚ_[p] Ω] T.KK := (ek.symm : e.range →ₐ[_] T.KK).comp ((sk.comp e).codRestrict e.range hf)
  have hτ : ∀ z, e (τ z) = s (e z) := fun z => congrArg Subtype.val (ek.apply_symm_apply ((sk.comp e).codRestrict e.range hf z))
  have hMor : ∀ d z, τ (T.af d z) = T.af d (τ z) := fun d z => by
    obtain ⟨u, rfl⟩ := h2 d
    obtain ⟨v, hv⟩ := exists_conj_galois_of_map_mem_iff M s s1 s2 u
    have hvu : h v = h u := s3 u v hv
    apply e.toRingHom.injective
    show e (τ (T.af (h u) z)) = e (T.af (h u) (τ z))
    rw [hτ, hT.2 u z, ← hv, ← hτ, ← hvu, hT.2 v]
  obtain ⟨U, J, hU⟩ := bcx_holds (algebraicClosure ℚ_[p] Ω) (AbsoluteGrothendieck.L0.Qb p) Q ι.toRingEquiv.toRingHom T
  have G := glu_holds₂ (algebraicClosure ℚ_[p] Ω) (AbsoluteGrothendieck.L0.Qb p) Q ι.toRingEquiv.toRingHom T T U U J J hU hU
  have hUF : U.IsFreeOnPlacesWithGenus g := (G.2.2.2.2 g).1 hF
  have hSol : U.Sol g (AlgHom.id (AbsoluteGrothendieck.L0.Qb p) U.KK).fieldRange := ⟨U, AlgHom.id _ _, hUF, fun d z => rfl, rfl⟩
  have hSt := (sta_holds p Q (tp a) (tp b) hSg U _ hSol).1
  obtain ⟨θ0, -, huniq⟩ := iso_holds_surface p Q (tp a) (tp b) hSg U U hUF hUF hSt
  obtain ⟨τ', ⟨hτ1, hτ2⟩, hτu⟩ := G.1 τ.toRingHom (RingEquiv.refl _) (RingEquiv.refl _) (fun c => τ.commutes c) (fun c => rfl)
  have hM' : ∀ d y, τ' (U.af d y) = U.af d (τ' y) := fun d y => by
    let φ := U.af d
    have hl : ∀ c, φ (algebraMap (AbsoluteGrothendieck.L0.Qb p) U.KK c) = algebraMap (AbsoluteGrothendieck.L0.Qb p) U.KK c := U.lin.1 d
    have e1 : (φ.symm.toRingHom.comp τ').comp φ.toRingHom = τ' := hτu _ ⟨fun z => by
        show φ.symm (τ' (φ (J z))) = J (τ z)
        rw [← hU.eqv, hτ1]
        show φ.symm (J (τ (T.af d z))) = J (τ z)
        rw [hMor, hU.eqv, φ.symm_apply_apply], fun c => by
        show φ.symm (τ' (φ (algebraMap (AbsoluteGrothendieck.L0.Qb p) U.KK c))) = algebraMap (AbsoluteGrothendieck.L0.Qb p) U.KK c
        rw [hl, hτ2]
        exact φ.symm_apply_eq.2 (hl c).symm⟩
    have := congrArg (fun r : U.KK →+* U.KK => φ (r y)) e1
    simpa using this
  let θ' : U.KK →ₐ[AbsoluteGrothendieck.L0.Qb p] U.KK := { τ' with commutes' := hτ2 }
  have hθ : θ' = AlgHom.id _ _ := (huniq θ' hM').trans (huniq _ (fun d z => rfl)).symm
  have hτid : ∀ z, τ z = z := fun z => by
    apply J.injective
    exact (hτ1 z).symm.trans (congrArg (fun r : U.KK →ₐ[AbsoluteGrothendieck.L0.Qb p] U.KK => r (J z)) hθ)
  intro x hx
  obtain ⟨w, rfl⟩ := (hT.1 x).2 (fun t _ => t.1.commutes ⟨x, hx⟩)
  rw [← hτ, hτid]

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
theorem iota_algebraMap_const {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] {T : BranchedGaloisCover k G} (R : TowerInAlgebraicClosure₂ T) (c : k) :
    R.ι (algebraMap k T.KK c) = algebraMap k (AlgebraicClosure R.M) c := by
  rw [← R.j.commutes, R.ovr, ← IsScalarTower.algebraMap_apply]

theorem acts_up_to_inner_of_agree_on_fixedField {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] {T : BranchedGaloisCover k G} (R : TowerInAlgebraicClosure₂ T)
    (s : RingAut (AlgebraicClosure R.M)) (τ : RingAut T.KK) (κ : MulAut G) (hκ : ∀ d z, τ (T.af d z) = T.af (κ d) (τ z))
    (h : ∀ m, s (R.ι (R.j m)) = R.ι (τ (R.j m))) :
    ∃ u, ∀ γ γ' : GaM R.M, (∀ z, γ' (s z) = s (γ z)) → R.π γ' * u = u * κ (R.π γ) := by
  obtain ⟨Ψ, hΨ⟩ := exists_algebraicClosure_equiv_of_towerField_equiv R R τ
  let δ : GaM R.M := AlgEquiv.ofRingEquiv (f := s.trans Ψ.symm) fun m => by
    show Ψ.symm (s _) = _
    rw [← R.ovr, h, ← hΨ, Ψ.symm_apply_apply]
  have hs : ∀ z, s (R.ι z) = R.ι (T.af (κ (R.π δ)) (τ z)) := fun z => by
    rw [← hκ, ← hΨ, R.eqv]
    exact (Ψ.apply_symm_apply _).symm
  refine ⟨κ (R.π δ), fun γ γ' hγ => T.inj (RingEquiv.ext fun y => R.ι.injective ?_)⟩
  obtain ⟨z, rfl⟩ := τ.surjective y
  rw [map_mul, map_mul]
  show R.ι (T.af _ (T.af _ (τ z))) = R.ι (T.af _ (T.af _ (τ z)))
  rw [R.eqv, ← hs, hγ, ← R.eqv, hs, hκ]

theorem compactGroupFifthProperty_holds : compactGroupFifthProperty := by
  classical
  intro p _ G _ _ _ _ _ _ hP T T' R h ab c hSt hab ⟨_, hw, Bw, hB⟩
  obtain ⟨S, hS⟩ := ((rep_of p (Qb p) G T).2 R hP).1
  obtain ⟨B0, hB0, -⟩ := liftsDifferByInner_holds p (Qb p) G (g := 0) Fin.elim0 Fin.elim0 T
  obtain ⟨c0, hc0⟩ := hSt B0 Bw
  refine ⟨S, fun i => ⟨?_, fun x _ y _ => ?_⟩, fun γ hγ => ?_,
    B0.image R.ι ∪ c0.image (algebraMap (Qb p) _), fun σ s ⟨h1, h2⟩ γ γ' hγ => ?_⟩
  · exact (hab i).1.comp R.cont.continuousOn fun _ _ => trivial
  · show ab (R.π (x * y)) i = _
    rw [map_mul]; exact (hab i).2 _ trivial _ trivial
  · funext i
    have := (hab i).2 1 trivial 1 trivial
    simp only [mul_one] at this
    show ab (R.π γ) i = 0
    rw [hS γ hγ]; exact left_eq_add.1 this
  · obtain ⟨τ, τ', κ, ⟨o1, o2, o3⟩, o', -⟩ := hc0 σ fun x hx => (algebraMap (Qb p) (AlgebraicClosure R.M)).injective
      ((h1 x).symm.trans (h2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
    have key : ∀ z ∈ IntermediateField.adjoin (Qb p) (B0 : Set T.KK), s (R.ι z) = R.ι (τ z) := fun z hz => by
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx => rw [o3 x hx, h2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))]
      | algebraMap x => rw [o1, iota_algebraMap_const, iota_algebraMap_const, h1]
      | add x y _ _ a b => simp only [map_add, a, b]
      | inv x _ a => simp only [map_inv₀, a]
      | mul x y _ _ a b => simp only [map_mul, a, b]
    obtain ⟨u, hu⟩ := acts_up_to_inner_of_agree_on_fixedField R s τ κ o2 fun m => key _ (by rw [hB0, ← R.rng]; exact ⟨m, rfl⟩)
    have e := congrArg (fun v => form c (ab v)) (hu γ γ' hγ)
    have e1 := hw (R.π γ') trivial u trivial
    have e2 := hw u trivial (κ (R.π γ)) trivial
    have e3 := hB σ τ' κ o' (R.π γ) trivial
    simp only at e e1 e2 e3
    show form c (ab (R.π γ')) = chi p σ * σ • form c (ab (R.π γ))
    rw [← e3]
    linear_combination e - e1 + e2
end ProPGrothendieck.MetabelianQuotients

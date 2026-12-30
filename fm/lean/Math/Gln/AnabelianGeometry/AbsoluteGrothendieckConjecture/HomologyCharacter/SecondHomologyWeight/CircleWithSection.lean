import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.ProcyclicCosets

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.SecondHomologyWeight
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (chi)
open AbsoluteGrothendieck.NodalSurfaceGroup (Circ)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem wt_tate (hp : p ≠ 2) (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p))) (k : ℤ) (hk : k ≠ 0)
    (x : ℂ_[p]) (hx : ∀ σ ∈ G, σ • x = padicIntToComplexPadic p ((inertiaCyclotomicChar p σ ^ k : ℤ_[p]ˣ) : ℤ_[p]) * x) : x = 0 :=
  tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_of_ne_two hp) G hG k hk x hx

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem wt_prim (hP : ProP p F) (hS : Surf p (⊤ : Subgroup F)) {d : F} (hd1 : d ≠ 1) :
    ∃ (V : Subgroup F) (l : F → ℤ_[p]), IsOpen (V : Set F) ∧ d ∈ V ∧ IsHom p V l ∧ l d ≠ 0 := by
  obtain ⟨N, hNo, hNn, hd⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.exists_open_normal_not_mem_of_ne_one hd1
  have hVo := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.isOpen_closure_singleton_union N hNo d
  have hAb := (surfaceGroupSecondMoment_holds p F (fun W hW => AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hS W hW) _ hVo).1
  have h2 := (AbsoluteGrothendieck.SecondMomentDistributions.MM.levelSubgroup_closure_subset_and_coset_notMem p hP N hNo hNn d hd hAb).2 d (by simp [N.one_mem])
  have hdV : d ∈ Subgroup.closure ({d} ∪ (N : Set F)) := Subgroup.subset_closure (Or.inl rfl)
  by_contra hcon
  apply h2
  refine ⟨hdV, fun lam hlam => ?_⟩
  have h0 : lam d = 0 := by
    by_contra h
    exact hcon ⟨_, lam, hVo, hdV, hlam, h⟩
  rw [h0, norm_zero]
  positivity

theorem hom_apply_padic_pow_eq_mul {V : Subgroup F} (hV : IsOpen (V : Set F)) {ψ : V → ℂ_[p]} (hψ : isContinuousHomToCp p V ψ) {c w : F}
    {u : ℤ_[p]} (h : IsPadicPower₄ p c u w) (hc : c ∈ V) (hw : w ∈ V) :
    ψ ⟨w, hw⟩ = (rankOneBaseCp p).ι u * ψ ⟨c, hc⟩ := by
  obtain ⟨e, he, h1, hu⟩ := h
  have hle : Cyc c ≤ V := Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hc)
    (V.isClosed_of_isOpen hV)
  have hm : ∀ x : ℤ_[p], e (Multiplicative.ofAdd x) ∈ V := fun x => hle (power_mem_aux ⟨e, he, h1, rfl⟩)
  have hf : Continuous fun x : ℤ_[p] => ψ ⟨e (Multiplicative.ofAdd x), hm x⟩ :=
    hψ.1.comp ((he.comp continuous_ofAdd).subtype_mk hm)
  have hg : Continuous fun x : ℤ_[p] => (rankOneBaseCp p).ι x * ψ ⟨c, hc⟩ := (rankOneBaseCp p).ι_cont.mul continuous_const
  have key := PadicInt.denseRange_natCast.equalizer hf hg (funext fun n : ℕ => by
    have e1 : (⟨e (Multiplicative.ofAdd (n : ℤ_[p])), hm n⟩ : V) = (⟨c, hc⟩ : V) ^ n := by
      apply Subtype.ext
      rw [Subgroup.coe_pow]
      show e (Multiplicative.ofAdd (n : ℤ_[p])) = c ^ n
      rw [← h1, ← map_pow, ← ofAdd_nsmul, nsmul_one]
    show ψ ⟨e (Multiplicative.ofAdd (n : ℤ_[p])), hm n⟩ = (rankOneBaseCp p).ι (n : ℤ_[p]) * ψ ⟨c, hc⟩
    rw [e1, AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_hom_pow hψ.2, map_natCast])
  subst hu
  exact congrFun key u
end

theorem weight_one_form_of_circle (hp : p ≠ 2) (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)) (hH : HypW p π a b) (hC : Circ π) : W1E p π := by
  obtain ⟨-, hπ, -, hP, hS, hW⟩ := hH
  obtain ⟨c, G3, s, hc, hG3, hs, hsec⟩ := hC
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1
    (IsClosed.isCompact (isClosed_singleton.preimage hπ : IsClosed (π ⁻¹' {1})))
  obtain ⟨V, l, hV, hcV, hl, hl0⟩ := wt_prim p hP ⟨g, a, b, hS⟩ hc.1
  by_contra hno
  refine hl0 (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_iota_inj p ?_)
  have hsp := hW V hV _ (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_isHomC p hl)
  suffices h : ∀ φ : V → ℂ_[p], φ ∈ Submodule.span ℂ_[p]
      {ψ : V → ℂ_[p] | isContinuousHomToCp p V ψ ∧ ∃ (k : ℤ) (U : Subgroup E), (k = 0 ∨ k = 1) ∧ IsOpen (U : Set E) ∧
        ∀ e ∈ U, ∀ (u : V) (y : π.ker), (y : E) = e * ((u : π.ker) : E) * e⁻¹ →
          ∃ hy : y ∈ V, ψ ⟨y, hy⟩ = chi p (π e) ^ k * (π e : padicAbsGaloisGroup p) • ψ u} → φ ⟨c, hcV⟩ = 0 from h _ hsp
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | zero => rfl
  | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
  | smul r x _ hx => rw [Pi.smul_apply, hx, smul_zero]
  | mem ψ hψ =>
    obtain ⟨hψ, k, U, hk, hU, hE⟩ := hψ
    rcases hk with rfl | rfl
    · have hG : IsOpen ((((U.comap s).map G3.subtype).comap (padicInertiaSubgroup p).subtype : Subgroup (padicInertiaSubgroup p)) :
          Set (padicInertiaSubgroup p)) :=
        (hG3.isOpenMap_subtype_val _ (hU.preimage hs)).preimage continuous_subtype_val
      refine wt_tate p hp _ hG 1 one_ne_zero _ ?_
      rintro σ ⟨τ, hτ, hστ⟩
      have hστ' : (τ : padicAbsGaloisGroup p) = (σ : padicAbsGaloisGroup p) := hστ
      obtain ⟨hy, e1⟩ := hE (s τ) hτ ⟨c, hcV⟩ (MulAut.conjNormal (s τ) c) (MulAut.conjNormal_apply _ _)
      rw [hom_apply_padic_pow_eq_mul p hV hψ (hsec τ).2 hcV hy, zpow_zero, one_mul, (hsec τ).1, hστ'] at e1
      rw [zpow_one]
      exact e1.symm
    · by_contra h0
      refine hno ⟨V, ψ, U, hV, hU, fun h => h0 (by rw [h]; rfl), hψ, fun e he u y hy => ?_⟩
      obtain ⟨hy, e1⟩ := hE e he u y hy
      exact ⟨hy, by rw [e1, zpow_one]⟩

theorem wt_circ (_hA : InertiaStableLineFixed p) (hp : p ≠ 2) (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* Γ) (g : ℕ) (a b : Fin g → (⊤ : Subgroup π.ker)) (hH : HypW p π a b) (hC : Circ π) : W1E p π :=
  weight_one_form_of_circle p hp Γ E π g a b hH hC

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.SecondHomologyWeight

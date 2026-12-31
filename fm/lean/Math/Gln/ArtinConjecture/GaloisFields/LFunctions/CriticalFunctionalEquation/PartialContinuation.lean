import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.Contragredient
import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.AbsoluteValueWeight
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Complex Filter Polynomial ArtinSoluble ArtinSoluble.Z ArtinGalois ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical DirectSum
noncomputable section
namespace ArtinGaloisProofs.CriticalFormFunctionalEquation₂
variable {π : Form} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {ρ : AutomorphicRepresentation.Rep π.K π.f.n} {φ χ : AutomorphicRepresentation.Fam π.K π.f.n}
  {A : CompletedLFunctionResults.Aux π.K} {Φ : Set GQ}

theorem equiv_single {G W : Type} [Monoid G] [AddCommGroup W] [Module ℂ W] (R : Representation ℂ G W) :
    Nonempty (R.Equiv (Representation.directSum fun _ : Fin 1 => R)) := by
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofLinearMap (DirectSum.lof ℂ (Fin 1) (fun _ => W) 0)
    (DirectSum.component ℂ (Fin 1) (fun _ => W) 0) ?_ ?_) fun g => ?_⟩
  · refine DirectSum.linearMap_ext ℂ fun i => ?_
    obtain rfl := Subsingleton.elim i 0
    ext y; simp
  · ext y; simp
  · ext y
    simp [Representation.directSum]

theorem isobaric_single {F : Type} [Field F] [NumberField F] {n : ℕ} {ρ : AutomorphicRepresentation.Rep F n} {φ : AutomorphicRepresentation.Fam F n}
    (hc : ρ.Cuspidal) (hu : ρ.Unitary) (hr : ρ.Rec r φ) :
    φ.IsIsobaricSum r (fun _ : Fin 1 => ρ) (0 : Fin 1 → ℝ) := by
  refine ⟨⟨fun _ => φ, fun _ => ⟨hc, hr⟩, fun v => ⟨by simp, fun _ => 1, ?_, fun _ => ⟨by simp, fun w => ?_⟩⟩,
    fun τ => equiv_single _⟩, fun _ z => ?_⟩
  · simp
  · simp [ArtinGaloisProofs.e_l1c.nrm_zero]
  · obtain ⟨c, hc1, hc2⟩ := hu z
    exact ⟨c, by simp [hc1], hc2⟩

theorem not_abs (hfl : AutomorphicRepresentation.FormLink) (hR : IsRepOf r π ρ φ) (hty : IsType π.G Φ) (hΦ : π.Critical Φ) (hT : IsOverTotallyComplexField π)
    (t : ℝ) : ¬ CompletedLFunctionResults.IsAbs ρ t := by
  intro h
  obtain ⟨hn, hw⟩ := abs_wt hfl hR.cusp hR.unit hR.par h (not_real hT 1)
  obtain ⟨l, u, hcnt, hp, hq⟩ := hR.inf (emb π 1)
  let i : Fin π.f.n := ⟨0, by omega⟩
  have hl : l i = 0 := hw _ (u i) (by
    rw [hcnt]; exact ((Set.ncard_pos (Set.toFinite _)).2 (⟨i, rfl, rfl⟩ : {j | l j = l i ∧ u j = u i}.Nonempty)).ne')
  obtain ⟨k, hk, ek⟩ := Multiset.mem_map.1 (hp ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  obtain ⟨k', hk', ek'⟩ := Multiset.mem_map.1 (hq ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have e : k = k' := by
    have : (k : ℂ) = k' := by
      rw [hl] at ek ek'
      simp at ek ek'
      linear_combination ek - ek'
    exact_mod_cast this
  rw [show (starRingEnd ℂ).comp (emb π 1) = emb π (Qb.conj * 1) from by rw [emb_conj]; rfl] at hk'
  have h1 : 1 ≤ k ↔ (1 : GQ) ∈ Φ := hΦ 1 k hk
  have h2 : 1 ≤ k ↔ Qb.conj * 1 ∈ Φ := e ▸ hΦ _ k' hk'
  have h3 := hty.1 1
  tauto

theorem exists_functional_equation_data (hM : CompletedLFunctionResults.Main) (hfl : AutomorphicRepresentation.FormLink) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hR : IsRepOf r π ρ φ)
    (hty : IsType π.G Φ) (hΦ : π.Critical Φ) (hT : IsOverTotallyComplexField π) (hχ : CompletedLFunctionResults.IsDualParameterFamily φ χ) (A : CompletedLFunctionResults.Aux π.K) :
    ∃ E E' : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ E' ∧
      (∀ s : ℂ, 1 < s.re → CompletedLFunctionResults.HasCompletedEulerProduct A φ s (E s) ∧ CompletedLFunctionResults.HasCompletedEulerProduct A χ s (E' s) ∧ E s ≠ 0 ∧ E' s ≠ 0) ∧
      (∀ᶠ v in cofinite, CompletedLFunctionResults.epsAt ε A φ v = 1) ∧ ∀ s, E s = CompletedLFunctionResults.globalEpsilon ε A φ s * E' (1 - s) := by
  obtain ⟨⟨T, hN, hcount⟩, -⟩ := (hM.1 a ε r hL π.K).2.1 _ 1 _ (fun _ : Fin 1 => ρ) φ Nat.one_pos
    (isobaric_single hR.cusp hR.unit hR.par)
  have hT0 : T = 0 := Multiset.eq_zero_of_forall_notMem fun t ht => by
    have h := hcount t
    rw [show {i : Fin 1 | CompletedLFunctionResults.IsAbs ρ t} = ∅ from Set.eq_empty_of_forall_notMem fun _ => not_abs hfl hR hty hΦ hT t,
      Set.ncard_empty, Multiset.count_eq_zero] at h
    exact h ht
  obtain ⟨E, E', hE, hE', -, -, hΛ, hε, hfe, hne⟩ := hN A χ hχ
  refine ⟨E, E', hE, hE', fun s hs => ?_, hε, hfe⟩
  obtain ⟨x, x', h1, h2, e, e'⟩ := hΛ s hs
  simp only [hT0, CompletedLFunctionResults.edge, CompletedLFunctionResults.pol, Multiset.zero_bind, Multiset.map_zero, Multiset.prod_zero, one_mul] at e e'
  refine ⟨e ▸ h1, e' ▸ h2, hne s (.inr hs.le), fun h0 => hne (1 - s) (.inl (by simp; linarith)) ?_⟩
  rw [hfe, sub_sub_cancel, h0, mul_zero]

theorem linvInf_diff (hR : IsRepOf r π ρ φ) (hχ : ∀ τ, Nonempty ((χ.inf τ).Equiv (φ.inf τ).dual))
    (hΦ : π.Critical Φ) (hty : IsType π.G Φ) (hT : IsOverTotallyComplexField π) :
    Differentiable ℂ (CompletedLFunctionResults.InfiniteLFactorInv A φ) ∧ Differentiable ℂ (CompletedLFunctionResults.InfiniteLFactorInv A χ) := by
  have key : ∀ w : InfinitePlace π.K, Differentiable ℂ (CompletedLFunctionResults.InverseLocalLFactor₂ A φ (.inr w)) ∧
      Differentiable ℂ (CompletedLFunctionResults.InverseLocalLFactor₂ A χ (.inr w)) := by
    intro w
    obtain ⟨q, rfl⟩ := (placeEquiv hty).surjective w
    have hτ : A.t (placeEquiv hty q) = emb π q.1.out ∨ A.t (placeEquiv hty q) = ComplexEmbedding.conjugate (emb π q.1.out) := by
      rcases InfinitePlace.mk_eq_iff.1 (A.pl (placeEquiv hty q)) with h | h
      · exact .inl h
      · exact .inr (by rw [← h]; exact (star_star _).symm)
    obtain ⟨-, h2, h3⟩ := place_factors hR hχ hΦ hty hT _ q.2 _ hτ
    have hr : (placeEquiv hty q).IsReal = False := eq_false (complex_place hT _)
    constructor
    · have e : CompletedLFunctionResults.InverseLocalLFactor₂ A φ (.inr (placeEquiv hty q)) = fun s => invGammaFactorProd (π.wt q.1.out) (s - π.x) := funext fun s => by
        rw [← h2, sub_add_cancel]; simp only [CompletedLFunctionResults.InverseLocalLFactor₂, hr]
      rw [e]
      exact Differentiable.fun_finsetProd fun k _ =>
        differentiable_Gammaℂ_inv.comp ((differentiable_id.sub_const _).add_const _)
    · have e : CompletedLFunctionResults.InverseLocalLFactor₂ A χ (.inr (placeEquiv hty q)) =
          fun s => invDualGammaFactorProd (π.wt (Qb.conj * q.1.out)) (1 - s - π.x) := funext fun s => by
        rw [← h3, show 1 - (1 - s - (π.x : ℂ) + π.x) = s by ring]; simp only [CompletedLFunctionResults.InverseLocalLFactor₂, hr]
      rw [e]
      exact Differentiable.fun_finsetProd fun k _ =>
        differentiable_Gammaℂ_inv.comp (((differentiable_const _).sub (((differentiable_const _).sub differentiable_id).sub_const _)).sub_const _)
  exact ⟨Differentiable.fun_finsetProd fun w _ => (key w).1, Differentiable.fun_finsetProd fun w _ => (key w).2⟩

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem lam_split {A : CompletedLFunctionResults.Aux F} {ψ : AutomorphicRepresentation.Fam F n} {s x : ℂ} (h : CompletedLFunctionResults.HasCompletedEulerProduct A ψ s x) (hx : x ≠ 0) {T : Set (RamanujanSelberg.Pl F)}
    (hT : T.Finite) :
    HasProd (fun w : {w // w ∉ T} => (CompletedLFunctionResults.InverseLocalLFactor₂ A ψ (.inl w.1) s)⁻¹)
      (x * (CompletedLFunctionResults.InfiniteLFactorInv A ψ s * ∏ v ∈ hT.toFinset, CompletedLFunctionResults.InverseLocalLFactor₂ A ψ (.inl v) s)) ∧
    ∀ v, CompletedLFunctionResults.InverseLocalLFactor₂ A ψ v s ≠ 0 := by
  have h0 : ∀ v, CompletedLFunctionResults.InverseLocalLFactor₂ A ψ v s ≠ 0 := fun v hv => hx <| tendsto_nhds_unique h <|
    tendsto_const_nhds.congr' <| (Filter.eventually_atTop.2 ⟨{v}, fun T hT => (Finset.prod_eq_zero
      (hT (Finset.mem_singleton_self v)) (by simp [hv])).symm⟩)
  refine ⟨?_, h0⟩
  let S : Finset (RamanujanSelberg.Pl F ⊕ InfinitePlace F) := hT.toFinset.disjSum Finset.univ
  let f := fun v => (CompletedLFunctionResults.InverseLocalLFactor₂ A ψ v s)⁻¹
  have hS : HasProd (fun v => if v ∈ S then CompletedLFunctionResults.InverseLocalLFactor₂ A ψ v s else 1) (∏ v ∈ S, if v ∈ S then CompletedLFunctionResults.InverseLocalLFactor₂ A ψ v s else 1) :=
    hasProd_prod_of_ne_finset_one fun v hv => if_neg hv
  have e := h.mul hS
  rw [Finset.prod_congr rfl fun v hv => if_pos hv, Finset.prod_disjSum, mul_comm (∏ v ∈ hT.toFinset, _)] at e
  have inj : Function.Injective fun w : {w // w ∉ T} => (Sum.inl w.1 : RamanujanSelberg.Pl F ⊕ InfinitePlace F) :=
    fun v w h => Subtype.ext (Sum.inl_injective h)
  refine ((inj.hasProd_iff ?_).2 e).congr_fun ?_
  · intro v hv
    have : v ∈ S := by
      rcases v with v | v
      · simpa [S] using (not_not.1 fun h => hv ⟨⟨v, h⟩, rfl⟩)
      · simp [S]
    simp [this, inv_mul_cancel₀ (h0 v)]
  · intro w
    have : (Sum.inl w.1 : RamanujanSelberg.Pl F ⊕ InfinitePlace F) ∉ S := by simpa [S] using w.2
    simp [this]

theorem countable_zero {G : ℂ → ℂ} (hd : Differentiable ℂ G) {z₀ : ℂ} (h : G z₀ ≠ 0) : {z | G z = 0}.Countable := by
  have hc := hd.differentiableOn.analyticOnNhd isOpen_univ
  rcases hc.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h' | h'
  · exact absurd (h' (Set.mem_univ z₀)) h
  · rw [Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE] at h'
    have : IsDiscrete {z | G z = 0} := by
      rw [isDiscrete_iff_forall_mem_exists_isOpen]
      intro z _
      obtain ⟨U, hU, hz, hsub⟩ := mem_nhdsWithin.1 (h' z (Set.mem_univ z))
      refine ⟨U, hU, Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
      · by_contra hne
        rcases hsub ⟨hy.1, hne⟩ with h1 | h1
        · exact h1 hy.2
        · exact h1 (Set.mem_univ y)
      · rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨hz, ‹_›⟩
    have : DiscreteTopology {z | G z = 0} := this.to_subtype
    exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

end ArtinGaloisProofs.CriticalFormFunctionalEquation₂

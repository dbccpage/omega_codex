import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.ActionOnPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

def cm_top {F : Type} [Group F] : F →* (⊤ : Subgroup F) where
  toFun f := ⟨f, Subgroup.mem_top f⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem cm_pow_st {k : Type} [Field k] {G : Type} [Group G] {KK : Type} [Field KK] [Algebra k KK]
    {af : G →* RingAut KK} (hk : ∀ (f : G) (c : k), af f (algebraMap k KK c) = algebraMap k KK c)
    {f : G} {P : Place k KK} (h : MapsPlaceTo af f P P) (m : ℕ) : MapsPlaceTo af (f ^ m) P P := by
  rw [cm_st hk] at h ⊢
  induction m with
  | zero => rw [pow_zero, cm_mv_one]
  | succ m ih => rw [pow_succ, cm_mv_mul, h, ih]

variable (p : ℕ) [Fact p.Prime]

theorem cm_low (hUpC : Up_Cut) (hFr : Fr_Cut) (hRk : Rank_Cut) (hTy : OpenSubgroupProPQuotientType p) (hGi : DeterminantFactorization.SurfaceSubgroupFirstProperty p)
    (hGal : Gal_Cut) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (hGG : ClassGroupPTorsion.QuotientBoundByGenus p k M) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (h1 : 1 ≤ n) (h3 : 3 ≤ 2 * g + n) (hPA : PreAll α β x) {U : Subgroup F} (hU : IsOpen (U : Set F))
    (hUn : U.Normal) {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
    [T2Space F1] [TotallyDisconnectedSpace F1] {q : U →* F1} (hUp : Up p U q) {KK : Type} [Field KK]
    [Algebra k KK] {ac : F →* RingAut KK} (hLin : Lin k ac) (hN : ∀ f : F, ac f = 1 → f ∈ QuotientKernel q)
    (j : M →ₐ[k] KK) (hFix : Fix ac j) (S : Finset (Place k M)) (hS : S.card = n)
    (hram : ∀ (P : Place k KK) (V : Place k M), P.1.comap (j : M →+* KK) = V.1 → V ∉ S →
      ∀ u : U, MapsPlaceTo ac (u : F) P P → (u : F) ∈ QuotientKernel q) :
    g ≤ FunctionFieldAdelesRiemannRoch.gen k M := by
  classical
  have htopo : IsOpen ((⊤ : Subgroup F) : Set F) := by rw [Subgroup.coe_top]; exact isOpen_univ
  obtain ⟨⟨F0, _, _, _, _, _, _, q0, hq0⟩, hall⟩ := hUpC p F ⊤ htopo
  obtain ⟨hPP0, -, -, -, hNN⟩ := hall F0 q0 hq0
  have hNq : QuotientKernel q ≤ QuotientKernel q0 := hNN U F1 q le_top hU hUp
  let q0' : F →* F0 := q0.comp cm_top
  have hct : Continuous (cm_top : F →* (⊤ : Subgroup F)) := by
    show Continuous fun f : F => (⟨f, Subgroup.mem_top f⟩ : (⊤ : Subgroup F))
    exact continuous_id.subtype_mk _
  have hq0c : Continuous q0' := by rw [MonoidHom.coe_comp]; exact hq0.1.comp hct
  have hq0s : Function.Surjective q0' := fun z => by
    obtain ⟨v, hv⟩ := hq0.2.1 z
    exact ⟨v.1, hv⟩
  have hq0N : ∀ f : F, f ∈ QuotientKernel q0 → q0' f = 1 := by
    rintro f ⟨v, hv, rfl⟩
    exact MonoidHom.mem_ker.1 hv
  obtain ⟨-, ⟨n1, cb, tb, hL⟩, hmain⟩ := hTy F g n α β x ⊤ h1 h3 hPA htopo
  obtain ⟨-, g0, α0, β0, y0, -, -, -, hMk0, -⟩ := hmain F0 q0 n1 cb tb hq0 hL
  have htf : ∀ z : F0, ∀ m : ℕ, 0 < m → z ^ m = 1 → z = 1 := fun z m hm hz => by
    by_contra hne
    exact (hGi F0 ⟨hPP0, Or.inr ⟨g0, n1, α0, β0, y0, hMk0⟩⟩ z hne).1 m hm hz
  have hi : U.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen U hU
    exact Subgroup.index_ne_zero_of_finite
  haveI := hUn
  obtain ⟨e, he⟩ := hFr F g n α β x h1 hPA
  have key : ∀ (m : ℕ) (e : Fin m → F), FreeAll e → m = (2 * g + n - 2) + 1 → g ≤ FunctionFieldAdelesRiemannRoch.gen k M := by
    intro m e he hm
    subst hm
    obtain ⟨⟨b, hb⟩, -⟩ := hRk p F (2 * g + n - 2) e ⊤ F0 q0 he htopo hq0
    obtain ⟨ι, ρ, hρc, hρs, hιj, hγf, -, hρq, -⟩ := hGal k M F F0 KK ac j q0' hLin hFix hq0c hq0s
      (fun f hf => hq0N f (hNq (hN f hf)))
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    have hun : ∀ γ : GaM M, FixesMaxProPUnramifiedOutside p S γ → ρ γ = 1 := by
      intro γ hγ
      by_contra hne
      obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (isOpen_compl_singleton (x := ρ γ)) (Set.mem_compl_singleton_iff.2 (Ne.symm hne))
      have hmem : γ ∈ W.toSubgroup.comap ρ := by
        refine hγ _ (W.isNormal'.comap ρ) (W.isOpen.preimage hρc)
          (by rw [Subgroup.index_comap_of_surjective _ hρs]; exact hPP0 _ W.isOpen W.isNormal') ?_
        intro V O hV hO δ hδ
        obtain ⟨f, hf⟩ := hγf δ
        rw [Subgroup.mem_comap, hρq δ f hf]
        suffices h : q0' f = 1 by rw [h]; exact one_mem _
        have hιm : ∀ m : M, ι (j m) = algebraMap M (AlgebraicClosure M) m := hιj
        let P : Place k KK := ⟨O.comap ι, fun c => by
            show ι (algebraMap k KK c) ∈ O
            rw [← AlgHom.commutes j c, hιm]
            have h0 : algebraMap k M c ∈ V.1 := V.2.1 c
            rw [← hO] at h0; exact h0, fun ht => V.2.2 (by
            rw [← hO, eq_top_iff]; intro m _
            show algebraMap M _ m ∈ O
            rw [← hιm]
            show j m ∈ O.comap ι
            rw [ht]; exact ValuationSubring.mem_top _)⟩
        have hPV : P.1.comap (j : M →+* KK) = V.1 := by
          rw [← hO]; ext m
          show ι (j m) ∈ O ↔ algebraMap M _ m ∈ O
          rw [hιm]
        have hPst : MapsPlaceTo ac f P P := fun z => by
          show ι z ∈ O ↔ ι (ac f z) ∈ O
          rw [hf]; exact hδ (ι z)
        have h2 := hram P V hPV hV ⟨_, Subgroup.pow_index_mem U f⟩ (cm_pow_st hLin.1 hPst U.index)
        have h4 : q0' f ^ U.index = 1 := by rw [← map_pow]; exact hq0N _ (hNq h2)
        exact htf _ U.index (Nat.pos_of_ne_zero hi) h4
      exact hW (Subgroup.mem_comap.1 hmem) rfl
    have hG := (hGG S _ F0 b ρ hSne hPP0 hb hρc hρs hun).1
    rw [Subgroup.index_top, hS] at hG
    omega
  exact key _ e he (by omega)

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison

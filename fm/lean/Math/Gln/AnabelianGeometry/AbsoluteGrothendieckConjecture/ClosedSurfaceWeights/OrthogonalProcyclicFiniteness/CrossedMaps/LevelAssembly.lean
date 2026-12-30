import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.LevelAssemblyStatement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {C : Subgroup F}
  (w : ∀ U : Subgroup F, F → F ⧸ U → ZMod p)

def cosetLevelSum (U : Subgroup F) (g : F) (φ : F ⧸ U → ZMod p) : ZMod p := ∑ᶠ q, φ q * w U g q

theorem levelSum_eq_sum (U : Subgroup F) [Fintype (F ⧸ U)] (g : F) (φ : F ⧸ U → ZMod p) :
    cosetLevelSum p w U g φ = ∑ q, φ q * w U g q :=
  finsum_eq_sum_of_fintype _

theorem levelSum_add (U : Subgroup F) [Finite (F ⧸ U)] (g : F) (φ ψ : F ⧸ U → ZMod p) :
    cosetLevelSum p w U g (φ + ψ) = cosetLevelSum p w U g φ + cosetLevelSum p w U g ψ := by
  letI := Fintype.ofFinite (F ⧸ U)
  simp only [levelSum_eq_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem levelSum_smul (U : Subgroup F) [Finite (F ⧸ U)] (g : F) (s : ZMod p)
    (φ : F ⧸ U → ZMod p) : cosetLevelSum p w U g (s • φ) = s * cosetLevelSum p w U g φ := by
  letI := Fintype.ofFinite (F ⧸ U)
  simp only [levelSum_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem levelPullback_injective {V : Subgroup F} (hV : IsOpen (V : Set F)) (hCV : C ≤ V)
    {ψ ψ' : F ⧸ V → ZMod p} (h : cosetFunctionPullback p hV hCV ψ = cosetFunctionPullback p hV hCV ψ') : ψ = ψ' := by
  funext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have := congrArg (fun f : locallyConstantModP p (F ⧸ C) => f (x : F ⧸ C)) h
  simpa only [levelPullback_mk] using this

theorem levelPullback_add {V : Subgroup F} (hV : IsOpen (V : Set F)) (hCV : C ≤ V)
    (ψ ψ' : F ⧸ V → ZMod p) :
    cosetFunctionPullback p hV hCV (ψ + ψ') = cosetFunctionPullback p hV hCV ψ + cosetFunctionPullback p hV hCV ψ' := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
  rw [LocallyConstant.add_apply, levelPullback_mk, levelPullback_mk, levelPullback_mk, Pi.add_apply]

theorem levelPullback_smul {V : Subgroup F} (hV : IsOpen (V : Set F)) (hCV : C ≤ V) (s : ZMod p)
    (ψ : F ⧸ V → ZMod p) : cosetFunctionPullback p hV hCV (s • ψ) = s • cosetFunctionPullback p hV hCV ψ := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
  rw [LocallyConstant.smul_apply, levelPullback_mk, levelPullback_mk, Pi.smul_apply]

variable [CompactSpace F]

theorem levelSum_comp_quotientMapOfLE {U V : Subgroup F} (hVU : V ≤ U) (hV : IsOpen (V : Set F))
    (hpush : cosetPushforward p hVU (w V) = w U) (g : F) (φ : F ⧸ U → ZMod p) :
    cosetLevelSum p w V g (fun q => φ (Subgroup.quotientMapOfLE hVU q)) = cosetLevelSum p w U g φ := by
  classical
  have : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U (Subgroup.isOpen_mono hVU hV)
  letI := Fintype.ofFinite (F ⧸ V)
  letI := Fintype.ofFinite (F ⧸ U)
  rw [levelSum_eq_sum, levelSum_eq_sum, ← hpush]
  have hin : ∀ q, cosetPushforward p hVU (w V) g q =
      ∑ q' ∈ Finset.univ.filter (fun q' => Subgroup.quotientMapOfLE hVU q' = q), w V g q' := by
    intro q
    show ∑ᶠ (q' : F ⧸ V) (_ : Subgroup.quotientMapOfLE hVU q' = q), w V g q' = _
    rw [Finset.sum_filter, ← finsum_eq_sum_of_fintype]
    exact finsum_congr fun q' => finsum_eq_if
  simp only [hin, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (Subgroup.quotientMapOfLE hVU)
    (fun q' => φ (Subgroup.quotientMapOfLE hVU q') * w V g q')]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' hq' => ?_
  rw [(Finset.mem_filter.1 hq').2]

theorem levelSum_eq_of_levelPullback_eq {U0 : Subgroup F}
    (hpush : ∀ (U V : Subgroup F) (hVU : V ≤ U), IsOpen (V : Set F) → C ≤ V → U ≤ U0 →
      cosetPushforward p hVU (w V) = w U)
    {U U' : Subgroup F} (hU : IsOpen (U : Set F)) (hCU : C ≤ U) (hU0 : U ≤ U0)
    (hU' : IsOpen (U' : Set F)) (hCU' : C ≤ U') (hU0' : U' ≤ U0)
    (ψ : F ⧸ U → ZMod p) (ψ' : F ⧸ U' → ZMod p)
    (h : cosetFunctionPullback p hU hCU ψ = cosetFunctionPullback p hU' hCU' ψ') (g : F) :
    cosetLevelSum p w U g ψ = cosetLevelSum p w U' g ψ' := by
  have hV : IsOpen ((U ⊓ U' : Subgroup F) : Set F) := hU.inter hU'
  have hCV : C ≤ U ⊓ U' := le_inf hCU hCU'
  rw [← levelSum_comp_quotientMapOfLE p w (inf_le_left : U ⊓ U' ≤ U) hV (hpush _ _ _ hV hCV hU0) g ψ,
    ← levelSum_comp_quotientMapOfLE p w (inf_le_right : U ⊓ U' ≤ U') hV (hpush _ _ _ hV hCV hU0') g ψ']
  congr 1
  apply levelPullback_injective p hV hCV
  rw [← levelPullback_of_le p hU hCU hV hCV inf_le_left, ← levelPullback_of_le p hU' hCU' hV hCV inf_le_right, h]

theorem levelSum_mul_crossed {V : Subgroup F} (hV : IsOpen (V : Set F)) (hcr : isCosetCrossedMap p V (w V))
    (g h : F) (φ : F ⧸ V → ZMod p) :
    cosetLevelSum p w V (g * h) φ = cosetLevelSum p w V g φ + cosetLevelSum p w V h (fun q => φ (g • q)) := by
  have : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  let _ := Fintype.ofFinite (F ⧸ V)
  simp only [levelSum_eq_sum, hcr.2 g h, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  exact (Equiv.sum_comp (MulAction.toPerm g) (fun q => φ q * w V h (g⁻¹ • q))).symm.trans
    (Finset.sum_congr rfl fun q _ => by simp [MulAction.toPerm_apply])

end

theorem levelAssembly_holds : compatibleLevelsAssemble p := by
  intro F _ _ _ _ _ _ C U0 hU0o hCU0 w hcr hpush
  classical
  have hrep : ∀ f : locallyConstantModP p (F ⧸ C), ∃ (V : Subgroup F) (hV : IsOpen (V : Set F)) (hCV : C ≤ V)
      (_ : V ≤ U0) (φ : F ⧸ V → ZMod p), f = cosetFunctionPullback p hV hCV φ := by
    intro f
    obtain ⟨V, hV, hCV, φ, hf⟩ := exists_eq_levelPullback p f
    refine ⟨V ⊓ U0, hV.inter hU0o, le_inf hCV hCU0, inf_le_right,
      fun q => φ (Subgroup.quotientMapOfLE inf_le_left q), ?_⟩
    rw [hf]
    exact levelPullback_of_le p hV hCV (hV.inter hU0o) (le_inf hCV hCU0) inf_le_left φ
  choose V hV hCV hVU0 φ hφ using hrep
  have hfin : ∀ f, Finite (F ⧸ V f) := fun f => Subgroup.quotient_finite_of_isOpen _ (hV f)
  have KEY : ∀ (g : F) (f : locallyConstantModP p (F ⧸ C)) (U : Subgroup F) (hU : IsOpen (U : Set F))
      (hCU : C ≤ U) (_ : U ≤ U0) (ψ : F ⧸ U → ZMod p), f = cosetFunctionPullback p hU hCU ψ →
      cosetLevelSum p w (V f) g (φ f) = cosetLevelSum p w U g ψ := by
    intro g f U hU hCU hU0 ψ hf
    exact levelSum_eq_of_levelPullback_eq p w hpush (hV f) (hCV f) (hVU0 f) hU hCU hU0 (φ f) ψ ((hφ f).symm.trans hf) g
  let d : F → measureModP p (F ⧸ C) := fun g =>
    { toFun := fun f => cosetLevelSum p w (V f) g (φ f)
      map_add' := by
        intro f1 f2
        have hU : IsOpen ((V f1 ⊓ V f2 : Subgroup F) : Set F) := (hV f1).inter (hV f2)
        have hCU : C ≤ V f1 ⊓ V f2 := le_inf (hCV f1) (hCV f2)
        have hU0 : V f1 ⊓ V f2 ≤ U0 := inf_le_left.trans (hVU0 f1)
        have : Finite (F ⧸ (V f1 ⊓ V f2)) := Subgroup.quotient_finite_of_isOpen _ hU
        let ψ1 := fun q => φ f1 (Subgroup.quotientMapOfLE (inf_le_left : V f1 ⊓ V f2 ≤ V f1) q)
        let ψ2 := fun q => φ f2 (Subgroup.quotientMapOfLE (inf_le_right : V f1 ⊓ V f2 ≤ V f2) q)
        have h1 : f1 = cosetFunctionPullback p hU hCU ψ1 :=
          (hφ f1).trans (levelPullback_of_le p (hV f1) (hCV f1) hU hCU inf_le_left (φ f1))
        have h2 : f2 = cosetFunctionPullback p hU hCU ψ2 :=
          (hφ f2).trans (levelPullback_of_le p (hV f2) (hCV f2) hU hCU inf_le_right (φ f2))
        have h12 : f1 + f2 = cosetFunctionPullback p hU hCU (ψ1 + ψ2) := by
          rw [levelPullback_add, ← h1, ← h2]
        show cosetLevelSum p w (V (f1 + f2)) g (φ (f1 + f2)) =
          cosetLevelSum p w (V f1) g (φ f1) + cosetLevelSum p w (V f2) g (φ f2)
        rw [KEY g _ _ hU hCU hU0 _ h12, KEY g _ _ hU hCU hU0 _ h1, KEY g _ _ hU hCU hU0 _ h2,
          levelSum_add]
      map_smul' := by
        intro s f
        have := hfin f
        have h1 : s • f = cosetFunctionPullback p (hV f) (hCV f) (s • φ f) :=
          (congrArg (s • ·) (hφ f)).trans (levelPullback_smul p (hV f) (hCV f) s (φ f)).symm
        show cosetLevelSum p w (V (s • f)) g (φ (s • f)) = s • cosetLevelSum p w (V f) g (φ f)
        rw [KEY g _ _ (hV f) (hCV f) (hVU0 f) _ h1, levelSum_smul, smul_eq_mul] }
  have hd : ∀ g f, d g f = cosetLevelSum p w (V f) g (φ f) := fun _ _ => rfl
  refine ⟨d, ⟨fun g h => ?_, fun f => ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro f
    have hcf : LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) g) f =
        cosetFunctionPullback p (hV f) (hCV f) (fun q => φ f (g • q)) :=
      (congrArg (LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) g)) (hφ f)).trans
        (comap_levelPullback p (hV f) (hCV f) (φ f) g)
    show d (g * h) f = d g f + d h (LocallyConstant.comap (smulContinuousMap (X := F ⧸ C) g) f)
    rw [hd, hd, hd, KEY h _ _ (hV f) (hCV f) (hVU0 f) _ hcf]
    exact levelSum_mul_crossed p w (hV f) (hcr _ (hV f) (hCV f) (hVU0 f)) g h (φ f)
  · have := hfin f
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g0
    have hq : ∀ q, ∀ᶠ g in nhds g0, w (V f) g q = w (V f) g0 q := fun q =>
      (IsLocallyConstant.iff_eventually_eq _).1 ((hcr _ (hV f) (hCV f) (hVU0 f)).1 q) g0
    filter_upwards [Filter.eventually_all.2 hq] with g hg
    show cosetLevelSum p w (V f) g (φ f) = cosetLevelSum p w (V f) g0 (φ f)
    unfold cosetLevelSum
    exact finsum_congr fun q => by rw [hg q]
  · intro U hU hCU hU0 g ψ
    exact KEY g _ U hU hCU hU0 ψ rfl

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂

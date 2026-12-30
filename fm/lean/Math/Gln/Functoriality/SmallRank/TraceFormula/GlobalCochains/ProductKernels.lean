import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.ProductTestFunctions
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ProductIntegratedOperator
open SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel SimpleTraceFormula.TensorTestFunction LocalHarmonicAnalysis
section pi
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
theorem locallyCompactGroup_pi (ι : Type) [Fintype ι] : LG (ι → G) :=
  { toIsTopologicalGroup := inferInstance, toLocallyCompactSpace := inferInstance, toT2Space := inferInstance,
    toSecondCountableTopology := inferInstance, toBorelSpace := Pi.borelSpace }
attribute [local instance] locallyCompactGroup_pi
theorem unimodularHaar_pi₂ (ι : Type) [Fintype ι] (μ : Measure G) [IsTwoSidedHaarMeasure μ] : IsTwoSidedHaarMeasure (Measure.pi fun _ : ι => μ) :=
  { toIsHaarMeasure := inferInstance, toIsMulRightInvariant := inferInstance, toIsInvInvariant := inferInstance }
attribute [local instance] unimodularHaar_pi₂
def eS (k : ℕ) : (Fin (k + 1) → G) ≃ₜ* G × (Fin k → G) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := funext fun i => Fin.cases rfl (fun j => rfl) i
  right_inv p := by simp
  map_mul' f f' := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using continuous_fst
    · simpa [Function.comp_def] using (continuous_apply j).comp (continuous_snd (X := G) (Y := Fin k → G))
variable (μ : Measure G) [IsTwoSidedHaarMeasure μ]
theorem map_eS_pi_eq_prod (k : ℕ) : (Measure.pi fun _ : Fin (k + 1) => μ).map (eS k) = μ.prod (Measure.pi fun _ : Fin k => μ) := by
  have := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).map_eq
  convert this using 2
  funext f
  refine Prod.ext rfl (funext fun j => ?_)
  simp [eS, MeasurableEquiv.piFinSuccAbove]
  rfl
theorem cS {ι : Type} [DecidableEq ι] (i : ι) : Continuous (MonoidHom.mulSingle (fun _ : ι => G) i) :=
  continuous_mulSingle (A := fun _ : ι => G) i
theorem first_factor_eq_mulSingle_zero (k : ℕ) (a : G) : j1 (eS k) a = (Pi.mulSingle 0 a : Fin (k + 1) → G) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · show (Fin.cons a (1 : Fin k → G) : Fin (k + 1) → G) 0 = _
    simp
  · show (Fin.cons a (1 : Fin k → G) : Fin (k + 1) → G) j.succ = _
    simp [(Fin.succ_ne_zero j)]
theorem second_factor_mulSingle_eq_succ (k : ℕ) (i : Fin k) (a : G) : j2 (eS k) (Pi.mulSingle i a) = (Pi.mulSingle i.succ a : Fin (k + 1) → G) := by
  funext l
  refine Fin.cases ?_ (fun j => ?_) l
  · show (Fin.cons (1 : G) (Pi.mulSingle i a) : Fin (k + 1) → G) 0 = _
    simp [(Fin.succ_ne_zero i).symm]
  · show (Fin.cons (1 : G) (Pi.mulSingle i a) : Fin (k + 1) → G) j.succ = _
    simp [Pi.mulSingle_apply]
theorem Op_comp {K K' : Type} [Group K] [TopologicalSpace K] [Group K'] [TopologicalSpace K'] [MeasurableSpace K]
    [SecondCountableTopology K] [BorelSpace K]
    (π : UnitaryContinuousRep K') (j : K →* K') (hj : Continuous j) {ν : Measure K} {g : K → ℂ} (hg : Integrable g ν) (v) :
    Op (π.comp j hj) ν g v = ∫ x, g x • π.ρ (j x) v ∂ν := by
  rw [Op, dif_pos hg]; rfl
theorem op_fin : ∀ (k : ℕ) (π : UnitaryContinuousRep (Fin k → G)) (g : Fin k → G → ℂ), (∀ i, Integrable (g i) μ) →
    Op π (Measure.pi fun _ : Fin k => μ) (fun x => ∏ i, g i (x i)) =
      (List.ofFn fun i => Op (π.comp (MonoidHom.mulSingle (fun _ => G) i) (cS i)) μ (g i)).prod := by
  intro k
  induction k with
  | zero =>
    intro π g _
    ext v
    have i1 : Integrable (fun x : Fin 0 → G => ∏ i, g i (x i)) (Measure.pi fun _ : Fin 0 => μ) := by
      simp
    rw [Op_eq π i1, Measure.pi_of_empty _ (1 : Fin 0 → G), integral_dirac]
    simp
  | succ k ih =>
    intro π g hg
    have ip : Integrable (fun y : Fin k → G => ∏ j, g j.succ (y j)) (Measure.pi fun _ : Fin k => μ) :=
      Integrable.fintype_prod fun j => hg j.succ
    have e : (fun x : Fin (k + 1) → G => ∏ i, g i (x i)) = tp (eS k) (g 0) fun y => ∏ j, g j.succ (y j) := by
      funext x; simp [tp, eS, Fin.prod_univ_succ]
    rw [e, integratedOperator_tensorTestFunction (eS k) (map_eS_pi_eq_prod μ k) π (hg 0) ip, ih _ _ fun j => hg j.succ, List.ofFn_succ, List.prod_cons]
    congr 1
    · ext v
      rw [Op_comp _ _ _ (hg 0), Op_comp _ _ _ (hg 0)]
      refine integral_congr_ae (.of_forall fun a => ?_)
      show _ • π.ρ (j1 (eS k) a) v = _ • π.ρ (Pi.mulSingle 0 a) v
      rw [first_factor_eq_mulSingle_zero]
    · congr 2
      funext i
      ext v
      rw [Op_comp _ _ _ (hg i.succ), Op_comp _ _ _ (hg i.succ)]
      refine integral_congr_ae (.of_forall fun a => ?_)
      show _ • π.ρ (j2 (eS k) (Pi.mulSingle i a)) v = _ • π.ρ (Pi.mulSingle i.succ a) v
      rw [second_factor_mulSingle_eq_succ]
def eR {I J : Type} (ε : J ≃ I) : (I → G) ≃ₜ* (J → G) where
  toFun x := x ∘ ε
  invFun y := y ∘ ε.symm
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem op_list {I : Type} [Fintype I] [DecidableEq I] (l : List I) (hl : l.Nodup) (hm : ∀ i, i ∈ l)
    (ν : Measure (I → G)) (hν : ∀ s : I → Set G, (∀ i, MeasurableSet (s i)) → ν (Set.univ.pi s) = ∏ i, μ (s i))
    (π : UnitaryContinuousRep (I → G)) (g : I → G → ℂ) (hg : ∀ i, Integrable (g i) μ) :
    Op π ν (fun x => ∏ i, g i (x i)) =
      (l.map fun i => Op (π.comp (MonoidHom.mulSingle (fun _ => G) i) (cS i)) μ (g i)).prod := by
  obtain rfl : ν = Measure.pi fun _ : I => μ := (Measure.pi_eq hν).symm
  let ε : Fin l.length ≃ I := hl.getEquivOfForallMemList l hm
  have hε : ∀ j, ε j = l.get j := fun j => rfl
  let Φ : (I → G) ≃ₜ* (Fin l.length → G) := eR ε
  have hΦ : (Measure.pi fun _ : I => μ).map Φ = Measure.pi fun _ : Fin l.length => μ := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply (map_continuous Φ).measurable (MeasurableSet.univ_pi hs)]
    have : Φ ⁻¹' Set.univ.pi s = Set.univ.pi fun i => s (ε.symm i) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h i => by simpa [Φ, eR] using h (ε.symm i), fun h j => by simpa [Φ, eR] using h (ε j)⟩
    rw [this, Measure.pi_pi]
    exact Fintype.prod_equiv ε.symm _ _ fun i => rfl
  let σ : UnitaryContinuousRep (Fin l.length → G) := π.comp (Φ.symm : (Fin l.length → G) →* (I → G)) Φ.symm.continuous
  have hf := op_fin μ l.length σ (fun j => g (ε j)) fun j => hg _
  have i1 : Integrable (fun x : I → G => ∏ i, g i (x i)) (Measure.pi fun _ : I => μ) := Integrable.fintype_prod hg
  have i2 : Integrable (fun y : Fin l.length → G => ∏ j, g (ε j) (y j)) (Measure.pi fun _ : Fin l.length => μ) :=
    Integrable.fintype_prod fun j => hg _
  have e1 : Op π (Measure.pi fun _ : I => μ) (fun x => ∏ i, g i (x i)) =
      Op σ (Measure.pi fun _ : Fin l.length => μ) (fun y => ∏ j, g (ε j) (y j)) := by
    ext v
    have me : MeasurableEmbedding Φ := Φ.toHomeomorph.measurableEmbedding
    rw [Op_eq π i1, Op_eq σ i2, ← hΦ, me.integral_map]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have : Φ.symm (Φ x) = x := Φ.symm_apply_apply x
    have e3 : ∏ j, g (ε j) (Φ x j) = ∏ i, g i (x i) := Fintype.prod_equiv ε _ _ fun j => rfl
    show _ • π.ρ x v = (∏ j, g (ε j) (Φ x j)) • π.ρ (Φ.symm (Φ x)) v
    rw [this, e3]
  rw [e1, hf]
  congr 1
  conv_rhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  congr 1
  funext j
  ext v
  show _ = Op (π.comp (MonoidHom.mulSingle (fun _ => G) (l.get j)) (cS _)) μ (g (l.get j)) v
  rw [← hε, Op_comp _ _ _ (hg _), Op_comp _ _ _ (hg _)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  show _ • π.ρ (Φ.symm (Pi.mulSingle j a)) v = _ • π.ρ (Pi.mulSingle (ε j) a) v
  congr 3
  funext i
  show (Pi.mulSingle j a : Fin l.length → G) (ε.symm i) = _
  simp only [Pi.mulSingle_apply, Equiv.symm_apply_eq]
theorem op_list' {I : Type} [Fintype I] [DecidableEq I] [m : MeasurableSpace (I → G)] [hb : BorelSpace (I → G)]
    (l : List I) (hl : l.Nodup) (hm : ∀ i, i ∈ l)
    (ν : Measure (I → G)) (hν : ∀ s : I → Set G, (∀ i, MeasurableSet (s i)) → ν (Set.univ.pi s) = ∏ i, μ (s i))
    (π : UnitaryContinuousRep (I → G)) (g : I → G → ℂ) (hg : ∀ i, Integrable (g i) μ) :
    Op π ν (fun x => ∏ i, g i (x i)) =
      (l.map fun i => Op (π.comp (MonoidHom.mulSingle (fun _ => G) i) (cS i)) μ (g i)).prod := by
  obtain rfl : m = MeasurableSpace.pi := hb.measurable_eq.trans (Pi.borelSpace (X := fun _ : I => G)).measurable_eq.symm
  exact op_list μ l hl hm ν hν π g hg
theorem convolution_prod_eq_prod {I : Type} [Fintype I] [m : MeasurableSpace (I → G)] [hb : BorelSpace (I → G)]
    (ν : Measure (I → G)) (hν : ∀ s : I → Set G, (∀ i, MeasurableSet (s i)) → ν (Set.univ.pi s) = ∏ i, μ (s i))
    (g h : I → G → ℂ) (x : I → G) :
    cv ν (fun y => ∏ i, g i (y i)) (fun y => ∏ i, h i (y i)) x = ∏ i, cv μ (g i) (h i) (x i) := by
  obtain rfl : m = MeasurableSpace.pi := hb.measurable_eq.trans (Pi.borelSpace (X := fun _ : I => G)).measurable_eq.symm
  obtain rfl : ν = Measure.pi fun _ => μ := (Measure.pi_eq hν).symm
  simp only [cv, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (fun i y => g i y * h i (y⁻¹ * x i))
end pi
theorem op_tail {H G G' J : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G'] (e : H ≃ₜ* G × G')
    {μ : Measure H} [IsTwoSidedHaarMeasure μ] {m : Measure G} [IsTwoSidedHaarMeasure m] {m' : Measure G'} [IsTwoSidedHaarMeasure m'] (hm : μ.map e = m.prod m') (π : UnitaryContinuousRep H)
    {h : G → ℂ} {f : G' → ℂ} (ih : Integrable h m) (jf : Integrable f m') (s : Finset J) {a b : J → H → ℂ}
    (ia : ∀ j, Integrable (a j) μ) (ib : ∀ j, Integrable (b j) μ)
    (he : tp e h f = fun x => ∑ j ∈ s, cv μ (a j) (b j) x) (v : π.E) :
    Op (π.comp (j1 e) (j1_cont e)) m h (Op (π.comp (j2 e) (j2_cont e)) m' f v) =
      ∑ j ∈ s, Op π μ (a j) (Op π μ (b j) v) := by
  have t := integratedOperator_tensorTestFunction e hm π ih jf
  rw [he, Op_sum π s fun j => integrable_groupConvolution (ia j) (ib j)] at t
  have := congrArg (fun T : π.E →L[ℂ] π.E => T v) t
  simp only [ContinuousLinearMap.sum_apply, integratedOperator_convolution π (ia _) (ib _)] at this
  exact this.symm
section fold
variable {I : Type} [DecidableEq I] {D : I → Type} [∀ i, Fintype (D i)] [Fintype (∀ j, D j)] {X V : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V] (st : I → X → X) (f : X → (∀ j, D j) → V) (O : ∀ i, D i → D i → V →L[ℂ] V)
  (hst : ∀ i c p, f (st i c) p = ∑ t, O i (p i) t (f c (Function.update p i t)))
include hst
open scoped Classical in
theorem fold_ent (y : X) (l : List I) (hl : l.Nodup) (p : ∀ j, D j) :
    f (l.foldr st y) p = ∑ q : ∀ j, D j, if ∀ j, j ∉ l → p j = q j then
      (l.map fun i => O i (p i) (q i)).prod (f y q) else 0 := by
  induction l generalizing p with
  | nil =>
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      rw [if_neg fun h => hq (funext fun j => (h j (by simp)).symm)]
    · simp
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    rw [List.foldr_cons, hst]
    simp only [ih hl', map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (q i)]
    · have m : (l.map fun a => O a (Function.update p i (q i) a) (q a)) = l.map fun a => O a (p a) (q a) :=
        List.map_congr_left fun a ha => by
          rw [Function.update_of_ne (fun e => hi (by rw [← e]; exact ha))]
      by_cases h : ∀ j, j ∉ i :: l → p j = q j
      · have h' : ∀ j, j ∉ l → Function.update p i (q i) j = q j := fun j hj => by
          by_cases e : j = i
          · subst e; simp
          · rw [Function.update_of_ne e]; exact h j (by simp [e, hj])
        rw [if_pos h, if_pos h', m, List.map_cons, List.prod_cons]
        rfl
      · have h' : ¬ ∀ j, j ∉ l → Function.update p i (q i) j = q j := fun h' => h fun j hj => by
          have := h' j (fun m => hj (by simp [m]))
          rwa [Function.update_of_ne (fun e => hj (by simp [e]))] at this
        rw [if_neg h, if_neg h', map_zero]
    · intro t _ ht
      rw [if_neg, map_zero]
      intro h
      have := h i hi
      simp at this
      exact ht this
    · simp
end fold
end TwistedTraceFormula.ProductIntegratedOperator

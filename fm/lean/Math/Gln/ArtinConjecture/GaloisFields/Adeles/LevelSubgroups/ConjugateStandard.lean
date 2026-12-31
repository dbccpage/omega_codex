import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.EigenclassDecomposition
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z4conj

section loc
variable {F : Type} [Field F] {N : ℕ} (A : ValuationSubring F)

def IsIntegralGL₃ (g : GL (Fin N) F) : Prop := (∀ i j, g.val i j ∈ A) ∧ ∀ i j, (g⁻¹).val i j ∈ A

theorem mem_range_map_of_intg {g : GL (Fin N) F} (h : IsIntegralGL₃ A g) :
    g ∈ (GeneralLinearGroup.map (n := Fin N) A.subtype).range := by
  refine ⟨⟨(Matrix.of fun i j => ⟨g.val i j, h.1 i j⟩ : Matrix (Fin N) (Fin N) A),
    (Matrix.of fun i j => ⟨(g⁻¹).val i j, h.2 i j⟩ : Matrix (Fin N) (Fin N) A), ?_, ?_⟩, ?_⟩
  · apply Matrix.map_injective (f := A.subtype) Subtype.val_injective
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact g.mul_inv
  · apply Matrix.map_injective (f := A.subtype) Subtype.val_injective
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact g.inv_mul
  · ext i j; rfl

theorem intg_of_mem_range_map {g : GL (Fin N) F}
    (h : g ∈ (GeneralLinearGroup.map (n := Fin N) A.subtype).range) : IsIntegralGL₃ A g := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨fun i j => (c.val i j).2, fun i j => ?_⟩
  rw [← map_inv]
  exact ((c⁻¹).val i j).2

theorem exists_conj [IsPrincipalIdealRing A] {G : Type} [Group G] (φ : G →* GL (Fin N) F)
    {ι : Type} [Fintype ι] [Nonempty ι] (h : ι → GL (Fin N) F)
    (hh : ∀ u i, ∃ j, ∃ k : GL (Fin N) F, (∀ a b, k.val a b ∈ A) ∧ φ u * h i = h j * k) :
    ∃ g : GL (Fin N) F, ∀ u, IsIntegralGL₃ A (g⁻¹ * φ u * g) := by
  let col : ι × Fin N → (Fin N → F) := fun x r => (h x.1).val r x.2
  let M : Submodule A (Fin N → F) := Submodule.span A (Set.range col)
  have hst : ∀ u, ∀ v ∈ M, (φ u).val *ᵥ v ∈ M := by
    intro u v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
        obtain ⟨⟨i, c⟩, rfl⟩ := hv
        obtain ⟨j, k, hk, he⟩ := hh u i
        have e : (φ u).val *ᵥ col (i, c) = ∑ l, (⟨k.val l c, hk l c⟩ : A) • col (j, l) := by
          funext r
          have := congrArg (fun m : GL (Fin N) F => m.val r c) he
          simp only [Units.val_mul, Matrix.mul_apply] at this
          simp only [Finset.sum_apply, Pi.smul_apply, col, Matrix.mulVec, dotProduct]
          refine this.trans (Finset.sum_congr rfl fun l _ => ?_)
          exact mul_comm _ _
        rw [e]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, l), rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact M.add_mem hx hy
    | smul a x _ hx => rw [Matrix.mulVec_smul]; exact M.smul_mem a hx
  have : Submodule.IsLattice F M := ⟨Submodule.fg_span (Set.finite_range _), by
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have hv : v = ∑ l, (((h i)⁻¹).val *ᵥ v) l • col (i, l) := by
      funext r
      have : v = (h i).val *ᵥ (((h i)⁻¹).val *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
      conv_lhs => rw [this]
      simp [col, Matrix.mulVec, dotProduct, mul_comm]
    rw [hv]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Submodule.subset_span ⟨(i, l), rfl⟩))⟩
  have := Submodule.IsLattice.free F M
  let b₀ := Module.Free.chooseBasis A M
  have hc : Fintype.card (Module.Free.ChooseBasisIndex A M) = N := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Submodule.IsLattice.finrank_of_pi F M, Fintype.card_fin]
  let b : Module.Basis (Fin N) A M := b₀.reindex (Fintype.equivFinOfCardEq hc)
  let g : GL (Fin N) F := GeneralLinearGroup.mkOfDetNeZero (Matrix.of fun r l => (b l).val r) (by
    have hli : LinearIndependent F (fun l => (b l).val) := by
      have e : ⇑(b.extendOfIsLattice F) = fun l => (b l).val := funext (Module.Basis.extendOfIsLattice_apply F b)
      exact e ▸ (b.extendOfIsLattice F).linearIndependent
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hli)).ne_zero)
  have key : ∀ u, ∀ i j, (g⁻¹ * φ u * g).val i j ∈ A := by
    intro u i j
    let C : Matrix (Fin N) (Fin N) F :=
      Matrix.of fun l j => ((b.repr ⟨(φ u).val *ᵥ (b j).val, hst u _ (b j).2⟩ l : A) : F)
    have e : (φ u * g).val = g.val * C := by
      ext r c
      have := congrArg (fun x : M => x.val r) (b.sum_repr ⟨(φ u).val *ᵥ (b c).val, hst u _ (b c).2⟩)
      simp only [Submodule.coe_sum, Finset.sum_apply] at this
      refine (Eq.trans ?_ this.symm).trans ?_
      · rfl
      · exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have : (g⁻¹ * φ u * g).val = C := by
      rw [mul_assoc, Units.val_mul, e, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [this]
    exact SetLike.coe_mem _
  refine ⟨g, fun u => ⟨key u, ?_⟩⟩
  have : (g⁻¹ * φ u * g)⁻¹ = g⁻¹ * φ u⁻¹ * g := by rw [map_inv]; group
  rw [this]
  exact key u⁻¹

end loc

open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def IntegralAdelicUnitSet : Set (FiniteAdelicGeneralLinear₂ K N) := {g | ∀ i j, (∀ w, g.val i j w ∈ w.adicCompletionIntegers K) ∧
  ∀ w, (g⁻¹).val i j w ∈ w.adicCompletionIntegers K}

theorem isOpen_integralAdelicUnitSet : IsOpen (IntegralAdelicUnitSet (K := K) (N := N)) := by
  have hO : IsOpen {x : FiniteAdeles₈ K | ∀ w, x w ∈ w.adicCompletionIntegers K} :=
    RestrictedProduct.isOpen_forall_mem fun w => Valued.isOpen_valuationSubring _
  have e : IntegralAdelicUnitSet (K := K) (N := N) = ⋂ i, ⋂ j,
      ((fun g : FiniteAdelicGeneralLinear₂ K N => g.val i j) ⁻¹' {x : FiniteAdeles₈ K | ∀ w, x w ∈ w.adicCompletionIntegers K}) ∩
      ((fun g : FiniteAdelicGeneralLinear₂ K N => (g⁻¹).val i j) ⁻¹' {x : FiniteAdeles₈ K | ∀ w, x w ∈ w.adicCompletionIntegers K}) := by
    ext g; simp [IntegralAdelicUnitSet]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (hO.preimage (Units.continuous_val.matrix_elem i j)).inter
      (hO.preimage (Units.continuous_coe_inv.matrix_elem i j))

theorem one_mem_integralAdelicUnitSet : (1 : FiniteAdelicGeneralLinear₂ K N) ∈ IntegralAdelicUnitSet (K := K) (N := N) := by
  have h : ∀ i j w, (1 : FiniteAdelicGeneralLinear₂ K N).val i j w ∈ w.adicCompletionIntegers K := by
    intro i j w
    have e : (1 : FiniteAdelicGeneralLinear₂ K N).val i j w = ((1 : GL (Fin N) (w.adicCompletion K)).val i j) := by
      rw [← map_one (cpt w)]; rfl
    rw [e]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  intro i j
  exact ⟨h i j, by rw [inv_one]; exact h i j⟩

theorem intg_cpt_of_mem_OSet {g : FiniteAdelicGeneralLinear₂ K N} (hg : g ∈ IntegralAdelicUnitSet (K := K) (N := N)) (w : RamanujanSelberg.Pl K) :
    IsIntegralGL₃ (w.adicCompletionIntegers K) (cpt w g) :=
  ⟨fun i j => (hg i j).1 w, fun i j => by rw [← map_inv]; exact (hg i j).2 w⟩

theorem eventually_cofinite_intg_cpt (g : FiniteAdelicGeneralLinear₂ K N) :
    ∀ᶠ w in cofinite, IsIntegralGL₃ (w.adicCompletionIntegers K) (cpt w g) := by
  have h1 : ∀ᶠ w in cofinite, ∀ i j, g.val i j w ∈ w.adicCompletionIntegers K :=
    eventually_all.2 fun i => eventually_all.2 fun j => (g.val i j).2
  have h2 : ∀ᶠ w in cofinite, ∀ i j, (g⁻¹).val i j w ∈ w.adicCompletionIntegers K :=
    eventually_all.2 fun i => eventually_all.2 fun j => ((g⁻¹).val i j).2
  filter_upwards [h1, h2] with w a b
  exact ⟨a, fun i j => by rw [← map_inv]; exact b i j⟩

theorem exists_global (f : ∀ w : RamanujanSelberg.Pl K, GL (Fin N) (w.adicCompletion K))
    (hf : ∀ᶠ w in cofinite, IsIntegralGL₃ (w.adicCompletionIntegers K) (f w)) :
    ∃ a : FiniteAdelicGeneralLinear₂ K N, ∀ w, cpt w a = f w := by
  have h1 : ∀ i j, ∀ᶠ w in cofinite, (f w).val i j ∈ w.adicCompletionIntegers K :=
    fun i j => hf.mono fun w h => h.1 i j
  have h2 : ∀ i j, ∀ᶠ w in cofinite, ((f w)⁻¹).val i j ∈ w.adicCompletionIntegers K :=
    fun i j => hf.mono fun w h => h.2 i j
  let ev (w : RamanujanSelberg.Pl K) : FiniteAdeles₈ K →+* w.adicCompletion K :=
    RestrictedProduct.evalRingHom (fun u : RamanujanSelberg.Pl K => u.adicCompletion K) w
  let a : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) := Matrix.of fun i j => ⟨fun w => (f w).val i j, h1 i j⟩
  let a' : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K) := Matrix.of fun i j => ⟨fun w => ((f w)⁻¹).val i j, h2 i j⟩
  have ext' : ∀ m m' : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K), (∀ w, m.map (ev w) = m'.map (ev w)) → m = m' :=
    fun m m' h => by
      refine Matrix.ext fun i j => FiniteAdeleRing.ext K fun w => ?_
      exact congrFun (congrFun (h w) i) j
  refine ⟨⟨a, a', ext' _ _ fun w => ?_, ext' _ _ fun w => ?_⟩, fun w => Units.ext rfl⟩
  · rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (f w).mul_inv
  · rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (f w).inv_mul

theorem conj (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsCompact (U : Set (FiniteAdelicGeneralLinear₂ K N))) :
    ∃ a : FiniteAdelicGeneralLinear₂ K N, ∀ u ∈ U, ∀ w : RamanujanSelberg.Pl K, cpt w (a⁻¹ * u * a) ∈ RamanujanSelberg.KO w N := by
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover
    (fun c : U => {x : FiniteAdelicGeneralLinear₂ K N | (c : FiniteAdelicGeneralLinear₂ K N)⁻¹ * x ∈ IntegralAdelicUnitSet (K := K) (N := N)})
    (fun c => isOpen_integralAdelicUnitSet.preimage (continuous_const_mul _))
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, by simpa using one_mem_integralAdelicUnitSet⟩)
  have cover : ∀ x ∈ U, ∃ c ∈ t, ((c : U) : FiniteAdelicGeneralLinear₂ K N)⁻¹ * x ∈ IntegralAdelicUnitSet (K := K) (N := N) := by
    intro x hx
    simpa using ht hx
  have : Nonempty t := by
    obtain ⟨c, hc, -⟩ := cover 1 U.one_mem
    exact ⟨⟨c, hc⟩⟩
  have loc : ∀ w : RamanujanSelberg.Pl K, ∃ g : GL (Fin N) (w.adicCompletion K), ∀ u : U, IsIntegralGL₃ (w.adicCompletionIntegers K)
      (g⁻¹ * ((cpt w).comp U.subtype) u * g) := by
    intro w
    refine exists_conj _ _ (fun c : t => cpt w ((c : U) : FiniteAdelicGeneralLinear₂ K N)) fun u c => ?_
    obtain ⟨d, hd, hk⟩ := cover ((u : FiniteAdelicGeneralLinear₂ K N) * ((c : U) : FiniteAdelicGeneralLinear₂ K N)) (U.mul_mem u.2 (c : U).2)
    refine ⟨⟨d, hd⟩, cpt w (((d : U) : FiniteAdelicGeneralLinear₂ K N)⁻¹ * ((u : FiniteAdelicGeneralLinear₂ K N) * ((c : U) : FiniteAdelicGeneralLinear₂ K N))),
      (intg_cpt_of_mem_OSet hk w).1, ?_⟩
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype]
    rw [← map_mul, ← map_mul, mul_inv_cancel_left]
  choose g hg using loc
  have good : ∀ᶠ w in cofinite, ∀ u : U, IsIntegralGL₃ (w.adicCompletionIntegers K) (cpt w (u : FiniteAdelicGeneralLinear₂ K N)) := by
    have : ∀ᶠ w in cofinite, ∀ c ∈ t, IsIntegralGL₃ (w.adicCompletionIntegers K) (cpt w ((c : U) : FiniteAdelicGeneralLinear₂ K N)) :=
      (eventually_all_finset t).2 fun c _ => eventually_cofinite_intg_cpt _
    filter_upwards [this] with w hw u
    obtain ⟨c, hc, hk⟩ := cover _ u.2
    apply intg_of_mem_range_map
    have := mul_mem (mem_range_map_of_intg _ (hw c hc)) (mem_range_map_of_intg _ (intg_cpt_of_mem_OSet hk w))
    rwa [← map_mul, mul_inv_cancel_left] at this
  let f : ∀ w : RamanujanSelberg.Pl K, GL (Fin N) (w.adicCompletion K) := fun w =>
    if ∀ u : U, IsIntegralGL₃ (w.adicCompletionIntegers K) (cpt w (u : FiniteAdelicGeneralLinear₂ K N)) then 1 else g w
  have h1 : ∀ w : RamanujanSelberg.Pl K, IsIntegralGL₃ (w.adicCompletionIntegers K) (1 : GL (Fin N) (w.adicCompletion K)) :=
    fun w => intg_of_mem_range_map _ (one_mem _)
  obtain ⟨a, ha⟩ := exists_global f (good.mono fun w hw => by
    simp only [f, if_pos hw]; exact h1 w)
  refine ⟨a, fun u hu w => mem_range_map_of_intg _ ?_⟩
  rw [map_mul, map_mul, map_inv, ha]
  by_cases hw : ∀ u : U, IsIntegralGL₃ (w.adicCompletionIntegers K) (cpt w (u : FiniteAdelicGeneralLinear₂ K N))
  · simp only [f, if_pos hw, inv_one, one_mul, mul_one]; exact hw ⟨u, hu⟩
  · simp only [f, if_neg hw]; exact hg w ⟨u, hu⟩

end ArtinGaloisProofs.z4conj

theorem ArtinGalois.FundamentalChainEigenclass.conjStd_holds : ArtinGalois.FundamentalChainEigenclass.ConjStd := by
  unfold ArtinGalois.FundamentalChainEigenclass.ConjStd
  intro K _ _ N U _ hU
  exact ArtinGaloisProofs.z4conj.conj U hU

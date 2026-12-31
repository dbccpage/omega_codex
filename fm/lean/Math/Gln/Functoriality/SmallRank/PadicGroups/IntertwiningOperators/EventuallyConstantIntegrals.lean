import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.LaurentPolynomials
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.FlatSections
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
open MeasureTheory Filter Topology
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
section ev
variable {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {μ : Measure S} [μ.IsHaarMeasure] {h h' : S → Y} {w w' : Y}
variable (S) in
def IsExhaustedByCompactOpenSubgroups : Prop := ∀ C : Set S, IsCompact C →
  ∃ T : Subgroup S, IsOpen (T : Set S) ∧ IsCompact (T : Set S) ∧ C ⊆ T
variable (μ) in
def IsEventualIntegral (h : S → Y) (w : Y) : Prop := ∃ C : Set S, IsCompact C ∧ ∀ T : Subgroup S, IsOpen (T : Set S) →
  IsCompact (T : Set S) → C ⊆ T → ∀ φ : Y →ₗ[ℂ] ℂ, ∫ u in (T : Set S), φ (h u) ∂μ = φ w
theorem dual_ext (e : ∀ φ : Y →ₗ[ℂ] ℂ, φ w = φ w') : w = w' :=
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ (w - w')).1 fun φ => by
    rw [map_sub, e, sub_self])
theorem lc_int {X : Type} {g : S → X} (l : IsLocallyConstant g) (φ : X → ℂ) {T : Set S}
    (hT : IsCompact T) : IntegrableOn (fun u => φ (g u)) T μ :=
  (l.comp φ).continuous.continuousOn.integrableOn_compact hT
theorem lc_sum {X : Type} {g : S → X} (l : IsLocallyConstant g) {T : Set S} (hT : IsCompact T) :
    ∃ (R : Finset X) (c : X → ℂ), (∀ x ∈ R, ∃ u, g u = x) ∧
      ∀ φ : X → ℂ, ∫ u in T, φ (g u) ∂μ = ∑ x ∈ R, c x * φ x := by
  classical
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  have hf := (l.comp_continuous (continuous_subtype_val (p := (· ∈ T)))).range_finite
  refine ⟨hf.toFinset, fun x => ∫ u in T, (if g u = x then 1 else 0) ∂μ, fun x hx => ?_, fun φ => ?_⟩
  · obtain ⟨u, hu⟩ := hf.mem_toFinset.1 hx; exact ⟨u.1, hu⟩
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun x _ => lc_int l (fun y => (if y = x then 1 else 0) * φ x) hT]
  refine setIntegral_congr_fun hT.measurableSet fun u hu => ?_
  have : g u ∈ hf.toFinset := hf.mem_toFinset.2 ⟨⟨u, hu⟩, rfl⟩
  simp [this]
theorem IsEventualIntegral.unique (hS : IsExhaustedByCompactOpenSubgroups S) (a : IsEventualIntegral μ h w) (b : IsEventualIntegral μ h w') : w = w' := by
  obtain ⟨C, hC, a⟩ := a; obtain ⟨C', hC', b⟩ := b
  obtain ⟨T, o, c, s⟩ := hS _ (hC.union hC')
  exact dual_ext fun φ => by
    rw [← a T o c (Set.subset_union_left.trans s), b T o c (Set.subset_union_right.trans s)]
theorem ev_zero : IsEventualIntegral μ (fun _ => (0 : Y)) 0 := ⟨∅, isCompact_empty, fun _ _ _ _ _ => by simp⟩
theorem IsEventualIntegral.add (l : IsLocallyConstant h) (l' : IsLocallyConstant h') (a : IsEventualIntegral μ h w) (b : IsEventualIntegral μ h' w') :
    IsEventualIntegral μ (fun u => h u + h' u) (w + w') := by
  obtain ⟨C, hC, a⟩ := a; obtain ⟨C', hC', b⟩ := b
  refine ⟨_, hC.union hC', fun T o c s φ => ?_⟩
  simp only [map_add]
  rw [integral_add (lc_int l φ c) (lc_int l' φ c), a T o c (Set.subset_union_left.trans s),
    b T o c (Set.subset_union_right.trans s)]
theorem IsEventualIntegral.map (A : Y →ₗ[ℂ] Y) (a : IsEventualIntegral μ h w) : IsEventualIntegral μ (fun u => A (h u)) (A w) :=
  let ⟨C, hC, a⟩ := a; ⟨C, hC, fun T o c s φ => a T o c s (φ ∘ₗ A)⟩
theorem IsEventualIntegral.smul (c : ℂ) (a : IsEventualIntegral μ h w) : IsEventualIntegral μ (fun u => c • h u) (c • w) := a.map (c • LinearMap.id)
theorem ev_cpt (l : IsLocallyConstant h) {C : Set S} (hC : IsCompact C) (s : ∀ u, h u ≠ 0 → u ∈ C) :
    ∃ w, IsEventualIntegral μ h w := by
  obtain ⟨R, c, -, e⟩ := lc_sum (μ := μ) l hC
  refine ⟨∑ x ∈ R, c x • x, C, hC, fun T o cT sT φ => ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero cT.measurableSet sT fun u hu => by
    rw [of_not_not (mt (s u) hu.2), map_zero], e φ]
  simp
theorem ev_sub (l : IsLocallyConstant h) (y : S) : IsEventualIntegral μ (fun u => h (u * y) - h u) 0 := by
  refine ⟨{y}, isCompact_singleton, fun T o c s φ => ?_⟩
  have hy : y ∈ T := s rfl
  simp only [map_sub, map_zero]
  rw [integral_sub (lc_int (g := fun u => h (u * y)) (l.comp_continuous (continuous_mul_const y)) φ c) (lc_int l φ c), sub_eq_zero]
  have e := (measurableEmbedding_mulRight y).setIntegral_map (μ := μ) (fun u => φ (h u)) T
  rw [haar_right_of_mem μ c o hy] at e
  rw [e]; congr 2; ext x; exact (T.mul_mem_cancel_right hy).symm
theorem IsEventualIntegral.aut (l : IsLocallyConstant h) (α : S ≃ₜ* S) {c : ℝ≥0} (hc : μ.map α = c • μ) (a : IsEventualIntegral μ h w) :
    IsEventualIntegral μ (fun u => h (α u)) (((c : ℝ) : ℂ) • w) := by
  obtain ⟨C, hC, a⟩ := a
  refine ⟨α.symm '' C, hC.image α.symm.continuous, fun T o cT s φ => ?_⟩
  have e := α.toHomeomorph.measurableEmbedding.setIntegral_map (μ := μ) (fun u => φ (h u)) (α '' T)
  have e1 : (α.toHomeomorph : S → S) = α := rfl
  rw [e1, hc, Set.preimage_image_eq _ α.injective, Measure.restrict_smul, integral_smul_nnreal_measure] at e
  have := a (T.map α.toMulEquiv.toMonoidHom) (α.toHomeomorph.isOpenMap _ o) (cT.image α.continuous)
    (fun x hx => ⟨_, s ⟨x, hx, rfl⟩, α.apply_symm_apply x⟩) φ
  rw [← e, map_smul, ← this]; rfl
theorem IsExhaustedByCompactOpenSubgroups.seq (hS : IsExhaustedByCompactOpenSubgroups S) : ∃ T : ℕ → Subgroup S, (∀ k, IsOpen (T k : Set S) ∧ IsCompact (T k : Set S)) ∧
    ∀ C : Set S, IsCompact C → ∀ᶠ k in atTop, C ⊆ T k := by
  let K := CompactExhaustion.choice S
  choose T o c s using fun k => hS _ (K.isCompact k)
  refine ⟨T, fun k => ⟨o k, c k⟩, fun C hC => ?_⟩
  obtain ⟨k, hk⟩ := K.exists_superset_of_isCompact hC
  exact eventually_atTop.2 ⟨k, fun m hm => hk.trans ((K.subset hm).trans (s m))⟩
theorem IsEventualIntegral.integral (hS : IsExhaustedByCompactOpenSubgroups S) (a : IsEventualIntegral μ h w) (φ : Y →ₗ[ℂ] ℂ) (i : Integrable (fun u => φ (h u)) μ) :
    ∫ u, φ (h u) ∂μ = φ w := by
  obtain ⟨C, hC, a⟩ := a
  obtain ⟨T, oc, s⟩ := hS.seq
  have t := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k => (T k : Set S).indicator fun u => φ (h u)) (f := fun u => φ (h u)) _
    (fun k => (i.indicator (oc k).1.measurableSet).aestronglyMeasurable) i.norm
    (fun k => .of_forall fun u => norm_indicator_le_norm_self _ _)
    (.of_forall fun u => tendsto_const_nhds.congr' ((s _ (isCompact_singleton (x := u))).mono
      fun k hk => (Set.indicator_of_mem (hk rfl) _).symm))
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ((s C hC).mono fun k hk => ?_))
  simp only
  rw [integral_indicator (oc k).1.measurableSet, a _ (oc k).1 (oc k).2 hk]
variable {σ : Type} [Fintype σ] {q : ℝ}
def IsVectorLaurentPolynomial (q : ℝ) (F : (σ → ℂ) → Y) : Prop := ∃ (m : ℕ) (ρ : Fin m → (σ → ℂ) → ℂ) (y : Fin m → Y),
  (∀ j, LocalFactorsTheory.Laurent q (ρ j)) ∧ ∀ z, F z = ∑ j, ρ j z • y j
theorem IsVectorLaurentPolynomial.mk' {ι : Type} [Fintype ι] {F : (σ → ℂ) → Y} (ρ : ι → (σ → ℂ) → ℂ) (y : ι → Y)
    (r : ∀ j, LocalFactorsTheory.Laurent q (ρ j)) (e : ∀ z, F z = ∑ j, ρ j z • y j) : IsVectorLaurentPolynomial q F :=
  ⟨_, fun j => ρ ((Fintype.equivFin ι).symm j), fun j => y ((Fintype.equivFin ι).symm j), fun _ => r _,
    fun z => (e z).trans ((Fintype.equivFin ι).symm.sum_comp fun j => ρ j z • y j).symm⟩
theorem IsVectorLaurentPolynomial.const (y : Y) : IsVectorLaurentPolynomial q fun _ : σ → ℂ => y :=
  ⟨1, fun _ _ => 1, fun _ => y, fun _ => .const 1, by simp⟩
theorem IsVectorLaurentPolynomial.add {F G : (σ → ℂ) → Y} (a : IsVectorLaurentPolynomial q F) (b : IsVectorLaurentPolynomial q G) : IsVectorLaurentPolynomial q fun z => F z + G z := by
  obtain ⟨m, ρ, y, r, e⟩ := a; obtain ⟨m', ρ', y', r', e'⟩ := b
  exact IsVectorLaurentPolynomial.mk' (Sum.elim ρ ρ') (Sum.elim y y') (by rintro (j | j); exacts [r j, r' j])
    fun z => by simp [e, e']
theorem IsVectorLaurentPolynomial.smul {F : (σ → ℂ) → Y} {ρ} (r : LocalFactorsTheory.Laurent q ρ) (a : IsVectorLaurentPolynomial q F) : IsVectorLaurentPolynomial q fun z => ρ z • F z := by
  obtain ⟨m, ρ', y, r', e⟩ := a
  exact ⟨m, fun j z => ρ z * ρ' j z, y, fun j => r.mul (r' j), fun z => by
    simp [e, Finset.smul_sum, mul_smul]⟩
theorem IsVectorLaurentPolynomial.sum {κ : Type} (s : Finset κ) {F : κ → (σ → ℂ) → Y} (a : ∀ k ∈ s, IsVectorLaurentPolynomial q (F k)) :
    IsVectorLaurentPolynomial q fun z => ∑ k ∈ s, F k z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsVectorLaurentPolynomial.const 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (a k (by simp)).add (ih fun j hj => a j (by simp [hj]))
theorem IsVectorLaurentPolynomial.map {Y' : Type} [AddCommGroup Y'] [Module ℂ Y'] (A : Y →ₗ[ℂ] Y') {F : (σ → ℂ) → Y}
    (a : IsVectorLaurentPolynomial q F) : IsVectorLaurentPolynomial q fun z => A (F z) := by
  obtain ⟨m, ρ, y, r, e⟩ := a
  exact ⟨m, ρ, fun j => A (y j), r, fun z => by simp [e]⟩
theorem IsVectorLaurentPolynomial.dual (φ : Y →ₗ[ℂ] ℂ) {F : (σ → ℂ) → Y} (a : IsVectorLaurentPolynomial q F) : LocalFactorsTheory.Laurent q fun z => φ (F z) := by
  obtain ⟨m, ρ, y, r, e⟩ := a
  simp only [e, map_sum, map_smul, smul_eq_mul]
  exact LC.lsum _ fun j _ => (r j).mul (.const _)
theorem IsEventualIntegral.laurent (hq : 1 < q) (hS : IsExhaustedByCompactOpenSubgroups S) {h : (σ → ℂ) → S → Y} {w : (σ → ℂ) → Y}
    (l : IsLocallyConstant fun u z => h z u) (y : ∀ u, IsVectorLaurentPolynomial q fun z => h z u) (a : ∀ z, IsEventualIntegral μ (h z) (w z)) :
    IsVectorLaurentPolynomial q w := by
  obtain ⟨T, oc, s⟩ := hS.seq
  have W : ∀ k, ∃ W : (σ → ℂ) → Y, IsVectorLaurentPolynomial q W ∧
      ∀ z (φ : Y →ₗ[ℂ] ℂ), ∫ u in (T k : Set S), φ (h z u) ∂μ = φ (W z) := fun k => by
    obtain ⟨R, c, hR, e⟩ := lc_sum (μ := μ) l (oc k).2
    refine ⟨fun z => ∑ x ∈ R, c x • x z, IsVectorLaurentPolynomial.sum _ fun x hx => ?_, fun z φ => ?_⟩
    · obtain ⟨u, rfl⟩ := hR x hx; exact (y u).smul (.const _)
    · simpa using e fun x => φ (x z)
  choose W hW e using W
  have ev : ∀ z, ∀ᶠ k in atTop, W k z = w z := fun z => by
    obtain ⟨C, hC, a⟩ := a z
    exact (s C hC).mono fun k hk => dual_ext fun φ => by rw [← e, a _ (oc k).1 (oc k).2 hk]
  obtain ⟨k, z₀, hk⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun k => ⋂ m, ⋂ _ : k ≤ m, ⋂ φ : Y →ₗ[ℂ] ℂ, {z | φ (W m z) = φ (W k z)})
    (fun k => isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun φ =>
      isClosed_eq (((hW m).dual φ).cont hq) (((hW k).dual φ).cont hq))
    (Set.eq_univ_of_forall fun z => by
      obtain ⟨k, hk⟩ := eventually_atTop.1 (ev z)
      exact Set.mem_iUnion.2 ⟨k, by
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro m hm φ; rw [hk m hm, hk k le_rfl]⟩)
  have : w = W k := funext fun z => by
    obtain ⟨m, h1, h2⟩ := ((ev z).and (eventually_ge_atTop k)).exists
    rw [← h1]
    refine dual_ext fun φ => LocalZetaIntegrals.laurent_eq_of_eqOn_open hq ((hW m).dual φ) ((hW k).dual φ) isOpen_interior ⟨z₀, hk⟩
      (fun z hz => ?_) z
    have := interior_subset hz
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
    exact this m h2 φ
  exact this ▸ hW k
theorem IsVectorLaurentPolynomial.self {F : (σ → ℂ) → Y} (a : IsVectorLaurentPolynomial q F) :
    ∃ (m : ℕ) (ρ : Fin m → (σ → ℂ) → ℂ) (zs : Fin m → σ → ℂ), (∀ j, LocalFactorsTheory.Laurent q (ρ j)) ∧
      ∀ z, F z = ∑ j, ρ j z • F (zs j) := by
  obtain ⟨s, hs, sp, li⟩ := exists_linearIndependent ℂ (Set.range F)
  have : Finite s := by
    obtain ⟨m, ρ, y, -, e⟩ := a
    refine li.finite_of_le_span_finite _ (Set.range y) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hs x.2
    simp only [← hz, e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have := Fintype.ofFinite s
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 li)
  choose zs hz using fun x : s => hs x.2
  let E := (Fintype.equivFin s).symm
  refine ⟨_, fun j z => (Finsupp.lapply (E j) ∘ₗ g) (F z), fun j => zs (E j), fun j => a.dual _, fun z => ?_⟩
  have : F z ∈ LinearMap.range (Finsupp.linearCombination ℂ (Subtype.val : s → Y)) := by
    rw [Finsupp.range_linearCombination, Subtype.range_coe, sp]; exact Submodule.subset_span ⟨z, rfl⟩
  obtain ⟨c, hc⟩ := this
  have e : g (F z) = c := by rw [← hc]; exact LinearMap.congr_fun hg c
  simp only [LinearMap.comp_apply, e, hz, Finsupp.lapply_apply]
  rw [E.sum_comp fun x => c x • x.1, ← hc, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  simp
theorem exists_laurent_sum_smul_eq_on_finset {X : Type} {F : (σ → ℂ) → X → Y} {K : Set X} (T : Finset X) (hT : ∀ t ∈ T, t ∈ K)
    (c : ∀ x ∈ K, ∃ t ∈ T, ∀ z, F z x = F z t) (y : ∀ x ∈ K, IsVectorLaurentPolynomial q fun z => F z x) :
    ∃ (m : ℕ) (ρ : Fin m → (σ → ℂ) → ℂ) (zs : Fin m → σ → ℂ), (∀ j, LocalFactorsTheory.Laurent q (ρ j)) ∧
      ∀ z, ∀ x ∈ K, F z x = ∑ j, ρ j z • F (zs j) x := by
  classical
  have : IsVectorLaurentPolynomial q fun z (t : T) => F z t := by
    have := IsVectorLaurentPolynomial.sum (q := q) (F := fun (t : T) z => LinearMap.single ℂ (fun _ : T => Y) t (F z t))
      Finset.univ fun (t : T) _ =>
      (y _ (hT _ t.2)).map (LinearMap.single ℂ (fun _ : T => Y) t)
    convert this using 2 with z
    exact (Finset.univ_sum_single _).symm
  obtain ⟨m, ρ, zs, r, e⟩ := this.self
  refine ⟨m, ρ, zs, r, fun z x hx => ?_⟩
  obtain ⟨t, ht, c⟩ := c x hx
  simpa [c] using congrFun (e z) ⟨t, ht⟩
end ev
open AdelicSymplecticBasics in
theorem nonzeroOnDiagonalLines_eval_monomial {F : Type} [Field F] [NumberField F] (v : Pl F) {r : ℕ} {e : Fin r → ℤ}
    (he : ∑ i, e i ≠ 0) {p : Polynomial ℂ} (hp : p ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    NonzeroOnDiagonalLines fun z => p.eval (c * LA.mono v e z) := fun z₀ => by
  by_contra! H
  have hq := one_lt_residueCard₇ v
  have h0 : c * LA.mono v e z₀ ≠ 0 :=
    mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (LA.qp_residueCard_ne_zero _ _))
  refine hp (p.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => c * LA.mono v e z₀ * (((qv v ^ (k * ∑ i, e i) : ℝ)) : ℂ)) (fun a b h => ?_) fun k => ?_))
  · have := Complex.ofReal_injective (mul_left_cancel₀ h0 h)
    have := mul_right_cancel₀ he (LA.q_inj this)
    exact_mod_cast this
  · have := H k
    refine Eq.trans ?_ this
    congr 1
    simp only [LA.mono, LocalFactorsTheory.powerPoint, Complex.cpow_add _ _ (LA.ofReal_residueCard_ne_zero (v := v)), mul_zpow,
      Finset.prod_mul_distrib, mul_assoc, Complex.cpow_natCast]
    congr 2
    push_cast
    rw [zpow_mul, zpow_natCast]
    have hk : ((qv v : ℝ) : ℂ) ^ k ≠ 0 := pow_ne_zero _ LA.ofReal_residueCard_ne_zero
    generalize ((qv v : ℝ) : ℂ) ^ k = x at hk
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ hk, ih]
end SymplecticTransfer.G4

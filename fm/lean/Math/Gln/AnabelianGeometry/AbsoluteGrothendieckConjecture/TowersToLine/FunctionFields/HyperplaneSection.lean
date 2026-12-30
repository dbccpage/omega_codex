import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFields.ConstantExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.GeneralHyperplaneSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas
open AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.GaussFields.HyodoTheorem

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem adjoin_range_eq_top_of_adjoin_le {ι : Type} (x : ι → Ω) (z : ι → IntermediateField.adjoin K (Set.range x))
    (h : IntermediateField.adjoin K (Set.range x) ≤
      IntermediateField.adjoin K (Set.range fun i => (z i : Ω))) :
    IntermediateField.adjoin K (Set.range z) = ⊤ := by
  rw [eq_top_iff]
  intro e _
  have he : (e : Ω) ∈ (IntermediateField.adjoin K (Set.range z)).map
      (IntermediateField.adjoin K (Set.range x)).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact h e.2
  obtain ⟨e', he', hee⟩ := (IntermediateField.mem_map _).1 he
  have h' : e' = e := Subtype.ext hee
  rwa [← h']

theorem isAlgebraic_algebraAdjoin_of_adjoin_eq_top {E : Type} [Field E] [Algebra K E] {ι : Type} (z : ι → E)
    (h : IntermediateField.adjoin K (Set.range z) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range z)) E := by
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top, h, Algebra.isAlgebraic_iff_isIntegral]
  exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective

theorem indep_gen {ι : Type} [Finite ι] (x y : ι → Ω) (hx : AlgebraicIndependent K x)
    (hyx : ∀ i, y i ∈ IntermediateField.adjoin K (Set.range x))
    (hxy : ∀ i, x i ∈ IntermediateField.adjoin K (Set.range y)) : AlgebraicIndependent K y := by
  let xE : ι → IntermediateField.adjoin K (Set.range x) :=
    fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let yE : ι → IntermediateField.adjoin K (Set.range x) := fun i => ⟨y i, hyx i⟩
  have hxE : AlgebraicIndependent K xE :=
    AlgebraicIndependent.of_comp (IntermediateField.adjoin K (Set.range x)).val hx
  have hax := isAlgebraic_algebraAdjoin_of_adjoin_eq_top xE (adjoin_range_eq_top_of_adjoin_le x xE le_rfl)
  have hbx : IsTranscendenceBasis K xE := hxE.isTranscendenceBasis_iff_isAlgebraic.2 hax
  have hay := isAlgebraic_algebraAdjoin_of_adjoin_eq_top yE (adjoin_range_eq_top_of_adjoin_le x yE (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact hxy i)))
  have hby : IsTranscendenceBasis K yE :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K yE hbx.cardinalMk_eq_trdeg.le
  exact hby.1.map' (f := (IntermediateField.adjoin K (Set.range x)).val) Subtype.val_injective
end

theorem subst_indep {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n m : ℕ} (θ : Fin n → Ω)
    (hθ : AlgebraicIndependent k θ) (a : Fin n → Fin m → k) (b : Fin m → Fin n → k)
    (hBA : ∀ l i, ∑ j, b l j * a j i = if i = l then 1 else 0) :
    AlgebraicIndependent k (fun i => ∑ j, algebraMap k Ω (a j i) * θ j) := by
  have hBA' : ∀ l i, ∑ j, a j i * b l j = if i = l then 1 else 0 := fun l i => by
    rw [← hBA l i]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let ψ : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval fun i => ∑ j, MvPolynomial.C (a j i) * MvPolynomial.X j
  let χ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin m) k :=
    MvPolynomial.aeval fun j => ∑ l, MvPolynomial.C (b l j) * MvPolynomial.X l
  have hχψ : χ.comp ψ = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ, χ, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, hBA']
    simp [apply_ite MvPolynomial.C, ite_mul]
  have hinj : Function.Injective ψ := Function.LeftInverse.injective (g := χ) fun p => by
    rw [← AlgHom.comp_apply, hχψ, AlgHom.id_apply]
  have hcomp : MvPolynomial.aeval (fun i => ∑ j, algebraMap k Ω (a j i) * θ j) =
      (MvPolynomial.aeval θ).comp ψ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ψ]
  unfold AlgebraicIndependent
  rw [hcomp, AlgHom.coe_comp]
  exact Function.Injective.comp (show Function.Injective (MvPolynomial.aeval θ) from hθ) hinj

theorem cnt_alg {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    {Ω : Type} [Field Ω] [Algebra k Ω] {n : ℕ} (g : Fin n → M) (θ : Fin n → Ω)
    (hθ : AlgebraicIndependent k θ) (hg : ∃ j, g j ≠ 0) (φ : M →ₐ[k] Ω) (hφ : φ ∈ HyperplanePointSet k g θ)
    (L : Subfield Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ L) (hθL : ∀ j, θ j ∈ L) (a : M) :
    isAlgebraicOverSubfield L (φ a) := by
  by_contra hna
  have htr : Transcendental (Algebra.adjoin k (Set.range θ)) (φ a) := by
    intro halg
    apply hna
    obtain ⟨p, hp0, hpa⟩ := halg
    let L' : Subalgebra k Ω := { L.toSubring with algebraMap_mem' := hk }
    have hle : Algebra.adjoin k (Set.range θ) ≤ L' :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hθL j)
    refine ⟨p.map (algebraMap (Algebra.adjoin k (Set.range θ)) Ω), ?_, fun i => ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hp0
    · rw [Polynomial.coeff_map]
      exact hle (p.coeff i).2
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hpa
  have hind := (AlgebraicIndependent.option_iff_transcendental hθ (φ a)).2 htr
  have hK := algebraicIndependent_exchange_key φ.fieldRange (c := φ (algebraMap (RatFunc k) M RatFunc.X))
    (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩) (img_alg φ) θ (φ a) hind
    ((IntermediateField.adjoin φ.fieldRange (Set.range θ)).algebraMap_mem
      ⟨φ a, AlgHom.mem_fieldRange.2 ⟨a, rfl⟩⟩)
  obtain ⟨j0, hj0⟩ := hg
  have h0 := Fintype.linearIndependent_iff.1 hK.linearIndependent
    (fun j => (⟨φ (g j), AlgHom.mem_fieldRange.2 ⟨g j, rfl⟩⟩ : φ.fieldRange)) (by
      have h1 : ∑ j, θ j * φ (g j) = 0 := hφ
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, mul_comm]
      rfl) j0
  exact hj0 ((map_eq_zero φ).1 (congrArg Subtype.val h0))

theorem orbitCountBound_of_functionField (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] : OrbitCountBound k M := by
  intro Ω _ _ _ _ n m g θ f hθ hf hm hspan
  have hg : ∀ j, g j ∈ Submodule.span k (Set.range f) := fun j =>
    hspan ▸ Submodule.subset_span ⟨j, rfl⟩
  have hf' : ∀ i, f i ∈ Submodule.span k (Set.range g) := fun i =>
    hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  choose a ha using fun j => (Submodule.mem_span_range_iff_exists_fun k).1 (hg j)
  choose b hb using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (hf' i)
  have hBA : ∀ l i, ∑ j, b l j * a j i = if i = l then 1 else 0 := by
    intro l
    have e1 : ∑ i, (∑ j, b l j * a j i) • f i = f l := by
      calc _ = ∑ i, ∑ j, b l j • a j i • f i := by simp_rw [Finset.sum_smul, mul_smul]
        _ = ∑ j, b l j • ∑ i, a j i • f i := by rw [Finset.sum_comm]; simp_rw [Finset.smul_sum]
        _ = f l := by simp_rw [ha]; exact hb l
    have e2 : ∑ i, (if i = l then (1 : k) else 0) • f i = f l := by simp
    have h := Fintype.linearIndependent_iff.1 hf
      (fun i => (∑ j, b l j * a j i) - if i = l then 1 else 0) (by
        simp_rw [sub_smul, Finset.sum_sub_distrib, e1, e2, sub_self])
    intro i
    exact sub_eq_zero.1 (h i)
  have hθ' := subst_indep θ hθ a b hBA
  set θ' : Fin m → Ω := fun i => ∑ j, algebraMap k Ω (a j i) * θ j with hθ'def
  have hθne : ∀ i, θ' i ≠ 0 := fun i => hθ'.ne_zero i
  have hrel : ∀ φ : M →ₐ[k] Ω, ∑ j, θ j * φ (g j) = ∑ i, θ' i * φ (f i) := by
    intro φ
    simp_rw [← ha, map_sum, map_smul, Algebra.smul_def, Finset.mul_sum, hθ'def, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hZs : ∀ φ, φ ∈ HyperplanePointSet k g θ ↔ ∑ i, θ' i * φ (f i) = 0 := fun φ => by
    show ∑ j, θ j * φ (g j) = 0 ↔ _
    rw [hrel]
  have hgne : ∃ j, g j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := hf' ⟨0, hm⟩
    have hbot : Submodule.span k (Set.range g) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨j, rfl⟩
      exact hall j
    rw [hbot, Submodule.mem_bot] at h0
    exact hf.ne_zero _ h0
  have halg : ∀ φ ∈ HyperplanePointSet k g θ, ∀ L : Subfield Ω, (∀ c : k, algebraMap k Ω c ∈ L) → (∀ j, θ j ∈ L) →
      ∀ a : M, isAlgebraicOverSubfield L (φ a) := fun φ hφ L hk hθL c => cnt_alg g θ hθ hgne φ hφ L hk hθL c
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rcases r with _ | r
  · have hempty : HyperplanePointSet k g θ = ∅ := by
      ext φ
      simp only [Set.mem_empty_iff_false, iff_false]
      rw [hZs, Fin.sum_univ_one]
      exact mul_ne_zero (hθne 0) ((map_ne_zero φ).2 (hf.ne_zero 0))
    refine ⟨by rw [hempty]; exact Set.finite_empty, ?_, halg⟩
    rw [hempty, Set.ncard_empty]
    unfold sysDeg
    have hinf : ∀ V : Place k M, ⨅ i : Fin (0 + 1), ord V (f i) = ord V (f 0) := fun V =>
      le_antisymm (ciInf_le (Set.finite_range _).bddBelow 0)
        (le_ciInf fun i => by rw [show i = 0 from Fin.ext (by omega)])
    rw [finsum_congr hinf, sum_ord]
    simp
  · obtain ⟨M', _, _, _, _, _, ι, hι⟩ := constantClassDimensionBound_holds₃ k M Ω
    set θ'' : Fin (r + 2) → Ω := fun i => θ' i / θ' 0 with hθ''def
    let τ : Fin 1 → Ω := fun _ => θ' 0
    let x : Fin (r + 1) ⊕ Fin 1 → Ω := Sum.elim (fun i => θ' i.succ) τ
    let y : Fin (r + 1) ⊕ Fin 1 → Ω := Sum.elim (fun i => θ'' i.succ) τ
    have he : Function.Injective (Sum.elim Fin.succ (fun _ : Fin 1 => (0 : Fin (r + 2)))) := by
      intro s t h
      rcases s with i | i <;> rcases t with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · rw [Fin.succ_inj.1 h]
      · exact absurd h (Fin.succ_ne_zero i)
      · exact absurd h.symm (Fin.succ_ne_zero j)
      · rw [Subsingleton.elim i j]
    have hx : AlgebraicIndependent k x := by
      have h := hθ'.comp _ he
      convert h using 1
      funext s
      rcases s with i | i <;> rfl
    have hθ0 := hθne 0
    have hind : AlgebraicIndependent k y := by
      refine indep_gen x y hx (fun s => ?_) (fun s => ?_)
      · rcases s with i | i
        · exact div_mem (IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
            (IntermediateField.subset_adjoin _ _ ⟨Sum.inr 0, rfl⟩)
        · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
      · rcases s with i | i
        · have e : x (Sum.inl i) = y (Sum.inl i) * y (Sum.inr 0) := by
            simp only [x, y, τ, θ'', Sum.elim_inl, Sum.elim_inr, div_mul_cancel₀ _ hθ0]
          rw [e]
          exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
            (IntermediateField.subset_adjoin _ _ ⟨Sum.inr 0, rfl⟩)
        · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
    obtain ⟨-, -, -, hZfin, hZcard, -, -⟩ := generalMemberSimpleZeros_holds k M Ω M' ι hι r 1 f θ'' τ _
      {φ | ∑ i, θ'' i * φ (f i) = 0} hf (div_self hθ0) hind rfl rfl
    have hZeq : HyperplanePointSet k g θ = {φ | ∑ i, θ'' i * φ (f i) = 0} := by
      ext φ
      rw [hZs, Set.mem_ofPred_eq]
      have e : ∑ i, θ'' i * φ (f i) = (∑ i, θ' i * φ (f i)) / θ' 0 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [hθ''def]; ring
      rw [e, div_eq_zero_iff, or_iff_left hθ0]
    exact ⟨by rw [hZeq]; exact hZfin, by rw [hZeq]; exact hZcard, halg⟩

end AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas

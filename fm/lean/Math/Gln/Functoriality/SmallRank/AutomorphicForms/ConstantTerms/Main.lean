import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeActionStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.TranslationAnnihilators
import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.ShiftEquations
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.TranslationStableStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.WhittakerExpansion
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Poles
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.GramComparison
section

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open MeasureTheory

lemma subgroup_measurableMul {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (V : Subgroup G) :
    MeasurableMul V :=
  ⟨fun c => ((measurable_const_mul c.1).comp measurable_subtype_coe).subtype_mk,
    fun c => ((measurable_mul_const c.1).comp measurable_subtype_coe).subtype_mk⟩

lemma int_ind {Z B I : Type} [MeasurableSpace Z] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (μ : Measure Z) (T : Finset I) (C : I → Set Z) (hC : ∀ c, MeasurableSet (C c))
    (h1 : ∀ c, μ (C c) ≠ ⊤) (b : I → B) :
    ∫ z, ∑ c ∈ T, (C c).indicator (fun _ => b c) z ∂μ = ∑ c ∈ T, μ.real (C c) • b c := by
  rw [integral_finsetSum _ fun c _ =>
    (integrable_indicator_iff (hC c)).mpr (integrableOn_const (h1 c))]
  exact Finset.sum_congr rfl fun c _ => integral_indicator_const _ (hC c)

theorem heckeFormula : HeckeFormula := by
  classical
  intro G _ _ _ K V L mK μ μV μL _ _ _ h1 hV1 hL1 hIw hn hK δ hδ B _ _ _ f Φ fK ⟨T, hT⟩ ΦK ΦV
  have := subgroup_measurableMul V
  have := subgroup_measurableMul L
  choose υ hυ y hy κ hκ e using hIw
  let T' := T.image (QuotientGroup.mk : G → G ⧸ K)
  let C : G ⧸ K → Set G := fun c => (fun g => (υ c.out * y c.out)⁻¹ * g) ⁻¹' K
  have mC : ∀ c, MeasurableSet (C c) := fun c => mK.preimage (measurable_const_mul _)
  have hC : ∀ c g, g ∈ C c ↔ (g : G ⧸ K) = c := fun c g => by
    have : ((υ c.out * y c.out : G) : G ⧸ K) = c := by
      conv_rhs => rw [← QuotientGroup.out_eq' c, e c.out, QuotientGroup.mk_mul_of_mem _ (hκ _)]
    conv_rhs => rw [← this, eq_comm, QuotientGroup.eq]
    rfl
  have ef : ∀ {B : Type} [AddCommGroup B] [Module ℂ B] (Φ : G → B), (∀ g, ∀ κ ∈ K, Φ (g * κ) = Φ g) →
      ∀ g, f g • Φ g = ∑ c ∈ T', (C c).indicator
        (fun _ => f (υ c.out * y c.out) • Φ (υ c.out * y c.out)) g := by
    intro B _ _ Φ ΦK g
    rw [Finset.sum_eq_single (g : G ⧸ K)]
    · have h := (hC _ g).mpr rfl
      rw [Set.indicator_of_mem h, ← fK (υ _ * y _) _ h, ← ΦK (υ _ * y _) _ h, mul_inv_cancel_left]
    · intro c _ hc; exact Set.indicator_of_notMem (fun h => hc ((hC _ _).mp h).symm) _
    · intro hg
      have h := (hC _ g).mpr rfl
      rw [Set.indicator_of_mem h, ← fK (υ _ * y _) _ h, mul_inv_cancel_left]
      have : f g = 0 := by
        by_contra h0
        obtain ⟨t, ht, h⟩ := hT g h0
        exact hg (Finset.mem_image.mpr ⟨t, ht, QuotientGroup.eq.mpr h⟩)
      rw [this, zero_smul]
  have μC : ∀ c, μ (C c) = 1 := fun c => (measure_preimage_mul μ _ _).trans h1
  let CL : G ⧸ K → Set L := fun c => (fun z => (⟨y c.out, hy _⟩ : L)⁻¹ * z) ⁻¹' {z | z.1 ∈ K}
  have mCL : ∀ c, MeasurableSet (CL c) := fun c =>
    (mK.preimage measurable_subtype_coe).preimage (measurable_const_mul _)
  have μCL : ∀ c, μL (CL c) = 1 := fun c => (measure_preimage_mul μL _ _).trans hL1
  have δ0 : ∀ z, δ z ≠ 0 := fun z h => by
    have := hδ z Set.univ .univ
    simp only [h, Set.mem_univ, Set.ofPred_true, ENNReal.coe_zero, zero_mul] at this
    exact zero_ne_one ((measure_mono_null (Set.subset_univ _) this).symm.trans hV1)
  have μCV : ∀ c (z : L), μV ((fun v : V => v.1 * z.1) ⁻¹' C c) =
      if z ∈ CL c then (δ z : ENNReal) else 0 := by
    intro c z
    split_ifs with h
    · have h' : (y c.out)⁻¹ * z.1 ∈ K := h
      rw [← mul_one (δ z : ENNReal), ← hV1, ← show _ = _ * μV {υ | υ.1 ∈ K} from hδ z K mK,
        ← measure_preimage_mul μV (⟨υ c.out, hυ _⟩ : V)⁻¹ {v | z.1⁻¹ * v.1 * z.1 ∈ (K : Set G)}]
      congr 1; ext v
      show (υ c.out * y c.out)⁻¹ * (v.1 * z.1) ∈ K ↔ z.1⁻¹ * ((υ c.out)⁻¹ * v.1) * z.1 ∈ K
      rw [← K.mul_mem_cancel_left (y := z.1⁻¹ * _ * _) h']; congr! 1; group
    · convert measure_empty (μ := μV)
      refine Set.eq_empty_of_forall_notMem fun v hv => h ?_
      have hv' : (υ c.out * y c.out)⁻¹ * (v.1 * z.1) ∈ K := hv
      refine (hK _ (hn _ (inv_mem (hy c.out)) _ (mul_mem (inv_mem (hυ c.out)) v.2)) _
        (mul_mem (inv_mem (hy c.out)) z.2) ?_).2
      convert hv' using 1; group
  have eR : ∀ z : L, (((δ z : ℝ) : ℂ)⁻¹ * ∫ v : V, f (v * z) ∂μV) • Φ z = ∑ c ∈ T', (CL c).indicator
      (fun _ => f (υ c.out * y c.out) • Φ (υ c.out * y c.out)) z := by
    intro z
    have e1 : ∀ v : V, f (v * z) = ∑ c ∈ T', ((fun v : V => v.1 * z.1) ⁻¹' C c).indicator
        (fun _ => f (υ c.out * y c.out)) v := fun v => by
      simpa [Set.indicator] using ef (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) (v * z)
    simp only [e1]
    rw [int_ind μV _ (fun c => (fun v : V => v.1 * z.1) ⁻¹' C c) (fun c => (mC c).preimage
      ((measurable_mul_const _).comp measurable_subtype_coe))
      (fun c => by rw [μCV]; split_ifs <;> simp), Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Measure.real, μCV]
    split_ifs with h
    · have h' : (y c.out)⁻¹ * z.1 ∈ K := h
      rw [Set.indicator_of_mem h, ΦV _ _ (hυ _), ← ΦK (y _) _ h', mul_inv_cancel_left]
      simp [δ0 z]
    · simp [Set.indicator_of_notMem h]
  simp only [eR]
  rw [funext (ef Φ ΦK), int_ind _ _ _ mC (by simp [μC]), int_ind _ _ _ mCL (by simp [μCL])]
  simp [Measure.real, μC, μCL]

end CellEstimates.MirabolicSeriesAndConstantTerms
end
section

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open CellEstimates.ExpPolynomialsAndLatticeHeights

lemma expPoly_diff {f : ℝ → ℂ} (hf : f ∈ expPoly) : Differentiable ℝ f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨k, z, rfl⟩ := h
    have : Differentiable ℝ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.differentiable
    fun_prop
  | zero => exact differentiable_const _
  | add f g _ _ h1 h2 => exact h1.add h2
  | smul c f _ h => exact h.const_smul c

theorem multi (r : ℕ) (α β : Fin r → ℝ) (Q Q' : Fin r → Polynomial ℂ)
    (h : ∀ i, Irrational (α i / β i)) (hQ : ∀ i, (Q i).eval 0 ≠ 0) (hQ' : ∀ i, (Q' i).eval 0 ≠ 0) :
    ∃ E : Submodule ℂ ((Fin r → ℝ) → ℂ), FiniteDimensional ℂ E ∧ (∀ e ∈ E, Differentiable ℝ e) ∧
      (∀ e ∈ E, ∀ t, (fun z => e (z + t)) ∈ E) ∧
      ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (H : (Fin r → ℝ) → B),
        Continuous H → (∀ i, Kills (Q i) i (α i) H) → (∀ i, Kills (Q' i) i (β i) H) →
          InTensor E H := by
  classical
  choose E fd ex st m e pt he hint using fun i => lemma53 _ _ _ _ (h i) (hQ i) (hQ' i)
  let S : Set ((Fin r → ℝ) → ℂ) := {g | ∃ f : Fin r → ℝ → ℂ, (∀ i, f i ∈ E i) ∧
    g = fun z => ∏ i, f i (z i)}
  refine ⟨Submodule.span ℂ S, ?_, fun g hg => ?_, fun g hg t => ?_, fun B _ _ _ H cH k1 k2 => ?_⟩
  · let b := fun i => Module.finBasis ℂ (E i)
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range
      fun (j : ∀ i, Fin (Module.finrank ℂ (E i))) (z : Fin r → ℝ) => ∏ i, (b i (j i)).1 (z i))
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range
      fun (j : ∀ i, Fin (Module.finrank ℂ (E i))) (z : Fin r → ℝ) => ∏ i, (b i (j i)).1 (z i)))
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨f, hf, rfl⟩
    have e1 : ∀ i x, f i x = ∑ j, (b i).repr ⟨f i, hf i⟩ j * (b i j).1 x := fun i x => by
      have := congrFun (congrArg Subtype.val ((b i).sum_repr ⟨f i, hf i⟩)) x
      rw [Submodule.coe_sum, Finset.sum_apply] at this
      exact this.symm
    have e2 : (fun z : Fin r → ℝ => ∏ i, f i (z i)) =
        ∑ j : ∀ i, Fin (Module.finrank ℂ (E i)), (∏ i, (b i).repr ⟨f i, hf i⟩ (j i)) •
          fun z : Fin r → ℝ => ∏ i, (b i (j i)).1 (z i) := by
      ext z
      rw [Finset.prod_congr rfl fun i _ => e1 i (z i), Finset.prod_univ_sum]
      simp [Finset.sum_apply, Finset.prod_mul_distrib]
    rw [e2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨f, hf, rfl⟩ := h
      have d : ∀ i, Differentiable ℝ fun z : Fin r → ℝ => f i (z i) := fun i => by
        have := expPoly_diff (ex i (hf i)); fun_prop
      exact fun z => (HasFDerivAt.finsetProd fun i _ => (d i z).hasFDerivAt).differentiableAt
    | zero => exact differentiable_const _
    | add f g _ _ h1 h2 => exact h1.add h2
    | smul c f _ h => exact h.const_smul c
  · induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨f, hf, rfl⟩ := h
      exact Submodule.subset_span ⟨fun i x => f i (x + t i), fun i => st i _ (hf i) _, rfl⟩
    | zero => exact zero_mem _
    | add f g _ _ h1 h2 => exact add_mem h1 h2
    | smul c f _ h => exact Submodule.smul_mem _ c h
  · have one : ∀ i w, H w = ∑ k, e i k (w i) • H (Function.update w i (pt i k)) := fun i w => by
      have := hint i B (fun x => H (Function.update w i x)) (by fun_prop) (k1 i w) (k2 i w) (w i)
      rwa [Function.update_eq_self] at this
    have key : ∀ s : Finset (Fin r), ∃ (J : Type) (_ : Fintype J) (f : J → Fin r → ℝ → ℂ)
        (p : J → Fin r → ℝ), (∀ j, ∀ i ∈ s, f j i ∈ E i) ∧
        ∀ z, H z = ∑ j, (∏ i ∈ s, f j i (z i)) • H (s.piecewise (p j) z) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨Unit, inferInstance, 0, 0, by simp, by simp⟩
      | insert a s ha ih =>
        obtain ⟨J, _, f, p, hf, hz⟩ := ih
        refine ⟨J × Fin (m a), inferInstance, fun j => Function.update (f j.1) a (e a j.2),
          fun j => Function.update (p j.1) a (pt a j.2), fun j i hi => ?_, fun z => ?_⟩
        · by_cases h : i = a
          · subst h; simpa using he i j.2
          · simpa [h] using hf j.1 i (by simpa [h] using hi)
        · rw [hz z, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [one a (s.piecewise (p j) z), Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_smul, Finset.prod_insert ha, Finset.piecewise_eq_of_notMem _ _ _ ha, mul_comm]
          congr 2
          · simp
          · exact Finset.prod_congr rfl fun i hi => by
              have : i ≠ a := fun h => ha (h ▸ hi)
              simp [this]
          · ext i
            by_cases h : i = a
            · subst h; simp
            · by_cases h' : i ∈ s <;> simp [Finset.piecewise, h, h']
    obtain ⟨J, _, f, p, hf, hz⟩ := key Finset.univ
    let σ := (Fintype.equivFin J).symm
    refine ⟨_, fun j z => ∏ i, f (σ j) i (z i), fun j => H (p (σ j)),
      fun j => Submodule.subset_span ⟨f (σ j), fun i => hf _ i (by simp), rfl⟩, fun z => ?_⟩
    rw [hz z, ← σ.sum_comp]; simp

lemma socle {𝒜 V : Type} [CommRing 𝒜] [Algebra ℂ 𝒜] [AddCommGroup V] [Module ℂ V]
    (Φ : 𝒜 →ₐ[ℂ] Module.End ℂ V) (k : ℕ) : ∀ W : Submodule ℂ V, FiniteDimensional ℂ W →
    Module.finrank ℂ W = k → W ≠ ⊥ → (∀ x, ∀ w ∈ W, Φ x w ∈ W) →
    ∃ D, (∃ w ∈ W, Φ D w ≠ 0) ∧ ∀ x, ∃ χ : ℂ, ∀ w ∈ W, Φ x (Φ D w) = χ • Φ D w := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W _ hk hW st
  by_cases h : ∀ x, ∃ χ : ℂ, ∀ w ∈ W, Φ x w = χ • w
  · exact ⟨1, by simpa using W.exists_mem_ne_zero_of_ne_bot hW, by simpa using h⟩
  push Not at h
  obtain ⟨x, hx⟩ := h
  have := Submodule.nontrivial_iff_ne_bot.mpr hW
  obtain ⟨χ, hχ⟩ := Module.End.exists_eigenvalue ((Φ x).restrict (st x))
  obtain ⟨v, hv⟩ := hχ.exists_hasEigenvector
  have ey : ∀ w, Φ (x - algebraMap ℂ 𝒜 χ) w = Φ x w - χ • w := fun w => by
    simp [Algebra.algebraMap_eq_smul_one]
  have lt : Module.finrank ℂ (W.map (Φ (x - algebraMap ℂ 𝒜 χ))) < k := by
    have h1 := ((Φ (x - algebraMap ℂ 𝒜 χ)).domRestrict W).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, hk] at h1
    have : 0 < Module.finrank ℂ (LinearMap.ker ((Φ (x - algebraMap ℂ 𝒜 χ)).domRestrict W)) := by
      rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
      refine ⟨v, ?_, hv.2⟩
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, ey, sub_eq_zero]
      exact congrArg Subtype.val hv.apply_eq_smul
    omega
  obtain ⟨D, ⟨_, ⟨w, hw, rfl⟩, h1⟩, h2⟩ := ih _ lt _ inferInstance rfl (by
    obtain ⟨w, hw, h⟩ := hx χ
    exact (Submodule.ne_bot_iff _).mpr ⟨_, ⟨w, hw, rfl⟩, by rwa [ey, sub_ne_zero]⟩) (by
    rintro y _ ⟨w, hw, rfl⟩
    exact ⟨_, st y w hw, by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]⟩)
  refine ⟨D * (x - algebraMap ℂ 𝒜 χ), ⟨w, hw, by rwa [map_mul]⟩, fun y => ?_⟩
  obtain ⟨c, hc⟩ := h2 y
  exact ⟨c, fun w hw => by rw [map_mul]; exact hc _ ⟨w, hw, rfl⟩⟩

lemma char_exp {r : ℕ} {χ : (Fin r → ℝ) → ℂ} (hd : Differentiable ℝ χ) (h0 : χ 0 = 1)
    (hm : ∀ s t, χ (s + t) = χ s * χ t) :
    ∃ s : Fin r → ℂ, ∀ t, χ t = Complex.exp (∑ i, s i * t i) := by
  refine ⟨fun i => fderiv ℝ χ 0 (Pi.single i 1), fun t => ?_⟩
  have e : ∑ i, fderiv ℝ χ 0 (Pi.single i 1) * t i = fderiv ℝ χ 0 t := by
    conv_rhs => rw [pi_eq_sum_univ' t, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_comm]; simp
  rw [e]
  set c := fderiv ℝ χ 0 t
  have d1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => χ (x • t)) (χ (x • t) * c) x := fun x => by
    have a1 : HasDerivAt (fun y : ℝ => (y - x) • t) t x := by
      simpa using ((hasDerivAt_id x).sub_const x).smul_const t
    have a2 := ((hd 0).hasFDerivAt.comp_hasDerivAt_of_eq x a1 (by simp)).const_mul (χ (x • t))
    refine a2.congr_of_eventuallyEq (.of_forall fun y => ?_)
    show χ (y • t) = χ (x • t) * χ ((y - x) • t)
    rw [← hm]; congr 1; module
  have d2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => χ (x • t) * Complex.exp (-(c * x))) 0 x := fun x => by
    have a1 : HasDerivAt (fun y : ℝ => -(c * y)) (-(c * 1)) x :=
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).neg
    exact ((d1 x).mul a1.cexp).congr_deriv (by ring)
  have := is_const_of_deriv_eq_zero (fun x => (d2 x).differentiableAt) (fun x => (d2 x).deriv) 1 0
  simp only [one_smul, zero_smul, h0, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
    neg_zero, Complex.exp_zero, Complex.exp_neg] at this
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp this

end CellEstimates.MirabolicSeriesAndConstantTerms
end
section

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open CellEstimates.ExpPolynomialsAndLatticeHeights

section
variable {Z B : Type} [AddCommGroup B] [Module ℂ B] {E : Submodule ℂ (Z → ℂ)}

lemma InTensor.add {H H' : Z → B} (h : InTensor E H) (h' : InTensor E H') : InTensor E (H + H') := by
  obtain ⟨m, e, b, he, h⟩ := h
  obtain ⟨m', e', b', he', h'⟩ := h'
  refine ⟨m + m', Fin.append e e', Fin.append b b', fun j => ?_, fun z => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [he, he']
  · simp [Fin.sum_univ_add, h, h']

lemma InTensor.map {B' : Type} [AddCommGroup B'] [Module ℂ B'] {H : Z → B} (h : InTensor E H)
    (T : B →ₗ[ℂ] B') : InTensor E fun z => T (H z) := by
  obtain ⟨m, e, b, he, h⟩ := h
  exact ⟨m, e, fun j => T (b j), he, fun z => by simp [h]⟩

lemma InTensor.shift [Add Z] (st : ∀ e ∈ E, ∀ t, (fun z => e (z + t)) ∈ E) {H : Z → B}
    (h : InTensor E H) (t : Z) : InTensor E fun z => H (z + t) := by
  obtain ⟨m, e, b, he, h⟩ := h
  exact ⟨m, fun j z => e j (z + t), b, fun j => st _ (he j) t, fun z => h _⟩

lemma InTensor.mem {H : Z → ℂ} (h : InTensor E H) : H ∈ E := by
  obtain ⟨m, e, b, he, h⟩ := h
  have : H = ∑ j, b j • e j := by ext z; simp [h, Finset.sum_apply, mul_comm]
  rw [this]; exact Submodule.sum_mem _ fun j _ => E.smul_mem _ (he j)
end

lemma exists_D {r : ℕ} {B I : Type} [AddCommGroup B] [Module ℂ B]
    {E : Submodule ℂ ((Fin r → ℝ) → ℂ)} [FiniteDimensional ℂ E] (hd : ∀ e ∈ E, Differentiable ℝ e)
    (st : ∀ e ∈ E, ∀ t, (fun z => e (z + t)) ∈ E) (h : I → (Fin r → ℝ) → B)
    (hE : ∀ i, InTensor E (h i)) (h0 : ∃ i z, h i z ≠ 0) :
    ∃ (D : (Fin r → ℝ) →₀ ℂ) (s : Fin r → ℂ), (∃ i z, (D.sum fun t c => c • h i (z + t)) ≠ 0) ∧
      ∀ i z t', (D.sum fun t c => c • h i (z + t' + t)) =
        Complex.exp (∑ j, s j * t' j) • D.sum fun t c => c • h i (z + t) := by
  let Φ := AddMonoidAlgebra.lift ℂ (Module.End ℂ ((Fin r → ℝ) → ℂ)) (Fin r → ℝ) (tr ℂ)
  have eΦ : ∀ D w z, Φ D w z = D.coeff.sum fun t c => c • w (z + t) := fun D w z => by
    simp [Φ, AddMonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply, tr]
  have eΦ' : ∀ D w, Φ D w = D.coeff.sum fun t c => c • fun z => w (z + t) := fun D w => by
    ext z; simp [eΦ, Finsupp.sum, Finset.sum_apply]
  let S : Set ((Fin r → ℝ) → ℂ) := {w | ∃ (l : Module.Dual ℂ B) (i : I) (t : Fin r → ℝ),
    w = fun z => l (h i (z + t))}
  have WE : Submodule.span ℂ S ≤ E := Submodule.span_le.mpr (by
    rintro _ ⟨l, i, t, rfl⟩; exact (((hE i).shift st t).map l).mem)
  have stW : ∀ t, ∀ w ∈ Submodule.span ℂ S, (fun z => w (z + t)) ∈ Submodule.span ℂ S := by
    intro t w hw
    induction hw using Submodule.span_induction with
    | mem g h =>
      obtain ⟨l, i, t', rfl⟩ := h
      exact Submodule.subset_span ⟨l, i, t + t', by simp [add_assoc]⟩
    | zero => exact zero_mem _
    | add f g _ _ h1 h2 => exact add_mem h1 h2
    | smul c f _ h => exact Submodule.smul_mem _ c h
  have stΦ : ∀ x, ∀ w ∈ Submodule.span ℂ S, Φ x w ∈ Submodule.span ℂ S := fun x w hw => by
    rw [eΦ']; exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (stW t w hw)
  have lD : ∀ D (l : Module.Dual ℂ B) i t z, Φ D (fun z => l (h i (z + t))) z =
      l (D.coeff.sum fun t' c => c • h i (z + t + t')) := fun D l i t z => by
    simp [eΦ, Finsupp.sum, add_right_comm]
  obtain ⟨D, ⟨w, hw, hw0⟩, hD⟩ := socle Φ _ (Submodule.span ℂ S)
    (Submodule.finiteDimensional_of_le WE) rfl (by
      obtain ⟨i, z, h0⟩ := h0
      obtain ⟨l, hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).mp h0)
      exact (Submodule.ne_bot_iff _).mpr ⟨_, Submodule.subset_span ⟨l, i, z, rfl⟩,
        fun h => hl (by simpa using congrFun h 0)⟩) stΦ
  choose χ hχ using fun t : Fin r → ℝ => hD (.single t 1)
  have hχ' : ∀ t, ∀ w ∈ Submodule.span ℂ S, ∀ z, Φ D w (z + t) = χ t * Φ D w z := fun t w hw z => by
    simpa [Φ, tr] using congrFun (hχ t w hw) z
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hw0
  obtain ⟨s, hs⟩ := char_exp (χ := χ) (by
      have : χ = fun t => Φ D w (z₀ + t) / Φ D w z₀ := by
        ext t; rw [hχ' t w hw, mul_div_cancel_right₀ _ hz₀]
      have := hd _ (WE (stΦ D w hw))
      rw [‹χ = _›]; fun_prop)
    (mul_right_cancel₀ hz₀ (by rw [← hχ' 0 w hw]; simp))
    (fun s t => mul_right_cancel₀ hz₀ (by
      rw [← hχ' _ w hw, add_comm s, ← add_assoc, hχ' s w hw, hχ' t w hw, mul_assoc]))
  refine ⟨D.coeff, s, ?_, fun i z t' => ?_⟩
  · by_contra hc
    push Not at hc
    refine hw0 (LinearMap.mem_ker.mp ((Submodule.span_le (p := LinearMap.ker (Φ D))).mpr ?_ hw))
    rintro _ ⟨l, i, t, rfl⟩
    ext z; rw [lD, hc]; simp
  · rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    have := hχ' t' _ (Submodule.subset_span ⟨l, i, 0, rfl⟩) z
    rw [lD, lD, hs] at this
    simpa [sub_eq_zero] using this

theorem thm54mid : SplitCentreActsByCharacter₂ := by
  intro r d n p p' a b hd hn hp hp' hne ha hb 𝒟 𝒟' G Gf X B _ _ _ _ _ _ _ A V L1 ρ j P H Sph K G0
    hAV hAL cH eH rH H0 hK hgen hIw hHe
  choose Q hQ kQ using heckeAnnihilatingPolynomial_holds r 𝒟
  choose Q' hQ' kQ' using heckeAnnihilatingPolynomial_holds r 𝒟'
  obtain ⟨E, fd, dE, st, hE⟩ := multi r (step (p ^ a) d n) (step (p' ^ b) d n) Q Q' (fun i => by
    have : (d * n i : ℝ) ≠ 0 := by have := hn i; positivity
    rw [step, step, div_div_div_cancel_right₀ this, neg_div_neg_eq]
    exact logIrr p p' a b hp hp' hne ha hb) hQ hQ'
  have mv : ∀ ξ g, ∀ υ ∈ V, ∀ y : L1, ∀ z t : Fin r → ℝ, H ξ (A (.ofAdd z) * (υ * y * A (.ofAdd t) * g)) =
      ρ y (H ξ (A (.ofAdd (z + t)) * g)) := fun ξ g υ hυ y z t => by
    rw [← eH ξ _ _ (hAV (.ofAdd z) υ hυ) y, ofAdd_add, map_mul]
    congr 1
    have := hAL (.ofAdd z) y y.2
    simp only [mul_assoc]
    rw [← mul_assoc y.1 (A (.ofAdd z)), ← this]; group
  have all : ∀ ξ g, InTensor E fun z => H ξ (A (.ofAdd z) * g) := by
    have h1 : ∀ ξ ∈ Sph, ∀ g, InTensor E fun z => H ξ (A (.ofAdd z) * g) := by
      intro ξ hξ g
      obtain ⟨υ, hυ, y, hy, t, g₀, hg₀, κ, hκ, rfl⟩ := hIw g
      have := ((hE B _ (cH ξ g₀) (fun i => kQ i _ _ _ (hHe ξ hξ g₀ hg₀).1)
        (fun i => kQ' i _ _ _ (hHe ξ hξ g₀ hg₀).2)).shift st t.toAdd).map (ρ ⟨y, hy⟩)
      convert this using 2 with z
      rw [← mul_assoc, ← rH, hK ξ hξ κ hκ]
      exact mv ξ g₀ υ hυ ⟨y, hy⟩ z t.toAdd
    intro ξ
    have hξ : ξ ∈ Submodule.span ℂ {x | ∃ h, ∃ ξ ∈ Sph, x = P h ξ} := hgen ▸ trivial
    induction hξ using Submodule.span_induction with
    | mem x h =>
      obtain ⟨h, ξ, hξ, rfl⟩ := h
      intro g; simpa only [rH, mul_assoc] using h1 ξ hξ (g * j h)
    | zero => exact fun g => ⟨0, 0, 0, by simp, by simp⟩
    | add x y _ _ h1 h2 => intro g; rw [map_add]; exact (h1 g).add (h2 g)
    | smul c x _ h => intro g; rw [map_smul]; exact (h g).map (c • LinearMap.id)
  refine ⟨⟨E, fd, st, all⟩, ?_⟩
  obtain ⟨D, s, ⟨⟨ξ₀, g₀⟩, z₀, h0⟩, hD⟩ := exists_D dE st
    (fun (i : X × G) z => H i.1 (A (.ofAdd z) * i.2)) (fun i => all i.1 i.2) (by
      by_contra hc
      push Not at hc
      exact H0 (by ext ξ g; simpa using hc (ξ, g) 0))
  let H' : X →ₗ[ℂ] G → B := D.sum fun t c => c • (LinearMap.funLeft ℂ B (A (.ofAdd t) * ·)).comp H
  have eH' : ∀ ξ g, H' ξ g = D.sum fun t c => c • H ξ (A (.ofAdd t) * g) := fun ξ g => by
    simp [H', Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply]
  refine ⟨D, s, H', eH', fun h => h0 ?_, fun ξ g υ hυ y t => ?_, fun ξ g h => ?_⟩
  · have := eH' ξ₀ (A (.ofAdd z₀) * g₀)
    rw [h] at this
    simpa only [← mul_assoc, ← map_mul, ← ofAdd_add, add_comm z₀, LinearMap.zero_apply,
      Pi.zero_apply] using this.symm
  · have := congrArg (ρ y) (hD (ξ, g) 0 t)
    simp only [zero_add, map_smul] at this
    rw [eH', eH', ← this]
    simp only [mv ξ g υ hυ, Finsupp.sum, map_sum, map_smul, add_comm t]
  · simp only [eH', rH, mul_assoc]

end CellEstimates.MirabolicSeriesAndConstantTerms
end
section

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open Filter Topology

variable {r : ℕ}

lemma partialDeriv_mem_of_translation_stable {W : Submodule ℂ ((Fin r → ℝ) → ℂ)} [FiniteDimensional ℂ W]
    (st : ∀ e ∈ W, ∀ t, (fun z => e (z + t)) ∈ W) {w} (hw : w ∈ W) (hd : Differentiable ℝ w)
    (i : Fin r) : coordinatePartialDeriv₂ i w ∈ W := by
  refine W.closed_of_finiteDimensional.mem_of_tendsto (b := 𝓝[≠] (0 : ℝ))
    (f := fun x : ℝ => x⁻¹ • ((fun z => w (z + x • Pi.single i 1)) - w))
    (tendsto_pi_nhds.mpr fun z => ?_)
    (.of_forall fun x => W.smul_of_tower_mem _ (sub_mem (st w hw _) hw))
  have := ((hd z).hasFDerivAt.hasLineDerivAt (Pi.single i 1)).tendsto_slope_zero
  simpa only [Pi.smul_apply, Pi.sub_apply, coordinatePartialDeriv₂] using this

lemma partialDeriv_sum_smul {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {m : ℕ}
    {e : Fin m → (Fin r → ℝ) → ℂ} (hd : ∀ j, Differentiable ℝ (e j)) (b : Fin m → B) (i z) :
    coordinatePartialDeriv₂ i (fun z => ∑ j, e j z • b j) z = ∑ j, coordinatePartialDeriv₂ i (e j) z • b j := by
  have := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hd j z).hasFDerivAt.smul_const (b j)
  simp [coordinatePartialDeriv₂, this.fderiv]

lemma map_add_eq_exp_mul_of_partialDeriv_eq_smul {u : (Fin r → ℝ) → ℂ} (hd : Differentiable ℝ u) {s : Fin r → ℂ}
    (h : ∀ i, coordinatePartialDeriv₂ i u = s i • u) (z t) : u (z + t) = Complex.exp (∑ j, s j * t j) * u z := by
  set c := ∑ j, s j * t j with hc
  have d1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => u (z + x • t)) (u (z + x • t) * c) x := fun x => by
    have a1 : HasDerivAt (fun y : ℝ => z + y • t) t x := by
      simpa using ((hasDerivAt_id x).smul_const t).const_add z
    refine ((hd _).hasFDerivAt.comp_hasDerivAt x a1).congr_deriv ?_
    generalize z + x • t = y
    conv_lhs => rw [pi_eq_sum_univ' t, map_sum]
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, show fderiv ℝ u y _ = _ from congrFun (h i) y]; simp; ring
  have d2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => u (z + x • t) * Complex.exp (-(c * x))) 0 x :=
    fun x => by
    have a1 : HasDerivAt (fun y : ℝ => -(c * y)) (-(c * 1)) x :=
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).neg
    exact ((d1 x).mul a1.cexp).congr_deriv (by ring)
  have := is_const_of_deriv_eq_zero (fun x => (d2 x).differentiableAt) (fun x => (d2 x).deriv) 1 0
  simp only [one_smul, zero_smul, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
    neg_zero, Complex.exp_zero, Complex.exp_neg, add_zero] at this
  rw [← this]; field_simp

variable {E : Submodule ℂ ((Fin r → ℝ) → ℂ)} [FiniteDimensional ℂ E]

lemma exists_diffOp_eigen_socle (hd : ∀ e ∈ E, Differentiable ℝ e) (k : ℕ) : ∀ W ≤ E, Module.finrank ℂ W = k →
    W ≠ ⊥ → (∀ e ∈ W, ∀ t, (fun z => e (z + t)) ∈ W) → ∃ D : List (Fin r × ℂ),
      (∃ w ∈ W, constCoeffDiffOperator D w ≠ 0) ∧ (∀ w ∈ W, constCoeffDiffOperator D w ∈ W) ∧ (∀ w ∈ W, w = 0 → constCoeffDiffOperator D w = 0) ∧
      ∀ i, ∃ c : ℂ, ∀ w ∈ W, coordinatePartialDeriv₂ i (constCoeffDiffOperator D w) = c • constCoeffDiffOperator D w := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W WE hk hW st
  have := Submodule.finiteDimensional_of_le WE
  by_cases h : ∀ i, ∃ c : ℂ, ∀ w ∈ W, coordinatePartialDeriv₂ i w = c • w
  · exact ⟨[], W.exists_mem_ne_zero_of_ne_bot hW, fun _ h => h, fun _ _ h => h, h⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  let P : W →ₗ[ℂ] W :=
    { toFun w := ⟨coordinatePartialDeriv₂ i w.1, partialDeriv_mem_of_translation_stable st w.2 (hd _ (WE w.2)) i⟩
      map_add' a b := by
        ext z; simp [coordinatePartialDeriv₂, fderiv_add (hd _ (WE a.2) z) (hd _ (WE b.2) z)]
      map_smul' c a := by ext z; simp [coordinatePartialDeriv₂, fderiv_const_smul (hd _ (WE a.2) z)] }
  have := Submodule.nontrivial_iff_ne_bot.mpr hW
  obtain ⟨χ, hχ⟩ := Module.End.exists_eigenvalue P
  obtain ⟨v, hv⟩ := hχ.exists_hasEigenvector
  let T : W →ₗ[ℂ] (Fin r → ℝ) → ℂ := W.subtype ∘ₗ (P - χ • LinearMap.id)
  have eT : ∀ w : W, T w = coordinatePartialDeriv₂ i w.1 - χ • w.1 := fun w => rfl
  have TW : LinearMap.range T ≤ W := by rintro _ ⟨w, rfl⟩; exact sub_mem (P w).2 (W.smul_mem _ w.2)
  have lt : Module.finrank ℂ (LinearMap.range T) < k := by
    have h1 := T.finrank_range_add_finrank_ker
    have : 0 < Module.finrank ℂ (LinearMap.ker T) := by
      refine Nat.pos_of_ne_zero fun h0 => hv.2 ?_
      exact (Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp h0) v
        (sub_eq_zero.mpr (congrArg Subtype.val hv.apply_eq_smul))
    omega
  obtain ⟨D, ⟨_, ⟨w, rfl⟩, h1⟩, h2, h3, h4⟩ := ih _ lt _ (TW.trans WE) rfl (by
    obtain ⟨w, hw, h⟩ := hi χ
    exact (Submodule.ne_bot_iff _).mpr ⟨_, ⟨⟨w, hw⟩, rfl⟩, sub_ne_zero.mpr h⟩) (by
    rintro _ ⟨w, rfl⟩ t
    refine ⟨⟨_, st _ w.2 t⟩, ?_⟩
    ext z; simp [eT, coordinatePartialDeriv₂, fderiv_comp_add_right])
  refine ⟨(i, χ) :: D, ⟨w, w.2, h1⟩, fun w hw => TW (h2 _ ⟨⟨w, hw⟩, rfl⟩), fun w hw h0 =>
    h3 _ ⟨⟨w, hw⟩, rfl⟩ (by subst h0; ext z; simp [coordinatePartialDeriv₂]), fun j => ?_⟩
  obtain ⟨c, hc⟩ := h4 j
  exact ⟨c, fun w hw => hc _ ⟨⟨w, hw⟩, rfl⟩⟩

lemma dop_comp_dual {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hd : ∀ e ∈ E, Differentiable ℝ e) (st : ∀ e ∈ E, ∀ t, (fun z => e (z + t)) ∈ E)
    (l : Module.Dual ℂ B) (D : List (Fin r × ℂ)) : ∀ H : (Fin r → ℝ) → B, InTensor E H →
      constCoeffDiffOperator D (fun z => l (H z)) = fun z => l (constCoeffDiffOperator D H z) := by
  induction D with
  | nil => exact fun _ _ => rfl
  | cons p D ih =>
    rintro H ⟨m, e, b, he, h⟩
    obtain rfl : H = fun z => ∑ j, e j z • b j := funext h
    have d := fun j => hd _ (he j)
    rw [constCoeffDiffOperator, constCoeffDiffOperator, ← ih _ ⟨m, fun j => coordinatePartialDeriv₂ p.1 (e j) - p.2 • e j, b, fun j =>
      sub_mem (partialDeriv_mem_of_translation_stable st (he j) (d j) _) (E.smul_mem _ (he j)), fun z => by
        simp [partialDeriv_sum_smul d, Finset.smul_sum, sub_smul, mul_smul]⟩]
    congr 1; ext z
    simp only [map_sum, map_smul, Pi.sub_apply, Pi.smul_apply, partialDeriv_sum_smul d, map_sub]

lemma dop_comp_add_right {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (t : Fin r → ℝ)
    (D : List (Fin r × ℂ)) : ∀ H : (Fin r → ℝ) → B,
      constCoeffDiffOperator D (fun z => H (z + t)) = fun z => constCoeffDiffOperator D H (z + t) := by
  induction D with
  | nil => exact fun _ => rfl
  | cons p D ih =>
    intro H
    rw [constCoeffDiffOperator, constCoeffDiffOperator, ← ih]; congr 1; ext z; simp [coordinatePartialDeriv₂, fderiv_comp_add_right]

theorem diffOp : DiffOp := by
  intro r B I _ _ E _ hd st h hE ⟨i₀, h0⟩
  let W := sInf {W : Submodule ℂ ((Fin r → ℝ) → ℂ) | (∀ e ∈ W, ∀ t, (fun z => e (z + t)) ∈ W) ∧
    ∀ (l : Module.Dual ℂ B) i, (fun z => l (h i z)) ∈ W}
  have WE : W ≤ E := sInf_le ⟨st, fun l i => ((hE i).map l).mem⟩
  have mW : ∀ (l : Module.Dual ℂ B) i, (fun z => l (h i z)) ∈ W := fun l i =>
    Submodule.mem_sInf.mpr fun _ h => h.2 l i
  have stW : ∀ e ∈ W, ∀ t, (fun z => e (z + t)) ∈ W := fun e he t =>
    Submodule.mem_sInf.mpr fun W' h => h.1 e (Submodule.mem_sInf.mp he W' h) t
  obtain ⟨D, ⟨w, hw, hw0⟩, h2, -, h4⟩ := exists_diffOp_eigen_socle hd _ W WE rfl (by
    obtain ⟨z, hz⟩ := Function.ne_iff.mp h0
    obtain ⟨l, hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).mp hz)
    exact (Submodule.ne_bot_iff _).mpr ⟨_, mW l i₀, fun h => hl (congrFun h z)⟩) stW
  choose s hs using h4
  refine ⟨D, s, ?_, fun i z t => ?_⟩
  · by_contra hc
    push Not at hc
    have lin : ∀ (l : Module.Dual ℂ (ℂ × ℂ)), ∀ a ∈ E, ∀ b ∈ E, constCoeffDiffOperator D (fun z => l (a z, b z)) =
        fun z => l (constCoeffDiffOperator D (fun z => (a z, b z)) z) := fun l a ha b hb =>
      dop_comp_dual hd st l D _ ⟨2, ![a, b], ![(1, 0), (0, 1)], by simp [Fin.forall_fin_two, ha, hb],
        by simp [Fin.sum_univ_two]⟩
    have lin' : ∀ c : ℂ, ∀ a ∈ E, ∀ b ∈ E, constCoeffDiffOperator D a = 0 → constCoeffDiffOperator D b = 0 → constCoeffDiffOperator D (c • a + b) = 0 := by
      intro c a ha b hb h1 h2
      have e1 := lin (LinearMap.fst ℂ ℂ ℂ) a ha b hb
      have e2 := lin (LinearMap.snd ℂ ℂ ℂ) a ha b hb
      have e3 := lin (c • LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) a ha b hb
      ext z
      have f1 := congrFun (h1.symm.trans e1) z
      have f2 := congrFun (h2.symm.trans e2) z
      refine (congrFun e3 z).trans ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply, ← f1, ← f2]; simp
    have z0 : constCoeffDiffOperator D (0 : (Fin r → ℝ) → ℂ) = 0 := by
      have := dop_comp_dual hd st 0 D _ (hE i₀)
      exact this
    let W' : Submodule ℂ ((Fin r → ℝ) → ℂ) :=
      { carrier := {w | w ∈ E ∧ constCoeffDiffOperator D w = 0}
        add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by
          simpa using lin' 1 a ha.1 b hb.1 ha.2 hb.2⟩
        zero_mem' := ⟨zero_mem _, z0⟩
        smul_mem' := fun c a ha => ⟨E.smul_mem c ha.1, by
          simpa using lin' c a ha.1 0 (zero_mem _) ha.2 z0⟩ }
    have : W ≤ W' := sInf_le ⟨fun e he t => ⟨st e he.1 t, by rw [dop_comp_add_right, he.2]; rfl⟩,
      fun l i => ⟨WE (mW l i), by rw [dop_comp_dual hd st l D _ (hE i), hc]; ext; simp⟩⟩
    exact hw0 (this hw).2
  · rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    have := map_add_eq_exp_mul_of_partialDeriv_eq_smul (hd _ (WE (h2 _ (mW l i)))) (fun j => hs j _ (mW l i)) z t
    rw [dop_comp_dual hd st l D _ (hE i)] at this
    simpa [sub_eq_zero] using this

end CellEstimates.MirabolicSeriesAndConstantTerms
end
section

namespace CellEstimates.MirabolicSeriesAndConstantTerms

theorem main51coef : MirabolicSeriesWhittakerCoefficient := lemma51coef
theorem main51 : MirabolicSeriesExpansion := lemma51
theorem annihilator_holds : HeckeAnnihilatingPolynomial := heckeAnnihilatingPolynomial_holds
theorem mainThetaRing : ThetaRing := thetaRing
theorem mainThetaForm : ThetaForm := thetaForm
theorem mainLogIrr : LogIrr := logIrr
theorem mainHecke : HeckeFormula := heckeFormula
theorem mainMulti : TranslationStableSpanSeveralVariables := multi
theorem mainDiffOp : DiffOp := diffOp
theorem main54 : SplitCentreActsByCharacter₂ := thm54mid
theorem main52last : LatticeHeightLogNormBound := lemma52last
theorem main55poles : PartialLFunctionPoleRemoval := lemma55poles
theorem main55link : NormPowersUnlinkedToSegments := lemma55link

end CellEstimates.MirabolicSeriesAndConstantTerms
end

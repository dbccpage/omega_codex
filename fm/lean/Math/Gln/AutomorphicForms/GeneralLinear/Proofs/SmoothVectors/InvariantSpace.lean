import Gln.AutomorphicForms.GeneralLinear.SmoothVectors.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def Lin (P : AdelicBoundedContinuous k n → Prop) : Prop := ∃ V : Submodule ℂ (AdelicBoundedContinuous k n), IsClosed (V : Set (AdelicBoundedContinuous k n)) ∧ ∀ φ, φ ∈ V ↔ P φ

theorem lin_all {ι : Sort*} {P : ι → AdelicBoundedContinuous k n → Prop} (h : ∀ i, Lin (P i)) : Lin fun φ => ∀ i, P i φ := by
  choose V hc hV using h
  refine ⟨⨅ i, V i, ?_, fun φ => ?_⟩
  · rw [Submodule.coe_iInf]; exact isClosed_iInter hc
  · rw [Submodule.mem_iInf]; exact forall_congr' fun i => hV i φ

theorem lin_and {P Q : AdelicBoundedContinuous k n → Prop} (h : Lin P) (h' : Lin Q) : Lin fun φ => P φ ∧ Q φ := by
  obtain ⟨V, hc, hV⟩ := h
  obtain ⟨W, hc', hW⟩ := h'
  exact ⟨V ⊓ W, by rw [Submodule.coe_inf]; exact hc.inter hc', fun φ => by rw [Submodule.mem_inf, hV, hW]⟩

theorem lin_eq (L L' : AdelicBoundedContinuous k n →L[ℂ] ℂ) : Lin fun φ => L φ = L' φ :=
  ⟨((L - L' : AdelicBoundedContinuous k n →L[ℂ] ℂ) : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ).ker, (L - L').isClosed_ker, fun φ => by simp [sub_eq_zero]⟩

theorem lin_congr {P Q : AdelicBoundedContinuous k n → Prop} (h : ∀ φ, P φ ↔ Q φ) (h' : Lin Q) : Lin P := by
  obtain ⟨V, hc, hV⟩ := h'
  exact ⟨V, hc, fun φ => by rw [hV, h]⟩

abbrev e (g : G k n) : AdelicBoundedContinuous k n →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ g

theorem cont_uni {i : ℕ} : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have : Continuous (blk : (Blk n i → Ad k) → _) := continuous_matrix fun a b => by
    simp only [blk, Matrix.of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩

theorem av [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (A : AdelicAverageProperties k ι) (u : (ι → Ad k) → G k n) (hu : Continuous u) :
    ∃ L : AdelicBoundedContinuous k n →L[ℂ] ℂ, ∀ φ, L φ = avg fun x => φ (u x) :=
  ⟨LinearMap.mkContinuous
    { toFun := fun φ => avg fun x => φ (u x)
      map_add' := fun φ φ' => integral_add (A.int _ (φ.continuous.comp hu)) (A.int _ (φ'.continuous.comp hu))
      map_smul' := fun c φ => integral_const_mul c _ } 1
    (fun φ => by rw [one_mul]; exact A.le _ _ fun x => φ.norm_coe_le_norm _), fun φ => rfl⟩

theorem orb_fin (hc : SymmetricFunctions.St_cos) (v : Pl k) (i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ n) :
    (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n)).Finite := by
  obtain ⟨U, -, hU⟩ := hc k v n i ϖ hϖ hi
  rw [← hU.image_eq]
  refine Set.Finite.image _ (Set.Finite.subset (Set.finite_iUnion fun I => ((U I).finite_toSet.image (Prod.mk I))) fun x hx => ?_)
  exact Set.mem_iUnion.2 ⟨x.1, x.2, hx.2, rfl⟩

theorem lin_main [AdeleTopologyProperties k] (hc : SymmetricFunctions.St_cos) (ha : AdelicAnalysis.St_avg) (η : (Ad k)ˣ →* ℂ) (S S' : Set (Pl k)) (a : Sys k) (M : (Ad k)ˣ)
    (hcard : ∀ v ∉ S, (a v).card = n) : Lin fun φ : AdelicBoundedContinuous k n => In η S a φ ∧ Lev S' M φ := by
  unfold In IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow Lev
  refine lin_and (lin_and (lin_and ?_ ?_) (lin_and ?_ ?_)) ?_
  · exact lin_all fun γ => lin_all fun g => lin_all fun _ => lin_eq (e (rat γ * g)) (e g)
  · refine lin_all fun i => lin_all fun _ => lin_all fun _ => lin_all fun g => ?_
    obtain ⟨L, hL⟩ := av (n := n) (ha k (Blk n i)) (fun x => uni x * g) (cont_uni.mul continuous_const)
    exact lin_congr (fun φ => by rw [← hL]; rfl) (lin_eq L 0)
  · exact lin_all fun z => lin_all fun g => lin_eq (e (blockScalarDiagonal n z * g)) (η z • e g)
  · refine lin_all fun v => lin_all fun hv => lin_congr (fun φ => ⟨fun h => h.2, fun h => ⟨hcard v hv, h⟩⟩) (lin_and ?_ ?_)
    · exact lin_all fun x => lin_all fun _ => lin_all fun g => lin_eq (e (g * finitePlaceEmbedding v x)) (e g)
    · refine lin_all fun ϖ => lin_all fun hϖ => lin_all fun i => lin_all fun hi => lin_all fun g => ?_
      refine lin_congr (fun φ => ?_) (lin_eq (∑ h ∈ (orb_fin hc v i ϖ hϖ hi).toFinset, e (g * finitePlaceEmbedding v h.out))
        ((√(q v) ^ (i * (n - i)) * (a v).esymm i : ℂ) • e g))
      rw [hecke, finsum_mem_eq_finite_toFinset_sum _ (orb_fin hc v i ϖ hϖ hi), _root_.sum_apply]
      rfl
  · exact lin_all fun y => lin_all fun g => lin_all fun _ => lin_eq (e (g * y)) (e g)

theorem comm1 (C : AdelicGLComponentProperties k n) {v : Pl k} {y : G k n} (hy : gv v y = 1) (h : GL (Fin n) (v.adicCompletion k)) :
    finitePlaceEmbedding v h * y = y * finitePlaceEmbedding v h := by
  refine C.ext _ _ (by simp [map_mul, (C.jF v h).1]) fun w => ?_
  by_cases hw : w = v
  · subst hw; simp [map_mul, (C.jF w h).2.1, hy]
  · simp [map_mul, (C.jF v h).2.2 w hw]

theorem comm2 (C : AdelicGLComponentProperties k n) {y' : G k n} (hy : glInfiniteComponent y' = 1) (y : GL (Fin n) (EE k)) : y' * jE y = jE y * y' :=
  C.ext _ _ (by simp [map_mul, (C.jE y).1, hy]) fun w => by simp [map_mul, (C.jE y).2 w]

theorem mem_invariantSpace_rightTranslation [AdeleTopologyProperties k] (C : AdelicGLComponentProperties k n) (R : RightTranslationProperties k n) {η : (Ad k)ˣ →* ℂ} {S : Set (Pl k)} {a : Sys k} {y : G k n} (hy : IsTrivialOff S y)
    {φ : AdelicBoundedContinuous k n} (h : In η S a φ) : In η S a (RightTranslationOperator₂ y φ) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have e : ∀ g, RightTranslationOperator₂ y φ g = φ (g * y) := fun g => R.app y g φ
  refine ⟨⟨fun γ g hγ => by rw [e, e, mul_assoc, h1 γ _ hγ], fun i hi hi' g => by
    simp only [e, mul_assoc]; exact h2 i hi hi' _⟩, fun z g => by rw [e, e, mul_assoc, h3], fun v hv => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h4 v hv
  have cm := fun h => comm1 C (hy v hv) h
  refine ⟨c1, fun x hx g => by rw [e, e, mul_assoc, cm, ← mul_assoc, c2 x hx], fun ϖ hϖ i hi g => ?_⟩
  have := c3 ϖ hϖ i hi (g * y)
  rw [e, ← this]
  simp only [hecke, e, mul_assoc, cm]

theorem level_rightTranslation_arch (C : AdelicGLComponentProperties k n) (R : RightTranslationProperties k n) {S' : Set (Pl k)} {M : (Ad k)ˣ} (y : GL (Fin n) (EE k)) {φ : AdelicBoundedContinuous k n}
    (h : Lev S' M φ) : Lev S' M (RightTranslationOperator₂ (jE y) φ) := fun y' g hy' => by
  have h1 : glInfiniteComponent y' = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy'.1))
  rw [R.app, R.app, mul_assoc, comm2 C h1, ← mul_assoc, h y' _ hy']

theorem main : SymmetricFunctions.St_cos → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → ReductionTheory.St_mat → AllRightTranslationProperties → LevelEigenspaceClosed := by
  intro hc hC ha _ hR k _ _ _ n η S S' a M hcard
  exact ⟨lin_main hc ha η S S' a M hcard, fun φ => ⟨fun y hy h => mem_invariantSpace_rightTranslation (hC k n) (hR k n) hy h, fun y h => level_rightTranslation_arch (hC k n) (hR k n) y h⟩⟩

end GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace

import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.InvariantSpace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃
open GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace (Lin lin_all lin_and lin_eq lin_congr e av cont_uni orb_fin comm1 comm2)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem linear_cuspidal_and_centralInvariant [AdeleTopologyProperties k] (ha : St_avg) : Lin fun φ : AdelicBoundedContinuous k m => IsCuspidalFunction₂ φ ∧ IsPositiveScalarInvariant φ := by
  unfold IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow IsPositiveScalarInvariant
  refine lin_and (lin_and ?_ ?_) ?_
  · exact lin_all fun γ => lin_all fun g => lin_all fun _ => lin_eq (e (rat γ * g)) (e g)
  · refine lin_all fun i => lin_all fun _ => lin_all fun _ => lin_all fun g => ?_
    obtain ⟨L, hL⟩ := av (n := m) (ha k (Blk m i)) (fun x => uni x * g) (cont_uni.mul continuous_const)
    exact lin_congr (fun φ => by rw [← hL]; rfl) (lin_eq L 0)
  · exact lin_all fun x => lin_all fun g => lin_eq (e (blockScalarDiagonal m (zr k x) * g)) (e g)

theorem linear_levelSubspace_condition [AdeleTopologyProperties k] (ha : St_avg) (M : (Ad k)ˣ) : Lin fun φ : AdelicBoundedContinuous k m => IsBoundedCuspidalOfLevel M φ := by
  refine lin_congr (fun φ => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩) (lin_and (linear_cuspidal_and_centralInvariant ha) ?_)
  unfold Lev
  exact lin_all fun y => lin_all fun g => lin_all fun _ => lin_eq (e (g * y)) (e g)

theorem cuspidal_comp_mul_right [AdeleTopologyProperties k] {F : G k m → ℂ} (h : IsCuspidalFunction₂ F) (y : G k m) : IsCuspidalFunction₂ fun g => F (g * y) :=
  ⟨fun γ g hγ => by
    show F (rat γ * g * y) = F (g * y)
    rw [mul_assoc]; exact h.1 γ _ hγ, fun i hi hi' g => by
    show avg (fun x : Blk m i → Ad k => F (uni x * g * y)) = 0
    simp only [mul_assoc]; exact h.2 i hi hi' _⟩

theorem zi_comp_mul_right {F : G k m → ℂ} (h : IsPositiveScalarInvariant F) (y : G k m) : IsPositiveScalarInvariant fun g => F (g * y) := fun x g => by
  show F (blockScalarDiagonal m (zr k x) * g * y) = F (g * y)
  rw [mul_assoc]; exact h x _

theorem cen {A : Type} [CommRing A] (z : Aˣ) (g : GL (Fin m) A) : blockScalarDiagonal m z * g = g * blockScalarDiagonal m z := by
  apply Units.ext; ext a b
  simp only [Units.val_mul]
  show (diagonal (fun a : Fin m => if a.val < m then (z : A) else 1) * g.val) a b =
    (g.val * diagonal (fun a : Fin m => if a.val < m then (z : A) else 1)) a b
  rw [diagonal_mul, mul_diagonal]; simp [a.isLt, b.isLt, mul_comm]

theorem near_finEmbed_of_mem_maximalCompact (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (v : Pl k) (M : (Ad k)ˣ) (hM : ‖pv v M.val‖ = 1)
    (x : GL (Fin m) (v.adicCompletion k)) (hx : x ∈ KO v m) : Near Set.univ 0 M (finitePlaceEmbedding v x : G k m) := by
  refine ⟨by rw [(C.jF v x).1]; simp, fun w hw => absurd (Set.mem_univ w) hw, fun w => ?_⟩
  by_cases hw : w = v
  · subst hw
    rw [(C.jF w x).2.1]
    refine ⟨hx, fun a b => ?_⟩
    rw [hM]
    have := ((C.ko w x).1 hx a b).1
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (((B.nrm w _).2.2 _).2).trans (max_le this ?_)
    rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
  · rw [(C.jF v x).2.2 w hw]; exact ⟨one_mem _, fun a b => by simp⟩

theorem archComponent_eq_one_of_near_zero₂ {S : Set (Pl k)} {M : (Ad k)ˣ} {y : G k m} (h : Near S 0 M y) : glInfiniteComponent y = 1 :=
  Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))

theorem vm_rightTranslate_jE [AdeleTopologyProperties k] (C : AdelicGLComponentProperties k m) (R : RightTranslationProperties k m) {M : (Ad k)ˣ} {φ : AdelicBoundedContinuous k m} (h : IsBoundedCuspidalOfLevel M φ) (o : GL (Fin m) (EE k)) :
    IsBoundedCuspidalOfLevel M (RankinSelbergDefinitions.RightTranslationOperator₂ (jE o) φ) := by
  have e1 : ⇑(RankinSelbergDefinitions.RightTranslationOperator₂ (jE o) φ) = fun g => φ (g * jE o) := funext fun g => R.app _ g φ
  refine ⟨by rw [e1]; exact cuspidal_comp_mul_right h.1 _, by rw [e1]; exact zi_comp_mul_right h.2.1 _, fun y g hy => ?_⟩
  rw [R.app, R.app, mul_assoc, comm2 C (archComponent_eq_one_of_near_zero₂ hy), ← mul_assoc, h.2.2 y _ hy]

theorem vm_rightTranslate_dia [AdeleTopologyProperties k] (R : RightTranslationProperties k m) {M : (Ad k)ˣ} {φ : AdelicBoundedContinuous k m} (h : IsBoundedCuspidalOfLevel M φ) (z : (Ad k)ˣ) :
    IsBoundedCuspidalOfLevel M (RankinSelbergDefinitions.RightTranslationOperator₂ (blockScalarDiagonal m z) φ) := by
  have e1 : ⇑(RankinSelbergDefinitions.RightTranslationOperator₂ (blockScalarDiagonal m z) φ) = fun g => φ (g * blockScalarDiagonal m z) := funext fun g => R.app _ g φ
  refine ⟨by rw [e1]; exact cuspidal_comp_mul_right h.1 _, by rw [e1]; exact zi_comp_mul_right h.2.1 _, fun y g hy => ?_⟩
  rw [R.app, R.app, mul_assoc, ← cen, ← mul_assoc, h.2.2 y _ hy]

theorem avg_conj [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (F : (ι → Ad k) → ℂ) : avg (fun x => conj (F x)) = conj (avg F) := integral_conj

theorem vm_star_of_vm [AdeleTopologyProperties k] {M : (Ad k)ˣ} {φ : AdelicBoundedContinuous k m} (h : IsBoundedCuspidalOfLevel M φ) : IsBoundedCuspidalOfLevel M (star φ) := by
  have hs : ∀ y, (star φ) y = conj (φ y) := fun y => rfl
  refine ⟨⟨fun γ g hγ => by rw [hs, hs, h.1.1 γ g hγ], fun i hi hi' g => ?_⟩, fun x g => by rw [hs, hs, h.2.1 x g],
    fun y g hy => by rw [hs, hs, h.2.2 y g hy]⟩
  simp only [hs]
  rw [avg_conj, h.1.2 i hi hi' g, map_zero]

theorem exists_coe_eq_hecke_and_vm [AdeleTopologyProperties k] (ha : St_avg) (hc : St_cos) (hcm : SphericalHeckeGeneratorsCommute) (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (R : RightTranslationProperties k m) {M : (Ad k)ˣ}
    {φ : AdelicBoundedContinuous k m} (h : IsBoundedCuspidalOfLevel M φ) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hM : ‖pv v M.val‖ = 1) (hϖ : Unif v ϖ) (i : ℕ) (hi : i ≤ m) :
    ∃ ψ : AdelicBoundedContinuous k m, ⇑ψ = hecke v (blockScalarDiagonal i ϖ) φ ∧ IsBoundedCuspidalOfLevel M ψ := by
  have hf := orb_fin hc v i ϖ hϖ hi
  have hk : ∀ x ∈ KO v m, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g := fun x hx g => h.2.2 _ g (near_finEmbed_of_mem_maximalCompact B C v M hM x hx)
  have he : ⇑(∑ t ∈ hf.toFinset, RankinSelbergDefinitions.RightTranslationOperator₂ (finitePlaceEmbedding v t.out) φ) = hecke v (blockScalarDiagonal i ϖ) φ := by
    funext g
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun t _ => R.app _ g φ
  refine ⟨∑ t ∈ hf.toFinset, RankinSelbergDefinitions.RightTranslationOperator₂ (finitePlaceEmbedding v t.out) φ, he, ?_⟩
  obtain ⟨W, -, hW⟩ := linear_cuspidal_and_centralInvariant (k := k) (m := m) ha
  have h1 : IsCuspidalFunction₂ (∑ t ∈ hf.toFinset, RankinSelbergDefinitions.RightTranslationOperator₂ (finitePlaceEmbedding v t.out) φ : AdelicBoundedContinuous k m) ∧ IsPositiveScalarInvariant (∑ t ∈ hf.toFinset, RankinSelbergDefinitions.RightTranslationOperator₂ (finitePlaceEmbedding v t.out) φ : AdelicBoundedContinuous k m) := by
    refine (hW _).1 (Submodule.sum_mem _ fun t _ => (hW _).2 ?_)
    have e1 : ⇑(RankinSelbergDefinitions.RightTranslationOperator₂ (finitePlaceEmbedding v t.out) φ) = fun g => φ (g * finitePlaceEmbedding v t.out) := funext fun g => R.app _ g φ
    beta_reduce
    rw [e1]; exact ⟨cuspidal_comp_mul_right h.1 _, zi_comp_mul_right h.2.1 _⟩
  refine ⟨h1.1, h1.2, C.lev _ _ _ (BoundedContinuousFunction.continuous _) fun w _ y g hy => ?_⟩
  rw [he]
  by_cases hw : w = v
  · subst hw
    have ey : y = finitePlaceEmbedding w (gv w y) := by
      refine C.ext _ _ (by rw [archComponent_eq_one_of_near_zero₂ hy, (C.jF w _).1]) fun w' => ?_
      by_cases h' : w' = w
      · subst h'; rw [(C.jF w' _).2.1]
      · rw [(C.jF w _).2.2 w' h']; exact hy.2.1 w' h'
    rw [ey]
    exact (hcm k m w ϖ i φ hϖ hi hk).1 _ (hy.2.2 w).1 g
  · have hy1 : gv v y = 1 := hy.2.1 v (fun e => hw e.symm)
    have hyu : Near Set.univ 0 M y := ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, hy.2.2⟩
    have : ∀ t, φ (g * y * finitePlaceEmbedding v t) = φ (g * finitePlaceEmbedding v t) := fun t => by
      rw [mul_assoc, ← comm1 C hy1 t, ← mul_assoc]; exact h.2.2 y _ hyu
    simp only [hecke, this]

end GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition

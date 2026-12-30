import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.ElementaryMatrixOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace Row
open DerivativeWords GeneralLinearForms.Main.Top CayleyChainRule

theorem hs_le (u : ℂ) (l : Multiset ℂ) : 1 ≤ ArchimedeanSizeProduct l ∧ ‖(l.map (u + ·)).prod‖ ≤ (1 + ‖u‖) ^ l.card * ArchimedeanSizeProduct l := by
  induction l using Multiset.induction_on with
  | empty => simp [ArchimedeanSizeProduct]
  | cons z l ih =>
    simp only [ArchimedeanSizeProduct, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul] at ih ⊢
    refine ⟨one_le_mul_of_one_le_of_one_le (by simp) ih.1, (mul_le_mul (show _ ≤ (1 + ‖u‖) * (1 + ‖z‖) by
      nlinarith [norm_add_le u z, mul_nonneg (norm_nonneg u) (norm_nonneg z)]) ih.2 (norm_nonneg _) (by positivity)).trans_eq (by ring)⟩
theorem lastDiag_mul_single (t x : EE k) (a b : Fin (m + 1)) : dl t * single a b x = single a b ((if a = Fin.last m then t else 1) * x) := Matrix.ext fun i j => by
  simp only [dl, diagonal_mul, single, of_apply]
  by_cases h : a = i ∧ b = j
  · simp [h]
  · simp [h]

variable [AdeleTopologyProperties k]
def LastRowDerivativeData (V : Submodule ℂ (AdelicBoundedContinuous k (m + 1))) (l : (k →+* ℂ) → Multiset ℂ) (t : EE k) (b₀ : ℕ) (Ω : ℝ) : Prop := Spc V ∧ (∀ φ ∈ V, IsSmoothVector₃ φ → ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter σ φ (l σ)) ∧
  (∀ σ, sS σ t = (ArchimedeanSizeProduct (l σ) : ℂ)⁻¹) ∧ 0 ≤ Ω ∧ Dom (· ∈ V) b₀ Ω
def IsUniformlyBoundedFunctional (b : ℕ) (C : ℝ) (f : EE k → WW k (m + 1) → ℂ) : Prop :=
  0 ≤ C ∧ ∀ V l t b₀ Ω, LastRowDerivativeData V l t b₀ Ω → ∀ φ : WW k (m + 1), φ.1 ∈ V → ∀ A, IsSobolevNormLe (b₀ + b) 0 A φ.1 → ‖f t φ‖ ≤ C * Ω * A
theorem IsUniformlyBoundedFunctional.le {b C K} {f g : EE k → WW k (m + 1) → ℂ} (h : IsUniformlyBoundedFunctional b C g) (K0 : 0 ≤ K)
    (h' : ∀ V l t b₀ Ω, LastRowDerivativeData V l t b₀ Ω → ∀ φ : WW k (m + 1), φ.1 ∈ V → ‖f t φ‖ ≤ K * ‖g t φ‖) : IsUniformlyBoundedFunctional b (K * C) f :=
  ⟨mul_nonneg K0 h.1, fun V l t b₀ Ω d φ a A n => (h' V l t b₀ Ω d φ a).trans
    ((mul_le_mul_of_nonneg_left (h.2 V l t b₀ Ω d φ a A n) K0).trans_eq (by ring))⟩
variable (k m) in
def Gd : Submodule ℂ (EE k → WW k (m + 1) → ℂ) where
  carrier := {f | ∃ b C, IsUniformlyBoundedFunctional b C f}
  add_mem' := fun ⟨b, C, h⟩ ⟨b', C', h'⟩ => ⟨b + b', C + C', add_nonneg h.1 h'.1, fun V l t b₀ Ω d φ a A n => (norm_add_le_of_le
    (h.2 V l t b₀ Ω d φ a A (wordNormBound_mono n (by omega) le_rfl)) (h'.2 V l t b₀ Ω d φ a A (wordNormBound_mono n (by omega) le_rfl))).trans_eq (by ring)⟩
  zero_mem' := ⟨0, 0, le_rfl, by simp⟩
  smul_mem' c _ := fun ⟨b, _, h⟩ => ⟨b, _, h.le (norm_nonneg c) fun _ _ _ _ _ _ _ _ => (norm_mul _ _).le⟩
theorem mem_uniformlyBoundedFunctionals_of_eq {f g} (h : g ∈ Gd k m) (h' : ∀ V l t b₀ Ω, LastRowDerivativeData (m := m) V l t b₀ Ω → ∀ φ, f t φ = g t φ) : f ∈ Gd k m :=
  have ⟨b, _, h⟩ := h
  ⟨b, _, h.le zero_le_one fun V l t b₀ Ω d φ _ => by rw [h' V l t b₀ Ω d, one_mul]⟩
theorem derivative_mem_uniformlyBoundedFunctionals {f} (h : f ∈ Gd k m) {a : Fin (m + 1)} (ha : a ≠ Fin.last m) (c : Fin (m + 1)) (x : EE k) : (fun t φ => f t (DD (single a c x) φ)) ∈ Gd k m :=
  have ⟨b, C, h⟩ := h
  ⟨b + 1, C * ‖single a c x‖, mul_nonneg h.1 (norm_nonneg _), fun V l t b₀ Ω d φ e A n => by
    have := wordNormBound_deriv (r := b₀ + b) (s_lie k) φ.2.2 n (single a c x)
    rw [lastDiag_mul_single, if_neg ha, one_mul] at this
    exact (h.2 V l t b₀ Ω d (DD (single a c x) φ) ((s_lie k).mem _ V _ _ d.1 e φ.2.2) _ this).trans_eq (by ring)⟩
variable (k n) in
abbrev SmoothOperatorSubmodule := Submodule ℂ (Module.End ℂ (WW k n))
def BoundedOperatorSubmodule (Λ : AdelicBoundedContinuous k (m + 1) →L[ℂ] ℂ) (σ : k →+* ℂ) : SmoothOperatorSubmodule k (m + 1) where
  carrier := {T | (fun t φ => sS σ t * Λ (T φ)) ∈ Gd k m}
  add_mem' a b := mem_uniformlyBoundedFunctionals_of_eq (add_mem a b) fun _ _ _ _ _ _ _ => by simp [mul_add]
  zero_mem' := mem_uniformlyBoundedFunctionals_of_eq (zero_mem _) fun _ _ _ _ _ _ _ => by simp
  smul_mem' c _ a := mem_uniformlyBoundedFunctionals_of_eq (Submodule.smul_mem _ c a) fun _ _ _ _ _ _ _ => by simp [mul_left_comm]

variable {Λ : AdelicBoundedContinuous k (m + 1) →L[ℂ] ℂ} (l1 : ∀ φ, Λ φ = co 1 0 φ 1)
  (l3 : ∀ u φ, IsInvariantRationalUnipotentFromRow (m + 1) (φ : AdelicBoundedContinuous k (m + 1)) → Uni u → Λ (pE k _ u φ) = psi (infiniteInclusion (sup 0 u)) * Λ φ)
include l1
theorem base : IsUniformlyBoundedFunctional 0 1 fun _ (φ : WW k (m + 1)) => Λ φ := ⟨zero_le_one, fun V l t b₀ Ω d φ e A n => by beta_reduce; rw [l1, one_mul]; exact d.2.2.2.2 φ A e φ.2.2 n⟩
include l3
theorem last_E (σ : k →+* ℂ) (j) : DD (single (Fin.last m) j (uS σ 1)) - I • DD (single (Fin.last m) j (uS σ I)) ∈ BoundedOperatorSubmodule Λ σ := by
  obtain ⟨d, d0, hd⟩ := cap (m := m) σ
  have lr := fun n => @last_row m (Module.End ℂ (WW k n)) _ _
  refine ((BoundedOperatorSubmodule Λ σ).smul_mem_iff (inv_ne_zero d0)).1 (@lr (m + 1) (ElementaryMatrixOperator₂ σ d) (fun a => a.val - m / 2)
    (d⁻¹ * (2 * Real.pi * I * (Algebra.trace ℝ (EE k) (uS σ 1) - I * Algebra.trace ℝ (EE k) (uS σ I)))) (comm_E σ d)
    (mul_ne_zero (inv_ne_zero d0) (mul_ne_zero two_pi_I_ne_zero fun e => tr_ne σ (by simpa using congrArg re e))) (BoundedOperatorSubmodule Λ σ)
    ⟨0, _, (base l1).le zero_le_one fun V l t b₀ Ω a φ _ => ?_⟩ (fun T h a b c => ?_) (fun a b T c => mem_uniformlyBoundedFunctionals_of_eq (zero_mem _) fun _ _ t _ _ _ φ => ?_)
    (fun u => ⟨0, _, (base l1).le (K := (1 + ‖u‖) ^ (m + 1)) (by positivity) fun V l t b₀ Ω a φ e => ?_⟩) j)
  · refine (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [a.2.2.1, norm_inv, norm_real]
    exact inv_le_one_of_one_le₀ ((hs_le 0 _).1.trans (le_abs_self _))
  · rw [ElementaryMatrixOperator₂, mul_smul_comm, mul_sub, mul_smul_comm]
    exact Submodule.smul_mem _ _ (sub_mem (derivative_mem_uniformlyBoundedFunctionals h (Fin.ne_of_lt c) _ _) (Submodule.smul_mem _ _ (derivative_mem_uniformlyBoundedFunctionals h (Fin.ne_of_lt c) _ _)))
  · refine mul_eq_zero_of_right _ ?_
    simp only [ElementaryMatrixOperator₂, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, lam_D l3 c,
      smul_eq_mul]
    split_ifs <;> ring
  · obtain ⟨c1, c2⟩ := hd φ _ (a.2.1 _ e φ.2.2 σ)
    obtain ⟨h1, h2⟩ := hs_le u (l σ)
    show ‖sS σ t * Λ (ArchimedeanModels.rdt (R := Module.End ℂ (WW k (m + 1))) _ φ).1‖ ≤ _
    rw [c2, a.2.2.1, Submodule.coe_smul, map_smul, norm_mul, norm_smul, ← mul_assoc, norm_inv, norm_real, Real.norm_of_nonneg (by linarith)]
    rw [c1] at h2
    exact mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀' (by linarith)).2 h2) (norm_nonneg _)
theorem last_D (σ : k →+* ℂ) (j c) : DD (single (Fin.last m) j (uS σ c)) ∈ BoundedOperatorSubmodule Λ σ := by
  have a := last_E l1 l3 σ j
  have b : _ ∈ BoundedOperatorSubmodule Λ σ := mem_uniformlyBoundedFunctionals_of_eq (last_E l1 l3 (ComplexEmbedding.conjugate σ) j) fun _ l t _ _ d φ => congrArg (· * _) (show sS σ t = sS (ComplexEmbedding.conjugate σ) t by
    rw [(embedding_ring_map_section k σ).2.2.2.2.2.2.2.2.2.1, d.2.2.1, map_inv₀, conj_ofReal])
  rw [uS_conjugate_embedding, uS_conjugate_embedding, map_one, (us σ).lin (conj I)] at b
  rw [(us σ).lin c]
  simp only [single_add, ← smul_single, DD_add_matrix, DD_real_smul] at b ⊢
  generalize (c.re : ℂ) = x, (c.im : ℂ) = y
  convert add_mem (Submodule.smul_mem _ ((x + y * I) / 2) a) (Submodule.smul_mem _ ((x - y * I) / 2) b) using 1
  match_scalars
  · simp; ring
  · simp; ring_nf; simp
theorem all_D (Y : ArchimedeanMatrix₂ k (m + 1)) : (fun t φ => Λ (DD (dl t * Y) φ)) ∈ Gd k m := by
  have z : (fun t φ => Λ (DD (dl t * 0) φ)) ∈ Gd k m := mem_uniformlyBoundedFunctionals_of_eq (zero_mem _) fun _ _ _ _ _ _ φ => by simp [DD, der]
  have ad : ∀ X Y : ArchimedeanMatrix₂ k (m + 1), (fun t φ => Λ (DD (dl t * X) φ)) ∈ Gd k m → (fun t φ => Λ (DD (dl t * Y) φ)) ∈ Gd k m →
      (fun t φ => Λ (DD (dl t * (X + Y)) φ)) ∈ Gd k m := fun X Y a b => mem_uniformlyBoundedFunctionals_of_eq (add_mem a b) fun _ _ _ _ _ _ φ => by simp [mul_add, DD_add_matrix]
  refine Matrix.induction_on' Y z ad fun a b x => ?_
  by_cases h : a = Fin.last m
  · subst h
    refine archAlgebra_induction (P := fun x => (fun t φ => Λ (DD (dl t * single (Fin.last m) b x) φ)) ∈ Gd k m) (by rwa [single_zero])
      (fun x y c d => by rw [single_add]; exact ad _ _ c d) (fun σ c => mem_uniformlyBoundedFunctionals_of_eq (last_D l1 l3 σ b c) fun _ l t _ _ d φ => ?_) x
    show _ = sS σ t * _
    rw [lastDiag_mul_single, if_pos rfl, mul_placeInclusion, d.2.2.1, ← ofReal_inv, (us σ).smul, ← smul_single, DD_real_smul]
    simp
  · simpa only [lastDiag_mul_single, if_neg h, one_mul] using derivative_mem_uniformlyBoundedFunctionals ⟨_, _, base l1⟩ h b x
end Row

open Row DerivativeWords in
theorem s_row (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_row k := fun m => by
  obtain ⟨Λ, -, l1, -, l3⟩ := KirillovConstruction.lam (1 : G k (m + 1)) (map_one _)
  choose b C h using fun i => all_D l1 l3 (KirillovConstruction.bs k m i)
  choose K K0 hK using fun i => (lin ((KirillovConstruction.bs k m).coord i)).2
  refine ⟨∑ i, b i, ∑ i, K i * C i, fun V l t b₀ Ω a1 a2 a3 a4 a5 φ hφ X A s hX n => ?_⟩
  rw [← l1, ← (KirillovConstruction.bs k m).sum_repr X, Finset.mul_sum]
  simp only [mul_smul_comm, der_sum, map_sum, map_smul, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul, norm_real, mul_assoc (K i), mul_assoc (K i)]
  exact mul_le_mul ((hK i X).trans (mul_le_of_le_one_right (K0 i) hX)) ((h i).2 V l t b₀ Ω ⟨a1, a2, a3, a4, a5⟩ ⟨φ, (a1.2 φ hφ).1, s⟩ hφ A
    (wordNormBound_mono n (Nat.add_le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) _) le_rfl)) (norm_nonneg _) (K0 i)

end GeneralLinearForms.Growth

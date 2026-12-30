import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Recurrence.DominantMonoid
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Newforms.IntegralRootGroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.DeterminantExpansion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.TorusLaurentExpansion

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {t : v.adicCompletion k}

def LocalRightTranslation₂ (v : Pl k) (n : ℕ) : GL (Fin n) (v.adicCompletion k) →* Module.End ℂ (G k n → ℂ) where
  toFun x := LinearMap.funLeft ℂ ℂ (· * finitePlaceEmbedding v x)
  map_one' := by ext F g; simp
  map_mul' x y := by ext F g; simp [mul_assoc]

theorem localRightTranslation_apply (x) (F : G k n → ℂ) (g) : LocalRightTranslation₂ v n x F g = F (g * finitePlaceEmbedding v x) := rfl

theorem on_j (C : AdelicGLComponentProperties k n) (x : GL (Fin n) (v.adicCompletion k)) : IsTrivialOffPlaces ({v} : Finset (Pl k)) (finitePlaceEmbedding v x) :=
  ⟨(C.jF v x).1, fun w hw => (C.jF v x).2.2 w (by simpa using hw)⟩

theorem sp_eq (C : AdelicGLComponentProperties k n) (φ : G k n → ℂ) : Sp (LocalRightTranslation₂ v n) φ = spn {v} φ := by
  unfold Sp spn
  congr 1; ext ψ
  refine ⟨by rintro ⟨x, rfl⟩; exact ⟨_, on_j C x, rfl⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  have : finitePlaceEmbedding v (gv v y) = y := C.ext _ _ (by rw [(C.jF v _).1, hy.1]) fun w => by
    by_cases hw : w = v
    · subst hw; exact (C.jF w _).2.1
    · rw [(C.jF v _).2.2 w hw, hy.2 w (by simpa using hw)]
  exact ⟨gv v y, funext fun g => (localRightTranslation_apply _ _ _).trans (by rw [this])⟩

theorem mem_fixed_iff_level (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (φ : G k n → ℂ) : φ ∈ FixedVectorSubmodule (KlS B C v t) (LocalRightTranslation₂ v n) ↔ HasLevelAlong v (finitePlaceEmbedding v) t φ :=
  ⟨fun h κ hκ g => congrFun (h κ hκ) g, fun h κ hκ => funext (h κ hκ)⟩

variable [AdeleTopologyProperties k]
theorem wh_lw_of_isCuspForm (C : AdelicGLComponentProperties k n) (hm : St_mat) (hco : EisensteinSums.MirabolicCoefficientProperties) (c : k) {φ : G k n → ℂ} (hφ : IsCuspForm φ) {y : G k n} (hy : gv v y = 1) : GammaMultiplicativity.IsLocalWhittakerType v c (AdaptedFunctions.lw v c φ y) := fun u g hu => by
  have hcomm : y * finitePlaceEmbedding v u = finitePlaceEmbedding v u * y := C.ext _ _ (by rw [map_mul, map_mul, (C.jF v u).1, mul_one, one_mul]) fun w => by
    rw [map_mul, map_mul]
    by_cases hw : w = v
    · subst hw; rw [hy, mul_one, one_mul]
    · rw [(C.jF v u).2.2 w hw, mul_one, one_mul]
  unfold AdaptedFunctions.lw
  rw [map_mul, ← mul_assoc, hcomm, mul_assoc, (hco k n c φ n hφ.cont (fun γ g _ => hφ.inv γ g) 0 (Nat.zero_le _)).2.2.1 _ _
    (((hm (Ad k) n).z0 _).2.2.1.mp (LocalEmbeddingUnipotent.unipotent_localEmbedding v u hu)), LocalEmbeddingUnipotent.superdiagonal_localEmbedding]

theorem localWhittaker_mul_eq_rightTranslation (h1 : MirabolicExpansion.St_co1) (c : k) (φ : G k n → ℂ) (y) (x κ) : AdaptedFunctions.lw v c φ y (x * κ) = AdaptedFunctions.lw v c (LocalRightTranslation₂ v n κ φ) y x := by
  unfold AdaptedFunctions.lw
  rw [map_mul, ← mul_assoc]; exact ((h1 k n c).rt 0 φ _ _).symm

theorem localWhittaker_mul_congruenceSubgroup (h1 : MirabolicExpansion.St_co1) (c : k) {φ : G k n → ℂ} (h : HasLevelAlong v (finitePlaceEmbedding v) t φ) (y) : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ x, AdaptedFunctions.lw v c φ y (x * κ) = AdaptedFunctions.lw v c φ y x := fun κ hκ x => by
  rw [localWhittaker_mul_eq_rightTranslation h1, show LocalRightTranslation₂ v n κ φ = φ from funext (h κ hκ)]

omit [AdeleTopologyProperties k] in
theorem chi_one (hb : St_bas) (hp : St_psi) {c : k} (hc : c = 1 ∨ c = -1) (x : v.adicCompletion k) (hx : ‖x‖ ≤ 1) : psi (algebraMap k (Ad k) c * ev v x) = 1 := by
  rcases hc with rfl | rfl
  · rw [map_one, one_mul]; exact DeepTwistGaussSums.psi_ev hb hp v x hx
  · have : -ev v x = ev v (-x) := neg_eq_of_add_eq_zero_right (by rw [← LocalEmbeddingUnipotent.localToAdele_add, add_neg_cancel, LocalEmbeddingUnipotent.ev0])
    rw [map_neg, map_one, neg_one_mul, this]; exact DeepTwistGaussSums.psi_ev hb hp v _ (by rwa [norm_neg])

omit [AdeleTopologyProperties k] in
theorem mu {K : Subgroup (GL (Fin n) (v.adicCompletion k))} (C : AdelicGLComponentProperties k n) (P : Pts K) (s : Finset ℕ) (a : ℕ → ℂ) (g : ℕ → GL (Fin n) (v.adicCompletion k)) :
    ∃ μ : G k n →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces {v} y) ∧ ∀ F : G k n → ℂ, act μ F = ∑ j ∈ s, a j • P.mean (g j) fun x => LocalRightTranslation₂ v n x F := by
  refine ⟨∑ j ∈ s, a j • P.mean (g j) fun x => Finsupp.single (finitePlaceEmbedding v x) 1, fun y hy => ?_, fun F => funext fun h => ?_⟩
  · by_contra hn
    refine Finsupp.mem_support_iff.1 hy ?_
    have : ∀ x, (Finsupp.single (finitePlaceEmbedding v x) (1 : ℂ) : G k n →₀ ℂ) y = 0 := fun x => Finsupp.single_eq_of_ne (by rintro rfl; exact hn (on_j C x))
    simp [Pts.mean, Finsupp.finsetSum_apply, this, -map_mul]
  · have : ∀ μ : G k n →₀ ℂ, act μ F h = Finsupp.linearCombination ℂ (fun y => F (h * y)) μ := fun μ => rfl
    rw [this]
    simp [Pts.mean, localRightTranslation_apply, Finset.sum_apply, -map_mul]

end GeneralLinearForms.Proofs₂.FiniteTemperedness_rec

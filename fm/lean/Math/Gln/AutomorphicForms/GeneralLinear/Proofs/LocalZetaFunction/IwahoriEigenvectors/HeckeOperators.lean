import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.IwahoriEigenvectors.CommutingFactors
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.IwahoriEigenvectors.IwahoriIdempotent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def UoL (v : Pl k) (n : ℕ) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) : Module.End ℂ (G k n → ℂ) :=
  ∑ᶠ b : Blk n i → 𝓞 k ⧸ v.asIdeal, tr (finitePlaceEmbedding v (uni (lf v b) * blockScalarDiagonal i ϖ))

theorem fin_b (v : Pl k) (n i : ℕ) : Finite (Blk n i → 𝓞 k ⧸ v.asIdeal) := by
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  infer_instance

theorem iwahoriHeckeLinear_apply (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (F : G k n → ℂ) : UoL v n ϖ i F = IwahoriHeckeOperator₆ v ϖ i F := by
  have := fin_b v n i
  have := Fintype.ofFinite (Blk n i → 𝓞 k ⧸ v.asIdeal)
  funext g
  simp only [UoL, IwahoriHeckeOperator₆, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply, tr_apply]

theorem isRightTranslateSum_iwahoriHeckeLinear (C : AdelicGLComponentProperties k n) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) : IsRightTranslateSum (OnG v n).toSubmonoid (UoL v n ϖ i) := by
  have := fin_b v n i
  have := Fintype.ofFinite (Blk n i → 𝓞 k ⧸ v.asIdeal)
  rw [UoL, finsum_eq_sum_of_fintype]
  refine isRightTranslateSum_sum _ _ fun b _ => ?_
  have := isRightTranslateSum_smul_translate (Q := (OnG v n).toSubmonoid) (on_j C v (uni (lf v b) * blockScalarDiagonal i ϖ)) 1
  rwa [one_smul] at this

theorem exists_isRightTranslateSum_eq_act {H : Type} [Group H] {Q : Submonoid H} (ε : H →₀ ℂ) (h : ∀ y ∈ ε.support, y ∈ Q) : ∃ E : Module.End ℂ (H → ℂ), IsRightTranslateSum Q E ∧ ∀ F, E F = act ε F := by
  refine ⟨∑ y ∈ ε.support, ε y • tr y, isRightTranslateSum_sum _ _ fun y hy => isRightTranslateSum_smul_translate (h y hy) _, fun F => ?_⟩
  funext g
  simp [act, Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply, tr_apply]

theorem translate_mem_translateSpan_singleton (v : Pl k) (φ : G k n → ℂ) {y : G k n} (hy : y ∈ OnG v n) {F : G k n → ℂ} (hF : F ∈ spn {v} φ) : tr y F ∈ spn {v} φ := by
  have : (spn {v} φ).map (tr y) ≤ spn {v} φ := by
    rw [spn, Submodule.map_span_le]
    rintro _ ⟨z, hz, rfl⟩
    refine Submodule.subset_span ⟨y * z, (OnG v n).mul_mem hy hz, ?_⟩
    funext g; simp [tr_apply, mul_assoc]
  exact this ⟨F, hF, rfl⟩

theorem apply_mem_spn_of_Rp (v : Pl k) (φ : G k n → ℂ) {A : Module.End ℂ (G k n → ℂ)} (hA : IsRightTranslateSum (OnG v n).toSubmonoid A) {F : G k n → ℂ} (hF : F ∈ spn {v} φ) : A F ∈ spn {v} φ := by
  obtain ⟨μ, h1, rfl⟩ := (Rp_iff_exists_sum_smul_tr A).1 hA
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (translate_mem_translateSpan_singleton v φ (h1 y hy) hF)

def IwahoriFixedSubspace (v : Pl k) (n : ℕ) : Submodule ℂ (G k n → ℂ) where
  carrier := {F | IsIwahoriFixed v F}
  add_mem' := fun {a b} ha hb x hx hx' y => by simp only [Pi.add_apply, ha x hx hx' y, hb x hx hx' y]
  zero_mem' := fun _ _ _ _ => rfl
  smul_mem' := fun c a ha x hx hx' y => by simp only [Pi.smul_apply, ha x hx hx' y]

theorem level_of_iwahori_fixed (hlevj : LevelIffLocalLevel) (Bs : AdeleComponentProperties k) {v : Pl k} {M : (Ad k)ˣ} (hM : ‖pv v M.val‖ < 1) {F : G k n → ℂ} (hF : IsIwahoriFixed v F) : Lev {v} M F := by
  rw [hlevj]
  intro κ hκ g
  exact hF κ (congruenceSubgroup_subset_iwahoriSet Bs hM hκ).1 (congruenceSubgroup_subset_iwahoriSet Bs hM hκ).2 g

theorem prod_mem {W : Type} [AddCommGroup W] [Module ℂ W] {n : ℕ} (T : Fin n → Module.End ℂ W) (V : Submodule ℂ W) (h : ∀ i, ∀ x ∈ V, T i x ∈ V) (r : Fin n → ℂ[X])
    (L : List (Fin n)) {x : W} (hx : x ∈ V) : (L.map fun i => aeval (T i) (r i)).prod x ∈ V := by
  have := prod_res (fun i => aeval (T i) (r i)) V (fun i => aeval ((T i).restrict (h i)) (r i)) (fun i y => aeval_res _ _ _ _ y) L ⟨x, hx⟩
  rw [this]; exact Subtype.mem _

end GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector

import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Eigenfunctionals.IwahoriConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenfunctionalExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def LocalRightTranslation₃ (v : Pl k) (h : GL (Fin n) (v.adicCompletion k)) : (G k n → ℂ) →ₗ[ℂ] (G k n → ℂ) := LinearMap.funLeft ℂ ℂ fun g => g * finitePlaceEmbedding v h

theorem RL_apply_eq_mul_jFin (h : GL (Fin n) (v.adicCompletion k)) (x : G k n → ℂ) (g : G k n) : LocalRightTranslation₃ v h x g = x (g * finitePlaceEmbedding v h) := rfl

theorem on_mul (C : AdelicGLComponentProperties k n) (h : GL (Fin n) (v.adicCompletion k)) {y : G k n} (hy : IsTrivialOffPlaces {v} y) : IsTrivialOffPlaces {v} (finitePlaceEmbedding v h * y) := by
  obtain ⟨j1, _, j3⟩ := C.jF v h
  refine ⟨by rw [map_mul, j1, hy.1, one_mul], fun w hw => ?_⟩
  have hw' : w ≠ v := by simpa using hw
  rw [map_mul, j3 w hw', hy.2 w hw, one_mul]

theorem stab (C : AdelicGLComponentProperties k n) (ψ₀ : G k n → ℂ) (h : GL (Fin n) (v.adicCompletion k)) : ∀ x ∈ spn {v} ψ₀, LocalRightTranslation₃ v h x ∈ spn {v} ψ₀ := by
  have : (spn {v} ψ₀).map (LocalRightTranslation₃ v h) ≤ spn {v} ψ₀ := by
    refine (Submodule.map_span_le _ _ _).2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.subset_span ⟨finitePlaceEmbedding v h * y, on_mul C h hy, by funext g; rw [RL_apply_eq_mul_jFin, mul_assoc]⟩
  exact fun x hx => this (Submodule.mem_map_of_mem hx)

def rho (C : AdelicGLComponentProperties k n) (ψ₀ : G k n → ℂ) : GL (Fin n) (v.adicCompletion k) →* Module.End ℂ (spn {v} ψ₀) where
  toFun h := (LocalRightTranslation₃ v h).restrict (stab C ψ₀ h)
  map_one' := by
    refine LinearMap.ext fun x => Subtype.ext (funext fun g => ?_)
    show x.1 (g * finitePlaceEmbedding v 1) = x.1 g
    rw [map_one, mul_one]
  map_mul' a b := by
    refine LinearMap.ext fun x => Subtype.ext (funext fun g => ?_)
    show x.1 (g * finitePlaceEmbedding v (a * b)) = x.1 (g * finitePlaceEmbedding v a * finitePlaceEmbedding v b)
    rw [map_mul, mul_assoc]

theorem rho_apply (C : AdelicGLComponentProperties k n) (ψ₀ : G k n → ℂ) (h : GL (Fin n) (v.adicCompletion k)) (x : spn {v} ψ₀) (g : G k n) : (rho C ψ₀ h x).1 g = x.1 (g * finitePlaceEmbedding v h) := rfl

theorem level [AdeleTopologyProperties k] (C : AdelicGLComponentProperties k n) {φ : G k n → ℂ} {M : (Ad k)ˣ} (h : Lev Set.univ M φ) : pv v M.val ≠ 0 ∧ HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) φ := by
  refine ⟨(M.map (pv v).toMonoidHom).ne_zero, fun κ hκ g => h _ g ?_⟩
  obtain ⟨j1, j2, j3⟩ := C.jF v κ
  refine ⟨by rw [j1, Units.val_one, sub_self, norm_zero], fun w hw => absurd (Set.mem_univ w) hw, fun w => ?_⟩
  by_cases e : w = v
  · subst e; rw [j2]; exact hκ
  · rw [j3 w e]; exact ⟨(KO w n).one_mem, fun a b => by simp⟩

def Good {ψ₀ : G k n → ℂ} (x : spn {v} ψ₀) : Prop :=
  ∀ l ∈ KO v n, Uni (transposeInverse₃ l) → (∀ a b : Fin n, b < a → ‖l.val a b‖ < 1) → ∀ g, x.1 (g * finitePlaceEmbedding v l) = x.1 g

theorem lowerInvariant_dominant_diagonal (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) {ψ₀ : G k n → ℂ} (t : Fin n → (v.adicCompletion k)ˣ) (ht : ∀ a b : Fin n, b < a → rtH a b t ≤ 1)
    {x : spn {v} ψ₀} (hx : Good x) : Good (rho C ψ₀ (dgH t) x) := by
  intro l l1 l2 l3 g
  obtain ⟨c1, c2, c3, _⟩ := conj_lower_unipotent_contracts C hm t le_rfl ht l1 l2
  have := hx _ c1 c2 (fun a b hab => ((c3 a b hab).trans (by rw [one_mul])).trans_lt (l3 a b hab)) (g * finitePlaceEmbedding v (dg t))
  rw [rho_apply, rho_apply, diagonalHom_apply₂, ← this, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  group

theorem good_ex (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) {ψ₀ : G k n → ℂ} (t : Fin n → (v.adicCompletion k)ˣ) {r : ℝ} (r0 : 0 ≤ r) (hr : r < 1)
    (ht : ∀ a b : Fin n, b < a → rtH a b t ≤ r) (x : spn {v} ψ₀) {t0 : v.adicCompletion k} (h0 : t0 ≠ 0) (hl : HasLevelAlong v (finitePlaceEmbedding v) t0 x.1) : ∃ J : ℕ, Good (rho C ψ₀ (dgH t ^ J) x) := by
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) hr
  refine ⟨J, fun l l1 l2 _ g => ?_⟩
  have ht' : ∀ a b : Fin n, b < a → rtH a b (t ^ J) ≤ r ^ J := fun a b hab => by
    rw [map_pow]; exact pow_le_pow_left₀ (by rw [rootNormHom_apply]; exact norm_nonneg _) (ht a b hab) J
  have := hl _ (diagonal_conj_lowerUnipotent_mem_congruenceSubgroup C hm (t ^ J) (pow_le_one₀ r0 hr.le) ht' l1 l2 hJ.le (pow_nonneg r0 J)) (g * finitePlaceEmbedding v (dg (t ^ J)))
  rw [← map_pow, rho_apply, rho_apply, diagonalHom_apply₂, ← this, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  group

theorem lowerInvariant_of_iwahoriFixed (Bs : AdeleComponentProperties k) {ψ₀ : G k n → ℂ} {x : spn {v} ψ₀} (h : IsIwahoriFixed v x.1) : Good x := fun l l1 _ l3 g =>
  h l l1 (fun a b hab => (lt_one_iff Bs _).1 (l3 a b hab)) g

end GeneralLinearForms.Proofs₂.EigenfunctionalExtension

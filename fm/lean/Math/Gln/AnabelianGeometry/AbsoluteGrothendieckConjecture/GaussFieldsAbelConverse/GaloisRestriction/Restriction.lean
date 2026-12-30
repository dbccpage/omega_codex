import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.FaithfulAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Basic

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PadicGaloisTowers.Gal

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  {S : gaussFieldSetting p CC}

def re_j (A : GaussFieldArithmeticForm S) : PadicAlgCl p →+* CC := A.io.comp (algebraMap (PadicAlgCl p) ℂ_[p])

theorem re_j_apply (A : GaussFieldArithmeticForm S) (a : PadicAlgCl p) : re_j A a = A.io (a : ℂ_[p]) := by
  rw [PadicComplex.coe_eq]; rfl

theorem re_perm (A : GaussFieldArithmeticForm S) {K : Subfield CC} (hK : ∀ z ∈ fixSet A.U, A.io z ∈ K)
    (σ : RingAut CC) (hσ : ∀ a ∈ K, σ a = a) (a : PadicAlgCl p) :
    ∃ b : PadicAlgCl p, σ (re_j A a) = re_j A b := by
  have hint : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  set f := (minpoly ℚ_[p] a).map (algebraMap ℚ_[p] (PadicAlgCl p)) with hfd
  have hf0 : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hfa : f.eval a = 0 := by
    rw [hfd, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have hroots := Polynomial.roots_map_of_injective_of_card_eq_natDegree (re_j A).injective
    (IsAlgClosed.card_roots_eq_natDegree (p := f))
  have hcoef : ∀ n, σ ((f.map (re_j A)).coeff n) = (f.map (re_j A)).coeff n := by
    intro n
    rw [Polynomial.coeff_map, hfd, Polynomial.coeff_map]
    apply hσ
    have e : re_j A (algebraMap ℚ_[p] (PadicAlgCl p) ((minpoly ℚ_[p] a).coeff n)) =
        A.io (algebraMap ℚ_[p] ℂ_[p] ((minpoly ℚ_[p] a).coeff n)) := by
      rw [re_j_apply, PadicComplex.coe_eq, ← IsScalarTower.algebraMap_apply]
    rw [e]
    exact hK _ (mem_fixSet_of_mem_completedMaxUnramified A (algebraMap_mem_completedMaxUnramified _))
  have hm : (f.map (re_j A)).map (σ : CC →+* CC) = f.map (re_j A) := by
    ext n; rw [Polynomial.coeff_map]; exact hcoef n
  have hPw : (f.map (re_j A)).eval (re_j A a) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hfa, map_zero]
  have hroot : (f.map (re_j A)).eval (σ (re_j A a)) = 0 := by
    have h1 := Polynomial.eval₂_at_apply (p := f.map (re_j A)) (σ : CC →+* CC) (re_j A a)
    rw [← Polynomial.eval_map, hm, hPw, map_zero] at h1
    exact h1
  have hmem : σ (re_j A a) ∈ (f.map (re_j A)).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hf0)]; exact hroot
  rw [← hroots] at hmem
  obtain ⟨b, -, hb⟩ := Multiset.mem_map.1 hmem
  exact ⟨b, hb.symm⟩

theorem isometricAutFixing_io_mem_constants (A : GaussFieldArithmeticForm S) {K : Subfield CC} (hK : ∀ z ∈ fixSet A.U, A.io z ∈ K)
    (s : isometricAutFixing K) (z : ℂ_[p]) : s.1 (A.io z) ∈ S.C' := by
  have hcl : s.1 (A.io z) ∈ closure (S.C' : Set CC) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt z hε
    obtain ⟨b, hb⟩ := re_perm A hK s.1 (fun c hc => isometricAutFixing_fix s hc) a
    refine ⟨re_j A b, (A.memIffMemRangeEmbedding _).2 ⟨(b : ℂ_[p]), (re_j_apply A b).symm⟩, ?_⟩
    rw [← hb, dist_eq_norm, ← map_sub, isometricAutFixing_norm, re_j_apply, ← map_sub, A.io_norm,
      ← dist_eq_norm]
    exact ha
  rwa [S.C'_closed.closure_eq] at hcl

def re_pull (A : GaussFieldArithmeticForm S) {K : Subfield CC} (hK : ∀ z ∈ fixSet A.U, A.io z ∈ K)
    (s : isometricAutFixing K) (z : ℂ_[p]) : ℂ_[p] :=
  Classical.choose ((A.memIffMemRangeEmbedding _).1 (isometricAutFixing_io_mem_constants A hK s z))

theorem re_pull_spec (A : GaussFieldArithmeticForm S) {K : Subfield CC} (hK : ∀ z ∈ fixSet A.U, A.io z ∈ K)
    (s : isometricAutFixing K) (z : ℂ_[p]) : A.io (re_pull A hK s z) = s.1 (A.io z) :=
  Classical.choose_spec ((A.memIffMemRangeEmbedding _).1 (isometricAutFixing_io_mem_constants A hK s z))

def re_tau (A : GaussFieldArithmeticForm S) {K : Subfield CC} (hK : ∀ z ∈ fixSet A.U, A.io z ∈ K)
    (s : isometricAutFixing K) : ℂ_[p] ≃+* ℂ_[p] where
  toFun := re_pull A hK s
  invFun := re_pull A hK s⁻¹
  left_inv z := A.io.injective (by
    rw [re_pull_spec, re_pull_spec, ← isometricAutFixing_mul_apply, inv_mul_cancel]; rfl)
  right_inv z := A.io.injective (by
    rw [re_pull_spec, re_pull_spec, ← isometricAutFixing_mul_apply, mul_inv_cancel]; rfl)
  map_mul' x y := A.io.injective (by simp only [re_pull_spec, map_mul])
  map_add' x y := A.io.injective (by simp only [re_pull_spec, map_add])

theorem re_tau_spec (A : GaussFieldArithmeticForm S) {K : Subfield CC} (hK : ∀ z ∈ fixSet A.U, A.io z ∈ K)
    (s : isometricAutFixing K) (z : ℂ_[p]) : A.io (re_tau A hK s z) = s.1 (A.io z) :=
  re_pull_spec A hK s z

theorem re_restr (A : GaussFieldArithmeticForm S) {K : Subfield CC} (hK : ∀ z ∈ fixSet A.U, A.io z ∈ K)
    (s : isometricAutFixing K) : ∃ u : A.U, ∀ z : ℂ_[p], s.1 (A.io z) = A.io ((u : padicInertiaSubgroup p) • z) := by
  let τ := re_tau A hK s
  have hτn : ∀ z, ‖τ z‖ = ‖z‖ := fun z => by
    rw [← A.io_norm, re_tau_spec, isometricAutFixing_norm, A.io_norm]
  have hfixU : ∀ z ∈ fixSet A.U, τ z = z := fun z hz =>
    A.io.injective (by rw [re_tau_spec, isometricAutFixing_fix s (hK z hz)])
  obtain ⟨h, hh⟩ := re_act τ hτn (fun z hz => hfixU z (mem_fixSet_of_mem_completedMaxUnramified A hz))
  have hU : h ∈ A.U := re_galois A.U A.U_open h (fun z hz => by rw [hh]; exact hfixU z hz)
  refine ⟨⟨h, hU⟩, fun z => ?_⟩
  change _ = A.io (h • z)
  rw [hh, re_tau_spec]

theorem re_restr_unique (A : GaussFieldArithmeticForm S) (σ : RingAut CC) (u u' : A.U)
    (h1 : ∀ z : ℂ_[p], σ (A.io z) = A.io ((u : padicInertiaSubgroup p) • z))
    (h2 : ∀ z : ℂ_[p], σ (A.io z) = A.io ((u' : padicInertiaSubgroup p) • z)) : u = u' :=
  Subtype.ext (padicInertia_eq_of_smul_eq _ _ (fun z => A.io.injective ((h1 z).symm.trans (h2 z))))

end AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

end

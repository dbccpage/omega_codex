import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.DoubleCoset

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {v : Pl k}

theorem perm (hb : St_bas) (hc : St_cmp) (M : (Ad k)ˣ) (j : ℕ) (R : Finset (GL (Fin (m + 1)) (v.adicCompletion k)))
    (h1 : ∀ x ∈ IntegralLastRowDeterminantSet v M j, ∃! x₀, x₀ ∈ R ∧ K1 v M (x₀⁻¹ * x)) (h2 : ∀ x₀ ∈ R, x₀ ∈ IntegralLastRowDeterminantSet v M j)
    (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (hf : ∀ x κ, K1 v M κ → f (x * κ) = f x) {κ} (hκ : K1 v M κ) :
    ∑ x₀ ∈ R, f (κ * x₀) = ∑ x₀ ∈ R, f x₀ := by
  have ex : ∀ x₀ : GL (Fin (m + 1)) (v.adicCompletion k), ∃ x₁, x₀ ∈ R → x₁ ∈ R ∧ K1 v M (x₁⁻¹ * (κ * x₀)) := fun x₀ => by
    by_cases h : x₀ ∈ R
    · obtain ⟨x₁, h', _⟩ := h1 _ (mirahoric_mul_mem_doubleCoset hb hc M j hκ (h2 x₀ h))
      exact ⟨x₁, fun _ => h'⟩
    · exact ⟨1, fun e => absurd e h⟩
  choose σ hσ using ex
  have inj : Set.InjOn σ R := by
    intro x hx y hy e
    have hx' := (hσ x hx).2
    have hy' := (hσ y hy).2
    rw [e] at hx'
    have h3 : K1 v M (x⁻¹ * y) := by
      have := k1_mul hb hc M (k1_inv hb hc M hx') hy'
      have e2 : (((σ y)⁻¹ * (κ * x))⁻¹ * ((σ y)⁻¹ * (κ * y))) = x⁻¹ * y := by group
      rwa [e2] at this
    exact (h1 y (h2 y hy)).unique ⟨hx, h3⟩ ⟨hy, by rw [inv_mul_cancel]; exact k1_one M⟩
  have im : R.image σ = R :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun x hx => (hσ x hx).1) (by rw [Finset.card_image_of_injOn inj])
  calc ∑ x₀ ∈ R, f (κ * x₀) = ∑ x₀ ∈ R, f (σ x₀) := Finset.sum_congr rfl fun x hx => by
        rw [← hf (σ x) _ (hσ x hx).2, mul_inv_cancel_left]
    _ = ∑ x₀ ∈ R.image σ, f x₀ := (Finset.sum_image inj).symm
    _ = _ := by rw [im]

theorem k1_up (hm : St_mat) (M : (Ad k)ˣ) {κ : GL (Fin m) (v.adicCompletion k)} (hκ : κ ∈ KO v m) : K1 v M (up m.le_succ κ) := by
  refine ⟨?_, fun b => ?_⟩
  · obtain ⟨κ', rfl⟩ := hκ
    exact ⟨up m.le_succ κ', ((hm _ (m + 1)).map _ _).2.1 m m.le_succ κ'⟩
  · rw [Matrix.sub_apply, ((hm _ (m + 1)).up m m.le_succ κ).2.2.2.2, dif_neg (by simp), Matrix.one_apply, sub_self, norm_zero]
    exact norm_nonneg _

theorem k1_col (hb : St_bas) (hm : St_mat) (M : (Ad k)ˣ) {b : Fin m → v.adicCompletion k} (h : ∀ i, ‖b i‖ ≤ 1) :
    K1 v M (RankinSelbergDefinitions.col m b : GL (Fin (m + 1)) (v.adicCompletion k)) := by
  refine ⟨?_, fun a => ?_⟩
  · refine ⟨RankinSelbergDefinitions.col m fun i => ⟨b i, (((hb k).nrm v _).1).1 (h i)⟩, ?_⟩
    rw [((hm _ (m + 1)).map _ _).1]; rfl
  · rw [Matrix.sub_apply, uni_col hm m b _ a (Fin.le_last a), Matrix.one_apply, sub_self, norm_zero]
    exact norm_nonneg _

theorem x00 (hm : St_mat) {R : Type} [CommRing R] (b : Fin (m + 1) → R) {x : GL (Fin (m + 1)) R} (hx : Uni x) (t : Fin (m + 1) → Rˣ) :
    ((RankinSelbergDefinitions.col (m + 1) b : GL (Fin (m + 1 + 1)) R) * up (m + 1).le_succ (x * dg t)).val 0 0 = t 0 := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [uni_col hm _ b 0 0 le_rfl, if_pos rfl, one_mul, ((hm _ (m + 1 + 1)).up (m + 1) (m + 1).le_succ _).2.2.2.2, dif_pos (by simp)]
    have e' : (dg t).val = diagonal fun i => (t i).val := rfl
    rw [Units.val_mul, e', Matrix.mul_diagonal]
    have := hx 0 0 le_rfl
    rw [if_pos rfl] at this
    show x.val 0 0 * _ = _
    rw [this, one_mul]; rfl
  · intro c _ hc
    rw [((hm _ (m + 1 + 1)).up (m + 1) (m + 1).le_succ _).2.2.2.2]
    split_ifs with h1
    · have e' : (dg t).val = diagonal fun i => (t i).val := rfl
      have h0 : x.val ⟨c.val, h1.1⟩ ⟨(0 : Fin (m + 1 + 1)).val, h1.2⟩ = 0 := by
        refine (hx ⟨c.val, h1.1⟩ ⟨(0 : Fin (m + 1 + 1)).val, h1.2⟩ (by rw [Fin.le_def]; simp)).trans (if_neg ?_)
        intro e; exact hc (Fin.ext (by simpa using congrArg Fin.val e))
      rw [Units.val_mul, e', Matrix.mul_diagonal, h0, zero_mul, mul_zero]
    · rw [mul_zero]
  · simp

theorem centreMirabolic_column_mul_blockEmbed (hm : St_mat) {R : Type} [CommRing R] (b : Fin m → R) (x : GL (Fin m) R) :
    HasLastRowZeroOffDiagonal ((RankinSelbergDefinitions.col m b : GL (Fin (m + 1)) R) * up m.le_succ x) := centreMirabolic_unipotent_mul (uni_col hm _ _) (centreMirabolic_blockEmbed_succ hm _)

theorem norm_uniformiser_zpow_eq_iff (hb : St_bas) (hq : NumberFieldPlaces.St_q1) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (d : ℤ) (j : ℕ) :
    ‖((ϖ ^ d : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ = (q v ^ j)⁻¹ ↔ d = j := by
  rw [norm_pi hb hq hϖ, ← zpow_natCast, ← _root_.zpow_neg]
  have := (hq k).1 v
  rw [zpow_right_inj₀ (by linarith) (by linarith)]
  omega

end GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

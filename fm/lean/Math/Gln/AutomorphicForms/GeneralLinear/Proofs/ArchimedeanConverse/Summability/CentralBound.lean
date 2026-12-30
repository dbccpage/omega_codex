import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Summability.UniformGauge
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.Families
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.DoubleCosets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstSeriesSummability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.UnipotentFamily (uni_map uni_cmp uni_one)
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (scalarMatrix_mul_comm₃)
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

lemma exists_component_eq_one_on_finset (C : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (x : G k n) :
    ∃ x' : G k n, glInfiniteComponent x' = glInfiniteComponent x ∧ (∀ v ∈ S, gv v x' = 1) ∧ ∀ v ∉ S, gv v x' = gv v x := by
  obtain ⟨x', h1, h2⟩ := C.ex (glInfiniteComponent x) (fun v => if v ∈ S then 1 else gv v x)
    ((C.ae x).mono fun v hv => by
      show (if v ∈ S then 1 else gv v x) ∈ KO v n
      split_ifs
      · exact one_mem _
      · exact hv)
  exact ⟨x', h1, fun v hv => by rw [h2, if_pos hv], fun v hv => by rw [h2, if_neg hv]⟩

lemma fam_uni (hb : St_base) {T : Finset (Pl k)} {c : k} {W : G k n → ℂ} (hW : Fam T c W) (y g : G k n) (hy : Uni y) :
    ‖W (y * g)‖ = ‖W g‖ := by
  obtain ⟨y', h1, h2, h3⟩ := exists_component_eq_one_on_finset (hb.cmp k n) T y
  have hu : Uni y' := uni_cmp (hb.bas k) (by rw [h1]; exact uni_map _ hy) fun v => by
    by_cases hv : v ∈ T
    · rw [h2 v hv]; exact uni_one
    · rw [h3 v hv]; exact uni_map _ hy
  have e : W (y * g) = W (y' * g) := hW.1 _ _ (by rw [map_mul, map_mul, h1]) fun v hv => by rw [map_mul, map_mul, h3 v hv]
  rw [e, hW.2 y' g hu h2, norm_mul, (hb.psi k).2.1, one_mul]

lemma exists_eq_scalar_mul_unipotent_mul_blockEmbed_mul {R : Type} [CommRing R] (M : MatApi R (m + 1)) (g o : GL (Fin (m + 1)) R) (a : Rˣ) (hl : RankinSelbergDefinitions.lastRow₄ g = a.val • RankinSelbergDefinitions.lastRow₄ o) :
    ∃ (Z : GL (Fin (m + 1)) R) (h : GL (Fin m) R), IsUnipotentTrivialColumns₂ m Z ∧ g = blockScalarDiagonal (m + 1) a * Z * up m.le_succ h * o := by
  have e1 : (blockScalarDiagonal (m + 1) a)⁻¹ * g * o⁻¹ = g * o⁻¹ * (blockScalarDiagonal (m + 1) a)⁻¹ := by
    have := scalarMatrix_mul_comm₃ a (g * o⁻¹)
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, this, mul_inv_cancel_right]
  have hr : RankinSelbergDefinitions.lastRow₄ ((blockScalarDiagonal (m + 1) a)⁻¹ * g * o⁻¹) = RankinSelbergDefinitions.lastRow₄ (1 : GL (Fin (m + 1)) R) := by
    rw [e1, M.lrow, M.lrow, hl, Matrix.smul_vecMul, ← M.lrow, mul_inv_cancel]
    funext i
    show ((a.val • RankinSelbergDefinitions.lastRow₄ (1 : GL (Fin (m + 1)) R)) ᵥ* (diagonal fun j : Fin (m + 1) => if j.val < m + 1 then ((a⁻¹ : Rˣ) : R) else 1)) i = _
    rw [Matrix.vecMul_diagonal, if_pos i.isLt, Pi.smul_apply, smul_eq_mul, mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  have hq : IsUnipotentFromRow m ((blockScalarDiagonal (m + 1) a)⁻¹ * g * o⁻¹) := by
    have h0 := ((M.z0 ((blockScalarDiagonal (m + 1) a)⁻¹ * g * o⁻¹)).2.2.2.2.2.1 (Nat.succ_pos m)).2 hr
    rwa [Nat.add_sub_cancel] at h0
  obtain ⟨Z, h, hZ, hh⟩ := (M.qz m m.le_succ _).1 hq
  refine ⟨Z, h, hZ, ?_⟩
  rw [mul_assoc (blockScalarDiagonal (m + 1) a) Z, ← hh]
  simp only [mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]

lemma dec (hb : St_base) (g : G k (m + 1)) : ∃ (a : (Ad k)ˣ) (Z : G k (m + 1)) (h : G k m) (o : G k (m + 1)),
    IsUnipotentTrivialColumns₂ m Z ∧ o ∈ (BoundedEntriesSet₂ 1 : Set (G k (m + 1))) ∧ g = blockScalarDiagonal (m + 1) a * Z * uh h * o := by
  obtain ⟨a, o, ho, hl, -⟩ := (hb.om k (m + 1)).piv g
  obtain ⟨Z, h, hZ, hh⟩ := exists_eq_scalar_mul_unipotent_mul_blockEmbed_mul (hb.mat (Ad k) (m + 1)) g o a hl
  exact ⟨a, Z, h, o, hZ, ho, hh⟩

lemma generalLinearGroup_map_partialScalar {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (i : ℕ) (z : Rˣ) :
    GeneralLinearGroup.map f (blockScalarDiagonal i z : GL (Fin n) R) = blockScalarDiagonal i (Units.map f.toMonoidHom z) := by
  apply Units.ext
  ext a b
  show f ((diagonal fun a : Fin n => if a.val < i then z.val else 1) a b) = (diagonal fun a : Fin n => if a.val < i then f z.val else 1) a b
  by_cases hab : a = b
  · subst hab; rw [diagonal_apply_eq, diagonal_apply_eq]; split_ifs <;> simp
  · rw [diagonal_apply_ne _ hab, diagonal_apply_ne _ hab, map_zero]

lemma cen [IsTotallyReal k] (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (sh : G k n → ℂ) (hw : ∀ τ, IsWhittakerModerateUnderCentre 1 (w τ))
    (hs : ∀ z : (Ad k)ˣ, ∃ e : ℂ, ∀ g, sh (blockScalarDiagonal n z * g) = e * sh g) (a : (Ad k)ˣ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖WhittakerProduct₂ w sh (blockScalarDiagonal n a * x)‖ ≤ K * ‖WhittakerProduct₂ w sh x‖ := by
  obtain ⟨e0, he0⟩ := hs a
  have h1 : ∀ τ, ∃ c : ℝ, 0 ≤ c ∧ ∀ x : G k n, ‖w τ (gr τ (blockScalarDiagonal n a * x))‖ ≤ c * ‖w τ (gr τ x)‖ := fun τ => by
    obtain ⟨e, he⟩ := (hw τ).2
    have : ∃ z : ℝˣ, gr τ (blockScalarDiagonal n a : G k n) = blockScalarDiagonal n z := ⟨_, generalLinearGroup_map_partialScalar _ n a⟩
    obtain ⟨z, hz⟩ := this
    exact ⟨(‖z.val‖ + ‖z.val‖⁻¹) ^ e, by positivity, fun x => by rw [map_mul, hz]; exact he z _⟩
  choose c hc0 hc using h1
  refine ⟨(∏ τ, c τ) * ‖e0‖, mul_nonneg (Finset.prod_nonneg fun τ _ => hc0 τ) (norm_nonneg _), fun x => ?_⟩
  unfold ArchimedeanConverse.WhittakerProduct₂
  rw [he0, norm_mul, norm_mul, norm_mul, norm_prod, norm_prod]
  have : ∏ τ, ‖w τ (gr τ (blockScalarDiagonal n a * x))‖ ≤ (∏ τ, c τ) * ∏ τ, ‖w τ (gr τ x)‖ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun τ _ => norm_nonneg _) fun τ _ => hc τ x
  calc _ ≤ ((∏ τ, c τ) * ∏ τ, ‖w τ (gr τ x)‖) * (‖e0‖ * ‖sh x‖) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.FirstSeriesSummability

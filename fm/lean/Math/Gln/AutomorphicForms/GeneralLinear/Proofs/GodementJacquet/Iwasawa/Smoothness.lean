import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Iwasawa.ExistenceUniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SmoothIwasawaDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives GeneralLinearForms.GodementJacquet.DifferentiationUnderIntegral

variable {n : ℕ}

def xr (f : GL (Fin n) ℝ → ℝ) (y : V n) : ℝ := if h : y ∈ U n then f (un y h) else 0

theorem xr_eq_apply_un_of_mem (f : GL (Fin n) ℝ → ℝ) (y : V n) (hy : y ∈ U n) : xr f y = f (un y hy) := dif_pos hy

theorem xr_vl_eq (f : GL (Fin n) ℝ → ℝ) (h : GL (Fin n) ℝ) : xr f (vl h) = f h := by
  rw [xr_eq_apply_un_of_mem f _ (mem_U h), toUnit_entries]

theorem smo_of_contDiffOn_xr {f : GL (Fin n) ℝ → ℝ} (h : ContDiffOn ℝ ∞ (xr f) (U n)) : IsSmoothOnRealGroup fun g => (f g : ℂ) :=
  smooth_of_rep₂ (Φ := fun y => ((xr f y : ℝ) : ℂ))
    ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn h, fun g => by rw [xr_vl_eq]⟩

def uu (κ : GL (Fin n) ℝ → GL (Fin n) ℝ) (i b : Fin n) (y : V n) : ℝ :=
  y i b - ∑ j, (if i < j then (∑ c, y i c * xr (fun g => (κ g).val j c) y) * xr (fun g => (κ g).val j b) y else 0)

variable {τ : GL (Fin n) ℝ → Fin n → ℝˣ} {κ : GL (Fin n) ℝ → GL (Fin n) ℝ}

theorem uu_eq_diagonal_mul_entry (hD : ∀ g, Dec g (τ g) (κ g)) (i b : Fin n) (y : V n) (hy : y ∈ U n) :
    uu κ i b y = (τ (un y hy) i).val * (κ (un y hy)).val i b := by
  rw [← (hD (un y hy)).row i b]
  simp only [uu, xr_eq_apply_un_of_mem _ y hy]
  rfl

theorem sum_sq_eq_torusComponent_sq (hD : ∀ g, Dec g (τ g) (κ g)) (i : Fin n) (y : V n) (hy : y ∈ U n) :
    ∑ b, uu κ i b y ^ 2 = (τ (un y hy) i).val ^ 2 := by
  simp only [uu_eq_diagonal_mul_entry hD i _ y hy, mul_pow]
  rw [← Finset.mul_sum, nrm (hD _).1, mul_one]

theorem sm (hD : ∀ g, Dec g (τ g) (κ g)) : ∀ m : ℕ, ∀ i : Fin n, n - i.val ≤ m →
    ContDiffOn ℝ ∞ (xr fun g => (τ g i).val) (U n) ∧ ∀ b, ContDiffOn ℝ ∞ (xr fun g => (κ g).val i b) (U n) := by
  intro m
  induction m with
  | zero => intro i hi; have := i.2; omega
  | succ m ih =>
    intro i hi
    have hu : ∀ b, ContDiffOn ℝ ∞ (uu κ i b) (U n) := by
      intro b
      refine (contDiff_apply_apply ℝ ℝ i b).contDiffOn.sub (ContDiffOn.sum fun j _ => ?_)
      split_ifs with hij
      · have hj := (ih j (by have : i.val < j.val := hij; omega)).2
        exact (ContDiffOn.sum fun c _ => (contDiff_apply_apply ℝ ℝ i c).contDiffOn.mul (hj c)).mul (hj b)
      · exact contDiffOn_const
    have hQ : ContDiffOn ℝ ∞ (fun y => ∑ b, uu κ i b y ^ 2) (U n) := ContDiffOn.sum fun b _ => (hu b).pow 2
    have hT : ContDiffOn ℝ ∞ (fun y => Real.sqrt (∑ b, uu κ i b y ^ 2)) (U n) :=
      hQ.sqrt fun y hy => by rw [sum_sq_eq_torusComponent_sq hD i y hy]; exact pow_ne_zero 2 (τ _ i).ne_zero
    have hTe : ∀ y (hy : y ∈ U n), Real.sqrt (∑ b, uu κ i b y ^ 2) = (τ (un y hy) i).val := fun y hy => by
      rw [sum_sq_eq_torusComponent_sq hD i y hy, Real.sqrt_sq ((hD _).2.1 i).le]
    refine ⟨hT.congr fun y hy => by rw [xr_eq_apply_un_of_mem _ y hy, hTe y hy], fun b => ?_⟩
    refine ((hu b).div hT fun y hy => by rw [hTe y hy]; exact (τ _ i).ne_zero).congr fun y hy => ?_
    rw [xr_eq_apply_un_of_mem _ y hy]
    show _ = uu κ i b y / Real.sqrt (∑ b, uu κ i b y ^ 2)
    rw [hTe y hy, uu_eq_diagonal_mul_entry hD i b y hy, mul_div_cancel_left₀ _ (τ _ i).ne_zero]

theorem main : ReductionTheory.St_mat → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → RealIwasawaDecompositionSmooth := by
  intro _ hw n
  choose τ κ hD using fun g : GL (Fin n) ℝ => ex hw g
  refine ⟨τ, κ, fun g => hD g, fun y t o hy ho ht => uniq (hD (y * dg t * o)) ⟨ho, ht, y, hy, rfl⟩, fun i => ?_,
    fun a b => smo_of_contDiffOn_xr ((sm hD n a (Nat.sub_le _ _)).2 b)⟩
  refine smo_of_contDiffOn_xr (f := fun g => Real.log (τ g i).val) ?_
  have h1 := (sm hD n i (Nat.sub_le _ _)).1
  refine (h1.log fun y hy => by rw [xr_eq_apply_un_of_mem _ y hy]; exact (τ _ i).ne_zero).congr fun y hy => ?_
  rw [xr_eq_apply_un_of_mem _ y hy, xr_eq_apply_un_of_mem _ y hy]

end GeneralLinearForms.GodementJacquet.SmoothIwasawaDecomposition

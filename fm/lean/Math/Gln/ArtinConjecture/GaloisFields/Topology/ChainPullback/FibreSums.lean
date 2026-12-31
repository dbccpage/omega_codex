import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.TypeChangePullback
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FundamentalDomains.SlabUnfolding
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeAction
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4pull
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

abbrev mix (X Y : Setup K N) : Setup K N :=
  { X with U := Y.U, opn := Y.opn, cptU := Y.cptU, neat := Y.neat }

section quo
variable (X Y : Setup K N)

def pr (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U := ((x.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)

abbrev LevelCosetIndex : Type := ↥X.U ⧸ (Y.U).subgroupOf X.U

def ev (p : (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) × LevelCosetIndex X Y) : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U :=
  ((p.1.out * ((p.2.out : X.U) : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U)

theorem finite_levelCosetIndex : Finite (LevelCosetIndex X Y) := by
  haveI : CompactSpace X.U := isCompact_iff_compactSpace.1 X.cptU
  exact Subgroup.quotient_finite_of_isOpen _ (Y.opn.preimage continuous_subtype_val)

noncomputable instance fintypeLevelCosetIndex : Fintype (LevelCosetIndex X Y) := @Fintype.ofFinite _ (finite_levelCosetIndex X Y)

def fib (A : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) := Finset.univ.image fun i => ev X Y (A, i)

variable {X Y} (hVU : Y.U ≤ X.U)
include hVU

theorem levelProjection_mk (b : FiniteAdelicGeneralLinear₂ K N) : pr X Y (b : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) = (b : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul Y.U b
  unfold pr
  rw [hv, QuotientGroup.eq, _root_.mul_inv_rev, inv_mul_cancel_right]
  exact inv_mem (hVU v.2)

theorem levelProjection_smul (g : FiniteAdelicGeneralLinear₂ K N) (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) : pr X Y (g • x) = g • pr X Y x := by
  induction x using QuotientGroup.induction_on with
  | H b => rw [MulAction.Quotient.smul_mk, levelProjection_mk hVU, levelProjection_mk hVU, MulAction.Quotient.smul_mk]

theorem pr_ev_eq_fst (A : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (i : LevelCosetIndex X Y) : pr X Y (ev X Y (A, i)) = A := by
  show pr X Y ((A.out * ((i.out : X.U) : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) = A
  rw [levelProjection_mk hVU]
  refine Eq.trans ?_ (QuotientGroup.out_eq' A)
  rw [QuotientGroup.eq, _root_.mul_inv_rev, inv_mul_cancel_right]
  exact inv_mem (i.out.2)

theorem levelProjection_eq_iff (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) (A : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : pr X Y x = A ↔ A.out⁻¹ * x.out ∈ X.U := by
  unfold pr
  conv_lhs => rw [← QuotientGroup.out_eq' A]
  rw [QuotientGroup.eq]
  constructor
  · intro h; simpa using inv_mem h
  · intro h; simpa using inv_mem h

theorem ev_inj_i (A : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : Function.Injective fun i => ev X Y (A, i) := by
  intro i i' h
  simp only [ev, QuotientGroup.eq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h
  rw [← QuotientGroup.out_eq' i, ← QuotientGroup.out_eq' i', QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simpa using h

theorem ev_surj (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) : ∃ i, ev X Y (pr X Y x, i) = x := by
  have hu : (pr X Y x).out⁻¹ * x.out ∈ X.U := (levelProjection_eq_iff hVU x _).1 rfl
  refine ⟨(QuotientGroup.mk (⟨_, hu⟩ : X.U) : LevelCosetIndex X Y), ?_⟩
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul ((Y.U).subgroupOf X.U) (⟨_, hu⟩ : X.U)
  unfold ev
  rw [hw]
  conv_rhs => rw [← QuotientGroup.out_eq' x]
  rw [QuotientGroup.eq]
  have hw' : ((w : X.U) : FiniteAdelicGeneralLinear₂ K N) ∈ Y.U := Subgroup.mem_subgroupOf.1 w.2
  simpa [mul_assoc] using inv_mem hw'

theorem mem_fib (A : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) : x ∈ fib X Y A ↔ pr X Y x = A := by
  unfold fib
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact pr_ev_eq_fst hVU A i
  · rintro rfl; exact ev_surj hVU x

theorem sum_fib {M : Type} [AddCommMonoid M] (A : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (φ : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U → M) :
    ∑ x ∈ fib X Y A, φ x = ∑ i, φ (ev X Y (A, i)) := by
  unfold fib
  rw [Finset.sum_image fun i _ j _ h => ev_inj_i hVU A h]

theorem sum_fib_smul {M : Type} [AddCommMonoid M] (g : FiniteAdelicGeneralLinear₂ K N) (A : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (φ : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U → M) :
    ∑ x ∈ fib X Y (g • A), φ x = ∑ x ∈ fib X Y A, φ (g • x) := by
  refine Finset.sum_bij' (fun x _ => g⁻¹ • x) (fun x _ => g • x) (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => by simp) (fun x _ => by simp) (fun x _ => by simp)
  · rw [mem_fib hVU] at hx ⊢; rw [levelProjection_smul hVU, hx, inv_smul_smul]
  · rw [mem_fib hVU] at hx ⊢; rw [levelProjection_smul hVU, hx]

end quo

variable (X Y : Setup K N)

def lift' {n : ℕ} (σ : Fin n → X.Z) (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) : Fin n → (mix X Y).Z := fun i => ((σ i).1, x)

def pb (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : (Fin (Fintype.card (mix X Y).ι) → (mix X Y).Z) →₀ ℤ :=
  ch.sum fun σ n => ∑ x ∈ fib X Y (X.tag σ), Finsupp.single (lift' X Y σ x) n

end ArtinGaloisProofs.z4pull

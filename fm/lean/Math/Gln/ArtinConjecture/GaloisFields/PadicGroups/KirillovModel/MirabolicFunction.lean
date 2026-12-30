import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SpecialVector
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerAverage.LeftEquivariance
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.LevelSubgroup
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KirillovVectorExistence
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.a5x_one ArtinGaloisProofs.InertMirabolicAverage ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup
variable {x : LocalCorrespondence.LF} {m n : ℕ}

theorem mem_unitUpperTriangular_iff (u : x.G n) : u ∈ (UTs n : Set (x.G n)) ↔ ArtinGalois.EllipticWhittakerLocal.IsUpperUnitriangularLocal u := Iff.rfl

theorem genericCharacter_mul₂ (ψ : AddChar x.K Circle) {u w : x.G n} (hu : u ∈ (UTs n : Set (x.G n)))
    (hw : w ∈ (UTs n : Set (x.G n))) : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ (u * w) = ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u * ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ w :=
  ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.unipotentChar_mul ψ hu hw

theorem genericCharacter_apply_ne_zero (ψ : AddChar x.K Circle) (u : x.G n) : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u ≠ 0 := Circle.coe_ne_zero _

theorem genericCharacter_one (ψ : AddChar x.K Circle) : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ (1 : x.G n) = 1 := ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.unipotentChar_one ψ

theorem unitriangular_mul_mem {u w : x.G n} (hu : u ∈ (UTs n : Set (x.G n))) (hw : w ∈ (UTs n : Set (x.G n))) :
    u * w ∈ (UTs n : Set (x.G n)) := (ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.UnitriangularSubgroup₄ x n).mul_mem (show IsUpperUnitriangularLocal u from hu) hw

theorem unitriangular_inv_mem {u : x.G n} (hu : u ∈ (UTs n : Set (x.G n))) : u⁻¹ ∈ (UTs n : Set (x.G n)) :=
  (ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.UnitriangularSubgroup₄ x n).inv_mem (show IsUpperUnitriangularLocal u from hu)

theorem one_mem_unitriangularSet : (1 : x.G n) ∈ (UTs n : Set (x.G n)) := (ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.UnitriangularSubgroup₄ x n).one_mem

theorem unipotentCharacter_inv (ψ : AddChar x.K Circle) {u : x.G n} (hu : u ∈ (UTs n : Set (x.G n))) :
    ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u⁻¹ = (ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u)⁻¹ := by
  have h := genericCharacter_mul₂ ψ (unitriangular_inv_mem hu) hu
  rw [inv_mul_cancel, genericCharacter_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

section phi
variable (ψ : AddChar x.K Circle) (P0 : Subgroup (x.G n)) (ψ0 : x.G n → ℂ)

def Phi (g : x.G n) : ℂ :=
  if h : ∃ u p : x.G n, u ∈ (UTs n : Set (x.G n)) ∧ p ∈ P0 ∧ g = u * p then
    (ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ h.choose)⁻¹ * (ψ0 h.choose_spec.choose)⁻¹ else 0

variable {ψ P0 ψ0}

theorem wd (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q) (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1)
    (hU : ∀ u ∈ P0, u ∈ (UTs n : Set (x.G n)) → ψ0 u = ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u)
    {u p u' p' : x.G n} (hu : u ∈ (UTs n : Set (x.G n))) (hp : p ∈ P0) (hu' : u' ∈ (UTs n : Set (x.G n)))
    (hp' : p' ∈ P0) (e : u * p = u' * p') :
    (ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u)⁻¹ * (ψ0 p)⁻¹ = (ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u')⁻¹ * (ψ0 p')⁻¹ := by
  have hk : u'⁻¹ * u = p' * p⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_assoc, mul_inv_cancel, mul_one]
  have hkU : u'⁻¹ * u ∈ (UTs n : Set (x.G n)) := unitriangular_mul_mem (unitriangular_inv_mem hu') hu
  have hkP : u'⁻¹ * u ∈ P0 := by rw [hk]; exact P0.mul_mem hp' (P0.inv_mem hp)
  have h1 : u = u' * (u'⁻¹ * u) := by group
  have h2 : p' = (u'⁻¹ * u) * p := by rw [hk]; group
  have e1 : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u = ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u' * ψ0 (u'⁻¹ * u) := by
    rw [hU _ hkP hkU]; conv_lhs => rw [h1]
    exact genericCharacter_mul₂ ψ hu' hkU
  have e2 : ψ0 p' = ψ0 (u'⁻¹ * u) * ψ0 p := by rw [h2]; exact hmul _ hkP _ hp
  rw [e1, e2, mul_inv, mul_inv]; ring

theorem Phi_eq (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q) (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1)
    (hU : ∀ u ∈ P0, u ∈ (UTs n : Set (x.G n)) → ψ0 u = ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u)
    {u p : x.G n} (hu : u ∈ (UTs n : Set (x.G n))) (hp : p ∈ P0) :
    Phi ψ P0 ψ0 (u * p) = (ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u)⁻¹ * (ψ0 p)⁻¹ := by
  have h : ∃ u' p' : x.G n, u' ∈ (UTs n : Set (x.G n)) ∧ p' ∈ P0 ∧ u * p = u' * p' := ⟨u, p, hu, hp, rfl⟩
  unfold Phi
  rw [dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec.choose_spec
  exact (wd hmul hn hU hu hp h1 h2 h3).symm

theorem Phi_zero {g : x.G n} (h : ¬ ∃ u p : x.G n, u ∈ (UTs n : Set (x.G n)) ∧ p ∈ P0 ∧ g = u * p) :
    Phi ψ P0 ψ0 g = 0 := by
  unfold Phi; rw [dif_neg h]

theorem Phi_P0 (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q) (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1)
    (hU : ∀ u ∈ P0, u ∈ (UTs n : Set (x.G n)) → ψ0 u = ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u) {p : x.G n} (hp : p ∈ P0) :
    Phi ψ P0 ψ0 p = (ψ0 p)⁻¹ := by
  have := Phi_eq hmul hn hU one_mem_unitriangularSet hp
  rw [one_mul, genericCharacter_one, inv_one, one_mul] at this
  exact this

theorem Phi_left (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q) (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1)
    (hU : ∀ u ∈ P0, u ∈ (UTs n : Set (x.G n)) → ψ0 u = ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u) {w : x.G n} (hw : w ∈ (UTs n : Set (x.G n)))
    (g : x.G n) : Phi ψ P0 ψ0 (w * g) = (ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ w)⁻¹ * Phi ψ P0 ψ0 g := by
  by_cases h : ∃ u p : x.G n, u ∈ (UTs n : Set (x.G n)) ∧ p ∈ P0 ∧ g = u * p
  · obtain ⟨u, p, hu, hp, rfl⟩ := h
    rw [← mul_assoc, Phi_eq hmul hn hU (unitriangular_mul_mem hw hu) hp, Phi_eq hmul hn hU hu hp, genericCharacter_mul₂ ψ hw hu, mul_inv]
    ring
  · have h' : ¬ ∃ u p : x.G n, u ∈ (UTs n : Set (x.G n)) ∧ p ∈ P0 ∧ w * g = u * p := by
      rintro ⟨u, p, hu, hp, e⟩
      exact h ⟨w⁻¹ * u, p, unitriangular_mul_mem (unitriangular_inv_mem hw) hu, hp, by rw [mul_assoc, ← e]; group⟩
    rw [Phi_zero h, Phi_zero h', mul_zero]

theorem Phi_right (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q) (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1)
    (hU : ∀ u ∈ P0, u ∈ (UTs n : Set (x.G n)) → ψ0 u = ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ u) {k : x.G n} (hk : k ∈ P0)
    (g : x.G n) : Phi ψ P0 ψ0 (g * k) = (ψ0 k)⁻¹ * Phi ψ P0 ψ0 g := by
  by_cases h : ∃ u p : x.G n, u ∈ (UTs n : Set (x.G n)) ∧ p ∈ P0 ∧ g = u * p
  · obtain ⟨u, p, hu, hp, rfl⟩ := h
    rw [mul_assoc, Phi_eq hmul hn hU hu (P0.mul_mem hp hk), Phi_eq hmul hn hU hu hp, hmul _ hp _ hk, mul_inv]
    ring
  · have h' : ¬ ∃ u p : x.G n, u ∈ (UTs n : Set (x.G n)) ∧ p ∈ P0 ∧ g * k = u * p := by
      rintro ⟨u, p, hu, hp, e⟩
      exact h ⟨u, p * k⁻¹, hu, P0.mul_mem hp (P0.inv_mem hk), by rw [← mul_assoc, ← e]; group⟩
    rw [Phi_zero h, Phi_zero h', mul_zero]
end phi

theorem exists_eq_mirabolicBlock_of_mirabolic {g : x.G (m + 1)} (hg : IsMirabolic₂ g) : ∃ (h : x.G m) (c : Fin m → x.K), g = MirabolicElement₂ h c := by
  obtain ⟨A, c, r, d, e⟩ := exists_eq_borderedMatrix g.val
  have hr : r = 0 := funext fun j => by
    have := hg j.castSucc
    rw [e, borderedMatrix_last_castSucc] at this
    rw [this, if_neg (Fin.castSucc_lt_last j).ne]; rfl
  have hd : d = 1 := by
    have := hg (Fin.last m)
    rw [e, borderedMatrix_last_last] at this
    rw [this, if_pos rfl]
  subst hr hd
  have hdet : A.det ≠ 0 := by
    have := GeneralLinearGroup.det_ne_zero g
    rwa [e, det_mirabolicBlock] at this
  refine ⟨GeneralLinearGroup.mkOfDetNeZero A hdet, c, Units.ext ?_⟩
  rw [Mb_val_eq_B4, e]; rfl

theorem eq_of_Mb_eq {h h' : x.G m} {c c' : Fin m → x.K} (e : MirabolicElement₂ h c = MirabolicElement₂ h' c') : h = h' := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  have := congrArg (fun g : x.G (m + 1) => g.val i.castSucc j.castSucc) e
  simpa [Mb_val_eq_B4] using this

theorem mem_UTs_of_Mb_mem_UTs {v : x.G m} {c : Fin m → x.K} (h : MirabolicElement₂ v c ∈ (UTs (m + 1) : Set (x.G (m + 1)))) :
    v ∈ (UTs m : Set (x.G m)) := by
  have h1 : IsUnitriangularElement (MirabolicElement₂ v c) := h
  have h2 := (UT_B4_iff.1 (show IsUpperUnitriangularMatrix₄ (B4 v.val c 0 1) from h1.ut)).1
  exact UU_of_UT_val h2

theorem Mb_mem_UTs {v : x.G m} (h : v ∈ (UTs m : Set (x.G m))) (c : Fin m → x.K) :
    MirabolicElement₂ v c ∈ (UTs (m + 1) : Set (x.G (m + 1))) := UU_Mb_of_UU (show IsUnitriangularElement v from h) c

theorem Mb_zero_mul_Mb_zero (h h' : x.G m) : MirabolicElement₂ h 0 * MirabolicElement₂ h' 0 = MirabolicElement₂ (h * h') 0 := by
  rw [mirabolicElement_mul, Matrix.mulVec_zero, zero_add]

theorem Mb_pow_zero_eq_pow (h : x.G m) (j : ℕ) : MirabolicElement₂ (h ^ j) 0 = (MirabolicElement₂ h 0) ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, mirabolicElement_one]
  | succ j ih => rw [pow_succ, pow_succ, ← ih, Mb_zero_mul_Mb_zero]

theorem unipotentCharacter_mirabolicBlock_zero (ψ : AddChar x.K Circle) (v : x.G m) :
    ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue ψ (MirabolicElement₂ v 0) = (ψ (∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then v.val i j else 0) : ℂ) := by
  have := su_Mb_zero_eq (x := x) v
  unfold su at this
  show (ψ (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i.val + 1 = j.val then (MirabolicElement₂ v 0).val i j else 0) : ℂ) = _
  rw [this]

theorem sq_step {w : ℂ} (hw : ‖w‖ = 1) (h : ‖w - 1‖ < 1) : 3 * ‖w - 1‖ ^ 2 ≤ ‖w ^ 2 - 1‖ ^ 2 := by
  have hp : ‖w + 1‖ ^ 2 + ‖w - 1‖ ^ 2 = 4 := by
    have := parallelogram_law_with_norm ℝ w 1
    rw [hw, norm_one] at this; nlinarith [this]
  have e : w ^ 2 - 1 = (w - 1) * (w + 1) := by ring
  rw [e, norm_mul, mul_pow]
  have h0 : 0 ≤ ‖w - 1‖ ^ 2 := by positivity
  have h1 : ‖w - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w - 1)]
  nlinarith

theorem circ_one {z : ℂ} (hz : ‖z‖ = 1) (h : ∀ j : ℕ, ‖z ^ (2 ^ j) - 1‖ < 1) : z = 1 := by
  have key : ∀ j : ℕ, 3 ^ j * ‖z - 1‖ ^ 2 ≤ ‖z ^ (2 ^ j) - 1‖ ^ 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hw : ‖z ^ (2 ^ j)‖ = 1 := by rw [norm_pow, hz, one_pow]
      have s := sq_step hw (h j)
      rw [← pow_mul, ← pow_succ] at s
      calc 3 ^ (j + 1) * ‖z - 1‖ ^ 2 = 3 * (3 ^ j * ‖z - 1‖ ^ 2) := by ring
        _ ≤ 3 * ‖z ^ 2 ^ j - 1‖ ^ 2 := by linarith
        _ ≤ _ := s
  by_contra hne
  have hpos : 0 < ‖z - 1‖ ^ 2 := by
    have : z - 1 ≠ 0 := sub_ne_zero.2 hne
    positivity
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / ‖z - 1‖ ^ 2) (by norm_num : (1 : ℝ) < 3)
  have h1 : ‖z ^ (2 ^ j) - 1‖ ^ 2 < 1 := by
    have := h j; nlinarith [norm_nonneg (z ^ (2 ^ j) - 1)]
  have h2 := key j
  rw [div_lt_iff₀ hpos] at hj
  linarith
end ArtinGaloisProofs.KirillovVectorExistence

import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilDeligneStructure
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilGroupDegrees

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.IrreducibleNoBreak
open PadicHodge
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

theorem n_zero {n : ℕ} {H : Subgroup (Γ p)} {U : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} (hn : 0 < n) (hWD : IsWeilDeligneRepOf H U r N)
    (hirr : ∀ V : Submodule (Qp p) (Fin n → Qp p), (∀ g ∈ H, (∃ a c, Deg g a c) → ∀ v ∈ V, (r g) *ᵥ v ∈ V) →
      (∀ v ∈ V, N *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) : N = 0 := by
  obtain ⟨hnil, -, -, hcomm, -⟩ := SemistableCompatibility.wd_str n H U r N hWD
  have hp : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rcases hirr (LinearMap.ker (Matrix.toLin' N)) (fun g hg ⟨a, c, hd⟩ v hv => by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
      have e := congrArg (fun M => M *ᵥ v) (hcomm g hg a c hd)
      simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero] at e
      exact (smul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ hp))
    (fun v hv => by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
      rw [hv, Matrix.mulVec_zero]) with h | h
  · exfalso
    obtain ⟨k, hk⟩ := hnil
    have hinj : Function.Injective (Matrix.toLin' N) := LinearMap.ker_eq_bot.1 h
    have hk' : (Matrix.toLin' N) ^ k = 0 := by rw [← Matrix.toLin'_pow, hk, map_zero]
    have hinjk : Function.Injective ((Matrix.toLin' N) ^ k) := by
      rw [Module.End.coe_pow]; exact hinj.iterate k
    have := @hinjk (Pi.single ⟨0, hn⟩ 1) 0 (by rw [hk']; rfl)
    have h1 := congrFun this ⟨0, hn⟩
    simp at h1
  · apply Matrix.toLin'.injective
    rw [map_zero, ← LinearMap.ker_eq_top, h]

theorem frob_central {H H₀ : Subgroup (Γ p)} (hH₀ : IsOpen (H₀ : Set (Γ p))) (hle : H₀ ≤ H)
    {n : ℕ} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    (hmul : ∀ g ∈ H, ∀ h ∈ H, SemistableCompatibility.InWeilGroup g → SemistableCompatibility.InWeilGroup h → r (g * h) = r g * r h)
    (h1 : ∀ g ∈ H₀, Deg g 0 0 → r g = 1) :
    ∃ γ ∈ H₀, ∃ F : ℕ, 0 < F ∧ Deg γ 0 F ∧ ∀ g ∈ H, ∀ a c, Deg g a c → r g * r γ = r γ * r g := by
  have : Finite (Γ p ⧸ H₀) := Subgroup.quotient_finite_of_isOpen H₀ hH₀
  have : H₀.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨γ₁, -, f₁, hf₁, hd₁⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open (p := p) (U := ⊤) isOpen_univ
  obtain ⟨M, hM0, -, hM⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := H₀.normalCore)
    Subgroup.FiniteIndex.index_ne_zero γ₁
  have hdγ : Deg (γ₁ ^ M) 0 (f₁ * M) := by simpa using PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd₁ M
  have hγ₀ : γ₁ ^ M ∈ H₀ := H₀.normalCore_le hM
  refine ⟨γ₁ ^ M, hγ₀, f₁ * M, Nat.mul_pos hf₁ hM0, hdγ, fun g hg a c hd => ?_⟩
  set γ := γ₁ ^ M
  set k := g * γ * g⁻¹ * γ⁻¹ with hkdef
  have hk : k ∈ H₀.normalCore :=
    H₀.normalCore.mul_mem ((Subgroup.normalCore_normal H₀).conj_mem _ hM g) (H₀.normalCore.inv_mem hM)
  have hdk : Deg k 0 0 := by
    have := SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul hd hdγ) (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv hd))
      (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv hdγ)
    have e1 : a + 0 + c + f₁ * M = 0 + (a + c + f₁ * M) := by ring
    have e2 : c + f₁ * M + a + 0 = 0 + (a + c + f₁ * M) := by ring
    rw [e1, e2] at this
    exact PhiModuleTheory.G.DegreeDeterminantNorm.deg_cancel _ this
  have hkH₀ := H₀.normalCore_le hk
  have hγH := hle hγ₀
  have e : g * γ = k * (γ * g) := by simp [hkdef, mul_assoc]
  have w1 : SemistableCompatibility.InWeilGroup g := ⟨a, c, hd⟩
  have wγ : SemistableCompatibility.InWeilGroup γ := ⟨0, _, hdγ⟩
  have wk : SemistableCompatibility.InWeilGroup k := ⟨0, 0, hdk⟩
  have wγg : SemistableCompatibility.InWeilGroup (γ * g) := ⟨0 + a, f₁ * M + c, SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul hdγ hd⟩
  rw [← hmul g hg γ hγH w1 wγ, ← hmul γ hγH g hg wγ w1, e,
    hmul k (hle hkH₀) (γ * g) (H.mul_mem hγH hg) wk wγg, h1 k hkH₀ hdk, Matrix.one_mul]

theorem schur {n : ℕ} (hn : 0 < n) {H : Subgroup (Γ p)} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} (hN : N = 0)
    (hirr : ∀ V : Submodule (Qp p) (Fin n → Qp p), (∀ g ∈ H, (∃ a c, Deg g a c) → ∀ v ∈ V, (r g) *ᵥ v ∈ V) →
      (∀ v ∈ V, N *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) (A : Matrix (Fin n) (Fin n) (Qp p))
    (hc : ∀ g ∈ H, ∀ a c, Deg g a c → r g * A = A * r g) : ∃ μ : Qp p, A = μ • (1 : Matrix (Fin n) (Fin n) (Qp p)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  refine ⟨μ, ?_⟩
  rcases hirr (Module.End.eigenspace (Matrix.toLin' A) μ) (fun g hg ⟨a, c, hd⟩ v hv => by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, ← hc g hg a c hd, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul])
    (fun v _ => by rw [hN, Matrix.zero_mulVec]; exact Submodule.zero_mem _) with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.1 hμ)
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ Module.End.eigenspace (Matrix.toLin' A) μ := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hv, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]

end ArtinGaloisProofs.IrreducibleNoBreak

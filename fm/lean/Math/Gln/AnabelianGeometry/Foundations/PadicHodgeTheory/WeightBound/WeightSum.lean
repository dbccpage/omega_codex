import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.CyclicExtension
noncomputable section
open Classical
namespace PadicSections.G.LtL_Bd_A
open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem chi_ne (σ : Au l) : chi σ ≠ 0 := by
  unfold chi
  exact (IsUnit.map zc (Units.isUnit _)).ne_zero

theorem indep {k : FinitePadicSubfield l} (hAx : AxLemma₄) (hT : Tate) {M ι : Type} [Fintype ι] (ℓ : ι → M → ℂ_[l]) (wt : ι → ℕ)
    (g : Au l → M → M)
    (hw : ∀ i σ x, IsIsometryFixingField k σ → ℓ i (g σ x) = chi σ ^ wt i * σ (ℓ i x))
    (hk : ∀ (s : ℕ) (a : ι → k.1), (∀ i, wt i ≠ s → a i = 0) → (∀ x, ∑ i, (a i : ℂ_[l]) * ℓ i x = 0) → a = 0)
    (c : ι → ℂ_[l]) (hc : ∀ x, ∑ i, c i * ℓ i x = 0) : c = 0 := by
  suffices H : ∀ S : Finset ι, ∀ c : ι → ℂ_[l], (∀ i ∉ S, c i = 0) → (∀ x, ∑ i, c i * ℓ i x = 0) → c = 0 from
    H Finset.univ c (by simp) hc
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro c hS hc
  by_contra hne
  obtain ⟨i0, hi0⟩ : ∃ i0, c i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hi0S : i0 ∈ S := by
    by_contra h
    exact hi0 (hS i0 h)
  set c' : ι → ℂ_[l] := fun i => (c i0)⁻¹ * c i with hc'
  have hc'0 : c' i0 = 1 := by simp [hc', inv_mul_cancel₀ hi0]
  have hc'S : ∀ i ∉ S, c' i = 0 := fun i hi => by simp [hc', hS i hi]
  have hc'r : ∀ x, ∑ i, c' i * ℓ i x = 0 := fun x => by
    simp only [hc', mul_assoc, ← Finset.mul_sum, hc x, mul_zero]
  have key : ∀ σ, IsIsometryFixingField k σ → ∀ i, σ (c' i) * chi σ ^ wt i0 = c' i * chi σ ^ wt i := by
    intro σ hσ
    set d : ι → ℂ_[l] := fun i => σ.symm (σ (c' i) * chi σ ^ wt i0 - c' i * chi σ ^ wt i) with hd
    have hdS : ∀ i ∉ S.erase i0, d i = 0 := by
      intro i hi
      by_cases h : i = i0
      · subst h
        simp [hd, hc'0]
      · have : i ∉ S := fun h' => hi (Finset.mem_erase.2 ⟨h, h'⟩)
        simp [hd, hc'S i this]
    have hdr : ∀ x, ∑ i, d i * ℓ i x = 0 := by
      intro x
      have h1 : ∑ i, c' i * ℓ i (g σ x) = 0 := hc'r _
      have h2 : σ (∑ i, c' i * ℓ i x) = 0 := by rw [hc'r x, map_zero]
      rw [map_sum] at h2
      simp only [map_mul] at h2
      simp only [hw _ σ x hσ] at h1
      have h3 : ∑ i, (σ (c' i) * chi σ ^ wt i0 - c' i * chi σ ^ wt i) * σ (ℓ i x) = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib]
        have e1 : ∑ i, σ (c' i) * chi σ ^ wt i0 * σ (ℓ i x) = chi σ ^ wt i0 * ∑ i, σ (c' i) * σ (ℓ i x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        have e2 : ∑ i, c' i * chi σ ^ wt i * σ (ℓ i x) = ∑ i, c' i * (chi σ ^ wt i * σ (ℓ i x)) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [e1, e2, h2, h1]
        ring
      have h4 : ∑ i, d i * ℓ i x = σ.symm (∑ i, (σ (c' i) * chi σ ^ wt i0 - c' i * chi σ ^ wt i) * σ (ℓ i x)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [hd, map_mul]
      rw [h4, h3, map_zero]
    have hd0 := ih (S.erase i0) (Finset.erase_ssubset hi0S) d hdS hdr
    intro i
    have hdi : d i = 0 := congrFun hd0 i
    have h5 : σ (c' i) * chi σ ^ wt i0 - c' i * chi σ ^ wt i = 0 := by
      have := congrArg σ hdi
      simpa [hd] using this
    exact sub_eq_zero.1 h5
  have hfix : ∀ i, wt i = wt i0 → ∀ σ, IsIsometryFixingField k σ → σ (c' i) = c' i := by
    intro i hi σ hσ
    have h := key σ hσ i
    rw [hi] at h
    exact mul_right_cancel₀ (pow_ne_zero _ (chi_ne σ)) h
  have hzero : ∀ i, wt i ≠ wt i0 → c' i = 0 := by
    intro i hi
    apply hT l ((wt i0 : ℤ) - wt i) (c' i) (sub_ne_zero.2 (by exact_mod_cast (Ne.symm hi)))
    refine ⟨k, fun σ hσ => ?_⟩
    have h := key σ hσ i
    have hc0 := chi_ne σ
    show chi σ ^ ((wt i0 : ℤ) - wt i) * σ (c' i) = c' i
    rw [zpow_sub₀ hc0, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, mul_comm, h, mul_div_assoc,
      div_self (pow_ne_zero _ hc0), mul_one]
  have hmem : ∀ i, wt i = wt i0 → c' i ∈ k.1 := fun i hi => PadicSections.G.PrimeDegreeCyclicExtension.fixIn hAx k (hfix i hi)
  let a : ι → k.1 := fun i => if h : wt i = wt i0 then ⟨c' i, hmem i h⟩ else 0
  have ha : ∀ i, (a i : ℂ_[l]) = c' i := by
    intro i
    by_cases h : wt i = wt i0
    · simp [a, h]
    · simp [a, h, hzero i h]
  have ha0 := hk (wt i0) a (fun i hi => by simp [a, hi]) (fun x => by simp only [ha]; exact hc'r x)
  have h1 := ha i0
  rw [ha0, hc'0] at h1
  simp at h1

section Lin
variable {M ι κ : Type} [AddCommGroup M] [Module ℚ_[l] M] [Fintype ι]

theorem zero_of_basis (ℓ : ι → M →ₗ[ℚ_[l]] ℂ_[l]) (e : Module.Basis κ ℚ_[l] M) (c : ι → ℂ_[l])
    (h : ∀ j, ∑ i, c i * ℓ i (e j) = 0) (x : M) : ∑ i, c i * ℓ i x = 0 := by
  let F : M →ₗ[ℚ_[l]] ℂ_[l] := ∑ i, c i • ℓ i
  have hF : F = 0 := e.ext fun j => by simpa [F] using h j
  have := LinearMap.congr_fun hF x
  simpa [F] using this

theorem card_le [FiniteDimensional ℚ_[l] M] (ℓ : ι → M →ₗ[ℚ_[l]] ℂ_[l])
    (hi : ∀ c : ι → ℂ_[l], (∀ x, ∑ i, c i * ℓ i x = 0) → c = 0) : Fintype.card ι ≤ Module.finrank ℚ_[l] M := by
  let e := Module.finBasis ℚ_[l] M
  let V : ι → (Fin (Module.finrank ℚ_[l] M) → ℂ_[l]) := fun i j => ℓ i (e j)
  have hV : LinearIndependent ℂ_[l] V := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c = 0 := hi c (zero_of_basis ℓ e c fun j => by
      have := congrFun hc j
      simpa [V, Finset.sum_apply] using this)
    exact fun i => congrFun h0 i
  have := hV.fintype_card_le_finrank
  simpa using this

theorem sum_weight_eq_det_exponent {k : FinitePadicSubfield l} (hT : Tate) [FiniteDimensional ℚ_[l] M]
    (ℓ : ι → M →ₗ[ℚ_[l]] ℂ_[l]) (wt : ι → ℕ) (g : Au l → M →ₗ[ℚ_[l]] M)
    (hi : ∀ c : ι → ℂ_[l], (∀ x, ∑ i, c i * ℓ i x = 0) → c = 0)
    (hw : ∀ i σ x, IsIsometryFixingField k σ → ℓ i (g σ x) = chi σ ^ wt i * σ (ℓ i x))
    (hn : Fintype.card ι = Module.finrank ℚ_[l] M) (d : ℕ)
    (hd : ∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (LinearMap.det (g σ)) = chi σ ^ d) : ∑ i, wt i = d := by
  let e : Module.Basis ι ℚ_[l] M := (Module.finBasisOfFinrankEq ℚ_[l] M hn.symm).reindex (Fintype.equivFin ι).symm
  let E : Matrix ι ι ℂ_[l] := fun i j => ℓ i (e j)
  have hE : E.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hv0
    apply hi v
    apply zero_of_basis ℓ e v
    intro j
    have := congrFun hv j
    simpa [Matrix.vecMul, dotProduct, E] using this
  have key : ∀ σ, IsIsometryFixingField k σ → E.det * chi σ ^ d = chi σ ^ (∑ i, wt i) * σ E.det := by
    intro σ hσ
    have hmat : E * (LinearMap.toMatrix e e (g σ)).map (algebraMap ℚ_[l] ℂ_[l]) =
        Matrix.diagonal (fun i => chi σ ^ wt i) * E.map σ := by
      ext i j
      rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.map_apply]
      show _ = chi σ ^ wt i * σ (ℓ i (e j))
      rw [← hw i σ (e j) hσ]
      conv_rhs => rw [← e.sum_repr (g σ (e j))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, Matrix.map_apply, LinearMap.toMatrix_apply, Algebra.smul_def, mul_comm]
    have h1 := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum] at h1
    have hdet1 : ((LinearMap.toMatrix e e (g σ)).map (algebraMap ℚ_[l] ℂ_[l])).det =
        algebraMap _ _ (LinearMap.det (g σ)) := by
      rw [← LinearMap.det_toMatrix e, RingHom.map_det]
      rfl
    have hdet2 : (E.map σ).det = σ E.det := by
      rw [show σ E.det = (σ : ℂ_[l] →+* ℂ_[l]) E.det from rfl, RingHom.map_det]
      rfl
    rw [hdet1, hdet2, hd σ hσ] at h1
    exact h1
  by_contra hne
  apply hE
  apply hT l ((∑ i, wt i : ℕ) - (d : ℤ)) E.det (sub_ne_zero.2 (by exact_mod_cast hne))
  refine ⟨k, fun σ hσ => ?_⟩
  have hc0 := chi_ne σ
  show chi σ ^ ((∑ i, wt i : ℕ) - (d : ℤ)) * σ E.det = E.det
  rw [zpow_sub₀ hc0, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, ← key σ hσ, mul_div_assoc,
    div_self (pow_ne_zero _ hc0), mul_one]
end Lin

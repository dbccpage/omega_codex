import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.ProductsNearOne
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z
open Finset

theorem reidx {F : Type} (rk : F → ℕ) (hrk : ∀ x, 1 ≤ rk x) (P : Finset F) (R : ℕ)
    (h : ∀ m : ℕ, (Fin m → F) → ℂ) :
    ∑ m ∈ range R, ∑ π ∈ (Fintype.piFinset fun _ : Fin (m + 1) => P) with ∑ a, rk (π a) ≤ R, h (m + 1) π =
      ∑ r ∈ Icc 1 R, ∑ m : Fin (r + 1), ∑ π ∈ (Fintype.piFinset fun _ : Fin m => P) with ∑ a, rk (π a) = r,
        h m π := by
  set g : ℕ → ℕ → ℂ := fun m r => ∑ π ∈ (Fintype.piFinset fun _ : Fin m => P) with ∑ a, rk (π a) = r, h m π
    with hg
  have hge : ∀ m (π : Fin m → F), m ≤ ∑ a, rk (π a) := by
    intro m π
    calc m = ∑ _a : Fin m, 1 := by simp
      _ ≤ ∑ a, rk (π a) := Finset.sum_le_sum fun a _ => hrk _
  have hz : ∀ m r, r < m → g m r = 0 := by
    intro m r hmr
    refine Finset.sum_eq_zero fun π hπ => ?_
    rw [Finset.mem_filter] at hπ
    have := hge m π
    omega
  have h0 : ∀ r, 1 ≤ r → g 0 r = 0 := by
    intro r hr
    refine Finset.sum_eq_zero fun π hπ => ?_
    rw [Finset.mem_filter] at hπ
    simp at hπ
    omega
  have hL : ∀ m, ∑ π ∈ (Fintype.piFinset fun _ : Fin (m + 1) => P) with ∑ a, rk (π a) ≤ R, h (m + 1) π =
      ∑ r ∈ Icc 1 R, g (m + 1) r := by
    intro m
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Fin (m + 1) → F => ∑ a, rk (π a)) (t := Icc 1 R)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Icc] at hr
      rw [hg, Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext π
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by omega, h3⟩
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      rw [Finset.mem_Icc]
      exact ⟨le_trans (by omega) (hge (m + 1) π), hπ.2⟩
  have hR : ∀ r ∈ Icc 1 R, ∑ m : Fin (r + 1), g m r = ∑ m ∈ range R, g (m + 1) r := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Fin.sum_univ_eq_sum_range (fun m => g m r) (r + 1)]
    rw [Finset.sum_subset (Finset.range_subset_range.2 (show r + 1 ≤ R + 1 by omega))]
    · rw [Finset.sum_range_succ', h0 r hr.1, add_zero]
    · intro m hm hm'
      simp only [Finset.mem_range] at hm hm'
      exact hz m r (by omega)
  simp_rw [hL]
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl hR).symm

theorem tsum_configurations_eq_sum (B : ArtinGalois.AW.Base) (r : ℕ) (P : Finset B.Form) (Pool : B.Form → Prop) (hP : ∀ x, Pool x ↔ x ∈ P)
    (h : ∀ m : ℕ, (Fin m → B.Form) → ℂ) :
    ∑' c : ArtinGalois.AsaiFamilyMasses.Cf B r, (if ∀ a, Pool (c.2.1 a) then h c.1 c.2.1 else 0) =
      ∑ m : Fin (r + 1), ∑ π ∈ (Fintype.piFinset fun _ : Fin m => P) with ∑ a, B.rank (π a) = r, h m π := by
  rw [tsum_eq_sum (s := Finset.univ.sigma fun m : Fin (r + 1) =>
      (Fintype.piFinset fun _ : Fin m => P).subtype fun π => ∑ a, B.rank (π a) = r)]
  · rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_subtype_eq_sum_filter (f := fun π : Fin m → B.Form => if ∀ a, Pool (π a) then h m π else 0)]
    refine Finset.sum_congr rfl fun π hπ => ?_
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hπ
    rw [if_pos fun a => (hP _).2 (hπ.1 a)]
  · intro c hc
    rw [if_neg]
    intro hpool
    apply hc
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_subtype, Fintype.mem_piFinset]
    exact fun a => (hP _).1 (hpool a)

theorem nu_fin {F : Type} (rk : F → ℕ) (P : Finset F) (Pool : F → Prop) (hP : ∀ x, Pool x ↔ x ∈ P) (R m : ℕ)
    (I : (Fin m → F) → ℂ) :
    ∑ᶠ (π : Fin m → F) (_ : (∀ a, Pool (π a)) ∧ ∑ a, rk (π a) ≤ R), I π =
      ∑ π ∈ (Fintype.piFinset fun _ : Fin m => P) with ∑ a, rk (π a) ≤ R, I π := by
  apply finsum_cond_eq_sum_of_cond_iff
  intro π _
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [hP]
end ArtinGaloisProofs.a12_fin5z

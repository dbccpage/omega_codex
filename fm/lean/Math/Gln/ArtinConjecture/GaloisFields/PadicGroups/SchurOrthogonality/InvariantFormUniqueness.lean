import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.VectorDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

namespace Setup
variable {D : LocalCorrespondence.Ms x} {σ₁ σ₂ : LocalCorrespondence.Irr x (m + 1)} (S : Setup D σ₁ σ₂)

theorem expand (hg : σ₁.Generic)
    (hsc : ∀ a, ∃ C : Set (x.G m), IsCompact C ∧ ∀ h, kf S.Λ₁ a h ≠ 0 → ∃ u c, UniT u ∧ c ∈ C ∧ h = u * c)
    (a : σ₁.V) (b : σ₂.V) :
    ∃ (l r : ℕ) (R : Fin r → Finset (x.G m)) (coef : Fin r → x.G m → ℂ) (bs : Fin r → x.G m → σ₂.V),
      S.L ≤ l ∧ (∀ j, ∀ t ∈ R j, Fix (bs j t) l) ∧
      ∀ β : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ, IsBlockDiagInvariantForm β → β a b = ∑ j, ∑ t ∈ R j, coef j t * β (S.E l) (bs j t) := by
  classical
  obtain ⟨C, hC, hs⟩ := hsc a
  obtain ⟨r, hh, p, l₁, hsum, hsupp, hinv⟩ := split D hg S.h1 S.n1 a hC hs
  have h6 : ∀ j, ∃ l, ∀ k ∈ CongruenceSubgroupFamily x m l, (hh j)⁻¹ * k * (hh j)⁻¹⁻¹ ∈ CongruenceSubgroupFamily x m l₁ := fun j => exists_conj _ _
  choose l6 hl6 using h6
  obtain ⟨lb, hlb⟩ := stab_ex b
  have h7 : ∀ j, ∃ l, ∀ k ∈ CongruenceSubgroupFamily x m l, (hh j)⁻¹ * k * (hh j)⁻¹⁻¹ ∈ CongruenceSubgroupFamily x m lb := fun j => exists_conj _ _
  choose l7 hl7 using h7
  obtain ⟨l, hldef⟩ : ∃ l, l = max S.L (max (Finset.univ.sup l6) (Finset.univ.sup l7)) := ⟨_, rfl⟩
  have hL : S.L ≤ l := hldef ▸ le_max_left _ _
  have hl6' : ∀ j, ∀ k ∈ CongruenceSubgroupFamily x m l, (hh j)⁻¹ * k * hh j ∈ CongruenceSubgroupFamily x m l₁ := fun j k hk => by
    have := hl6 j k (principalCongruenceSubgroupGL_anti (hldef ▸ (Finset.le_sup (Finset.mem_univ j)).trans
      ((le_max_left _ _).trans (le_max_right _ _))) hk)
    rwa [inv_inv] at this
  have hl7' : ∀ j, ∀ k ∈ CongruenceSubgroupFamily x m l, (hh j)⁻¹ * k * hh j ∈ CongruenceSubgroupFamily x m lb := fun j k hk => by
    have := hl7 j k (principalCongruenceSubgroupGL_anti (hldef ▸ (Finset.le_sup (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans (le_max_right _ _))) hk)
    rwa [inv_inv] at this
  have hgd : ∀ j, ∃ (R : Finset (x.G m)) (n : x.G m → ℂ), (∀ t ∈ R, t ∈ CongruenceSubgroupFamily x m 0) ∧
      σ₁.π (dG (hh j)) (p j) = ∑ t ∈ R, (kf S.Λ₁ (σ₁.π (dG (hh j)) (p j)) t / n t) • σ₁.π (dG t⁻¹) (S.E l) :=
    fun j => gd0 D S.h1 S.n1 (S.hE l hL)
      (fun h hne => by
        rw [kf_pi] at hne
        obtain ⟨v, k, hv, hk, e⟩ := hsupp j _ hne
        exact ⟨v, k, hv, hk, by
          have : h = h * hh j * (hh j)⁻¹ := by group
          rw [this, e]; group⟩)
      (fun h k hk => by
        rw [kf_pi, kf_pi]
        have e : h * k * hh j = h * hh j * ((hh j)⁻¹ * k * hh j) := by group
        rw [e, hinv j _ _ (hl6' j k hk)])
  choose R n hR hc using hgd
  refine ⟨l, r, R, fun j t => kf S.Λ₁ (σ₁.π (dG (hh j)) (p j)) t / n j t,
    fun j t => σ₂.π (dG t) (σ₂.π (dG (hh j)) b), hL, fun j t ht k hk => ?_, fun β hβ => ?_⟩
  · have hK : t ∈ IntegralGLSubgroup x.v (Fin m) := by rw [← principalCongruenceSubgroupGL_zero]; exact hR j t ht
    have hc1 := principalCongruenceSubgroupGL_conj (inv_mem hK) hk
    rw [inv_inv] at hc1
    have key : σ₂.π (dG ((hh j)⁻¹ * (t⁻¹ * k * t) * hh j)) b = b := hlb _ (hl7' j _ hc1)
    calc σ₂.π (dG k) (σ₂.π (dG t) (σ₂.π (dG (hh j)) b)) = σ₂.π (dG (k * t * hh j)) b := by
          simp only [map_mul, Module.End.mul_apply]
      _ = σ₂.π (dG (t * hh j * ((hh j)⁻¹ * (t⁻¹ * k * t) * hh j))) b := by congr 3; group
      _ = σ₂.π (dG (t * hh j)) (σ₂.π (dG ((hh j)⁻¹ * (t⁻¹ * k * t) * hh j)) b) := by
          rw [← Module.End.mul_apply, ← map_mul, ← map_mul]
      _ = σ₂.π (dG (t * hh j)) b := by rw [key]
      _ = σ₂.π (dG t) (σ₂.π (dG (hh j)) b) := by rw [map_mul, map_mul, Module.End.mul_apply]
  · rw [hsum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hβ (hh j) (p j) b, form_exp hβ (hc j)]

theorem uniq_main (hg : σ₁.Generic)
    (hsc : ∀ a, ∃ C : Set (x.G m), IsCompact C ∧ ∀ h, kf S.Λ₁ a h ≠ 0 → ∃ u c, UniT u ∧ c ∈ C ∧ h = u * c)
    {B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ} (hB : IsBlockDiagInvariantForm B)
    (hBx : ∀ (c : Fin m → x.K) a b, B (σ₁.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) a)
      (σ₂.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) b) = B a b) :
    ∃ C : ℂ, ∀ a b, B a b = C * kirillovBilinearIntegral S.Λ₁ S.Λ₂ a b := by
  obtain ⟨C, hC⟩ := S.key hB hBx
  refine ⟨C, fun a b => ?_⟩
  obtain ⟨l, r, R, coef, bs, hL, hfix, hexp⟩ := S.expand hg hsc a b
  rw [← whittakerIntegralBilinear_apply S.cs S.ct, hexp B hB]
  have e := hexp S.P S.P_inv
  rw [show S.P = whittakerIntegralBilinear S.cs S.ct from rfl] at e
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [hC l hL _ (hfix j t ht)]
  show _ = C * (coef j t * S.P (S.E l) (bs j t))
  ring

end Setup
end ArtinGaloisProofs.SplitSchurOrthogonality

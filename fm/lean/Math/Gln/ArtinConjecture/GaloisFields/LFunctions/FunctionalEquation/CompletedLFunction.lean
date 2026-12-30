import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.EpsilonMonomial
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DistinctConstituents
set_option autoImplicit false
open Filter Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeromorphicConjFunctionalEquation
open ArtinGalois.Par

theorem localField_q_pos (x : LocalCorrespondence.LF) : 0 < x.q := by
  apply Nat.pos_of_ne_zero
  simp only [LocalCorrespondence.LF.q]
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact x.v.ne_bot

theorem hasProd_split {ι : Type} (S : Finset ι) (f : ι → ℂ) (x y : ℂ) (hx : HasProd f x)
    (hy : HasProd (fun v : {v // v ∉ S} => f v.1) y) : x = (∏ v ∈ S, f v) * y := by
  have h1 : HasProd f ((∏ v ∈ S, f v) * y) :=
    HasProd.mul_compl (s := (S : Set ι)) (Finset.hasProd S f) (by exact hy)
  exact hx.unique h1

def CompletedFamilyLFunction {F : Type} [Field F] [NumberField F] (Φ : ∀ v : RamanujanSelberg.Pl F, (LocalCorrespondence.lf v).W) (S : Finset (RamanujanSelberg.Pl F))
    (η : Fam F) (Λ : ℂ → ℂ) (s : ℂ) : ℂ :=
  Λ s / ((∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s) * invLFactorInfinite η s)

theorem fam_main {F : Type} [Field F] [NumberField F] (ε : LocalCorrespondence.EpsilonFactorFunction) (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (LocalCorrespondence.lf v))
    (Φ : ∀ v : RamanujanSelberg.Pl F, (LocalCorrespondence.lf v).W) (η η' : Fam F) (S : Finset (RamanujanSelberg.Pl F)) (Λ Λ' : ℂ → ℂ)
    (hm : MeromorphicOn Λ Set.univ) (hm' : MeromorphicOn Λ' Set.univ)
    (hL : IsPartialLFunction₃ Φ S η Λ) (hL' : IsPartialLFunction₃ Φ S η' Λ')
    (hFE : ∀ᶠ s in codiscrete ℂ, Λ s * den Φ S η' s = num ε D Φ S η s * Λ' (1 - s))
    (hDL : ∀ v s, (η'.fin v).WeilDeligneLFactorInv (Φ v) (conj s) = conj ((η.fin v).WeilDeligneLFactorInv (Φ v) s))
    (hDI : ∀ s, invLFactorInfinite η' (conj s) = conj (invLFactorInfinite η s))
    (hdI : Differentiable ℂ (invLFactorInfinite η)) (s₀ : ℂ) (hI0 : invLFactorInfinite η s₀ ≠ 0)
    (hdL : ∀ v, Differentiable ℂ (fun s => (η.fin v).WeilDeligneLFactorInv (Φ v) s))
    (hL0 : ∀ v, ∃ s, (η.fin v).WeilDeligneLFactorInv (Φ v) s ≠ 0) :
    MeromorphicOn (CompletedFamilyLFunction Φ S η Λ) Set.univ ∧
    (∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∀ x, HasProd (fun v => ((η.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹) x →
      CompletedFamilyLFunction Φ S η Λ s = x / invLFactorInfinite η s) ∧
    ∀ᶠ u in codiscrete ℂ, CompletedFamilyLFunction Φ S η Λ (1 / 2 + u) =
      ((∏ v ∈ S, (η.fin v).eps ε (Φ v) (D v).ψ (1 / 2 + u)) * epsilonInfinite η) *
        conj (CompletedFamilyLFunction Φ S η Λ (1 / 2 + -(conj u))) := by
  obtain ⟨x₁, hx₁⟩ := hL
  obtain ⟨x₂, hx₂⟩ := hL'
  refine ⟨?_, ⟨x₁, fun s hs x hx => ?_⟩, ?_⟩
  ·
    have hden : MeromorphicOn (fun s => (∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s) * invLFactorInfinite η s) Set.univ := by
      intro z _
      have : AnalyticAt ℂ (fun s => (∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s) * invLFactorInfinite η s) z := by
        have hd : Differentiable ℂ (fun s => (∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s) * invLFactorInfinite η s) :=
          (Differentiable.fun_finsetProd (u := S) (f := fun v s => (η.fin v).WeilDeligneLFactorInv (Φ v) s) fun v _ => hdL v).mul hdI
        exact hd.analyticAt z
      exact this.meromorphicAt
    exact hm.div hden
  ·
    have hsplit := hasProd_split S _ x _ hx (hx₁ s hs).1
    simp only [CompletedFamilyLFunction]
    rw [hsplit, Finset.prod_inv_distrib]
    field_simp
  ·
    have hΛ' : ∀ᶠ s in codiscrete ℂ, Λ' s = conj (Λ (conj s)) := by
      refine mero_eq_right hm' (mero_conj hm) (max x₁ x₂) fun s hs => ?_
      have hs1 : x₁ < (conj s).re := by simpa using lt_of_le_of_lt (le_max_left _ _) hs
      have hs2 : x₂ < s.re := lt_of_le_of_lt (le_max_right _ _) hs
      have h1 := ((hx₁ (conj s) hs1).1).map (starRingEnd ℂ) Complex.continuous_conj
      have h2 := (hx₂ s hs2).1
      refine h2.unique ?_
      convert h1 using 1
      funext v
      simp only [Function.comp_apply, map_inv₀]
      rw [← hDL, Complex.conj_conj]
    have hnz : ∀ᶠ s in codiscrete ℂ, (∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s) * invLFactorInfinite η s ≠ 0 := by
      have h1 : ∀ᶠ s in codiscrete ℂ, ∀ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s ≠ 0 := by
        rw [Filter.eventually_all_finset]
        intro v _
        obtain ⟨s₁, hs₁⟩ := hL0 v
        exact mero_ne_zero (hdL v) s₁ hs₁
      filter_upwards [h1, mero_ne_zero hdI s₀ hI0] with s hs hs'
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 hs) hs'
    have key := family_functional_equation₂ S (fun v s => (η.fin v).WeilDeligneLFactorInv (Φ v) s) (fun v s => (η'.fin v).WeilDeligneLFactorInv (Φ v) s)
      (fun v s => (η.fin v).eps ε (Φ v) (D v).ψ s) (invLFactorInfinite η) (invLFactorInfinite η') (epsilonInfinite η) Λ Λ'
      (by simpa only [den, num] using hFE) hDL hDI hΛ' hnz
    filter_upwards [eventually_codiscrete_half_add key] with u hu
    have hc : conj (1 - (1 / 2 + u)) = 1 / 2 + -(conj u) := by
      rw [map_sub, map_add, map_one, map_div₀, map_one, map_ofNat]
      ring
    simp only [CompletedFamilyLFunction]
    rw [hu, hc]

end ArtinGaloisProofs.MeromorphicConjFunctionalEquation

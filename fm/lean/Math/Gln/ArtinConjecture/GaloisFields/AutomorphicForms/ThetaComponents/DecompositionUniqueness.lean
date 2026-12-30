import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaComponents.SatakeTranslation
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.ConjugateSelfDual
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralFamilyMembership
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

theorem hecke_sub {k : Type} [Field k] [NumberField k] {N : ℕ} (v : RamanujanSelberg.Pl k) (t : GL (Fin N) (v.adicCompletion k))
    (f1 f2 : RamanujanSelberg.G k N → ℂ) : RamanujanSelberg.hecke v t (fun g => f1 g - f2 g) = fun g => RamanujanSelberg.hecke v t f1 g - RamanujanSelberg.hecke v t f2 g := by
  funext g
  rw [ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_eq, ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_eq, ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_eq,
    Finset.sum_sub_distrib]

theorem eig_uniq {k : Type} [Field k] [NumberField k] {N J : ℕ} (Sg : Finset (RamanujanSelberg.Pl k))
    (φ χ : Fin J → RamanujanSelberg.G k N → ℂ) (a : Fin J → RamanujanSelberg.Pl k → Multiset ℂ)
    (hφ : ∀ j, ∀ w ∉ Sg, RamanujanSelberg.Sat w (φ j) (a j w)) (hχ : ∀ j, ∀ w ∉ Sg, RamanujanSelberg.Sat w (χ j) (a j w))
    (hd : ∀ j j', j ≠ j' → ∃ w ∉ Sg, a j w ≠ a j' w) (hs : ∀ z, ∑ j, χ j z = ∑ j, φ j z) : ∀ j, χ j = φ j := by
  let C : (Σ v : RamanujanSelberg.Pl k, (v.adicCompletion k)ˣ × ℕ) → Prop := fun o => o.1 ∉ Sg ∧ RamanujanSelberg.Unif o.1 o.2.1 ∧ o.2.2 ≤ N
  let T : (Σ v : RamanujanSelberg.Pl k, (v.adicCompletion k)ˣ × ℕ) → (RamanujanSelberg.G k N → ℂ) → RamanujanSelberg.G k N → ℂ := fun o f =>
    if C o then RamanujanSelberg.hecke o.1 (RamanujanSelberg.blockScalarDiagonal o.2.2 o.2.1) f else f
  let l : Fin J → (Σ v : RamanujanSelberg.Pl k, (v.adicCompletion k)ˣ × ℕ) → ℂ := fun j o =>
    if C o then (√(RamanujanSelberg.q o.1) : ℂ) ^ (o.2.2 * (N - o.2.2)) * (a j o.1).esymm o.2.2 else 1
  have hlin : ∀ o (u : Finset (Fin J)) (c : Fin J → ℂ) (f : Fin J → RamanujanSelberg.G k N → ℂ),
      T o (fun x => ∑ i ∈ u, c i * f i x) = fun x => ∑ i ∈ u, c i * T o (f i) x := by
    intro o u c f
    by_cases h : C o
    · simp only [T, if_pos h]; exact ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_lin _ _ u c f
    · simp only [T, if_neg h]
  have hdl : ∀ j j', j ≠ j' → ∃ o, l j o ≠ l j' o := by
    intro j j' hne
    obtain ⟨w, hw, hne'⟩ := hd j j' hne
    have c1 := (hφ j w hw).1
    have c2 := (hφ j' w hw).1
    obtain ⟨i, hi1, hi2, hi⟩ : ∃ i, 1 ≤ i ∧ i ≤ (a j w).card ∧ (a j w).esymm i ≠ (a j' w).esymm i := by
      by_contra hc
      push Not at hc
      exact hne' (esymm_eq (c1.trans c2.symm) hc)
    obtain ⟨ϖ, hϖ⟩ := unifEx w
    have hC : C ⟨w, ϖ, i⟩ := ⟨hw, hϖ, c1 ▸ hi2⟩
    refine ⟨⟨w, ϖ, i⟩, ?_⟩
    simp only [l, if_pos hC]
    intro he
    exact hi (mul_left_cancel₀ (pow_ne_zero _ (q_ne w)) he)
  let ψ : Fin J → RamanujanSelberg.G k N → ℂ := fun j z => χ j z - φ j z
  have heig : ∀ j o, T o (ψ j) = fun x => l j o * ψ j x := by
    intro j o
    by_cases h : C o
    · simp only [T, l, if_pos h, ψ]
      rw [hecke_sub]
      funext x
      rw [(hχ j o.1 h.1).2.2 o.2.1 h.2.1 o.2.2 h.2.2 x, (hφ j o.1 h.1).2.2 o.2.1 h.2.1 o.2.2 h.2.2 x]
      ring
    · simp only [T, l, if_neg h, one_mul]
  have hz : ∀ x, ∑ j ∈ Finset.univ, ψ j x = 0 := by
    intro x
    simp only [ψ, Finset.sum_sub_distrib, hs x, sub_self]
  intro j
  have := indep T hlin l hdl Finset.univ ψ heig hz j (Finset.mem_univ j)
  funext x
  have e := congrFun this x
  simp only [ψ, Pi.zero_apply, sub_eq_zero] at e
  exact e

theorem decomposition_uniqueness_holds : ArtinGalois.AutomorphicHeckeAnalysis.Cd.ThetaComponentCentreInvariant := by
  intro hIn hTr hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  refine ⟨0, fun κ _ Tw hN S t ht i J φ a hE j u hu x => ?_⟩
  have hs : ∀ z, ∑ j', φ j' (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) u * z) = ∑ j', φ j' z := by
    intro z
    rw [← hE.1, ← hE.1]
    show g.θ (S.Φ i 0) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) u * z * t⁻¹) = g.θ (S.Φ i 0) (z * t⁻¹)
    rw [mul_assoc, theta_center g _ u hu]
  have := eig_uniq Tw.S φ (fun j' z => φ j' (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) u * z)) a hE.2.2.1
    (fun j' w hw => sat_transl w (φ j') (a j' w) _ (hE.2.2.1 j' w hw)) hE.2.2.2 hs j
  exact congrFun this x
end ArtinGaloisProofs.SpectralFamilyMembership

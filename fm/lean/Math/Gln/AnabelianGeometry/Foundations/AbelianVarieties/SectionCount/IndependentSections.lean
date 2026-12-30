import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.IndependentSectionsStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.IndependentSubfamily
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.FiniteTranscendenceDegree

noncomputable section

open Classical

namespace PadicSections.G.ThetaSectionIndependence

open PadicSections.G.ThetaVarieties PadicSections.G.Statements₅ PadicSections.G.IndependentSectionsStatement

theorem ind_of : PIndOf := by
  intro hPs hS0b p K k Ω _ _ _ _ _ _ _ hp hUm h T hT
  have hC0 := c0_of p K k Ω hp hUm
  have hcl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hC0.1
  obtain ⟨m0, hyp443, hpm0⟩ : ∃ m0 ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m0 := by
    by_cases hp2 : p = 2
    · exact ⟨3, by simp, by subst hp2; norm_num⟩
    · exact ⟨2, by simp, fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd)⟩
  have hm0 : 2 ≤ m0 := by simp at hyp443; omega
  obtain ⟨N, ψ, hψ, hnz, hinj⟩ := hPs p K k Ω hp hUm h T hT m0 hyp443 hpm0
  have hq : 2 ≤ m0 ^ 2 := le_trans hm0 (Nat.le_self_pow two_ne_zero _)
  obtain ⟨X, hX⟩ := hT.o6c _ hcl
  obtain ⟨j0, hj0⟩ := hnz X
  let r : Fin N → Ω := fun j => ψ j X / ψ j0 X
  have hRg : ∀ j, T.IsRationalPeriodicFunction (k0 K k Ω) (ψ j0) (fun Y => ψ j Y / ψ j0 Y) := fun j =>
    (hS0b p K k Ω hp hUm h T hT (k0 K k Ω) hcl (m0 ^ 2) 0 (ψ j) hq (PadicSections.G.Squeeze₂.thetaVariety_fx_zero T _)
      (hψ j)).2.2.2 (ψ j0) (hψ j0)
  have hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → (∀ j, σ (r j) = r j) →
      ∀ a ∈ T.fl X, σ a = a := by
    intro σ hσ hr
    have e : ∀ j, ψ j (σ • X) / ψ j0 (σ • X) = r j := fun j =>
      (((hRg j).1 X hj0).2.2 σ hσ).trans (hr j)
    have h0 : ψ j0 (σ • X) ≠ 0 := by
      intro hz
      have h1 : r j0 = 1 := div_self hj0
      have := e j0
      rw [hz, div_zero, h1] at this
      exact zero_ne_one this
    have hsub := hinj X (σ • X) (ψ j0 (σ • X) / ψ j0 X) (fun j => by
      have := e j
      simp only [r] at this
      rw [div_eq_div_iff h0 hj0] at this
      rw [div_mul_eq_mul_div, eq_div_iff hj0]
      linear_combination this)
    exact hT.o5f X σ hsub
  let L' : IntermediateField K Ω := IntermediateField.adjoin K (Set.range r)
  obtain ⟨L'', hL''cl, hle, halgL''⟩ :=
    hC0.2.2.1 (k0 K k Ω) L' hcl.2 (PadicSections.G.AdjoinFiniteTranscendenceDegree.trdeg_adjoin_finite r)
  have hk0 : k0 K k Ω ≤ L'' := le_sup_left.trans hle
  have hflX : ∀ a ∈ T.fl X, a ∈ L'' := by
    intro a ha
    refine (hC0.2.1 L'' hL''cl).2 a (fun σ hσ => hfix σ (fun c hc => hσ c (hk0 hc)) (fun j => hσ _ ?_) a ha)
    exact hle (le_sup_right (a := k0 K k Ω) (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩))
  obtain ⟨ι, _, y, hy, hcard, hymem⟩ := PadicSections.G.AdjoinFiniteTranscendenceDegree.gen_basis (F := k0 K k Ω) (T.fl X : Set Ω) h hX
  have hadj : IntermediateField.adjoin (k0 K k Ω) (T.fl X : Set Ω) ≤ IntermediateField.extendScalars hk0 := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    exact hflX a ha
  have halg : ∀ i, IsAlgebraic (Algebra.adjoin (k0 K k Ω) (Set.range r)) (y i) := fun i =>
    PadicSections.G.AdjoinFiniteTranscendenceDegree.alg_transfer _ (k0 K k Ω) (Set.range r) (PadicSections.G.AdjoinFiniteTranscendenceDegree.sup_le_adjoin _ _) (y i)
      (halgL'' (y i) (hadj (hymem i)))
  obtain ⟨κ, hκ⟩ := PadicSections.G.IndependentSubfamily.pick r y hy hcard halg
  exact ⟨m0 ^ 2, X, ψ j0, fun i => ψ (κ i), hq, hψ j0, fun i => hψ (κ i), hj0, hκ⟩

end PadicSections.G.ThetaSectionIndependence

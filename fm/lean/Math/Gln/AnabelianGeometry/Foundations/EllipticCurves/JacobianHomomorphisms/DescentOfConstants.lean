import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.FrobeniusFixedField
noncomputable section
open Classical
namespace PadicSections.G.JacobianDescentOfConstants
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.JacobianFrobeniusFixedField

section Artin
variable {K κ F : Type} [Field K] [Field κ] [Field F] [Algebra K κ] [Algebra κ F] [Algebra K F] [IsScalarTower K κ F]

theorem artin {ι : Type} (t : F ≃+* F) (Q : ℕ) (ht : ∀ c : κ, t (algebraMap κ F c) = algebraMap κ F (c ^ Q))
    (hK : ∀ c : κ, c ^ Q = c → ∃ k : K, algebraMap K κ k = c) (v : ι → F) (hv : ∀ i, t (v i) = v i)
    (hind : LinearIndependent K v) : LinearIndependent κ v := by
  rw [linearIndependent_iff']
  have main : ∀ n : ℕ, ∀ s : Finset ι, s.card = n → ∀ g : ι → κ, ∑ i ∈ s, g i • v i = 0 → ∀ i ∈ s, g i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs g hg i0 hi0
      by_contra hne
      set g' : ι → κ := fun i => (g i0)⁻¹ * g i
      have hg' : ∑ i ∈ s, g' i • v i = 0 := by
        simp only [g', mul_smul, ← Finset.smul_sum, hg, smul_zero]
      have hg'0 : g' i0 = 1 := by simp [g', hne]
      have ht' : ∑ i ∈ s, (g' i ^ Q) • v i = 0 := by
        have := congrArg t hg'
        rw [map_zero, map_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, ht, hv]
      set h : ι → κ := fun i => g' i ^ Q - g' i
      have hh : ∑ i ∈ s.erase i0, h i • v i = 0 := by
        rw [Finset.sum_erase _ (by simp [h, hg'0])]
        simp only [h, sub_smul, Finset.sum_sub_distrib, ht', hg', sub_zero]
      have hcard : (s.erase i0).card < n := by
        rw [Finset.card_erase_of_mem hi0, ← hs]; exact Nat.sub_lt (Finset.card_pos.2 ⟨i0, hi0⟩) one_pos
      have hh0 := ih _ hcard (s.erase i0) rfl h hh
      have hfix : ∀ i ∈ s, g' i ^ Q = g' i := by
        intro i hi
        by_cases hii : i = i0
        · rw [hii, hg'0, one_pow]
        · exact sub_eq_zero.1 (hh0 i (Finset.mem_erase.2 ⟨hii, hi⟩))
      choose! k hk using fun i (hi : i ∈ s) => hK (g' i) (hfix i hi)
      have hKrel : ∑ i ∈ s, k i • v i = 0 := by
        rw [← hg']
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← hk i hi, algebraMap_smul]
      have := (linearIndependent_iff'.1 hind) s k hKrel i0 hi0
      have h1 := hk i0 hi0
      rw [this, map_zero, hg'0] at h1
      exact zero_ne_one h1
  intro s g hg i hi
  exact main s.card s rfl g hg i hi

end Artin

section Descent
variable {l e : ℕ} {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem descent (hl : l.Prime) (he : 0 < e) [CharP κ l] (hFb : ∀ x : κ, IsIntegral ℤ x)
    (t : ConstantPreservingAut₃ κ F) (ht : ∀ c, t.σ (algebraMap κ F c) = algebraMap κ F (c ^ (l ^ e)))
    (S : Finset F) (hS : ∀ z ∈ S, t.σ z = z) (hgen : IntermediateField.adjoin κ (S : Set F) = ⊤) :
    ZarhinThetaJacobians.Kf (k := κ) (fixF (κ := κ) hl e) (Subfield.closure (Set.range (ZarhinThetaJacobians.cK (k := κ) : fixF (κ := κ) hl e → F) ∪ S)) ∧
    ∀ x ∈ Subfield.closure (Set.range (ZarhinThetaJacobians.cK (k := κ) : fixF (κ := κ) hl e → F) ∪ S), t.σ x = x := by
  set K := fixF (κ := κ) hl e
  set F₀ := Subfield.closure (Set.range (ZarhinThetaJacobians.cK (k := κ) : K → F) ∪ S) with hF₀
  have hcK : ∀ c : K, ZarhinThetaJacobians.cK (k := κ) c = algebraMap K F c := fun c => rfl
  have hcF₀ : ∀ c : K, algebraMap K F c ∈ F₀ := fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have hSF₀ : ∀ z ∈ S, z ∈ F₀ := fun z hz => Subfield.subset_closure (Or.inr hz)
  have htF₀ : ∀ x ∈ F₀, t.σ x = x := by
    intro x hx
    have hle : F₀ ≤ t.σ.toRingHom.eqLocusField (RingHom.id F) := by
      rw [hF₀, Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | hy)
      · change t.σ (algebraMap κ F (c : κ)) = algebraMap κ F (c : κ)
        rw [ht, (mem_fixF hl e (c : κ)).1 c.2]
      · exact hS y hy
    exact hle hx
  have hclos : Subfield.closure (Set.range (algebraMap κ F) ∪ (S : Set F)) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubfield, hgen]; rfl
  have htop : Subfield.closure (Set.range (algebraMap κ F) ∪ (F₀ : Set F)) = ⊤ := by
    rw [eq_top_iff, ← hclos]
    exact Subfield.closure_mono (Set.union_subset_union_right _ fun z hz => hSF₀ z hz)
  refine ⟨⟨⟨fun c => hcF₀ c, S, rfl⟩, htop, fun d => ?_⟩, htF₀⟩
  let ιK : κ →ₐ[K] F := IsScalarTower.toAlgHom K κ F
  let A : Subalgebra K F := ιK.range
  let B : Subalgebra K F :=
    { F₀.toSubsemiring with algebraMap_mem' := fun c => hcF₀ c }
  have hmemB : ∀ x, x ∈ B ↔ x ∈ F₀ := fun x => Iff.rfl
  let b := Module.Basis.ofVectorSpace K B
  have hindK : LinearIndependent K (B.val ∘ b) :=
    b.linearIndependent.map' B.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hindκ : LinearIndependent κ (B.val ∘ b) := by
    refine artin t.σ (l ^ e) ht (fun c hc => ⟨⟨c, (mem_fixF hl e c).2 hc⟩, rfl⟩) _ (fun i => htF₀ _ (b i).2) hindK
  have hindA : LinearIndependent A (B.val ∘ b) := by
    rw [linearIndependent_iff'] at hindκ ⊢
    intro s g hg i hi
    choose c hc using fun j => (g j).2
    have := hindκ s c (by
      rw [← hg]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]; change _ = ((g j : A) : F) * _; rw [← hc j]; rfl) i hi
    apply Subtype.ext
    rw [← hc i, this, map_zero]; rfl
  have H : A.LinearDisjoint B := Subalgebra.LinearDisjoint.of_basis_right A B b hindA
  have halg : ∀ x ∈ Set.range (algebraMap κ F), IsAlgebraic F₀ x := by
    rintro x ⟨c, rfl⟩
    have h1 : IsIntegral ℤ (algebraMap κ F c) := (hFb c).map (IsScalarTower.toAlgHom ℤ κ F)
    exact (h1.tower_top (A := F₀)).isAlgebraic
  have hsup : A ⊔ B = ⊤ := by
    have hI : IntermediateField.adjoin F₀ (Set.range (algebraMap κ F)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Subfield.closure (Set.range (algebraMap κ F) ∪ (S : Set F)) := by rw [hclos]; trivial
      have hle : Subfield.closure (Set.range (algebraMap κ F) ∪ (S : Set F)) ≤
          (IntermediateField.adjoin F₀ (Set.range (algebraMap κ F))).toSubfield := by
        rw [Subfield.closure_le]
        rintro y (hy | hy)
        · exact IntermediateField.subset_adjoin _ _ hy
        · exact IntermediateField.algebraMap_mem _ (⟨y, hSF₀ y hy⟩ : F₀)
      exact hle hx
    have hIA := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg
    rw [eq_top_iff]
    rintro x -
    have hx : x ∈ (IntermediateField.adjoin F₀ (Set.range (algebraMap κ F))).toSubalgebra := by rw [hI]; trivial
    rw [hIA] at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨c, rfl⟩ := hy
      exact Algebra.mem_sup_left (⟨c, rfl⟩ : _ ∈ A)
    | algebraMap r => exact Algebra.mem_sup_right ((hmemB _).2 r.2)
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  let E := (H.mulMapLeftOfSupEqTop hsup).restrictScalars K
  have hEt : ∀ (a : A) (x : B), E (a ⊗ₜ[K] x) = (a : F) * (x : F) := fun a x => rfl
  let eA : κ ≃ₐ[K] A := AlgEquiv.ofInjective ιK ιK.toRingHom.injective
  let dA : A ≃ₐ[K] A := (eA.symm.trans d).trans eA
  let T := Algebra.TensorProduct.congr dA (AlgEquiv.refl : B ≃ₐ[K] B)
  let σ : F ≃ₐ[K] F := (E.symm.trans T).trans E
  have heA : ∀ c : κ, ((eA c : A) : F) = algebraMap κ F c := fun c => rfl
  have hσc : ∀ c : κ, σ (algebraMap κ F c) = algebraMap κ F (d c) := by
    intro c
    have h1 : E.symm (algebraMap κ F c) = eA c ⊗ₜ[K] (1 : B) := by
      rw [AlgEquiv.symm_apply_eq, hEt, heA]; simp
    change E (T (E.symm (algebraMap κ F c))) = _
    rw [h1]
    change E (dA (eA c) ⊗ₜ[K] (1 : B)) = _
    rw [hEt]
    simp [dA, heA]
  have hσF₀ : ∀ x ∈ F₀, σ x = x := by
    intro x hx
    have h1 : E.symm x = (1 : A) ⊗ₜ[K] (⟨x, hx⟩ : B) := by
      rw [AlgEquiv.symm_apply_eq, hEt]; simp
    change E (T (E.symm x)) = _
    rw [h1]
    change E (dA 1 ⊗ₜ[K] (⟨x, hx⟩ : B)) = _
    rw [hEt, map_one]; simp
  refine ⟨⟨σ.toRingEquiv, fun c => ⟨d c, hσc c⟩, fun c => ⟨d.symm c, ?_⟩⟩, ⟨hσF₀, hσc⟩⟩
  change σ.symm (algebraMap κ F c) = _
  rw [AlgEquiv.symm_apply_eq, hσc, AlgEquiv.apply_symm_apply]

end Descent

end PadicSections.G.JacobianDescentOfConstants

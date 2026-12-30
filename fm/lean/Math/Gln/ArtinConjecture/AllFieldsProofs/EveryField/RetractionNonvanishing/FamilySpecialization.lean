import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFieldsProofs.RetractionZeroLocus.FamilySpecialization
open ArtinAllFields ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing PowerSeries ArtinAllFields.EF.MC Filter

variable {Λ A : Type} [CommRing Λ] [IsCNL Λ] [Field A] (f : Λ →+* A)

theorem finite_zero {y : ℕ → Λ} (hy : ∀ n, y n ∈ maximalIdeal Λ) (inj : Function.Injective fun n => f (y n))
    {e : ℕ → Λ⟦X⟧ →+* Λ} (eC : ∀ n r, e n (C r) = r) (ker : ∀ n P, e n P = 0 ↔ X - C (y n) ∣ P)
    {Q : Λ⟦X⟧} (ne : PowerSeries.map f Q ≠ 0) : {n | f (e n Q) = 0}.Finite := by
  let π := Ideal.Quotient.mk (RingHom.ker f)
  let g : Λ ⧸ RingHom.ker f →+* A := RingHom.kerLift f
  have hg : ∀ z, g (π z) = f z := fun _ => rfl
  have ginj : Function.Injective g := RingHom.kerLift_injective f
  have := RingHom.ker_isPrime f
  have : Nontrivial (Λ ⧸ RingHom.ker f) := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top f)
  have : IsCNL (Λ ⧸ RingHom.ker f) := isCNL_of_surjective_of_nontrivial π Ideal.Quotient.mk_surjective
  have : IsDomain (Λ ⧸ RingHom.ker f) := Ideal.Quotient.isDomain _
  have my : ∀ n, π (y n) ∈ maximalIdeal (Λ ⧸ RingHom.ker f) := fun n => by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := RingHom.ker f) (u⁻¹ : (Λ ⧸ RingHom.ker f)ˣ).1
    have h1 : π (y n * z - 1) = 0 := by rw [map_sub, map_mul, ← hu, hz, map_one, u.mul_inv, sub_self]
    have h2 : y n * z - 1 ∈ maximalIdeal Λ :=
      (le_maximalIdeal (RingHom.ker_ne_top f)) (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    exact (maximalIdeal.isMaximal Λ).ne_top ((Ideal.eq_top_iff_one _).2 (by
      simpa using (maximalIdeal Λ).sub_mem (Ideal.mul_mem_right z _ (hy n)) h2))
  have injD : Function.Injective fun n => π (y n) := fun a b h => inj (by
    simp only at h ⊢; rw [← hg, ← hg, h])
  have neD : PowerSeries.map π Q ≠ 0 := fun h => ne (by
    rw [show PowerSeries.map f Q = PowerSeries.map g (PowerSeries.map π Q) by ext; simp [hg], h, map_zero])
  refine (ArtinAllFields.EF.MC.Annihilation.finite_roots neD injD my).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢
  obtain ⟨q, hq⟩ := (ker n (Q - C (e n Q))).1 (by simp [eC])
  have h0 : π (e n Q) = 0 := ginj (by rw [hg, hn, map_zero])
  refine ⟨PowerSeries.map π q, ?_⟩
  have := congrArg (PowerSeries.map π) hq
  simpa [h0] using this

theorem core {y : ℕ → Λ} (hy : ∀ n, y n ∈ maximalIdeal Λ) (inj : Function.Injective fun n => f (y n))
    {e : ℕ → Λ⟦X⟧ →+* Λ} (eC : ∀ n r, e n (C r) = r) (ker : ∀ n P, e n P = 0 ↔ X - C (y n) ∣ P)
    {ι : Type} [DecidableEq ι] (s : Finset ι) : ∀ (a : ι → A) (Q : ι → Λ⟦X⟧),
    ∑ i ∈ s, C (a i) * PowerSeries.map f (Q i) ≠ 0 → ∀ᶠ n in cofinite, ∑ i ∈ s, a i * f (e n (Q i)) ≠ 0 := by
  induction s using Finset.strongInduction with
  | H s ih =>
  intro a Q ne
  by_cases dep : ∃ l : ι → Λ, ∑ i ∈ s, a i * f (l i) = 0 ∧ ∃ i ∈ s, f (l i) ≠ 0
  · obtain ⟨l, hl, i₀, hi₀, hne⟩ := dep
    let Q' : ι → Λ⟦X⟧ := fun i => C (l i₀) * Q i - C (l i) * Q i₀
    rw [← Finset.add_sum_erase s _ hi₀] at hl ne
    have hl' : ∑ i ∈ s.erase i₀, a i * f (l i) = -(a i₀ * f (l i₀)) := by linear_combination hl
    have key1 : ∑ i ∈ s.erase i₀, C (a i) * PowerSeries.map f (Q' i) =
        C (f (l i₀)) * (C (a i₀) * PowerSeries.map f (Q i₀) + ∑ i ∈ s.erase i₀, C (a i) * PowerSeries.map f (Q i)) := by
      have : ∑ i ∈ s.erase i₀, C (a i) * PowerSeries.map f (Q' i) = C (f (l i₀)) * ∑ i ∈ s.erase i₀, C (a i) * PowerSeries.map f (Q i)
          - C (∑ i ∈ s.erase i₀, a i * f (l i)) * PowerSeries.map f (Q i₀) := by
        simp only [Q', map_sub, map_mul, PowerSeries.map_C, Finset.mul_sum, Finset.sum_mul, map_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hl']; simp only [map_neg, map_mul]; ring
    have key2 : ∀ n, ∑ i ∈ s.erase i₀, a i * f (e n (Q' i)) =
        f (l i₀) * (a i₀ * f (e n (Q i₀)) + ∑ i ∈ s.erase i₀, a i * f (e n (Q i))) := fun n => by
      have : ∑ i ∈ s.erase i₀, a i * f (e n (Q' i)) = f (l i₀) * ∑ i ∈ s.erase i₀, a i * f (e n (Q i))
          - (∑ i ∈ s.erase i₀, a i * f (l i)) * f (e n (Q i₀)) := by
        simp only [Q', map_sub, map_mul, eC, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hl']; ring
    have ne' : C (f (l i₀)) * (C (a i₀) * PowerSeries.map f (Q i₀) + ∑ i ∈ s.erase i₀, C (a i) * PowerSeries.map f (Q i)) ≠ 0 :=
      mul_ne_zero (by simpa using hne) ne
    refine (ih (s.erase i₀) (Finset.erase_ssubset hi₀) a Q' (key1 ▸ ne')).mono fun n hn h => hn ?_
    rw [key2, Finset.add_sum_erase s (fun i => a i * f (e n (Q i))) hi₀, h, mul_zero]
  · push Not at dep
    obtain ⟨i₀, hi₀, hQ⟩ : ∃ i ∈ s, PowerSeries.map f (Q i) ≠ 0 := by
      by_contra h; push Not at h; exact ne (Finset.sum_eq_zero fun i hi => by rw [h i hi, mul_zero])
    exact (finite_zero f hy inj eC ker hQ).eventually_cofinite_notMem.mono fun n hn h => hn (dep (fun i => e n (Q i)) h i₀ hi₀)

section B
open scoped TensorProduct
open ArtinAllFields.EF.MC.Annihilation
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ι : Type} [Fintype ι] [DecidableEq ι]
  [PComplete p Λ]

theorem spec_field {ρ : MatRep F.G ι Λ⟦X⟧} {T : F.Lev} (c : Conds B F ι A) {y : ℕ → Λ} (hy : ∀ n, y n ∈ maximalIdeal Λ)
    (inj : Function.Injective fun n => f (y n)) {e : ℕ → Λ⟦X⟧ →+* Λ} (eC : ∀ n r, e n (C r) = r)
    (ker : ∀ n P, e n P = 0 ↔ X - C (y n) ∣ P) (ne : xi (PowerSeries.map f) ρ T (c.map C) ≠ 0) :
    ∀ᶠ n in cofinite, xi (f.comp (e n)) ρ T c ≠ 0 := by
  let _ : Algebra Λ A := f.toAlgebra
  have fa : ∀ r, algebraMap Λ A r = f r := fun _ => rfl
  have aX : ∀ r, algebraMap Λ Λ⟦X⟧ r = C r := fun r => by simp
  let g₁ : Λ⟦X⟧ →ₐ[Λ] A⟦X⟧ := PowerSeries.mapAlgHom (Algebra.ofId Λ A)
  let f₁ : A →ₐ[Λ] A⟦X⟧ := (Algebra.ofId A A⟦X⟧).restrictScalars Λ
  let ι₁ : A ⊗[Λ] Λ⟦X⟧ →ₐ[Λ] A⟦X⟧ := Algebra.TensorProduct.lift f₁ g₁ fun _ _ => Commute.all _ _
  let eA : ℕ → Λ⟦X⟧ →ₐ[Λ] A := fun n => (Algebra.ofId Λ A).comp { e n with commutes' := fun r => by simp [eC] }
  let ev : ℕ → A ⊗[Λ] Λ⟦X⟧ →ₐ[Λ] A := fun n => Algebra.TensorProduct.lift (AlgHom.id Λ A) (eA n) fun _ _ => Commute.all _ _
  let incR : Λ⟦X⟧ →+* A ⊗[Λ] Λ⟦X⟧ := (Algebra.TensorProduct.includeRight : Λ⟦X⟧ →ₐ[Λ] A ⊗[Λ] Λ⟦X⟧).toRingHom
  let incL : A →+* A ⊗[Λ] Λ⟦X⟧ := (Algebra.TensorProduct.includeLeft : A →ₐ[Λ] A ⊗[Λ] Λ⟦X⟧).toRingHom
  have i1 : (ι₁ : A ⊗[Λ] Λ⟦X⟧ →+* A⟦X⟧).comp incR = PowerSeries.map f := RingHom.ext fun q => by
    simp [ι₁, incR, g₁, f₁, Algebra.TensorProduct.lift_tmul]; try rfl
  have i2 : (ι₁ : A ⊗[Λ] Λ⟦X⟧ →+* A⟦X⟧).comp incL = C := RingHom.ext fun a => by
    simp [ι₁, incL, g₁, f₁, Algebra.TensorProduct.lift_tmul]; try rfl
  have v1 : ∀ n, (ev n : A ⊗[Λ] Λ⟦X⟧ →+* A).comp incR = f.comp (e n) := fun n => RingHom.ext fun q => by
    simp [ev, incR, eA, Algebra.TensorProduct.lift_tmul]; try rfl
  have v2 : ∀ n, (ev n : A ⊗[Λ] Λ⟦X⟧ →+* A).comp incL = RingHom.id A := fun n => RingHom.ext fun a => by
    simp [ev, incL, Algebra.TensorProduct.lift_tmul]
  set ξ := xi incR ρ T (c.map incL) with hξ
  have h1 : ι₁ ξ = xi (PowerSeries.map f) ρ T (c.map C) := by
    have := map_xi (B := B) (ρ := ρ) (S := T) (ι₁ : A ⊗[Λ] Λ⟦X⟧ →+* A⟦X⟧) incR (c.map incL)
    rw [Annihilation.conds_map, i1, i2] at this; exact this
  have h2 : ∀ n, ev n ξ = xi (f.comp (e n)) ρ T c := fun n => by
    have := map_xi (B := B) (ρ := ρ) (S := T) (ev n : A ⊗[Λ] Λ⟦X⟧ →+* A) incR (c.map incL)
    rw [Annihilation.conds_map, v1, v2] at this
    rw [show c.map (RingHom.id A) = c from funext fun v => funext fun i => Finsupp.mapRange_id (c v i)] at this
    exact this
  obtain ⟨S, hS⟩ := TensorProduct.exists_finsupp_left ξ
  have s1 : ι₁ ξ = ∑ a ∈ S.support, C (id a) * PowerSeries.map f (S a) := by
    rw [hS, Finsupp.sum, map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    simp [ι₁, g₁, f₁, Algebra.TensorProduct.lift_tmul]; exact Or.inl rfl
  have s2 : ∀ n, ev n ξ = ∑ a ∈ S.support, id a * f (e n (S a)) := fun n => by
    rw [hS, Finsupp.sum, map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    simp [ev, eA, Algebra.TensorProduct.lift_tmul]; exact Or.inl rfl
  refine (core f hy inj eC ker S.support id (fun a => S a) (by rw [← s1, h1]; exact ne)).mono fun n hn => ?_
  rw [← h2, s2]; exact hn

end B

end ArtinAllFieldsProofs.RetractionZeroLocus.FamilySpecialization

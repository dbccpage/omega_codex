import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.IndependentFamilies
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.AlgebraicTransfer

noncomputable section

open Classical

namespace PadicSections.G.LinearDisjointnessTransfer

theorem eq_zero_of_linearIndependent_algebraMap {K E : Type} [Field K] [Field E] [Algebra K E] {n : ℕ} {Γ : Type} [Fintype Γ]
    (v : Fin n → Γ → K) (hv : LinearIndependent K v) (ω : Fin n → E)
    (h : ∀ γ, ∑ i, ω i * algebraMap K E (v i γ) = 0) : ω = 0 := by
  let W : Submodule K E := Submodule.span K (Set.range ω)
  haveI : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range ω)
  let b := Module.finBasis K W
  have hωW : ∀ i, ω i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hω : ∀ i, ω i = ∑ ρ, (b.repr ⟨ω i, hωW i⟩ ρ) • ((b ρ : W) : E) := by
    intro i
    have h2 := congrArg Subtype.val (b.sum_repr ⟨ω i, hωW i⟩)
    rw [Submodule.coe_sum] at h2
    simpa using h2.symm
  have hind : LinearIndependent K (fun ρ => ((b ρ : W) : E)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hc : ∀ ρ γ, ∑ i, b.repr ⟨ω i, hωW i⟩ ρ * v i γ = 0 := by
    intro ρ γ
    have h1 : ∑ ρ, (∑ i, b.repr ⟨ω i, hωW i⟩ ρ * v i γ) • ((b ρ : W) : E) = 0 := by
      rw [← h γ]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [hω i]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      ring
    exact (Fintype.linearIndependent_iff.1 hind) _ h1 ρ
  have hz : ∀ i ρ, b.repr ⟨ω i, hωW i⟩ ρ = 0 := by
    intro i ρ
    have := (Fintype.linearIndependent_iff.1 hv) (fun i => b.repr ⟨ω i, hωW i⟩ ρ) (by
      funext γ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hc ρ γ) i
    exact this
  funext i
  rw [hω i]
  simp [hz]

theorem alg_transfer {A B T U : Type} [Field A] [Field B] [CommRing T] [CommRing U] [Algebra T A]
    [Algebra U B] (f : A →+* B) (ψ : T →+* U) (hψ : Function.Injective ψ)
    (hcomm : ∀ r, algebraMap U B (ψ r) = f (algebraMap T A r)) {a : A} (ha : IsAlgebraic T a) :
    IsAlgebraic U (f a) := by
  obtain ⟨P, hP0, hP⟩ := ha
  refine ⟨P.map ψ, (Polynomial.map_ne_zero_iff hψ).2 hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap U B).comp ψ = f.comp (algebraMap T A) := RingHom.ext hcomm
  rw [this, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hP, map_zero]

theorem disj_gen {A Ω L0 : Type} [Field A] [Field Ω] [Field L0] [IsAlgClosed L0] [Algebra Ω A]
    [Algebra L0 Ω] [Algebra L0 A] [IsScalarTower L0 Ω A]
    (hΩ : ∀ a : A, IsAlgebraic Ω a → a ∈ Set.range (algebraMap Ω A))
    (J : Set A) (x₀ : A) (hx₀ : x₀ ∈ J) (hx₀' : x₀ ∉ Set.range (algebraMap Ω A))
    (hJ : ∀ y ∈ J, IsAlgebraic (Algebra.adjoin L0 ({x₀} : Set A)) y)
    {n : ℕ} (b : Fin n → A) (hb : ∀ i, b i ∈ IntermediateField.adjoin L0 J)
    (hli : LinearIndependent L0 b) (a : Fin n → Ω)
    (hab : ∑ i, algebraMap Ω A (a i) * b i = 0) : a = 0 := by
  let E1 : IntermediateField L0 A :=
    { (algebraMap Ω A).fieldRange with
      algebraMap_mem' := fun r => ⟨algebraMap L0 Ω r, (IsScalarTower.algebraMap_apply L0 Ω A r).symm⟩ }
  let E2 := IntermediateField.adjoin L0 J
  have : FaithfulSMul L0 Ω := (faithfulSMul_iff_algebraMap_injective L0 Ω).2 (algebraMap L0 Ω).injective
  obtain ⟨ι, tb, htb⟩ := exists_isTranscendenceBasis' L0 Ω
  let t : ι → E1 := fun j => ⟨algebraMap Ω A (tb j), ⟨tb j, rfl⟩⟩
  let s : Unit → E2 := fun _ => ⟨x₀, IntermediateField.subset_adjoin _ _ hx₀⟩
  have hrt : Set.range (fun j => (t j : A)) ⊆ (E1 : Set A) := by
    rintro _ ⟨j, rfl⟩
    exact (t j).2
  have hFr : PadicSections.G.DualOfLinearIndependent.Fr E1 E2 := by
    refine ⟨ι, Unit, t, s, ?_, ?_, ?_⟩
    · rw [← algebraicIndependent_equiv (Equiv.sumComm Unit ι)]
      have he : (Sum.elim (fun j => (t j : A)) (fun j => (s j : A))) ∘ (Equiv.sumComm Unit ι) =
          Sum.elim (fun j => (s j : A)) (fun j => (t j : A)) := by
        funext x
        cases x <;> rfl
      rw [he, AlgebraicIndependent.sumElim_iff]
      refine ⟨?_, ?_⟩
      · exact htb.1.map' (f := IsScalarTower.toAlgHom L0 Ω A) (algebraMap Ω A).injective
      · rw [algebraicIndependent_unique_type_iff]
        intro halg
        apply hx₀'
        apply hΩ
        refine PadicSections.G.isAlgebraic_of_range_le (U := Ω) (algebraMap Ω A).injective Subtype.val_injective ?_ halg
        intro r
        have hr : (r : A) ∈ E1 := (Algebra.adjoin_le hrt : Algebra.adjoin L0 _ ≤ E1.toSubalgebra) r.2
        obtain ⟨u, hu⟩ := hr
        exact ⟨u, hu⟩
    · intro y hy
      obtain ⟨ω, rfl⟩ := hy
      let S := Algebra.adjoin L0 (Set.range tb)
      let U := Algebra.adjoin L0 (Set.range fun j => (t j : A))
      have hmemU : ∀ r : S, algebraMap Ω A (r : Ω) ∈ U := by
        intro r
        have : algebraMap Ω A (r : Ω) ∈ Algebra.adjoin L0 (Set.range fun j => (t j : A)) := by
          have hmap := AlgHom.map_adjoin (IsScalarTower.toAlgHom L0 Ω A) (Set.range tb)
          have hr2 : (IsScalarTower.toAlgHom L0 Ω A) (r : Ω) ∈
              (Algebra.adjoin L0 (Set.range tb)).map (IsScalarTower.toAlgHom L0 Ω A) := ⟨r, r.2, rfl⟩
          rw [hmap] at hr2
          have hrange : (IsScalarTower.toAlgHom L0 Ω A) '' Set.range tb = Set.range fun j => (t j : A) := by
            ext z
            simp [t]
          rw [hrange] at hr2
          exact hr2
        exact this
      let ψ : S →+* U := ((algebraMap Ω A).comp (algebraMap S Ω)).codRestrict U.toSubring
        (fun r => hmemU r)
      have hψ : Function.Injective ψ := by
        intro r r' h
        apply Subtype.val_injective
        apply (algebraMap Ω A).injective
        exact congrArg Subtype.val h
      exact alg_transfer (algebraMap Ω A) ψ hψ (fun r => rfl) (htb.isAlgebraic.isAlgebraic ω)
    · intro y hy
      have hrs : Set.range (fun j => (s j : A)) = {x₀} := by
        ext z
        simp [s]
      rw [hrs]
      let K := IntermediateField.adjoin L0 ({x₀} : Set A)
      have hle : E2 ≤ (algebraicClosure K A).restrictScalars L0 := by
        apply IntermediateField.adjoin_le_iff.2
        intro z hz
        show z ∈ algebraicClosure K A
        rw [mem_algebraicClosure_iff]
        exact (IntermediateField.isAlgebraic_adjoin_iff).2 (hJ z hz)
      have := hle hy
      exact (IntermediateField.isAlgebraic_adjoin_iff).1 (mem_algebraicClosure_iff.1 this)
  have := PadicSections.G.DualOfLinearIndependent.li E1 E2 hFr (fun i => algebraMap Ω A (a i)) b (fun i => ⟨a i, rfl⟩) hb hli hab
  funext i
  show a i = 0
  exact (algebraMap Ω A).injective (by rw [this i, map_zero])

end PadicSections.G.LinearDisjointnessTransfer

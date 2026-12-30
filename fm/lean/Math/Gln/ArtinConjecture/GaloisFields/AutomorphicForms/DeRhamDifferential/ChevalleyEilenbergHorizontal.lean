import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.AlternatingForm
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
namespace ArtinGaloisProofs.drd
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

section props
variable {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}

theorem form_eq_zero_of_conj_invariant_arg {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ} {ω : Alt D V n} (hω : ω ∈ Om D j ρi U n) (X : Fin n → ComplexLieAlgebraCoordinates D)
    (m : Fin n) (hm : ∀ ι, X m (cj D ι) = X m ι) : ω X = 0 := hω.1 X ⟨m, hm⟩

theorem chevalleyEilenbergValue_zero_cons_compact (hE : IsArchimedeanExtension D j σ ρi) [FiniteDimensional ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)}
    (ω : Alt D V 0) (hω : ω ∈ Om D j ρi U 0) (A : ComplexLieAlgebraCoordinates D) (hA : ∀ ι, A (cj D ι) = A ι) (Y : Fin 0 → ComplexLieAlgebraCoordinates D)
    (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) : diagonalChevalleyEilenbergValue D j ρi 0 ω (Fin.cons A Y) ℓ x = 0 := by
  have hc := cartanC D j hE ω hω A hA Y x ℓ
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc
  unfold diagonalChevalleyEilenbergValue
  rw [Fin.sum_univ_one, show chevalleyEilenbergPairTerm D 0 ω (Fin.cons A Y) x = 0 from rfl, map_zero, add_zero]
  have e : Fin.removeNth 0 (Fin.cons A Y : Fin 1 → ComplexLieAlgebraCoordinates D) = Y := Subsingleton.elim _ _
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero]
  rw [e]; exact hc

theorem chevalleyEilenbergValue_succ_cons_compact (hE : IsArchimedeanExtension D j σ ρi) [FiniteDimensional ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)} {k : ℕ}
    (ω : Alt D V (k + 1)) (hω : ω ∈ Om D j ρi U (k + 1)) (A : ComplexLieAlgebraCoordinates D) (hA : ∀ ι, A (cj D ι) = A ι)
    (Y : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi (k + 1) ω (Fin.cons A Y) ℓ x = 0 := by
  have hc := cartanC D j hE ω hω A hA Y x ℓ
  have hcs : ∀ q : Fin (k + 1), ℓ (ω (Function.update Y q (complexLieBracket D A (Y q))) x) =
      (-1 : ℂ) ^ (q : ℕ) * ℓ (ω (Fin.cons (complexLieBracket D A (Y q)) (q.removeNth Y)) x) := by
    intro q
    rw [← Fin.insertNth_removeNth, AlternatingMap.map_insertNth]
    simp [zsmul_eq_mul]
    rfl
  have hT1 : (∑ i : Fin (k + 2), (-1 : ℂ) ^ (i : ℕ) * (dC D j (fun y => ℓ (ω (Fin.removeNth i (Fin.cons A Y : Fin (k + 2) → ComplexLieAlgebraCoordinates D)) y))
      ((Fin.cons A Y : Fin (k + 2) → ComplexLieAlgebraCoordinates D) i) x + dRho D ρi ((Fin.cons A Y : Fin (k + 2) → ComplexLieAlgebraCoordinates D) i)
      (ω (Fin.removeNth i (Fin.cons A Y : Fin (k + 2) → ComplexLieAlgebraCoordinates D)) x) ℓ)) = ∑ q : Fin (k + 1), (-1 : ℂ) ^ (q : ℕ) *
        ℓ (ω (Fin.cons (complexLieBracket D A (Y q)) (q.removeNth Y)) x) := by
    rw [Fin.sum_univ_succ]
    have h0 : ∀ q : Fin (k + 1), ω (Fin.removeNth q.succ (Fin.cons A Y : Fin (k + 2) → ComplexLieAlgebraCoordinates D)) = 0 := fun q =>
      form_eq_zero_of_conj_invariant_arg D j hω _ 0 (by intro ι; simp [Fin.removeNth_apply, hA])
    simp only [h0, Pi.zero_apply, map_zero, dC_zero_fun, dRho_zero_v D j hE, add_zero, mul_zero,
      Finset.sum_const_zero, Fin.val_zero, pow_zero, one_mul, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_zero]
    rw [hc]
    exact Finset.sum_congr rfl fun q _ => hcs q
  have hT2 : chevalleyEilenbergPairTerm D (k + 1) ω (Fin.cons A Y) x =
      -∑ q : Fin (k + 1), (-1 : ℂ) ^ (q : ℕ) • ω (Fin.cons (complexLieBracket D A (Y q)) (q.removeNth Y)) x := by
    simp only [chevalleyEilenbergPairTerm]
    rw [Fin.sum_univ_succ (n := k + 1)]
    apply (fun {a b c : V} (hb : b = 0) (ha : a = c) => (show a + b = c by rw [hb, add_zero, ha]))
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun m _ => ?_
      split_ifs with h
      · cases k with
        | zero =>
          exfalso
          have h1 := m.isLt
          have h2 : ((i.succ : Fin 2) : ℕ) < (m : ℕ) := h
          simp at h2; omega
        | succ k' =>
          have hne : ∀ h', (⟨(m : ℕ) - 1, h'⟩ : Fin (k' + 2)) ≠ 0 := by
            intro h' e
            have h2 : ((i.succ : Fin (k' + 3)) : ℕ) < (m : ℕ) := h
            have := congrArg Fin.val e
            simp at h2 this; omega
          rw [form_eq_zero_of_conj_invariant_arg D j hω _ (Fin.succ 0) ?_, Pi.zero_apply, smul_zero]
          intro ι
          simp only [Fin.cons_succ, Fin.removeNth_apply]
          rw [Fin.succAbove_ne_zero_zero (hne _)]
          simp [hA]
      · rfl
    · rw [Fin.sum_univ_succ (n := k + 1), if_neg (lt_irrefl _), zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [if_pos (Fin.succ_pos q)]
      have hq : ∀ h', (⟨((q.succ : Fin (k + 2)) : ℕ) - 1, h'⟩ : Fin (k + 1)) = q := fun h' => Fin.ext (by simp)
      rw [hq, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_zero, Fin.cons_succ]
      simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_succ, mul_neg_one, neg_smul]
  unfold diagonalChevalleyEilenbergValue
  rw [hT1, hT2]
  simp only [map_neg, map_sum, map_smul, smul_eq_mul]
  ring

theorem chevalleyEilenbergValue_eq_zero_of_compact_arg (hE : IsArchimedeanExtension D j σ ρi) [FiniteDimensional ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ}
    (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D)
    (hX : ∃ m, ∀ ι, X m (cj D ι) = X m ι) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j ρi n ω X ℓ x = 0 := by
  obtain ⟨m, hm⟩ := hX
  rw [← cA_apply_eq_chevalleyEilenbergValue D j hE ω hω, ← Fin.insertNth_self_removeNth m X, AlternatingMap.map_insertNth, cA_apply_eq_chevalleyEilenbergValue]
  have : diagonalChevalleyEilenbergValue D j ρi n ω (Fin.cons (X m) (m.removeNth X)) ℓ x = 0 := by
    cases n with
    | zero => exact chevalleyEilenbergValue_zero_cons_compact D j hE ω hω (X m) hm _ ℓ x
    | succ k => exact chevalleyEilenbergValue_succ_cons_compact D j hE ω hω (X m) hm _ ℓ x
  exact (congrArg _ this).trans (smul_zero _)

end props

end ArtinGaloisProofs.drd

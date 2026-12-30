import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.QuadraticRankTwo.UnitsAtP
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.QuadraticRankTwo.LogarithmBasis

set_option autoImplicit false

open scoped NumberField
open IsDedekindDomain NumberField WeilDeligneTheory.F PhiModuleTheory.PadicCompletionRank

noncomputable section
namespace ArtinGaloisProofs.b1_rank2

theorem locDim : LocDim := by
  intro L _ _ p _ w h
  let _ := completionPadicAlgebra h
  have hfd : FiniteDimensional ℚ_[p] (FinitePlaceCompletion w) := (fin_rank h).1
  have : ContinuousSMul ℚ_[p] (FinitePlaceCompletion w) := continuousSMul_of_algebraMap _ _ (phi_cont h)
  have : CharZero (FinitePlaceCompletion w) := charZero_of_injective_algebraMap (algebraMap ℚ_[p] (FinitePlaceCompletion w)).injective
  obtain ⟨U, Lg, hU, -, hn1, hLn, d⟩ := exists_log' (F := FinitePlaceCompletion w) (p := p)
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    (Valued.toNormedField.norm_lt_one_iff.2 (by simpa using phi_l h))
  have top : ⊤ ≤ Submodule.span ℚ_[p] (Set.range fun u : U => (Lg u).toAdd) := fun y _ =>
    closure_minimal (by
      rintro y ⟨u, k, e⟩
      have hk : ((p : ℚ_[p]) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      refine (Submodule.smul_mem_iff _ hk).1 (Submodule.subset_span ⟨u, ?_⟩)
      show (Lg u).toAdd = _
      rw [e, Algebra.smul_def, map_pow, map_natCast])
      (Submodule.closed_of_finiteDimensional (Submodule.span ℚ_[p] _)) (d y)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin (Module.finrank ℚ_[p] (FinitePlaceCompletion w))) ℚ_[p] (FinitePlaceCompletion w),
      Set.range b ⊆ Set.range (fun u : U => (Lg u).toAdd) :=
    ⟨(Module.Basis.ofSpan top).reindex ((Module.Basis.ofSpan top).indexEquiv (Module.finBasis _ _)), by
      rw [Module.Basis.range_reindex]; exact Module.Basis.ofSpan_subset top⟩
  choose u hu using fun i => hb ⟨i, rfl⟩
  refine ⟨fun j => (u j : (FinitePlaceCompletion w)ˣ), fun j => ?_, fun f hadd hc h0 x hx => ?_⟩
  · have := hn1 _ (u j).2
    exact le_antisymm (Valued.toNormedField.norm_le_one_iff.1 this.le) (Valued.toNormedField.one_le_norm_iff.1 this.ge)
  have hUf : ∀ y : U, f y = 0 := core U Lg hn1 hLn b u hu f hadd hc h0
  have f1 : f 1 = 0 := by
    have := hadd 1 1
    rw [one_mul] at this
    simpa using this
  have fpow : ∀ (y : (FinitePlaceCompletion w)ˣ) (k : ℕ), f (y ^ k) = k * f y := by
    intro y k
    induction k with
    | zero => simp [f1]
    | succ k ih => rw [pow_succ, hadd, ih]; push_cast; ring
  obtain ⟨U', -, hfi, hUV⟩ := exists_isOpen_finiteIndex_inf_units_le hU
  have h1 : x ^ U'.index ∈ U' := Subgroup.pow_index_mem U' x
  have h2 : x ^ U'.index ∈ CompletionUnits w := pow_mem (mem_completionUnits_iff_valued.2 hx) _
  have := hUf ⟨_, hUV _ h1 h2⟩
  rw [fpow] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)

end ArtinGaloisProofs.b1_rank2

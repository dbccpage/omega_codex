import Mathlib
noncomputable section
open Classical Polynomial Module
namespace PadicSections.G.FunctionFieldLanglands.B2
section
variable {V : Type} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V)

theorem eq_zero_of_nilpotent_of_commute_adjoint (hs : ∀ u v, B u v = B v u) (ha : ∀ u, B u u = 0 → u = 0) (N N' : End ℚ V)
    (hc : Commute N N') (had : ∀ u v, B (N u) v = B u (N' v)) (n : ℕ) (hn : N ^ n = 0) : N = 0 := by
  have h1 : ∀ u, N u = 0 → N' u = 0 := fun u hu => ha _ (by
    have : N (N' u) = N' (N u) := LinearMap.congr_fun hc.eq u
    rw [← had, this, hu]; simp)
  have h2 : ∀ u, N (N u) = 0 → N u = 0 := fun u hu => ha _ (by rw [had, h1 _ hu]; simp)
  have h3 : ∀ n u, (N ^ n) u = 0 → N u = 0 := by
    intro n
    induction n with
    | zero => intro u hu; simp at hu; simp [hu]
    | succ n ih => intro u hu; rw [pow_succ] at hu; exact h2 _ (ih _ hu)
  ext u
  exact h3 n u (by simp [hn])

theorem exists_squarefree_aeval_eq_zero_of_normal [FiniteDimensional ℚ V] (hs : ∀ u v, B u v = B v u) (ha : ∀ u, B u u = 0 → u = 0)
    (f f' : End ℚ V) (hc : Commute f f') (had : ∀ u v, B (f u) v = B u (f' v)) :
    ∃ p : ℚ[X], Squarefree p ∧ aeval f p = 0 := by
  obtain ⟨y, n, hy, -, z, hz⟩ := exists_squarefree_dvd_pow_of_ne_zero (LinearMap.charpoly_monic f).ne_zero
  have hp : ∀ (k : ℕ) u v, B ((f ^ k) u) v = B u ((f' ^ k) v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro u v; rw [pow_succ, pow_succ', End.mul_apply, End.mul_apply, ih, had]
  have hq : ∀ (p : ℚ[X]) u v, B (aeval f p u) v = B u (aeval f' p v) := by
    intro p u v
    induction p using Polynomial.induction_on' with
    | add p q a b => simp [a, b]
    | monomial k a => simp [aeval_monomial, hp]
  have hcc : ∀ (a b : End ℚ V) (p : ℚ[X]), Commute a b → Commute a (aeval b p) := by
    intro a b p h
    induction p using Polynomial.induction_on' with
    | add p q a b => rw [map_add]; exact a.add_right b
    | monomial k c =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_right c a).mul_right (h.pow_right k)
  refine ⟨y, hy, eq_zero_of_nilpotent_of_commute_adjoint B hs ha _ (aeval f' y) (hcc _ _ _ (hcc _ _ _ hc.symm).symm) (hq y) n ?_⟩
  rw [← map_pow, hz, map_mul, LinearMap.aeval_self_charpoly, zero_mul]

variable {Om W : Type} [Field Om] [CharZero Om] [IsAlgClosed Om] [AddCommGroup W] [Module Om W]

theorem exists_simultaneous_eigenbasis_of_squarefree [FiniteDimensional Om W] {J : Type} (φ : V →+ W)
    (hφ : Submodule.span Om (Set.range φ) = ⊤) (f : J → End ℚ V) (g : J → End Om W)
    (hi : ∀ j u, g j (φ u) = φ (f j u)) (hc : ∀ i j, Commute (f i) (f j))
    (hp : ∀ j, ∃ p : ℚ[X], Squarefree p ∧ aeval (f j) p = 0) :
    ∃ (n : ℕ) (b : Basis (Fin n) Om W) (la : Fin n → J → Om), ∀ a j, g j (b a) = la a j • b a := by
  have hss : ∀ j, (g j).IsSemisimple := by
    intro j
    obtain ⟨p, h1, h2⟩ := hp j
    have hk : ∀ (k : ℕ) u, (g j ^ k) (φ u) = φ ((f j ^ k) u) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => intro u; rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, hi, ih]
    have hq : ∀ (p : ℚ[X]) u, aeval (g j) (p.map (algebraMap ℚ Om)) (φ u) = φ (aeval (f j) p u) := by
      intro p u
      induction p using Polynomial.induction_on' with
      | add p q a b => simp only [Polynomial.map_add, map_add, LinearMap.add_apply, a, b]
      | monomial k a =>
        have := map_ratCast_smul φ ℚ Om a ((f j ^ k) u)
        rw [Rat.cast_id] at this
        rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial]
        simp [hk, this]
    refine End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := p.map (algebraMap ℚ Om)) ((PerfectField.separable_iff_squarefree.2 h1).map).squarefree ?_
    refine LinearMap.ext_on_range hφ fun u => ?_
    rw [hq, h2]; simp
  have hcg : ∀ i j, Commute (g i) (g j) := fun i j => by
    refine LinearMap.ext_on_range hφ fun u => ?_
    have : f i (f j u) = f j (f i u) := LinearMap.congr_fun (hc i j).eq u
    simp only [End.mul_apply, hi, this]
  have ht := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute g
    (fun i j _ => hcg i j) (fun i => End.iSup_maxGenEigenspace_eq_top _)
  have hsp : ⊤ ≤ Submodule.span Om {x : W | ∃ χ : J → Om, ∀ j, g j x = χ j • x} := by
    rw [← ht]
    refine iSup_le fun χ x hx => Submodule.subset_span ⟨χ, fun j => ?_⟩
    have := (Submodule.mem_iInf _).1 hx j
    rwa [(hss j).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, End.mem_eigenspace_iff] at this
  have b0 := Basis.ofSpan_subset hsp
  let b := (Basis.ofSpan hsp).reindex ((Basis.ofSpan hsp).indexEquiv (Module.finBasis Om W))
  have hb : ∀ a, ∃ χ : J → Om, ∀ j, g j (b a) = χ j • b a := fun a =>
    b0 ⟨_, (Basis.reindex_apply _ _ a).symm⟩
  choose la hla using hb
  exact ⟨_, b, la, hla⟩
end
end PadicSections.G.FunctionFieldLanglands.B2

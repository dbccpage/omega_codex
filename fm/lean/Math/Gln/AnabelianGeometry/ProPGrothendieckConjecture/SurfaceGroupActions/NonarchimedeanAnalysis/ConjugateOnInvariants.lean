import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
section
variable {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [Field E] [CharZero E]
theorem homs_conjugate_of_agree_on_invariants (R : Subring Ω) (hR : ∀ s : Ω ≃ₐ[K] Ω, ∀ x ∈ R, s x ∈ R) (φ ψ : R →+* E) (h : ∀ x : R, (∀ s : Ω ≃ₐ[K] Ω, s x = x) → ψ x = φ x) :
    ∃ s : Ω ≃ₐ[K] Ω, ∀ x : R, ψ x = φ ⟨s x, hR s x x.2⟩ := by
  let a : (Ω ≃ₐ[K] Ω) → R →+* R := fun s => (s : Ω →+* Ω).restrict R R (hR s)
  have am : ∀ s u x, a s (a u x) = a (s * u) x := fun s u x => rfl
  have a1 : ∀ x, a 1 x = x := fun x => rfl
  have fin : ∀ x : R, (Set.range fun s => a s x).Finite := fun x => by
    obtain ⟨p, p0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x.1
    refine ((p.rootSet_finite Ω).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
    rintro _ ⟨s, rfl⟩
    change s x.1 ∈ p.rootSet Ω
    rw [mem_rootSet_of_ne p0, aeval_algEquiv, AlgHom.comp_apply, hp, map_zero]
  let Z : R → Set (Ω ≃ₐ[K] Ω) := fun x => {s | ψ x = φ (a s x)}
  have ne : ∀ x, (Z x).Nonempty := fun x => by
    let P : R[X] := ∏ y ∈ (fin x).toFinset, (X - C y)
    have st : ∀ s, ∀ y ∈ (fin x).toFinset, a s y ∈ (fin x).toFinset := fun s y m => by
      rw [Set.Finite.mem_toFinset] at m ⊢
      obtain ⟨u, rfl⟩ := m; exact ⟨s * u, rfl⟩
    have inv : ∀ s, P.map (a s) = P := fun s => by
      simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      exact Finset.prod_nbij' (a s) (a s⁻¹) (st s) (st s⁻¹) (fun y _ => by rw [am, inv_mul_cancel, a1]) (fun y _ => by rw [am, mul_inv_cancel, a1]) fun _ _ => rfl
    have e : P.map ψ = P.map φ := by
      ext i
      rw [coeff_map, coeff_map]
      refine h _ fun s => ?_
      have := congrArg (fun Q : R[X] => (Q.coeff i).1) (inv s)
      simp only [coeff_map] at this
      exact this
    have e := congrArg (eval (ψ x)) e
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C] at e
    rw [Finset.prod_eq_zero (f := fun y => ψ x - ψ y) (i := x) ((fin x).mem_toFinset.2 ⟨1, rfl⟩) (sub_self _)] at e
    obtain ⟨y, m, e⟩ := Finset.prod_eq_zero_iff.1 e.symm
    obtain ⟨s, rfl⟩ := (fin x).mem_toFinset.1 m
    exact ⟨s, sub_eq_zero.1 e⟩
  have cl : ∀ x, IsClosed (Z x) := fun x => by
    refine ⟨isOpen_iff_forall_mem_open.2 fun s m => ⟨(fun u => s⁻¹ * u) ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[K] Ω) x.1), fun u o => ?_,
      (stabilizer_isOpen_of_isIntegral x.1).preimage (continuous_const.mul continuous_id), by simp⟩⟩
    have o : a (s⁻¹ * u) x = x := Subtype.ext o
    have : a u x = a s x := by conv_rhs => rw [← o, am, mul_inv_cancel_left]
    change ¬ ψ x = φ (a u x)
    rw [this]; exact m
  have di : Directed (· ⊇ ·) Z := fun x y => by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective (Nat.cast_injective (R := E))).exists_notMem_finite
      ((fin x).image2 (fun u v => -(ψ x - φ u) / (ψ y - φ v)) (fin y))
    have k : ∀ s ∈ Z (x + n * y), s ∈ Z x ∧ s ∈ Z y := fun s m => by
      have m : ψ (x + n * y) = φ (a s (x + n * y)) := m
      simp only [map_add, map_mul, map_natCast] at m
      have o : ψ y = φ (a s y) := by
        by_contra o
        refine hn ⟨_, ⟨s, rfl⟩, _, ⟨s, rfl⟩, ?_⟩
        simp only
        rw [div_eq_iff (sub_ne_zero.2 o)]; linear_combination -m
      rw [o] at m
      exact ⟨add_right_cancel m, o⟩
    exact ⟨x + n * y, fun s m => (k s m).1, fun s m => (k s m).2⟩
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z di ne (fun x => (cl x).isCompact) cl
  exact ⟨s, fun x => Set.mem_iInter.1 hs x⟩
end
end ProPGrothendieck.SurfaceActionLimitTower.A

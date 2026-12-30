import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.RationalPoints

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix MvPolynomial

section
variable {K : Type} [Field K] {g : ℕ}

def symplecticSubstitution : (Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g) → MvPolynomial ((Fin g ⊕ Fin g) ⊕ ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g))) K :=
  Sum.elim (fun k => X (.inl k)) fun k =>
    mu (fun j => X (.inl j)) (fun j => X (.inr (.inl j))) * X (.inr (.inr k)) -
      mu (fun j => X (.inl j)) (fun j => X (.inr (.inr j))) * X (.inr (.inl k))

theorem sz_eval_bind (z : (Fin g ⊕ Fin g) ⊕ ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) → K)
    (P : MvPolynomial ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) K) :
    eval z (bind₁ symplecticSubstitution P) = eval (Sum.elim (fun k => z (.inl k))
      (mu (fun j => z (.inl j)) (fun j => z (.inr (.inl j))) • (fun k => z (.inr (.inr k))) -
        mu (fun j => z (.inl j)) (fun j => z (.inr (.inr j))) • (fun k => z (.inr (.inl k))))) P := by
  have e : eval z (bind₁ symplecticSubstitution P) = eval (fun i => eval z (symplecticSubstitution i)) P := eval₂Hom_bind₁ (RingHom.id K) z symplecticSubstitution P
  rw [e]; refine congrArg (fun f => eval f P) ?_; funext i
  cases i with
  | inl k => simp [symplecticSubstitution]
  | inr k => simp [symplecticSubstitution, sz_mu_map (eval z), Function.comp_def]

theorem sz_dual (x : Fin g ⊕ Fin g → K) (k : Fin g ⊕ Fin g) (hk : x k ≠ 0) : ∃ β, mu x β = 1 := by
  cases k with
  | inl i => exact ⟨Pi.single (.inr i) (x (.inl i))⁻¹, by simp [mu, Pi.single_apply, hk]⟩
  | inr i => exact ⟨Pi.single (.inl i) (-(x (.inr i))⁻¹), by simp [mu, Pi.single_apply, hk]⟩
end

theorem sz_main (sp : HandleSymplecticLieAlgebra) : NeighbourhoodOrbitsDense := by
  intro p _ g o η P hη H
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hη (Padic.norm_p_lt_one (p := p))
  have Hr := fun n u hu => sz_rat (M := M) sp η P hM.le H n u hu
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let s : (Fin g ⊕ Fin g) ⊕ ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) → Set ℂ_[p] :=
    Sum.elim (fun k => Set.range fun t : ℤ => algebraMap ℚ_[p] ℂ_[p] (nearBasisCoordinate p o M k t))
      fun _ => Set.range fun t : ℤ => (t : ℂ_[p])
  have hs : ∀ i, (s i).Infinite := by
    intro i
    cases i with
    | inl k =>
      refine Set.infinite_range_of_injective fun t1 t2 h => ?_
      have h' := (algebraMap ℚ_[p] ℂ_[p]).injective h
      simp only [nearBasisCoordinate, add_right_inj] at h'
      have h'' := mul_left_cancel₀ (pow_ne_zero M hp0) h'
      split_ifs at h'' <;> simpa [hp0] using h''
    | inr _ => exact Set.infinite_range_of_injective Int.cast_injective
  have hQ : bind₁ (symplecticSubstitution (K := ℂ_[p])) P = 0 := by
    refine funext_set s hs fun z hz => ?_
    have h1 : ∀ k, ∃ t : ℤ, algebraMap ℚ_[p] ℂ_[p] (nearBasisCoordinate p o M k t) = z (.inl k) := fun k => hz (.inl k) trivial
    have h2 : ∀ k, ∃ t : ℤ, (t : ℂ_[p]) = z (.inr (.inl k)) := fun k => hz (.inr (.inl k)) trivial
    have h3 : ∀ k, ∃ t : ℤ, (t : ℂ_[p]) = z (.inr (.inr k)) := fun k => hz (.inr (.inr k)) trivial
    choose n hn using h1
    choose nb hnb using h2
    choose nw hnw using h3
    set x := nearBasisPoint p o M n with hxdef
    set β : Fin g ⊕ Fin g → ℚ_[p] := fun k => (nb k : ℚ_[p]) with hβ
    set w : Fin g ⊕ Fin g → ℚ_[p] := fun k => (nw k : ℚ_[p]) with hw
    have ex : (fun k => z (.inl k)) = algebraMap ℚ_[p] ℂ_[p] ∘ x := by funext k; rw [← hn]; rfl
    have eb : (fun k => z (.inr (.inl k))) = algebraMap ℚ_[p] ℂ_[p] ∘ β := by funext k; rw [← hnb]; simp [hβ]
    have ew : (fun k => z (.inr (.inr k))) = algebraMap ℚ_[p] ℂ_[p] ∘ w := by funext k; rw [← hnw]; simp [hw]
    have hu : mu x (mu x β • w - mu x w • β) = 0 := by
      rw [sz_mu_sub_right, sz_mu_smul_right, sz_mu_smul_right]; ring
    rw [sz_eval_bind, ex, eb, ew, ← sz_mu_map (algebraMap ℚ_[p] ℂ_[p]) x β,
      ← sz_mu_map (algebraMap ℚ_[p] ℂ_[p]) x w, map_zero]
    refine Eq.trans ?_ (Hr n _ hu)
    refine congrArg (fun f => eval f P) ?_
    funext i
    cases i with
    | inl k => rfl
    | inr k => simp [Algebra.smul_def]
  have hne : ∀ x u : Fin g ⊕ Fin g → ℂ_[p], x ≠ 0 → mu x u = 0 → P.eval (Sum.elim x u) = 0 := by
    intro x u hx hxu
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    obtain ⟨β, hβ⟩ := sz_dual x k hk
    have := congrArg (eval (Sum.elim x (Sum.elim β u))) hQ
    rw [sz_eval_bind, map_zero] at this
    simp only [Sum.elim_inl, Sum.elim_inr, hβ, hxu, one_smul, zero_smul, sub_zero] at this
    exact this
  intro x u hxu
  by_cases hx : x = 0
  · subst hx
    obtain ⟨x', hx'0, hx'u⟩ : ∃ x' : Fin g ⊕ Fin g → ℂ_[p], x' ≠ 0 ∧ mu x' u = 0 := by
      by_cases hu0 : u = 0
      · refine ⟨Pi.single (.inl o) 1, fun h' => ?_, by rw [hu0]; simp [mu]⟩
        have := congrFun h' (.inl o); simp at this
      · exact ⟨u, hu0, sz_mu_self u⟩
    have hf : Continuous fun t : ℂ_[p] => P.eval (Sum.elim (t • x') u) :=
      (continuous_eval P).comp (continuous_pi fun j => by
        cases j with
        | inl k => (simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; fun_prop)
        | inr k => exact continuous_const)
    have hz : ∀ t ∈ ({0}ᶜ : Set ℂ_[p]), P.eval (Sum.elim (t • x') u) = 0 := fun t ht =>
      hne _ u (smul_ne_zero ht hx'0) (by rw [sz_mu_smul_left, hx'u, mul_zero])
    have hcl := (isClosed_eq hf continuous_const).closure_subset_iff.mpr hz
    rw [(dense_compl_singleton (0 : ℂ_[p])).closure_eq] at hcl
    have := hcl (Set.mem_univ 0)
    simpa using this
  · exact hne x u hx hxu
end ProPGrothendieck.SurfaceGroupOuterActions.A

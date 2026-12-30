import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalLineStatements

namespace ProPGrothendieck.SO.A
open Polynomial Matrix Module
theorem weightLemma_holds : LocallyFiniteLineConnections := by
  classical
  intro k _ _ _ r ρ B D hρ hD
  let δ : End k (Fin r → k[X]) := derivative.compLeft _ + B.mulVecLin.restrictScalars k
  have le (c : k) (f : k[X]) (x) : (δ - c • 1) (f • x) = derivative f • x + f • (δ - c • 1) x := _root_.funext fun a => by simp [δ, mulVec_smul, smul_eq_C_mul]; ring
  let E := {x | (∃ c : k, (δ - c • 1) x = 0) ∧ ∃ ν, ∀ a, x a ≠ 0 → ρ a = ν}
  have e1 (c : k) (x) (h : (δ - c • 1) x = 0) : x ∈ Submodule.span k[X] E := by
    rw [show x = ∑ ν ∈ Finset.univ.image ρ, fun a => if ρ a = ν then x a else 0 from _root_.funext fun a => by simp]
    refine sum_mem fun ν _ => Submodule.subset_span ⟨⟨c, _root_.funext fun a => ?_⟩, ν, by simp +contextual⟩
    have : ∑ b, B a b * (if ρ b = ν then x b else 0) = if ρ a = ν then ∑ b, B a b * x b else 0 := by
      rw [← Finset.sum_const_zero (s := .univ (α := Fin r)), ← Finset.sum_ite_irrel]
      exact Finset.sum_congr rfl fun b _ => (em (B a b = 0)).elim (by simp [·]) fun o => by simp [hρ a b o]
    replace h := congrFun h a
    simp only [δ, LinearMap.sub_apply, LinearMap.add_apply, Pi.sub_apply, Pi.add_apply, LinearMap.compLeft_apply, Function.comp, LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec, dotProduct, this,
      LinearMap.smul_apply, End.one_apply, Pi.smul_apply] at h ⊢
    split_ifs <;> simp [h]
  have e2 (c : k) (n : ℕ) : ∀ x, ((δ - c • 1) ^ n) x = 0 → x ∈ Submodule.span k[X] {x | (δ - c • 1) x = 0} := by
    induction n with
    | zero => exact fun x (h : x = 0) => by rw [h]; exact zero_mem _
    | succ n I =>
      intro x h
      obtain ⟨m, f, y, e⟩ := Submodule.mem_span_set'.1 (I _ (by rwa [pow_succ] at h))
      choose F hF using fun f : k[X] => show ∃ F, derivative F = f from ⟨f.sum fun i a => monomial (i + 1) (a / (i + 1)), by
        simpa [Polynomial.sum, div_mul_cancel₀, Nat.cast_add_one_ne_zero] using f.as_sum_support.symm⟩
      rw [← sub_add_cancel x (∑ i, F (f i) • (y i).1)]
      exact add_mem (Submodule.subset_span (by simp only [Set.mem_ofPred_eq, map_sub, map_sum, le, hF, show ∀ i, (δ - c • 1) (y i).1 = 0 from fun i => (y i).2, smul_zero, add_zero, e, sub_self]))
        (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (y i).2))
  have e3 : ⊤ ≤ Submodule.span k[X] E := (Pi.basisFun _ _).span_eq.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun b => by
    let W := Submodule.span k (Set.range fun N : ℕ => (δ ^ N) (Pi.basisFun k[X] _ b))
    have : FiniteDimensional k W := have := Module.Finite.equiv (degreeLTEquiv k (D + 1)).symm
      Submodule.finiteDimensional_of_le (S₂ := LinearMap.range ((degreeLT k (D + 1)).subtype.compLeft _)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun N => ⟨fun a => ⟨_, mem_degreeLT.2
        (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (Nat.lt_succ_of_le (hD N a b))))⟩, by
          induction N with
          | zero => exact _root_.funext fun a => by simp [one_apply, Pi.single_apply]
          | succ N I => simp only [pow_succ', End.mul_apply, ← I, Function.iterate_succ_apply']; rfl⟩))
    have w : ∀ x ∈ W, δ x ∈ W := show W ≤ W.comap δ from Submodule.span_le.2 (Set.range_subset_iff.2 fun N => show δ _ ∈ W from Submodule.subset_span ⟨N + 1, by simp [pow_succ']⟩)
    refine (End.iSup_maxGenEigenspace_eq_top (δ.restrict w)).ge.trans (iSup_le fun c x m => ?_ : _ ≤ ((Submodule.span k[X] E).restrictScalars k).comap W.subtype) (Submodule.mem_top (x := ⟨_, Submodule.subset_span ⟨0, rfl⟩⟩))
    rw [End.maxGenEigenspace, End.genEigenspace_restrict] at m
    exact ((End.mem_maxGenEigenspace ..).1 m).elim fun n h => Submodule.span_le.2 (e1 c) (e2 c n _ h)))
  obtain ⟨S, s1, s2, s3⟩ := exists_linearIndependent k E
  choose c hc using fun x : S => (s1 x.2).1
  choose ν hν using fun x : S => (s1 x.2).2
  have li : LinearIndependent k[X] (Subtype.val : S → _) := linearIndependent_iff'.2 fun s f h => by
    generalize e : ∑ i ∈ s, (if f i = 0 then 0 else (f i).natDegree + 1) = n
    induction n using Nat.strong_induction_on generalizing f with
    | _ n I =>
      by_contra! o
      obtain ⟨j, j1, j0⟩ := o
      have dg (i) : (if derivative (f i) + C (c i - c j) * f i = 0 then 0 else (derivative (f i) + C (c i - c j) * f i).natDegree + 1) ≤ if f i = 0 then 0 else (f i).natDegree + 1 := by
        have := natDegree_add_le_of_degree_le ((natDegree_derivative_le (f i)).trans (Nat.sub_le ..)) (natDegree_C_mul_le (c i - c j) (f i))
        split_ifs with a b b <;> simp_all
      have z := I _ (e ▸ Finset.sum_lt_sum (fun i _ => dg i) ⟨j, j1, by
        simp only [sub_self, map_zero, zero_mul, add_zero, if_neg j0]
        split_ifs with a
        exacts [Nat.succ_pos _, Nat.succ_lt_succ (natDegree_derivative_lt fun o => a (derivative_of_natDegree_zero o))]⟩) _ (by
        rw [← map_zero (δ - c j • 1), ← h, map_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [le, show (δ - c j • 1) i.1 = (δ - c i • 1) i.1 + C (c i - c j) • i.1 from _root_.funext fun a => by simp [smul_eq_C_mul]; ring, hc, zero_add, add_smul, mul_comm, mul_smul]) rfl
      have q (i) (m : i ∈ s) : f i = C ((f i).coeff 0) := eq_C_of_natDegree_eq_zero (by_contra fun o => (em (c i - c j = 0)).elim (fun u => o (natDegree_eq_zero_of_derivative_eq_zero (by simpa [u] using z i m))) fun u =>
        (natDegree_derivative_lt o).ne (by rw [eq_neg_of_add_eq_zero_left (z i m), natDegree_neg, natDegree_C_mul u]))
      exact j0 (by rw [q j j1, linearIndependent_iff'.1 s3 s (fun i => (f i).coeff 0) ((Finset.sum_congr rfl fun i m => _root_.funext fun a => by rw [q i m]; simp [smul_eq_C_mul]).trans h) j j1, map_zero])
  let b := Basis.mk li (e3.trans (Submodule.span_le.2 fun x m => Subtype.range_coe.symm ▸ Submodule.span_subset_span k _ _ (s2.ge (Submodule.subset_span m))))
  let e := b.indexEquiv (Pi.basisFun _ _)
  have g : (Pi.basisFun k[X] _).toMatrix (b.reindex e) = .of fun a i => (e.symm i).1 a := Matrix.ext fun a i => by simp [Basis.toMatrix_apply, b]
  refine ⟨.of fun a i => (e.symm i).1 a, c ∘ e.symm, ν ∘ e.symm, g ▸ @isUnit_of_invertible _ _ _ (Basis.invertibleToMatrix ..), Matrix.ext fun a i => ?_, fun a i => hν _ a⟩
  simpa [δ, mul_apply, mulVec, dotProduct, diagonal_apply, sub_eq_zero, smul_eq_C_mul, mul_comm] using congrFun (hc (e.symm i)) a
end ProPGrothendieck.SO.A

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TwistedPolynomialFunctions.PolynomialFunctions

namespace AbsoluteGrothendieck.UniformWeights.TwistedPolynomialFunctions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.UniformWeights AbsoluteGrothendieck.UniformWeights.Jet
noncomputable section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] {m : ℕ} {φ : Fin m → V → ℂ_[p]}

def tw_Rep (φ : Fin m → V → ℂ_[p]) (g : V → ℂ_[p]) (Q : V → (Fin m → ℂ_[p]) → ℂ_[p]) : Prop :=
  (∀ y, Q y ∈ tw_Pi p m) ∧ ∀ y v, g (v * y) - g v = Q y (tw_pt φ v)

theorem tw_rep_ex {g : V → ℂ_[p]} (hg : ∀ y : V, (fun v : V => g (v * y) - g v) ∈ PolynomialFunctionAlgebra p φ) :
    ∃ Q, tw_Rep φ g Q := by
  choose Q h1 h2 using fun y => exists_polynomial_map_of_mem_polynomial_functions φ _ (hg y)
  exact ⟨Q, h1, h2⟩

variable (hφ : ∀ i u v, φ i (u * v) = φ i u + φ i v) (hli : LinearIndependent ℂ_[p] φ)
  {g : V → ℂ_[p]} {Q : V → (Fin m → ℂ_[p]) → ℂ_[p]}
include hφ hli

theorem polynomial_representation_cocycle (h : tw_Rep φ g Q) (v y : V) (x : Fin m → ℂ_[p]) :
    Q (v * y) x = Q y (tw_pt φ v + x) + Q v x := by
  refine tw_eq hφ hli (h.1 _) ((tw_Pi p m).add_mem (tw_sh (h.1 y) (tw_pt φ v)) (h.1 v)) (fun w => ?_) x
  show Q (v * y) (tw_pt φ w) = Q y (tw_pt φ v + tw_pt φ w) + Q v (tw_pt φ w)
  rw [add_comm (tw_pt φ v), ← tw_F_mul hφ, ← h.2, ← h.2, ← h.2, mul_assoc]
  ring

theorem tw_rep_sh (h : tw_Rep φ g Q) (α : Fin m → ℂ_[p]) :
    tw_Rep φ (fun y => Q y α) fun y x => Q y (α + x) :=
  ⟨fun y => tw_sh (h.1 y) α, fun y v => by
    show Q (v * y) α - Q v α = Q y (α + tw_pt φ v)
    rw [polynomial_representation_cocycle hφ hli h, add_comm α]; ring⟩

theorem tw_eig (h : tw_Rep φ g Q) (r : V → V) (hr : ∀ u v, r (u * v) = r u * r v) (S T : ℂ_[p] →+* ℂ_[p])
    (hTS : ∀ x, T (S x) = x) (κ α : Fin m → ℂ_[p]) (hκ : ∀ i, T (κ i) = κ i)
    (hE : ∀ i v, φ i (r v) = κ i * S (φ i v)) (c : V) (hc : ∀ i, φ i c = κ i * S (α i) - α i) (lam : ℂ_[p])
    (hg : (fun v => T (g (r v)) - lam * g v) ∈ PolynomialFunctionAlgebra p φ) :
    (fun v => T (Q (c * r v * c⁻¹) α) - lam * Q v α) ∈ PolynomialFunctionAlgebra p φ := by
  obtain ⟨R, hR, hRe⟩ := exists_polynomial_map_of_mem_polynomial_functions φ _ hg
  have key : ∀ y x, T (Q (r y) fun i => κ i * S (x i)) - lam * Q y x = R (tw_pt φ y + x) - R x := by
    intro y x
    have m1 : (fun x : Fin m → ℂ_[p] => T (Q (r y) fun i => κ i * S (x i))) ∈ tw_Pi p m :=
      tw_pull _ _ (fun (x : Fin m → ℂ_[p]) i => κ i * S (x i)) T (fun k => by
        simpa [hκ, hTS] using tw_lin (fun (i : Fin m) (x : Fin m → ℂ_[p]) => x i) k 0 (κ k)) _ (h.1 _)
    refine tw_eq hφ hli ((tw_Pi p m).sub_mem m1 ((tw_Pi p m).smul_mem (h.1 y) lam))
      ((tw_Pi p m).sub_mem (tw_sh hR (tw_pt φ y)) hR) (fun v => ?_) x
    show T (Q (r y) fun i => κ i * S (φ i v)) - lam * Q y (tw_pt φ v) =
      R (tw_pt φ y + tw_pt φ v) - R (tw_pt φ v)
    have e : (fun i => κ i * S (φ i v)) = tw_pt φ (r v) := funext fun i => (hE i v).symm
    rw [e, add_comm (tw_pt φ y), ← tw_F_mul hφ, ← h.2, ← h.2, ← hRe, ← hRe, ← hr, map_sub]
    ring
  have eα : tw_pt φ c + α = fun i => κ i * S (α i) := funext fun i => by
    show φ i c + α i = _
    rw [hc]; ring
  have m2 : (fun v => T (Q c⁻¹ (tw_pt φ (c * r v) + α))) ∈ PolynomialFunctionAlgebra p φ :=
    tw_pull _ _ (fun v => tw_pt φ (c * r v) + α) T (fun k => by
      convert tw_lin φ k (T (φ k c + α k)) (κ k) using 2 with v
      show T (φ k (c * r v) + α k) = _
      rw [hφ, hE]
      simp only [map_add, map_mul, hκ, hTS]
      ring) _ (h.1 _)
  have m3 := (PolynomialFunctionAlgebra p φ).add_mem ((PolynomialFunctionAlgebra p φ).add_mem m2 (tw_aff φ hR α))
    ((PolynomialFunctionAlgebra p φ).algebraMap_mem (T (Q c α) - R α))
  convert m3 using 1
  funext v
  show _ = T (Q c⁻¹ (tw_pt φ (c * r v) + α)) + R (α + tw_pt φ v) + (T (Q c α) - R α)
  have k := key v α
  rw [polynomial_representation_cocycle hφ hli h, polynomial_representation_cocycle hφ hli h c, eα, map_add, map_add, add_comm α]
  linear_combination k

variable [TopologicalSpace V] {j : ℕ}

omit hφ hli in
theorem iterated_difference_translate_sub_eq_zero (hg : IsLeafJetFunctional p φ j g) (l : List V) (hl : l.length = j) (w y : V) :
    dif l (fun z => g (z * w * y) - g (z * w)) = 0 := by
  have e := dif_fun_add₂ l (fun z => g (z * w * y) - g (z * w)) fun z => g (z * w) - g z
  rw [hg.2.2 l hl w, add_zero] at e
  rw [← e, ← hg.2.2 l hl (w * y)]
  congr 1
  funext z
  rw [mul_assoc]; ring

theorem tw_jet_sh (hg : IsLeafJetFunctional p φ j g) (h : tw_Rep φ g Q) (α : Fin m → ℂ_[p])
    (hc : Continuous fun y => Q y α) : IsLeafJetFunctional p φ j fun y => Q y α := by
  have h' := tw_rep_sh hφ hli h α
  refine ⟨hc, fun y => ?_, fun l hl y => ?_⟩
  · simp only [h'.2 y]
    exact tw_aff φ (h.1 y) α
  · simp only [h'.2 y]
    have ev : ∀ x, dif l (fun z => Q y (tw_pt φ z + x)) = dif l (fun z x => Q y (tw_pt φ z + x)) x := fun x =>
      dif_map_addMonoidHom (Pi.evalAddMonoidHom (fun _ : Fin m → ℂ_[p] => ℂ_[p]) x) l fun z x => Q y (tw_pt φ z + x)
    simp only [add_comm α]
    rw [ev]
    refine tw_eq hφ hli (tw_dif_mem _ l _ fun z => tw_sh (h.1 y) _) (tw_Pi p m).zero_mem (fun w => ?_) α
    rw [← ev]
    simp only [← tw_F_mul hφ, ← h.2]
    exact iterated_difference_translate_sub_eq_zero hg l hl w y

variable [IsTopologicalGroup V]

theorem tw_cont_line (hg : IsLeafJetFunctional p φ j g) (h : tw_Rep φ g Q) (a : V) (t : ℂ_[p]) :
    Continuous fun y => Q y (t • tw_pt φ a) := by
  classical
  have e : ∀ y, Q y (t • tw_pt φ a) = ∑ n ∈ Finset.range j, (g (a ^ n * y) - g (a ^ n)) *
      (Lagrange.basis (Finset.range j) (fun n : ℕ => (n : ℂ_[p])) n).eval t := by
    intro y
    obtain ⟨q, hq⟩ := tw_line (h.1 y) (tw_pt φ a)
    have hn : ∀ n : ℕ, g (a ^ n * y) - g (a ^ n) = q.eval (n : ℂ_[p]) := fun n => by
      rw [h.2, tw_F_pow hφ, hq]
    have hd : q.degree < j := tw_deg q j fun n => by
      rw [← tw_dif_fwd a j (fun z => g (z * a ^ n * y) - g (z * a ^ n)) q.eval n fun i => by
        rw [← pow_add, hn]; push_cast; rw [add_comm]]
      exact iterated_difference_translate_sub_eq_zero hg _ List.length_replicate _ _
    have := Lagrange.eq_interpolate (s := Finset.range j) (v := fun n : ℕ => (n : ℂ_[p])) (f := q)
      (Nat.cast_injective.injOn) (by rwa [Finset.card_range])
    rw [hq, this, Lagrange.interpolate_apply, Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, hn]
  simp only [e]
  exact continuous_finsetSum _ fun n _ =>
    ((hg.1.comp (continuous_const.mul continuous_id)).sub continuous_const).mul continuous_const

theorem tw_jet (hg : IsLeafJetFunctional p φ j g) (h : tw_Rep φ g Q) (α : Fin m → ℂ_[p]) : IsLeafJetFunctional p φ j fun y => Q y α := by
  have main : ∀ x ∈ Submodule.span ℂ_[p] (Set.range (tw_pt φ)), ∀ (t : ℂ_[p]) (g : V → ℂ_[p])
      (Q : V → (Fin m → ℂ_[p]) → ℂ_[p]), IsLeafJetFunctional p φ j g → tw_Rep φ g Q → Continuous fun y => Q y (t • x) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact fun t g Q hg h => tw_cont_line hφ hli hg h a t
    | zero => intro t g Q hg h; simpa using tw_cont_line hφ hli hg h 1 0
    | add x y _ _ h1 h2 =>
      intro t g Q hg h
      rw [smul_add]
      exact h2 t _ _ (tw_jet_sh hφ hli hg h _ (h1 t g Q hg h)) (tw_rep_sh hφ hli h _)
    | smul c x _ h1 => intro t g Q hg h; rw [smul_smul]; exact h1 _ g Q hg h
  refine tw_jet_sh hφ hli hg h α ?_
  simpa using main α (by rw [tw_top hφ hli]; trivial) 1 g Q hg h

end
end AbsoluteGrothendieck.UniformWeights.TwistedPolynomialFunctions

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenformRestriction.CrossedHomomorphismSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.CycleJets

namespace AbsoluteGrothendieck.UniformWeights.EigenformRestriction
open MvPolynomial AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.UniformWeights.Jet
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem mem_of_isClosed_of_generators_mem {U I : Type} [Group U] [TopologicalSpace U] (b : I → U)
    (hd : Dense ((Submonoid.closure (Set.range b) : Submonoid U) : Set U)) (S : Set U) (hc : IsClosed S)
    (h1 : 1 ∈ S) (hm : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (hb : ∀ i, b i ∈ S) (x : U) : x ∈ S := by
  have h : ((Submonoid.closure (Set.range b) : Submonoid U) : Set U) ⊆ S := by
    intro z hz
    induction hz using Submonoid.closure_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hb i
    | one => exact h1
    | mul x y _ _ hx hy => exact hm x hx y hy
  exact hc.closure_subset_iff.2 h (hd x)

theorem exists_continuous_crossedHom_of_letter_values {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] {R m j : ℕ} (b : Fin R → U)
    (hd : Dense ((Submonoid.closure (Set.range b) : Submonoid U) : Set U))
    (c : U → List (Fin R) → ℂ_[p]) (hc : ∀ w, Continuous fun y => c y w) (h0 : ∀ y, c y [] = 1)
    (h1 : ∀ w, w ≠ [] → c 1 w = 0) (hb : ∀ r y, c (b r * y) = fun w => c y w + 1 * letterMulSeries r (c y) w)
    (Φ : U → Fin m → ℂ_[p]) (hΦc : Continuous Φ) (hΦ : ∀ x y, Φ (x * y) = Φ x + Φ y)
    (q : Fin R → MvPolynomial (Fin m) ℂ_[p]) (hq : ∀ r, q r ∈ polysKilledByDiffs (m := m) j) :
    ∃ Ψ : U → MvPolynomial (Fin m) ℂ_[p], (∀ y, Ψ y ∈ polysKilledByDiffs (m := m) j) ∧
      (∀ t, Continuous fun y => eval t (Ψ y)) ∧ Ψ 1 = 0 ∧ (∀ r t, eval t (Ψ (b r)) = eval t (q r)) ∧
      ∀ x y t, eval t (Ψ (x * y)) = eval t (Ψ x) + eval (t + Φ x) (Ψ y) := by
  let Ψ : U → MvPolynomial (Fin m) ℂ_[p] := fun y => crossedHomSeries (fun r => Φ (b r)) q (j + 1) (c y)
  have hcont : ∀ t, Continuous fun y => eval t (Ψ y) := fun t => continuous_eval_crossedHomSeries _ q _ c hc t
  have hone : Ψ 1 = 0 := crossedHomSeries_eq_zero _ q _ _ h1
  have hgen : ∀ r y t, eval t (Ψ (b r * y)) = eval t (q r) + eval (t + Φ (b r)) (Ψ y) := fun r y t => by
    simp only [Ψ, hb]
    exact crossedHomSeries_generator _ q hq r _ (h0 y) t
  have hbr : ∀ r t, eval t (Ψ (b r)) = eval t (q r) := fun r t => by
    simpa [hone] using hgen r 1 t
  have hΦ1 : Φ 1 = 0 := by
    have := hΦ 1 1
    rw [one_mul] at this
    exact left_eq_add.1 this
  refine ⟨Ψ, fun y => crossedHomSeries_mem_polysKilledByDiffs _ q hq _ _, hcont, hone, hbr, fun x => ?_⟩
  refine mem_of_isClosed_of_generators_mem b hd {x | ∀ y t, eval t (Ψ (x * y)) = eval t (Ψ x) + eval (t + Φ x) (Ψ y)} ?_ ?_ ?_ ?_ x
  · simp only [Set.setOf_forall]
    refine isClosed_iInter fun y => isClosed_iInter fun t => isClosed_eq
      ((hcont t).comp (continuous_id.mul continuous_const)) ((hcont t).add ?_)
    exact (MvPolynomial.continuous_eval (Ψ y)).comp (continuous_const.add hΦc)
  · intro y t
    simp [hone, hΦ1]
  · intro x hx x' hx' y t
    rw [mul_assoc, hx, hx', hx, hΦ, add_assoc, add_assoc]
  · intro r y t
    rw [hgen, hbr]

theorem mem_polynomialFunctionAlgebra_iff {V : Type} {m : ℕ} (φ : Fin m → V → ℂ_[p]) (g : V → ℂ_[p]) :
    g ∈ PolynomialFunctionAlgebra p φ ↔ ∃ P : MvPolynomial (Fin m) ℂ_[p], ∀ v, g v = eval (fun i => φ i v) P := by
  have e : ∀ (P : MvPolynomial (Fin m) ℂ_[p]) v, (aeval φ P) v = eval (fun i => φ i v) P := fun P v => by
    simpa using MvPolynomial.comp_aeval_apply (f := φ) (Pi.evalAlgHom ℂ_[p] (fun _ : V => ℂ_[p]) v) P
  rw [PolynomialFunctionAlgebra, Algebra.adjoin_range_eq_range_aeval]
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P, e P⟩
  · rintro ⟨P, h⟩
    refine ⟨P, ?_⟩
    funext v
    rw [h v]
    exact e P v

theorem exists_mvPolynomial_of_isLeafJetFunctional (hI : Ind_Cut p) {V : Type} [Group V] [TopologicalSpace V] {m j : ℕ} (φ : Fin m → V → ℂ_[p])
    (hφ : ∀ i u v, φ i (u * v) = φ i u + φ i v) (hl : LinearIndependent ℂ_[p] φ) (f : V → ℂ_[p])
    (hf : IsLeafJetFunctional p φ j f) (y : V) : ∃ P ∈ polysKilledByDiffs (K := ℂ_[p]) (m := m) j,
      ∀ v, f (v * y) - f v = eval (fun i => φ i v) P := by
  obtain ⟨P, hP⟩ := (mem_polynomialFunctionAlgebra_iff p φ _).1 (hf.2.1 y)
  have hΦ : ∀ u v : V, (fun i => φ i (u * v)) = (fun i => φ i u) + fun i => φ i v :=
    fun u v => funext fun i => hφ i u v
  refine ⟨P, mem_polysKilledByDiffs_of_eval_image (fun v i => φ i v) (hI V m φ hφ hl) j P fun l h t => ?_, hP⟩
  rw [← dif_eval_eq_eval_iteratedPolyDiff (fun v i => φ i v) hΦ]
  have e := dif_fun_add₂ l (fun z => eval ((fun i => φ i z) + fun i => φ i t) P) fun z => f (z * t) - f z
  rw [hf.2.2 l h t, add_zero] at e
  rw [← e, ← hf.2.2 l h (t * y)]
  congr 1
  funext z
  rw [← hΦ, ← hP, mul_assoc]
  ring

theorem isLeafJetFunctional_extend_free_basis (hI : Ind_Cut p) {U V : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {R k m j : ℕ} (b : Fin R → U)
    (hd : Dense ((Submonoid.closure (Set.range b) : Submonoid U) : Set U))
    (c : U → List (Fin R) → ℂ_[p]) (hc : ∀ w, Continuous fun y => c y w) (h0 : ∀ y, c y [] = 1)
    (h1 : ∀ w, w ≠ [] → c 1 w = 0) (hb : ∀ r y, c (b r * y) = fun w => c y w + 1 * letterMulSeries r (c y) w)
    (y : Fin k → V) (hdy : Dense ((Submonoid.closure (Set.range y) : Submonoid V) : Set V))
    (ι : V →* U) (hι : Continuous ι) (e : Fin k → Fin R) (he : Function.Injective e)
    (hey : ∀ s, b (e s) = ι (y s)) (ψ : Fin m → U → ℂ_[p]) (hψc : ∀ i, Continuous (ψ i))
    (hψ : ∀ i u v, ψ i (u * v) = ψ i u + ψ i v) (φ : Fin m → V → ℂ_[p]) (hr : ∀ i v, ψ i (ι v) = φ i v)
    (hl : LinearIndependent ℂ_[p] φ) (f : V → ℂ_[p]) (hf : IsLeafJetFunctional p φ j f) :
    ∃ g : U → ℂ_[p], IsLeafJetFunctional p ψ j g ∧ ∀ v, g (ι v) = f v := by
  classical
  have hφ : ∀ i u v, φ i (u * v) = φ i u + φ i v := fun i u v => by rw [← hr, ← hr, ← hr, map_mul, hψ]
  choose P hPG hP using exists_mvPolynomial_of_isLeafJetFunctional p hI φ hφ hl f hf
  have hΦ : ∀ u v : U, (fun i => ψ i (u * v)) = (fun i => ψ i u) + fun i => ψ i v :=
    fun u v => funext fun i => hψ i u v
  obtain ⟨Ψ, hG, hcont, hone, hbr, hx⟩ := exists_continuous_crossedHom_of_letter_values p (j := j) b hd c hc h0 h1 hb (fun u i => ψ i u)
    (continuous_pi hψc) hΦ (Function.extend e (fun s => P (y s)) fun _ => 0) (fun r => by
      rw [Function.extend_def]
      split_ifs
      · exact hPG _
      · exact Submodule.zero_mem _)
  have hdiff : ∀ u z, f 1 + eval 0 (Ψ (u * z)) - (f 1 + eval 0 (Ψ u)) = eval (fun i => ψ i u) (Ψ z) :=
    fun u z => by rw [hx, zero_add]; ring
  refine ⟨fun u => f 1 + eval 0 (Ψ u), ⟨continuous_const.add (hcont 0), fun z => ?_, fun l h z => ?_⟩, fun v => ?_⟩
  · exact (mem_polynomialFunctionAlgebra_iff p ψ _).2 ⟨Ψ z, fun u => hdiff u z⟩
  · simp only [hdiff]
    have := dif_eval_eq_eval_iteratedPolyDiff (fun u i => ψ i u) hΦ l 0 (Ψ z)
    rw [hG z _ (by simpa using h), map_zero] at this
    simpa using this
  · have key := mem_of_isClosed_of_generators_mem y hdy
      {v | ∀ w, f 1 + eval 0 (Ψ (ι (w * v))) - (f 1 + eval 0 (Ψ (ι w))) = f (w * v) - f w} ?_ ?_ ?_ ?_ v 1
    · rw [one_mul, map_one, hone, map_zero] at key
      linear_combination key
    · simp only [Set.setOf_forall]
      refine isClosed_iInter fun w => isClosed_eq (Continuous.sub (continuous_const.add
        ((hcont 0).comp (hι.comp (continuous_const.mul continuous_id)))) continuous_const) ?_
      exact (hf.1.comp (continuous_const.mul continuous_id)).sub continuous_const
    · intro w
      simp
    · intro x hx x' hx' w
      have e1 := hx w
      have e2 := hx' (w * x)
      rw [← mul_assoc]
      linear_combination e1 + e2
    · intro s w
      rw [map_mul, hdiff, ← hey, hbr, he.extend_apply, hP]
      simp only [hr]

end
end AbsoluteGrothendieck.UniformWeights.EigenformRestriction

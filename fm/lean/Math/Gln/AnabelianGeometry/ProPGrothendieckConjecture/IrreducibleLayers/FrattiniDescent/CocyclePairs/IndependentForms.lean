import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.CommutantScalar
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.PowerSeriesRoots

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable {σ S : Type} [CommRing S] (wt : σ → ℕ)
def weightGrading (f : MvPowerSeries σ S) : PowerSeries (MvPowerSeries σ S) := fun s d => if Finsupp.weight wt d = s () then coeff d f else 0
theorem y1_gc (f : MvPowerSeries σ S) (n d) : coeff d (PowerSeries.coeff n (weightGrading wt f)) = if Finsupp.weight wt d = n then coeff d f else 0 :=
  congrArg (fun m => if Finsupp.weight wt d = m then coeff d f else 0) Finsupp.single_eq_same
def weightGradingHom₂ : MvPowerSeries σ S →+* PowerSeries (MvPowerSeries σ S) where
  toFun := weightGrading wt
  map_zero' := PowerSeries.ext fun n => MvPowerSeries.ext fun d => by simp [y1_gc]
  map_add' f g := PowerSeries.ext fun n => MvPowerSeries.ext fun d => by
    simp only [map_add, y1_gc]
    split_ifs <;> simp
  map_one' := PowerSeries.ext fun n => MvPowerSeries.ext fun d => by
    classical
    rw [y1_gc, PowerSeries.coeff_one, apply_ite (coeff d), coeff_one, map_zero]
    by_cases e : d = 0 <;> simp [e, eq_comm]
  map_mul' f g := PowerSeries.ext fun n => MvPowerSeries.ext fun d => by
    classical
    simp only [y1_gc, PowerSeries.coeff_mul, map_sum, coeff_mul]
    rw [Finset.sum_comm]
    refine Eq.trans (by rw [Finset.sum_ite_irrel, Finset.sum_const_zero]) (Finset.sum_congr rfl (f := fun z => if Finsupp.weight wt d = n then coeff z.1 f * coeff z.2 g else 0) fun z m => ?_)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add, Finset.sum_congr rfl (g := fun y => if (Finsupp.weight wt z.1, Finsupp.weight wt z.2) = y then coeff z.1 f * coeff z.2 g else 0) fun y _ => by
      simp only [ite_zero_mul_ite_zero, Prod.ext_iff], Finset.sum_ite_eq]
    simp
theorem y1_Gc (f : MvPowerSeries σ S) (n d) : coeff d (PowerSeries.coeff n (weightGradingHom₂ wt f)) = if Finsupp.weight wt d = n then coeff d f else 0 := y1_gc ..
theorem y1_Gi : Function.Injective (weightGradingHom₂ (S := S) wt) := fun f g e => MvPowerSeries.ext fun d => by
  simpa [y1_Gc] using congrArg (fun z => coeff d (PowerSeries.coeff (Finsupp.weight wt d) z)) e
theorem weightGradingHom_X (s : σ) : weightGradingHom₂ (S := S) wt (X s) = PowerSeries.X ^ wt s * PowerSeries.C (X s) := PowerSeries.ext fun n => MvPowerSeries.ext fun d => by
  classical
  rw [y1_Gc, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, ite_mul, one_mul, zero_mul, apply_ite (coeff d), coeff_X, map_zero]
  by_cases e : d = .single s 1 <;> simp [e, eq_comm, Finsupp.weight_single]
theorem y1_Gt [TopologicalSpace S] : Continuous (weightGradingHom₂ (S := S) wt) := continuous_pi fun s => continuous_pi fun d => by
  show Continuous fun f => if Finsupp.weight wt d = s () then coeff d f else 0
  split_ifs
  exacts [continuous_coeff _ _, continuous_const]
end
section
open TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {I A : Type} [Fintype I] [CommRing A] (ι : MvPowerSeries I ℤ_[p] →+* A) (g : I → A)
def firstOrderFlowHom : MvPowerSeries I ℤ_[p] →+* DualNumber A where
  toFun f := (ι f, ∑ i, g i * ι (pderiv (R := ℤ_[p]) i f))
  map_zero' := TrivSqZeroExt.ext (map_zero ι) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one ι) (by simp)
  map_add' a b := TrivSqZeroExt.ext (map_add ι a b) (show Finset.sum _ _ = Finset.sum _ _ + Finset.sum _ _ by simp [mul_add, Finset.sum_add_distrib])
  map_mul' a b := TrivSqZeroExt.ext (map_mul ι a b) (show Finset.sum _ _ = ι a * Finset.sum _ _ + Finset.sum _ _ * ι b by
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring)
theorem firstOrderFlowHom_fst (f) : (firstOrderFlowHom ι g f).fst = ι f := rfl
theorem firstOrderFlowHom_snd (f) : (firstOrderFlowHom ι g f).snd = ∑ i, g i * ι (pderiv (R := ℤ_[p]) i f) := rfl
theorem firstOrderFlowHom_X_snd (i) : (firstOrderFlowHom ι g (X i)).snd = g i := by
  classical
  simp [firstOrderFlowHom_snd, pderiv_X, Pi.single_apply, apply_ite ι]
theorem continuous_firstOrderFlowHom [TopologicalSpace A] [IsTopologicalRing A] (c : Continuous ι) : Continuous (firstOrderFlowHom ι g) :=
  c.prodMk (continuous_finsetSum _ fun i _ => continuous_const.mul (c.comp (continuous_mvPowerSeries_pderiv₂ i)))
end
section
variable {V R : Type} [Group V] [CommRing R] {χ ψ : V →* R} {v c b : V → R}
theorem y1_cm (f : V →* R) (s t : V) : f (s * t * s⁻¹ * t⁻¹) = 1 := by
  rw [map_mul, map_mul, map_mul, mul_right_comm (f s), ← map_mul, mul_assoc, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, one_mul]
theorem y1_par (hv : ∀ s t, v (s * t) = v s + ψ s * v t) (s t : V) : v (s * t * s⁻¹ * t⁻¹) = (ψ s - 1) * v t - (ψ t - 1) * v s := by
  have := hv (s * t * s⁻¹ * t⁻¹) (t * s)
  rw [y1_cm, show s * t * s⁻¹ * t⁻¹ * (t * s) = s * t by group, hv, hv t] at this
  linear_combination -this
theorem y1_rel {h : ℕ} {x : Fin h ⊕ Fin h → V} (r : rel (x ∘ .inl) (x ∘ .inr) = 1) (v1 : v 1 = 0) (hb : ∀ s t, b (s * t) = b s + ψ s * χ s * b t + v s * χ s * c t)
    (z : ∀ i, v (x (.inl i) * x (.inr i) * (x (.inl i))⁻¹ * (x (.inr i))⁻¹) = 0) : mu (fun i => ψ (x i) * χ (x i) - 1) (b ∘ x) + mu (fun i => χ (x i) * v (x i)) (c ∘ x) = 0 := by
  have b1 : b 1 = 0 := by simpa [v1] using hb 1 1
  have l : ∀ l : List V, (∀ u ∈ l, ψ u = 1 ∧ χ u = 1 ∧ v u = 0) → b l.prod = (l.map b).sum := fun l m => by
    induction l with
    | nil => exact b1
    | cons u l ih =>
      obtain ⟨a1, a2, a3⟩ := m u (by simp)
      rw [List.prod_cons, hb, a1, a2, a3, ih fun v n => m v (by simp [n]), List.map_cons, List.sum_cons]
      ring
  rw [← b1, ← r, rel, l _ (List.forall_mem_ofFn_iff.2 fun i => by exact ⟨y1_cm .., y1_cm .., z i⟩), List.map_ofFn, List.sum_ofFn, mu, mu, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hb (x (.inl i) * x (.inr i) * (x (.inl i))⁻¹ * (x (.inr i))⁻¹) (x (.inr i) * x (.inl i))
  rw [y1_cm, y1_cm, z, show ∀ s t : V, s * t * s⁻¹ * t⁻¹ * (t * s) = s * t from fun s t => by group, hb, hb (x (.inr i))] at this
  simp only [Function.comp]
  linear_combination this
end
theorem exists_bilinear_baseChange {R B I : Type} [CommRing R] [CommRing B] [Fintype I] (φ : R →+* B) (s : (I → R) →ₗ[R] (I → R) →ₗ[R] I → R) : ∃ T : (I → B) →ₗ[B] (I → B) →ₗ[B] I → B, ∀ w u, T (φ ∘ w) (φ ∘ u) = φ ∘ s w u := by
  classical
  refine ⟨(Pi.basisFun _ _).constr B fun i => (Pi.basisFun _ _).constr B fun j => φ ∘ s (Pi.single i 1) (Pi.single j 1), fun w u => funext fun l => ?_⟩
  conv_rhs => rw [pi_eq_sum_univ' w, pi_eq_sum_univ' u]
  simpa [Finset.mul_sum, mul_left_comm] using Finset.sum_comm
variable {h : ℕ} (o : Fin h)
def y1P {R : Type} [CommRing R] (ξ : Fin h ⊕ Fin h → R) : Module.End R (Fin h ⊕ Fin h → R) := ξ (.inl o) • LinearMap.id - (kaPhi ξ).smulRight (Pi.single (.inr o) 1)
theorem orthogonalizer_apply {R : Type} [CommRing R] (ξ w : Fin h ⊕ Fin h → R) : y1P o ξ w = ξ (.inl o) • w - mu ξ w • Pi.single (.inr o) 1 := rfl
theorem mu_orthogonalizer_eq_zero {R : Type} [CommRing R] (ξ w : Fin h ⊕ Fin h → R) : mu ξ (y1P o ξ w) = 0 := by
  rw [orthogonalizer_apply, ← koszulMap_eq_mu, map_sub, map_smul, map_smul, koszulMap_eq_mu, koszulMap_eq_mu, mu_single_inr₂, smul_eq_mul, smul_eq_mul]; ring
theorem comp_orthogonalizer_single {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) (ξ : Fin h ⊕ Fin h → R) (i) : φ ∘ y1P o ξ (Pi.single i 1) = y1P o (φ ∘ ξ) (Pi.single i 1) := funext fun j => by
  simp [orthogonalizer_apply, mu, Pi.single_apply, apply_ite φ]
theorem y1_ext {F M : Type} [Field F] [AddCommGroup M] [Module F M] {ξ : Fin h ⊕ Fin h → F} (n : ξ (.inl o) ≠ 0) (f : (Fin h ⊕ Fin h → F) →ₗ[F] M) (N : Submodule F M)
    (H : ∀ i, f (y1P o ξ (Pi.single i 1)) ∈ N) (w) (p : mu ξ w = 0) : f w ∈ N := by
  have : f (y1P o ξ w) ∈ N := by
    rw [pi_eq_sum_univ' w, map_sum, map_sum]
    exact N.sum_mem fun i _ => by rw [map_smul, map_smul]; exact N.smul_mem _ (H i)
  rwa [orthogonalizer_apply, p, zero_smul, sub_zero, map_smul, N.smul_mem_iff n] at this
theorem y1_end {A F : Type} [CommRing A] [IsDomain A] [Field F] (ι : A →+* F) (x : Fin h ⊕ Fin h → F) (g : ∀ a, ι ∘ a ⬝ᵥ x = 0 → a = 0) (h2 : 2 ≤ h) (α β : Fin h ⊕ Fin h → A) {i j} (n : α i * β j ≠ β i * α j)
    (e : F) (l : _ → F) (z : e ≠ 0 ∨ ∃ w, mu x w = 0 ∧ l w ≠ 0) : ¬ ∀ w, mu x w = 0 → ι ∘ α ⬝ᵥ (l w • x + e • w) = 0 ∧ ι ∘ β ⬝ᵥ (l w • x + e • w) = 0 := fun H => by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at H
  by_cases e0 : e = 0
  · obtain ⟨w, p, q⟩ := z.resolve_left (· e0)
    exact n (by simp [g α (by simpa [e0, q] using (H w p).1)])
  obtain ⟨y, m, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (toLin' (of ![α, β]))) fun k => by
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 k)
    simp at this; omega
  have a : ∀ γ : _ → A, γ ⬝ᵥ y = 0 → ι ∘ γ ⬝ᵥ ι ∘ y = 0 := fun γ k => by rw [← ι.map_dotProduct, k, map_zero]
  have m0 : mu x (ι ∘ y) ≠ 0 := fun k => y0 (by
    have := g (Sum.elim (y ∘ .inr) (-y ∘ .inl)) (by rw [← k]; simp [mu, dotProduct, mul_comm, sub_eq_add_neg, Finset.sum_add_distrib])
    exact funext (by rintro (s | s); exacts [neg_eq_zero.1 (congrFun this (.inr s)), congrFun this (.inl s)]))
  obtain ⟨p, q⟩ := H (mu x (ι ∘ y) • Pi.single j 1 - mu x (Pi.single j 1) • ι ∘ y) (by rw [← koszulMap_eq_mu, map_sub, map_smul, map_smul, koszulMap_eq_mu, koszulMap_eq_mu, smul_eq_mul, smul_eq_mul]; ring)
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, a α (congrFun m 0), a β (congrFun m 1), smul_eq_mul, Function.comp_apply] at p q
  refine n (((mul_comm _ _).trans (sub_eq_zero.1 (congrFun (g (β j • α - α j • β) (mul_left_cancel₀ (mul_ne_zero e0 m0) ?_)) i))).trans (mul_comm _ _))
  rw [show ι ∘ (β j • α - α j • β) = ι (β j) • ι ∘ α - ι (α j) • ι ∘ β from funext fun _ => by simp, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  linear_combination (ι ∘ α ⬝ᵥ x) * q - (ι ∘ β ⬝ᵥ x) * p
end ProPGrothendieck.IR

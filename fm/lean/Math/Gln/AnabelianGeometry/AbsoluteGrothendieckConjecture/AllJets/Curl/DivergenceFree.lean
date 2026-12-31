import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.PolynomialTranslation
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂
open MvPolynomial
noncomputable section

theorem exists_antisymm_of_divergence_eq_zero {A K N ι : Type} [CommRing A] [Field K] [AddCommGroup N] [Module K N] [Fintype ι]
    (act : A →+* Module.End K N) (D : ι → A) (S0 S1 : Submodule K N) (h1 : ∀ a : A, ∀ m ∈ S1, act a m ∈ S1)
    (hD : ∀ r, ∀ m ∈ S1, act (D r) m ∈ S0) {X Y : A} (hX : X ∈ Ideal.span (Set.range D))
    (hY : Y ∈ Ideal.span (Set.range D)) (oX : ∀ m ∈ S0, ∃ n ∈ S1, act X n = m)
    (oY : ∀ m ∈ S0, act X m = 0 → ∃ n ∈ S1, act X n = 0 ∧ act Y n = m) (m : ι → N) (hm : ∀ r, m r ∈ S0)
    (h0 : ∑ r, act (D r) (m r) = 0) :
    ∃ φ : ι → ι → N, (∀ r s, φ r s ∈ S1 ∧ φ s r = -φ r s) ∧ ∀ r, m r = ∑ s, act (D s) (φ r s) := by
  let _ := Module.compHom N act
  have e : ∀ (a : A) (x : N), act a x = a • x := fun _ _ => rfl
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 hX
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 hY
  choose n hn hn' using fun r => oX (m r) (hm r)
  obtain ⟨n', h2, h3, h4⟩ := oY (∑ s, act (D s) (n s)) (S0.sum_mem fun s _ => hD s _ (hn s)) (by
    rw [← h0, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [← hn', e, e, e, e, smul_comm])
  refine ⟨fun r s => act (a s) (n r) - act (a r) (n s) + act (a r * b s - a s * b r) n', fun r s =>
    ⟨S1.add_mem (S1.sub_mem (h1 _ _ (hn r)) (h1 _ _ (hn s))) (h1 _ _ h2), ?_⟩, fun r => ?_⟩
  · simp only [e]
    module
  · simp only [e] at *
    have : ∀ s, D s • (a s • n r - a r • n s + (a r * b s - a s * b r) • n') =
        (a s * D s) • n r - a r • D s • n s + a r • (b s * D s) • n' - b r • (a s * D s) • n' := fun s => by module
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, ha, hb,
      hn', h3, h4]
    simp

theorem linearMap_comp_mem_of_eval_mem {K X Y : Type} [Field K] {W : Submodule K (X → K)} [FiniteDimensional K W] (S : Submodule K (Y → K))
    (c : Y → W) (hc : ∀ w, (fun y => (c y : X → K) w) ∈ S) (l : W →ₗ[K] K) : (fun y => l (c y)) ∈ S := by
  have hl : l ∈ Submodule.span K (Set.range fun w : X => (LinearMap.proj w).comp W.subtype) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker fun m hm => by
      rw [show m = 0 from Subtype.ext (funext fun w => (Submodule.mem_iInf _).1 hm w)]
      exact zero_mem _
  induction hl using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, rfl⟩ := h
    exact hc w
  | zero => exact S.zero_mem
  | add _ _ _ _ h1 h2 => exact S.add_mem h1 h2
  | smul c _ _ h1 => exact S.smul_mem c h1

theorem exists_pderiv_eq_of_mvPolynomial {K σ : Type} [Field K] [CharZero K] (i : σ) (Φ : MvPolynomial σ K) :
    ∃ Ψ : MvPolynomial σ K, (∀ t ∈ Ψ.support, ∃ s ∈ Φ.support, t = s + Finsupp.single i 1) ∧ pderiv i Ψ = Φ ∧
      ∀ k, k ≠ i → pderiv k Φ = 0 → pderiv k Ψ = 0 := by
  classical
  refine ⟨∑ s ∈ Φ.support, monomial (s + Finsupp.single i 1) (coeff s Φ / (s i + 1)), fun t ht => ?_, ?_,
    fun k hk h0 => ?_⟩
  · obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 (support_sum ht)
    exact ⟨s, hs, Finset.mem_singleton.1 (support_monomial_subset h)⟩
  · rw [map_sum]
    refine (Finset.sum_congr rfl fun s _ => ?_).trans Φ.as_sum.symm
    have : (s i : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
    rw [pderiv_monomial, add_tsub_cancel_right]
    congr 1
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    push_cast
    field_simp
  · rw [map_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    have h1 : s k = 0 := by
      by_contra h
      have h2 := CompatibilityTheory.MvPolynomial.coeff_pderiv (i := k) Φ (s - Finsupp.single k 1)
      rw [h0, CompatibilityTheory.MvPolynomial.coeff_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))] at h2
      exact mul_ne_zero (CompatibilityTheory.MvPolynomial.mem_support_iff.1 hs) (Nat.cast_add_one_ne_zero _) h2.symm
    rw [pderiv_monomial]
    simp [h1, hk.symm]

def translationAction (K G : Type) [Field K] [CommGroup G] : MonoidAlgebra K G →ₐ[K] Module.End K (G → K) :=
  MonoidAlgebra.lift K _ G
    { toFun := fun g => LinearMap.funLeft K K (· * g)
      map_one' := by ext; simp
      map_mul' := fun g g' => by ext; simp [LinearMap.funLeft_apply, mul_assoc] }

theorem translationAction_of {K G : Type} [Field K] [CommGroup G] (g : G) (h : G → K) (w : G) :
    translationAction K G (MonoidAlgebra.of K G g) h w = h (w * g) := by
  rw [translationAction, MonoidAlgebra.lift_of]; rfl

end
end AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂

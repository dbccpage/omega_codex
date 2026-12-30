import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.UniformLevel
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.GenericTorusElement
namespace PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
open MvPolynomial
private theorem fac {E ι : Type} [Field E] [Fintype ι] (b M : ℕ) (u : ι → ℤ) (hu : ∀ x, |u x| ≤ b) (β : ι → Eˣ) :
    (∏ x, (β x : E) ^ (u x + b).toNat) ^ M - (∏ x, (β x : E) ^ b) ^ M = 0 ↔ (∏ x, β x ^ u x) ^ M = 1 := by
  have : ∀ x, β x ^ (u x + b).toNat = β x ^ u x * β x ^ b := fun x => by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [neg_abs_le (u x), hu x]), zpow_add, zpow_natCast]
  simp only [sub_eq_zero, ← Units.val_pow_eq_pow_val, ← Units.coe_prod, Units.val_inj, this,
    Finset.prod_mul_distrib, mul_pow, mul_eq_right]

theorem c7u_holds : C7u := by
  intro E _ _ _ N b M d hM hd
  have b1 : ∀ u : (i : Fin N) → Fin (d i) → ℤ, (∑ i, ∑ a, |u i a|) ≤ b → ∀ i, ∑ a, |u i a| ≤ b :=
    fun u h i => (Finset.single_le_sum (f := fun i => ∑ a, |u i a|) (fun _ _ => by positivity) (by simp)).trans h
  have b2 : ∀ u : (i : Fin N) → Fin (d i) → ℤ, (∑ i, ∑ a, |u i a|) ≤ b → ∀ i a, |u i a| ≤ b :=
    fun u h i a => (Finset.single_le_sum (f := fun a => |u i a|) (fun _ _ => by positivity) (by simp)).trans (b1 u h i)
  have hf : {u : (i : Fin N) → Fin (d i) → ℤ | (∑ i, ∑ a, |u i a|) ≤ b ∧ u ≠ 0}.Finite :=
    (Set.finite_Icc (fun _ _ => -(b : ℤ)) fun _ _ => (b : ℤ)).subset fun u h =>
      ⟨fun i a => (abs_le.1 (b2 u h.1 i a)).1, fun i a => (abs_le.1 (b2 u h.1 i a)).2⟩
  obtain ⟨F, hF⟩ := eval_eq_sum_perm_eval (E := E) d (∏ u ∈ hf.toFinset,
    ((∏ i, ∏ a, X ⟨i, a⟩ ^ (u i a + b).toNat) ^ M - (∏ i, ∏ a, X ⟨i, a⟩ ^ b) ^ M))
  have key : ∀ (g : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E) (β : (i : Fin N) → Fin (d i) → Eˣ),
      (∀ i, (g i).charpoly.roots = Finset.univ.val.map fun a => (β i a : E)) →
      (eval (fun x => g x.1 x.2.1 x.2.2) F = 0 ↔ ∃ u ∈ hf.toFinset, (∏ i, ∏ a, β i a ^ u i a) ^ M = 1) := by
    intro g β h
    rw [hF g _ h, Finset.sum_eq_card_nsmul (b := ∏ u ∈ hf.toFinset,
      ((∏ i, ∏ a, (β i a : E) ^ (u i a + b).toNat) ^ M - (∏ i, ∏ a, (β i a : E) ^ b) ^ M))]
    · rw [nsmul_eq_mul, mul_eq_zero, Finset.card_univ, or_iff_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Finset.prod_eq_zero_iff]
      refine exists_congr fun u => and_congr_right fun hu => ?_
      simpa only [Fintype.prod_sigma] using fac b M (fun x : (i : Fin N) × Fin (d i) => u x.1 x.2)
        (fun x => b2 u (hf.mem_toFinset.1 hu).1 _ _) fun x => β x.1 x.2
    · intro σ _
      simp only [map_prod, map_sub, map_pow, eval_X]
      symm
      refine Finset.prod_equiv (Equiv.piCongrRight fun i => (σ i).symm.arrowCongr (Equiv.refl ℤ))
        (fun u => ?_) fun u _ => ?_
      · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        refine and_congr (iff_of_eq ?_) (not_congr ?_)
        · congr 2
          funext i
          exact (Equiv.sum_comp (σ i) fun a => |u i a|).symm
        · exact (Equiv.injective _).eq_iff.symm
      · congr 2 <;> exact Finset.prod_congr rfl fun i _ => (Equiv.prod_comp (σ i) _).symm
  refine ⟨F, fun g hg => ?_, fun g β u h h1 h2 h3 => (key g β h).2 ⟨u, hf.mem_toFinset.2 ⟨h1, h2⟩, h3⟩⟩
  obtain ⟨β, p1, p2⟩ := exists_torus_element_prod_eq_pow_ne_one d M hM (fun i => Nat.zero_lt_of_lt (hd i)) hf.toFinset (fun u hu => by
    obtain ⟨h1, h2⟩ := hf.mem_toFinset.1 hu
    obtain ⟨i, h2⟩ := Function.ne_iff.1 h2
    obtain ⟨a, h2⟩ := Function.ne_iff.1 h2
    refine ⟨i, a, by_contra fun hn => ?_⟩
    push Not at hn
    have := (Finset.card_nsmul_le_sum _ _ 1 fun x _ => Int.one_le_abs (hn x h2)).trans (b1 u h1 i)
    have := hd i
    simp at *
    omega) fun i => Units.mk0 _ (hg i)
  refine ⟨fun i => Matrix.diagonal (fun a => (β i a : E)) * (g i)⁻¹, fun i => ?_, fun h => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_diagonal, ← Units.coe_prod, p1, Units.val_mk0, mul_comm,
      Matrix.det_nonsing_inv_mul_det _ (hg i).isUnit]
  · obtain ⟨u, hu, h⟩ := (key (fun i => Matrix.diagonal (fun a => (β i a : E)) * (g i)⁻¹ * g i) β fun i => by
      rw [Matrix.nonsing_inv_mul_cancel_right _ _ (hg i).isUnit, Matrix.charpoly_diagonal,
        ← Polynomial.roots_multiset_prod_X_sub_C (Multiset.map _ _), Multiset.map_map]
      rfl).1 h
    exact p2 u hu h
end PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups

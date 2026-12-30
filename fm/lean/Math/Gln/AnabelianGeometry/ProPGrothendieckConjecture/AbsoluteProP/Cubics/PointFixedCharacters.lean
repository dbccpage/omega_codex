import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Cubics.GenericCurve

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField Filter Topology
section
variable {C : Type} [Field C]
def affineNormalisedTriple (x : Fin 3 → C) (i : Fin 3) : C := (3 * x i - ∑ j, x j) * ((∑ l, (3 * x l - ∑ j, x j) ^ 2) / ∏ l, (3 * x l - ∑ j, x j))
theorem affineNormalisedTriple_comp_perm (x : Fin 3 → C) (σ : Equiv.Perm (Fin 3)) (i) : affineNormalisedTriple (x ∘ σ) i = affineNormalisedTriple x (σ i) := by
  simp only [affineNormalisedTriple, Function.comp_apply, Equiv.sum_comp σ x]
  rw [Equiv.sum_comp σ fun l => (3 * x l - ∑ j, x j) ^ 2, Equiv.prod_comp σ fun l => (3 * x l - ∑ j, x j)]
theorem affineNormalisedTriple_affine (x : Fin 3 → C) {c : C} (d : C) (h : c ≠ 0) (i) : affineNormalisedTriple (fun j => c * x j + d) i = affineNormalisedTriple x i := by
  have e : ∀ l, 3 * (c * x l + d) - ∑ j, (c * x j + d) = c * (3 * x l - ∑ j, x j) := fun l => by
    simp only [Fin.sum_univ_three]; ring
  simp only [affineNormalisedTriple, e, mul_pow, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_div_assoc, ← mul_div_assoc, eq_comm, ← mul_div_mul_left (_ * _) _ (pow_ne_zero 3 h)]
  congr 1; ring
theorem triple_eq_affine_zero_one_cr {x : Fin 3 → C} (h : x.Injective) (i) : x i = (x 1 - x 0) * ![0, 1, cr x] i + x 0 := by
  have n : x 1 - x 0 ≠ 0 := sub_ne_zero.2 (h.ne (by decide))
  fin_cases i <;> simp [cr, mul_div_cancel₀ _ n]
theorem affineNormalisedTriple_zero_one_cr {x : Fin 3 → C} (h : x.Injective) (i) : affineNormalisedTriple ![0, 1, cr x] i = affineNormalisedTriple x i := by
  rw [← affineNormalisedTriple_affine _ (x 0) (sub_ne_zero.2 (h.ne (show 1 ≠ 0 by decide)))]
  exact congrArg (affineNormalisedTriple · i) (funext fun j => (triple_eq_affine_zero_one_cr h j).symm)
theorem map_affineNormalisedTriple_zero_one (s : C ≃+* C) (z : C) (i) : s (affineNormalisedTriple ![0, 1, z] i) = affineNormalisedTriple ![0, 1, s z] i := by
  have : ∀ j, s (![0, 1, z] j) = ![0, 1, s z] j := fun j => by fin_cases j <;> simp
  simp only [affineNormalisedTriple, map_mul, map_sub, map_div₀, map_sum, map_prod, map_pow, map_ofNat, this]
theorem injective_zero_one_crossRatio {x : Fin 3 → C} (h : x.Injective) : (![0, 1, cr x] : Fin 3 → C).Injective := fun i j o => h (by rw [triple_eq_affine_zero_one_cr h i, triple_eq_affine_zero_one_cr h j, o])
theorem prod_X_sub_C_fin_three (x : Fin 3 → C) : ∏ i, (X - Polynomial.C (x i)) = X ^ 3 - Polynomial.C (x 0 + x 1 + x 2) * X ^ 2 + Polynomial.C (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) * X - Polynomial.C (x 0 * x 1 * x 2) := by
  simp only [Fin.prod_univ_three, map_add, map_mul]; ring
end
theorem exists_map_eq_prod_affineNormalisedTriple (k : Type) [Field k] [CharZero k] : Algebra.IsAlgebraic k⟮jj k⟯ (RatFuncAlgebraicClosure₃ k) ∧ (![0, 1, tt k] : Fin 3 → RatFuncAlgebraicClosure₃ k).Injective ∧ (affineNormalisedTriple ![0, 1, tt k]).Injective ∧ cr (affineNormalisedTriple ![0, 1, tt k]) = tt k ∧
    ∃ f : k⟮jj k⟯[X], f.map (algebraMap _ (RatFuncAlgebraicClosure₃ k)) = ∏ i, (X - C (affineNormalisedTriple ![0, 1, tt k] i)) := by
  obtain ⟨t1, t2⟩ := transcendental_coordinate_and_isAlgebraic k
  have : CharZero (RatFuncAlgebraicClosure₃ k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have n : ∀ c : k, tt k ≠ algebraMap k _ c := fun c o => t1 (o ▸ isAlgebraic_algebraMap c)
  have n0 : tt k ≠ 0 := by simpa using n 0
  have n1 : 1 - tt k ≠ 0 := sub_ne_zero.2 (by simpa using (n 1).symm)
  have n2 : tt k + 1 ≠ 0 := fun o => n (-1) (by simpa using eq_neg_of_add_eq_zero_left o)
  have n3 : tt k - 2 ≠ 0 := sub_ne_zero.2 (by simpa only [map_ofNat] using n 2)
  have n4 : 2 * tt k - 1 ≠ 0 := fun o => n 2⁻¹ (by rw [map_inv₀, map_ofNat]; linear_combination o / 2)
  have n5 : tt k ^ 2 - tt k + 1 ≠ 0 := fun o => t1 ⟨X ^ 2 - X + 1, Monic.ne_zero (by monicity!), by simpa using o⟩
  have hj : jj k * (tt k * (1 - tt k)) ^ 2 = (tt k ^ 2 - tt k + 1) ^ 3 := div_mul_cancel₀ _ (by positivity)
  generalize tt k = z at *
  have e : ∀ i, affineNormalisedTriple ![0, 1, z] i = (3 * ![0, 1, z] i - (1 + z)) * (6 * (z ^ 2 - z + 1) / ((z + 1) * (z - 2) * (2 * z - 1))) := fun i => by
    simp only [affineNormalisedTriple, Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val]
    congr 2 <;> ring
  have n7 := mul_ne_zero (mul_ne_zero n2 n3) n4
  have n6 : 6 * (z ^ 2 - z + 1) / ((z + 1) * (z - 2) * (2 * z - 1)) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) n5) n7
  have i0 : (![0, 1, z] : Fin 3 → RatFuncAlgebraicClosure₃ k).Injective := fun i j o => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd o (by simp [n0, n0.symm, sub_ne_zero.1 n1, (sub_ne_zero.1 n1).symm])
  have hJ : jj k / (4 * jj k - 27) = (z ^ 2 - z + 1) ^ 3 / ((z + 1) * (z - 2) * (2 * z - 1)) ^ 2 := by
    rw [← mul_div_mul_right _ _ (show (z * (1 - z)) ^ 2 ≠ 0 by positivity), hj]
    congr 1; linear_combination 4 * hj
  let J := AdjoinSimple.gen k (jj k)
  refine ⟨SurfaceActionWeightCriterion.isAlgebraic_of_mem_algebraicClosure k⟮z⟯ fun x => (adjoin_simple_le_iff (K := (algebraicClosure k⟮jj k⟯ (RatFuncAlgebraicClosure₃ k)).restrictScalars k)).2
    (mem_algebraicClosure_iff.2 ⟨(X ^ 2 - X + 1) ^ 3 - C J * (X * (1 - X)) ^ 2, Monic.ne_zero (by monicity!), by simp [J, hj]⟩) x.2, i0, fun i j o => i0 ?_, ?_,
    X ^ 3 - C (108 * (J / (4 * J - 27))) * X - C (216 * (J / (4 * J - 27))), ?_⟩
  · rw [e, e] at o
    linear_combination mul_right_cancel₀ n6 o / 3
  · simp only [cr, e, ← sub_mul, mul_div_mul_right _ _ n6, Matrix.cons_val]; ring
  · have m : algebraMap _ (RatFuncAlgebraicClosure₃ k) (J / (4 * J - 27)) = _ := Eq.trans (by rw [map_div₀, map_sub, map_mul, map_ofNat, map_ofNat]; rfl) hJ
    simp only [prod_X_sub_C_fin_three, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    rw [map_mul, map_mul (algebraMap _ (RatFuncAlgebraicClosure₃ k)), map_ofNat, map_ofNat, m]
    simp only [e, Matrix.cons_val]
    rw [show ∀ a b c b' c' : RatFuncAlgebraicClosure₃ k, a = 0 → b = -b' → c = c' → X ^ 3 - C a * X ^ 2 + C b * X - C c = X ^ 3 - C b' * X - C c' by rintro _ _ _ _ _ rfl rfl rfl; simp [sub_eq_add_neg]]
    · generalize 6 * (z ^ 2 - z + 1) / ((z + 1) * (z - 2) * (2 * z - 1)) = κ; ring
    · rw [show ∀ A B : RatFuncAlgebraicClosure₃ k, 108 * (A ^ 3 / B ^ 2) = 3 * A * (6 * A / B) ^ 2 from fun _ _ => by ring]; generalize 6 * (z ^ 2 - z + 1) / ((z + 1) * (z - 2) * (2 * z - 1)) = κ; ring
    · rw [(show ∀ A B : RatFuncAlgebraicClosure₃ k, B ≠ 0 → 216 * (A ^ 3 / B ^ 2) = B * (6 * A / B) ^ 3 from fun _ _ _ => by field_simp; ring) _ _ n7]; generalize 6 * (z ^ 2 - z + 1) / ((z + 1) * (z - 2) * (2 * z - 1)) = κ; ring
theorem isHyperbolicCurveProPGroup_of_map_eq_prod (pg : NormalClosedSubgroupCover) (m5 : M5) {p : ℕ} [Fact p.Prime] {K C : Type} [Field K] [Field C] [CharZero K] [Algebra K C] (l : C →ₐ[K] RatFuncAlgebraicClosure₃ K) (hp : p ≠ 2) (ι : Nonempty (K →+* Qb p)) {f : K[X]} {a : Fin 3 → C}
    (ia : a.Injective) (e : f.map (algebraMap K C) = ∏ i, (X - Polynomial.C (a i))) : f ≠ 0 ∧ (mq p f).ker = PuncturedLineProPKernel p (tt K) f ∧ Pf (GeometricProPGroup p f) ∧ IsHyperbolicCurveProPGroup p (mq p f) := by
  have f0 : f ≠ 0 := fun o => (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero (e.symm.trans (by simp [o]))
  have r : ∀ i, aeval (l (a i)) f = 0 := fun i => by
    rw [aeval_algHom_apply, ← eval_map_algebraMap, e, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), map_zero]
  have := (pg p K _ _ ∅ hp ι (transcendental_coordinate_and_isAlgebraic K).1 (transcendental_coordinate_and_isAlgebraic K).2 _ f0).1
  exact ⟨f0, (QuotientGroup.ker_mk' _).trans (normalCore_eq_self _), m5 p K _ _ _ hp ι f0 (l.injective.ne (ia.ne (show 0 ≠ 1 by decide))) (r 0) (r 1)⟩
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω]
theorem conj_equivariance_transfer {L L' : IntermediateField C Ω} (e : L = L') {E : Type} [Group E] [TopologicalSpace E] {Q : Subgroup E} (h : (Ω ≃ₐ[L] Ω) →* Q) {M : Set Ω} (a : Continuous h) (b : Function.Surjective h)
    (c : h.ker = fixingSubgroup _ M) : ∃ h' : (Ω ≃ₐ[L'] Ω) →* Q, Continuous h' ∧ Function.Surjective h' ∧ h'.ker = fixingSubgroup _ M ∧ ∀ (s : Ω → Ω) (y : E),
      (∀ u, ∃ v, (∀ z, v (s z) = s (u z)) ∧ (h v).1 = y * h u * y⁻¹) → ∀ u, ∃ v, (∀ z, v (s z) = s (u z)) ∧ (h' v).1 = y * h' u * y⁻¹ := by
  subst e; exact ⟨h, a, b, c, fun _ _ => id⟩
variable [IsAlgClosed C] [IsAlgClosed Ω] [CharZero C] {t : Ω} (ht : Transcendental C t) (ha : Algebra.IsAlgebraic C⟮t⟯ Ω) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (ι : Nonempty (C →+* Qb p))
include ht ha hp ι
open scoped Classical in
theorem exists_coordinate_proPTowerField_eq (mi : TowerDeterminedByCusps) {a : Fin 3 → C} (ia : a.Injective) : ∃ t' : Ω, t = algebraMap C Ω (a 1 - a 0) * t' + algebraMap C Ω (a 0) ∧ C⟮t⟯ = C⟮t'⟯ ∧ Transcendental C t' ∧
    ProPTowerField p t (∏ i, (X - Polynomial.C (a i))) = ProPTowerField p t' (pb (Finset.univ.image ![0, 1, cr a])) := by
  have n : a 1 - a 0 ≠ 0 := sub_ne_zero.2 (ia.ne (by decide))
  have n' := (map_ne_zero (algebraMap C Ω)).2 n
  obtain ⟨t', e', e⟩ : ∃ t', t' = (t - algebraMap C Ω (a 0)) / algebraMap C Ω (a 1 - a 0) ∧ t = algebraMap C Ω (a 1 - a 0) * t' + algebraMap C Ω (a 0) := ⟨_, rfl, by field_simp; ring⟩
  have q : C⟮t⟯ = C⟮t'⟯ := (adjoin_simple_le_iff.2 (e ▸ add_mem (mul_mem (_root_.algebraMap_mem _ _) (mem_adjoin_simple_self C t')) (_root_.algebraMap_mem _ _))).antisymm
    (adjoin_simple_le_iff.2 (e' ▸ div_mem (sub_mem (mem_adjoin_simple_self C t) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)))
  refine ⟨t', e, q, fun o => ht (e ▸ ((isAlgebraic_algebraMap _).mul o).add (isAlgebraic_algebraMap _)), ?_⟩
  refine (Set.image_id _).symm.trans (mi p C Ω t ∅ hp ι ht ha inferInstance (.refl _) (.refl _) t' _ _ (fun _ => rfl) q fun V v => ?_)
  have u : V.valuation (algebraMap C Ω (a 1 - a 0)) = 1 := by
    have b := fun c => (V.valuation_le_one_iff _).2 (SurfaceActionLimitTower.A.place_algebraMap_mem v c)
    have c := b (a 1 - a 0)⁻¹
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 n')] at c
    exact (b _).antisymm c
  rw [pb, Finset.prod_image (injective_zero_one_crossRatio ia).injOn, RingEquiv.refl_apply, map_prod, map_prod, map_prod, map_prod]
  rw [Finset.prod_congr rfl fun i _ => show V.valuation (aeval t (X - Polynomial.C (a i))) = V.valuation (aeval t' (X - Polynomial.C (![0, 1, cr a] i))) by
    rw [← one_mul (V.valuation (aeval t' _)), ← u, ← map_mul, triple_eq_affine_zero_one_cr ia i, e]; congr 1; simp only [map_sub (aeval _), aeval_X, aeval_C, map_add, map_mul]; ring]
theorem mul_inv_mem_characterKernelMod_of_fixes (kb : LinearFactorRootsInTower) {B : Finset C} {E : Type} [Group E] [TopologicalSpace E] {Q : Subgroup E} {h : (Ω ≃ₐ[C⟮t⟯] Ω) →* Q} (hc : Continuous h) (hk : h.ker = fixingSubgroup _ (ProPTowerField p t (pb B))) (s : Ω ≃+* Ω)
    (st : s t = t) (sb : ∀ b ∈ B, s (algebraMap C Ω b) = algebraMap C Ω b) (o : ∀ z, z ^ p = 1 → s z = z) {u v} (e : ∀ z, v (s z) = s (u z)) : (h v).1 * (h u).1⁻¹ ∈ CharacterKernelMod p Q := by
  have p0 := (Fact.out : p.Prime).pos
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap C Ω).injective
  have g : ∀ a, a ∈ Ge C⟮t⟯ := fun a => (mem_geometricGroup_iff_fixes_constants C).2 (algEquiv_adjoin_fixes_gen_and_constants a).2
  refine ⟨h v * (h u)⁻¹, Subgroup.mem_iInf.2 fun ⟨φ, c⟩ => ?_, rfl⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω p
  choose ρ hρ using fun b : B => IsAlgClosed.exists_pow_nat_eq (t - algebraMap C Ω b) p0
  let χ := (AddChar.zmodChar p hζ.pow_eq_one).toMonoidHom
  let w := h.comp (Ge C⟮t⟯).subtype
  obtain ⟨i, hi, -⟩ := (kb p C Ω t B hp ι ht ha 1 ρ (by simpa using hρ)).2 (χ.comp (φ.comp w)) ((c.comp_continuous (hc.comp continuous_subtype_val)).comp χ)
    (fun a y => by simp [show w a = 1 from hk.ge ((_root_.mem_fixingSubgroup_iff _).2 fun z m => m _ y)]) fun a => by
      rw [pow_one, MonoidHom.comp_apply, ← map_pow, show φ.comp w a ^ p = 1 from by simpa using pow_card_eq_one (x := φ.comp w a), map_one]
  have r : ∀ (a : Ω ≃+* Ω) (b : B), a t = t → a (algebraMap C Ω b) = algebraMap C Ω b → ρ b ≠ 0 ∧ (a (ρ b) / ρ b) ^ p = 1 := fun a b a1 a2 => by
    have n : ρ b ^ p ≠ 0 := hρ b ▸ fun y => ht (sub_eq_zero.1 y ▸ isAlgebraic_algebraMap _)
    exact ⟨ne_zero_pow p0.ne' n, by rw [div_pow, ← map_pow, div_eq_one_iff_eq n, hρ, map_sub, a1, a2]⟩
  have := (hi ⟨v, g v⟩).trans ((Finset.prod_congr rfl fun b _ => congrArg (fun y => (y / ρ b) ^ (i b).val) (show v (ρ b) = u (ρ b) by
    obtain ⟨n, r1⟩ := r s b st (sb _ b.2)
    have r2 : (u (ρ b) / ρ b) ^ p = 1 := (r u.toRingEquiv b (algEquiv_adjoin_fixes_gen_and_constants u).1 ((algEquiv_adjoin_fixes_gen_and_constants u).2 _)).2
    have := e (ρ b)
    rw [← div_mul_cancel₀ (u (ρ b)) n, map_mul, o _ r2, ← div_mul_cancel₀ (s (ρ b)) n, map_mul, (mem_Ge_iff_fixes_algebraic _ _).1 (g v) _ (IsAlgebraic.of_pow p0 (r1 ▸ isAlgebraic_one)), mul_left_comm,
      div_mul_cancel₀ _ n] at this
    exact mul_left_cancel₀ (ne_zero_pow p0.ne' (r1 ▸ one_ne_zero)) this)).trans (hi ⟨u, g u⟩).symm)
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  exact ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) this)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients

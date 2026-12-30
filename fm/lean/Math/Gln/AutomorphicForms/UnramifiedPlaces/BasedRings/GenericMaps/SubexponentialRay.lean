import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Defs
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.GenericMaps.RecurrenceRoots
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.GenericMaps.AlgebraicRelations
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.G
open Finset Filter Polynomial ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ} {B : Br}
theorem permutation_act_monomial (w : CoordinatePermutations n) (a) : (gl n).act w (tm a) = tm (a ∘ w.symm) := act_monomial₂ (y := gl n) w a
theorem act_e (w : CoordinatePermutations n) (i) : (gl n).act w (tm (Pi.single i 1)) = tm (Pi.single (w i) 1) := (permutation_act_monomial w _).trans (congrArg tm (funext fun j => by simp [Pi.single_apply, Equiv.symm_apply_eq]))
theorem act_es_eq_self (w : CoordinatePermutations n) (k : ℕ) : (gl n).act w (es n k) = es n k := by
  have e : ∀ f : Fin n → WeightLaurentPolynomials n, (univ.val.map f).esymm k = MvPolynomial.aeval f (MvPolynomial.esymm (Fin n) ℤ k) := fun f => (MvPolynomial.aeval_esymm_eq_multiset_esymm _ _ _ _).symm
  have t : (fun i => ((gl n).act w).toIntAlgHom (tv i)) = tv ∘ w := funext fun i => act_e w i
  rw [es, e]
  refine (DFunLike.congr_fun (MvPolynomial.comp_aeval tv ((gl n).act w).toIntAlgHom) _).trans ?_
  rw [t, ← MvPolynomial.aeval_rename, MvPolynomial.rename_esymm]
  congr!
theorem esymm_one_eq_sum_monomial : es n 1 = ∑ i, tm (Pi.single i 1) := by simp [es, Multiset.esymm, Multiset.powersetCard_one, List.sum_ofFn]; rfl
theorem ev_one (a : WeightLattice n) : ev 1 (tm a) = 1 := by simp [ev, tm, pushforward_single₃, tr, mon]
theorem ev_mass (f : WeightLaurentPolynomials n) : ev 1 f = mass f := by
  conv_lhs => rw [K.eq_sum f]
  simp [mass, ev_one]
theorem mass_map_eq_d_of_Gn {Φ : B.A →+* WeightLaurentPolynomials n} (g : B.IsGenericMap₂ Φ) (a) : mass (Φ a) = B.d a := by have := g.2.2.2 a; rw [ev_mass] at this; exact_mod_cast this
theorem map_basis_ne_zero_of_Gn {Φ : B.A →+* WeightLaurentPolynomials n} (g : B.IsGenericMap₂ Φ) (u) : Φ (B.b u) ≠ 0 := fun z => (B.dp u).ne' (by rw [← mass_map_eq_d_of_Gn g, z]; rfl)
theorem generic_act_comp {Φ : B.A →+* WeightLaurentPolynomials n} (g : B.IsGenericMap₂ Φ) (w : CoordinatePermutations n) : B.IsGenericMap₂ (((gl n).act w).comp Φ) :=
  ⟨by rw [RingHom.comp_apply, g.1, act_es_eq_self], fun a => by rw [RingHom.comp_apply, g.2.1]; exact act_bar (y := gl n) w _, fun u η => (g.2.2.1 _ _).trans_eq (co_act (y := gl n) w _ _).symm,
    fun a => by rw [← g.2.2.2, RingHom.comp_apply, K.eq_sum (Φ a)]; simp [ev_one, permutation_act_monomial]⟩
def sA (F : WeightLattice n → B.A) (a : WeightLattice n) : WeightLaurentPolynomials n →+ B.A := .mk' (fun f => sh f F a) fun f g => by
  show (f + g).coeff.sum (fun ν c => c • F (a + ν)) = f.coeff.sum (fun ν c => c • F (a + ν)) + g.coeff.sum fun ν c => c • F (a + ν)
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _
theorem shiftSum_monomial (F : WeightLattice n → B.A) (a ν) : sA F a (tm ν) = F (a + ν) := by show sh _ _ _ = _; simp [sh, tm]
theorem sA_mul (F : WeightLattice n → B.A) (a ν f) : sA F a (f * tm ν) = sh f F (a + ν) :=
  laurent_addHom_ext (f := (sA F a).comp (AddMonoidHom.mulRight (tm ν))) (g := sA F (a + ν)) (fun c => by
    show sA F a (tm c * tm ν) = _; rw [← monomial_add_weight, shiftSum_monomial, shiftSum_monomial, add_assoc, add_comm ν]) f
theorem ker_le (D : BasedRingDeepChamberStatement) {Ψ Φ : B.A →+* WeightLaurentPolynomials n} {io} (h : B.IsShiftCompatible Ψ io) (g : B.IsGenericMap₂ Φ) (r) (z : Ψ r = 0) : Φ r = 0 := by
  have := (D n).1
  obtain ⟨a, e⟩ := (h.2 r).exists
  replace e : r * B.b (io a) = 0 := e.trans (by rw [z]; rfl)
  exact (mul_eq_zero.1 ((map_mul Φ _ _).symm.trans (by rw [e, map_zero]))).resolve_right (map_basis_ne_zero_of_Gn g _)
theorem exists_algebraicIndependent_of_Io (D : BasedRingDeepChamberStatement) {Φ : B.A →+* WeightLaurentPolynomials n} {io} (h : B.IsBasisLatticeIndexing Φ io) : ∃ v : Fin n → B.E, AlgebraicIndependent ℤ fun i => Φ (B.b (v i)) := by
  have := (D n).1
  have p : ∀ᶠ a in deep n, ∀ i, Top (Φ (B.b (io (a + Pi.single i 1)))) (a + Pi.single i 1) :=
    eventually_all.2 fun i => ((D n).2.1 _).eventually (h.mono fun _ h => (⟨h.1, h.2.1⟩ : Top _ _))
  obtain ⟨a, p, q⟩ := (p.and (((D n).2.1 1).eventually p)).exists
  by_cases c : ∑ i, a i + 1 = 0
  · refine ⟨_, ind q fun z => ?_⟩
    simp only [Pi.add_apply, Pi.one_apply, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at z
    obtain rfl : n = 0 := by omega
    simp at c
  · exact ⟨_, ind p c⟩
theorem generic_algebraicIndependent_and_ker_le (D : BasedRingDeepChamberStatement) (T : BasedRingLatticeTheorem₂) (P : BasedRingPsiStatement) {Φ : B.A →+* WeightLaurentPolynomials n} (g : B.IsGenericMap₂ Φ) :
    (∃ v : Fin n → B.E, AlgebraicIndependent ℤ fun i => Φ (B.b (v i))) ∧ ∀ Φ' : B.A →+* WeightLaurentPolynomials n, B.IsGenericMap₂ Φ' → ∀ r, Φ r = 0 → Φ' r = 0 := by
  obtain ⟨io, h⟩ := T n B Φ g
  obtain ⟨Ψ, -, s⟩ := P n B Φ io g h
  obtain ⟨v, hv⟩ := exists_algebraicIndependent_of_Io D h
  exact ⟨⟨v, hv⟩, fun Φ' g' r z => ker_le D s g' r (ker (ker_le D s g) hv r z)⟩
theorem tail {f : ℕ → ℝ} {r : ℝ} (r1 : 1 < r) (h : ∀ᶠ m in atTop, f m ≤ r ^ m) (k : ℕ) : ∃ C, ∀ m, f (k + m) ≤ C * r ^ m := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨r ^ k + ∑ j ∈ range N, |f j|, fun m => ?_⟩
  have s : 0 ≤ ∑ j ∈ range N, |f j| := sum_nonneg fun _ _ => abs_nonneg _
  have o : 1 ≤ r ^ m := one_le_pow₀ r1.le
  have o' : 1 ≤ r ^ k := one_le_pow₀ r1.le
  rcases le_or_gt N (k + m) with c | c
  · have := hN _ c; rw [pow_add] at this; nlinarith
  · have := (le_abs_self _).trans (single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (mem_range.2 c)); nlinarith
theorem ray (D : BasedRingDeepChamberStatement) (T : BasedRingLatticeTheorem₂) (P : BasedRingPsiStatement) (S : BasedRingSubStatement) {Φ : B.A →+* WeightLaurentPolynomials (n + 1)} (g : B.IsGenericMap₂ Φ) : ∃ u : ℕ → B.E,
    (∃ c ≠ 0, ∃ Q, ∀ m, c * tm (Pi.single 0 1) ^ m = ap Q (fun m => Φ (B.b (u m))) m) ∧ ∀ r : ℝ, 1 < r → ∃ C, ∀ m, (B.d (B.b (u m)) : ℝ) ≤ C * r ^ m := by
  obtain ⟨io, h⟩ := T _ B Φ g
  obtain ⟨Ψ, -, s⟩ := P _ B Φ io g h
  obtain ⟨v, hv⟩ := exists_algebraicIndependent_of_Io D h
  obtain ⟨F, F0, hF⟩ := rel (ker_le D s g) hv (tm (Pi.single 0 1))
  have rc : ∀ᶠ a in deep (n + 1), ∑ k ∈ F.support, F.coeff k * B.b (io (a + k • Pi.single 0 1)) = 0 := by
    filter_upwards [(eventually_all_finset F.support).2 fun k _ => ((D _).2.1 (k • Pi.single 0 1)).eventually (s.2 (F.coeff k))] with a ha
    rw [sum_congr rfl ha, ← map_zero (sA (fun a => B.b (io a)) a), ← hF, eval₂_eq_sum, Polynomial.sum, map_sum]
    exact sum_congr rfl fun k _ => by rw [K.monomial_pow_eq, sA_mul]
  have := (D n).1
  obtain ⟨a, p, q⟩ := ((eventually_curry_iff.1 (eventually_map.1 (h.and rc))).and (S n B Φ io g h)).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually p)
  let z : ℕ → WeightLattice (n + 1) := fun m => Fin.cons (m : ℤ) a
  have e : ∀ m k : ℕ, z m + k • Pi.single 0 1 = z (m + k) := fun m k => funext fun i => by cases i using Fin.cases <;> simp [z]
  have sb := fun r r1 => tail (f := fun m => (B.d (B.b (io (z m))) : ℝ)) r1 (q r r1) N
  refine ⟨fun m => io (z (N + m)), occ _ _ (root 0 (z N) _ (fun m => g.2.2.1 _) (fun m => ?_) (fun m ν c => ?_) fun r r1 => ?_) _ F0 fun m => ?_, sb⟩
  · rw [e]; exact (hN _ (N.le_add_right m)).1.1.trans_ne one_ne_zero
  · have := congrArg (fun x => (Φ x).coeff ν) (hN _ (N.le_add_right m)).1.2.2.1
    simp only [map_mul, map_sum, g.1, esymm_one_eq_sum_monomial, mul_comm _ (Φ _), mul_sum, co_sum, coeff_mul_monomial_weight] at this
    by_contra! k
    rw [sum_eq_zero fun j _ => k j, eq_comm, sum_eq_zero_iff_of_nonneg fun i _ => g.2.2.1 _ _] at this
    refine c (Eq.trans ?_ (this 0 (mem_univ _)))
    exact congrArg (fun y => (Φ (B.b (io y))).coeff ν) ((e (N + m) 1).symm.trans (by rw [one_smul]; rfl))
  · simpa only [mass_map_eq_d_of_Gn g] using sb r r1
  · have := congrArg Φ (hN _ (N.le_add_right m)).2
    rw [map_sum, map_zero] at this
    refine (sum_eq_of_subset _ (fun _ => by exact zero_mul _) (support_map_subset Φ F)).trans (Eq.trans (sum_congr rfl fun k _ => ?_) this)
    rw [coeff_map, map_mul]; exact congrArg (fun y => _ * Φ (B.b (io y))) ((e (N + m) k).trans (by rw [add_assoc])).symm
end UnramifiedPlaces.BasedRingRigidity.G

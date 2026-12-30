import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.CyclotomicCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.ZerosAtConjugatePlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Polynomial IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem eq_zero_of_aeval_prod_X_sub_C_eq_zero {C V : Type} [Field C] [AddCommGroup V] [Module C V] (K : Module.End C V) (s : Multiset C) (h : ∀ a ∈ s, ∀ w, K w = a • w → w = 0) :
    ∀ w, aeval K (s.map (X - Polynomial.C ·)).prod w = 0 → w = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro w e
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply] at e
    exact ih (fun b m => h b (Multiset.mem_cons_of_mem m)) w (h a (Multiset.mem_cons_self _ _) _ (by simpa [sub_eq_zero] using e))
theorem exists_eigenvalue_of_pow_of_unique {C V : Type} [Field C] [CharZero C] [IsAlgClosed C] [AddCommGroup V] [Module C V] (K : Module.End C V) {v : V} {M : ℕ} {ν : C} (m : M ≠ 0) (n : ν ≠ 0) (e : (K ^ M) v = ν • v)
    (h : ∀ (a b : C) w w', w ≠ 0 → w' ≠ 0 → K w = a • w → K w' = b • w' → a ^ M = ν → b ^ M = ν → a = b) : ∃ a : C, K v = a • v := by
  classical
  have f := (IsAlgClosed.splits (X ^ M - Polynomial.C ν : C[X])).eq_prod_roots_of_monic (monic_X_pow_sub_C ν m)
  have d := nodup_roots (separable_X_pow_sub_C ν (Nat.cast_ne_zero.2 m) n)
  have r : ∀ a ∈ (X ^ M - Polynomial.C ν : C[X]).roots, a ^ M = ν := fun a o => by simpa [sub_eq_zero] using isRoot_of_mem_roots o
  have z : aeval K (X ^ M - Polynomial.C ν : C[X]) v = 0 := by simp [e]
  rw [f] at z
  generalize (X ^ M - Polynomial.C ν : C[X]).roots = s at d r z
  by_cases c : ∀ a ∈ s, ∀ w, K w = a • w → w = 0
  · exact ⟨0, by simp [eq_zero_of_aeval_prod_X_sub_C_eq_zero K s c v z]⟩
  push Not at c
  obtain ⟨a, o, w, w1, w2⟩ := c
  rw [← Multiset.cons_erase o, Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, Module.End.mul_apply] at z
  have := eq_zero_of_aeval_prod_X_sub_C_eq_zero K _ (fun b o' u q => by_contra fun u0 => (d.mem_erase_iff.1 o').1 (h b a u w u0 w2 q w1 (r b (Multiset.mem_of_mem_erase o')) (r a o))) _ z
  exact ⟨a, by simpa [sub_eq_zero] using this⟩
theorem eq_zero_of_forall_sy_eq_zero₄ {C : Type} [Field C] {h : ℕ} {v : Ix h → C} (e : ∀ w, sy w v = 0) : v = 0 := by
  classical
  funext i
  cases i with
  | inl i => simpa [sy, Pi.single_apply] using e (Pi.single (.inr i) 1)
  | inr i => simpa [sy, Pi.single_apply] using e (Pi.single (.inl i) 1)
theorem sy_sum_left {C : Type} [Field C] {h n : ℕ} (b : Fin n → C) (f : Fin n → Ix h → C) (v : Ix h → C) : sy (fun k => ∑ i, b i * f i k) v = ∑ i, b i * sy (f i) v := by
  simp only [sy, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem sy_smul_add_eq_zero {C : Type} [Field C] {h : ℕ} {μ c : C} {a a' b b' : Ix h → C} (i : sy (-μ • a + a') b' = 0) (j : sy a' b' = c * sy a b) : sy a (μ • b' + (-c • b + 0)) = 0 := by
  have : sy a (μ • b' + (-c • b + 0)) = sy a' b' - c * sy a b - sy (-μ • a + a') b' := by
    simp only [sy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, i, j, sub_self, sub_self]
variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
include hp
theorem norm_pow_sub_one_le_and_padicLogNearOne_pow {a : ℂ_[p]} (h : ‖a - 1‖ ≤ (p : ℝ)⁻¹) (n : ℕ) : ‖a ^ n - 1‖ ≤ (p : ℝ)⁻¹ ∧ padicLogNearOne (a ^ n) = n * padicLogNearOne a := by
  obtain ⟨s, t⟩ := padicLogNearOne_spec hp h
  have : ‖n * padicLogNearOne a‖ ≤ (p : ℝ)⁻¹ ∧ NormedSpace.exp (n * padicLogNearOne a) = a ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_one_mul, pow_succ, ← ih.2]; exact (e1_add hp ih.1 s).imp_right (·.trans (by rw [t]))
  rw [← this.2]
  exact ⟨(exp_norm ex_holds₂ hp (by simp) this.1).trans_le this.1, padicLogNearOne_exp hp this.1⟩
theorem pow_injective_of_norm_sub_one_le {a b : ℂ_[p]} (h : ‖a - 1‖ ≤ (p : ℝ)⁻¹) (h' : ‖b - 1‖ ≤ (p : ℝ)⁻¹) {n : ℕ} (m : n ≠ 0) (e : a ^ n = b ^ n) : a = b := by
  have := (norm_pow_sub_one_le_and_padicLogNearOne_pow hp h n).2
  rw [e, (norm_pow_sub_one_le_and_padicLogNearOne_pow hp h' n).2] at this
  rw [← (padicLogNearOne_spec hp h).2, ← mul_left_cancel₀ (Nat.cast_ne_zero.2 m) this, (padicLogNearOne_spec hp h').2]
variable {X : ClosedCurveField p} {t : X.Ω} (ht : Transcendental (Qb p) t)
include ht
theorem eq_zero_of_smul_eq_char_zpow_mul (tt : TT) {b : ℂ_[p]} {i : ℤ} (i0 : i ≠ 0) (h : HoldsNearIdentity₃ X fun s => ‖zC p (X.χ s) - 1‖ ≤ (p : ℝ)⁻¹ → X.res s • b = zC p (X.χ s) ^ i * b) : b = 0 := by
  obtain ⟨S, f, k⟩ := h
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 _ ht).2.1 0).1
  obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 V v.1).2.2.2 S f
  have o : {σ : padicAbsGaloisGroup p | ‖((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ < (p : ℝ)⁻¹} ∈ nhds 1 :=
    (isOpen_lt (padicCyclotomicChar_cont.sub continuous_const).norm continuous_const).mem_nhds (by simpa using (Fact.out : p.Prime).pos)
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 o
  refine (tt p (U ⊓ ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩) b hp).1 i (fun σ m => ?_) i0
  obtain ⟨s, s1, -, rfl⟩ := hU σ m.1
  refine k s s1 ?_
  rw [← map_one (zC p), ← map_sub]
  exact (padicComplex_norm_algebraMap _).trans_le (hE m.2).le
theorem exists_pow_mem_fixing_of_finite {s : X.Au} (e : s t = t) {S : Set X.Ω} (f : S.Finite) : ∃ j ≠ 0, s ^ j ∈ X.PointwiseFixingSubgroup S := by
  have := ((ev_holds₂ p X hp).2 _ ht).1
  have := hs_gal ℚ_[p]⟮t⟯
  obtain ⟨H, o, w⟩ := klO (L := ℚ_[p]⟮t⟯) (fg_adjoin_of_finite (F := ℚ_[p]) f)
  have := H.quotient_finite_of_isOpen o
  let r : (X.Ω ≃ₐ[ℚ_[p]⟮t⟯] X.Ω) →* X.Au := .mk' (·.restrictScalars ℚ_[p]) fun _ _ => rfl
  obtain ⟨g, rfl⟩ : ∃ g, r g = s := ⟨.ofRingEquiv (f := s.toRingEquiv) fun u => (adjoin_simple_le_iff.2 e : ℚ_[p]⟮t⟯ ≤
    (RingHom.eqLocusField (s : X.Ω →+* X.Ω) (.id _)).toIntermediateField s.commutes) u.2, rfl⟩
  obtain ⟨j, j0, -, m⟩ := H.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite g
  exact ⟨j, j0.ne', map_pow r g j ▸ mem_Fx_iff_forall_apply_eq.2 fun z o => w _ m z (subset_adjoin _ _ o)⟩
end ProPGrothendieck.HyperbolicCurves

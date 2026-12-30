import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open ProPGrothendieck.CurveTowers Multiplicative Polynomial
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt mem_level_iff_pow_dvd isOpen_level_of_continuous)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup)
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {N H V D O S W : Subgroup P} {E y : P → ℤ_[p]} {a d : P} {γ c : MulAut P} {τ : P →* Multiplicative ℤ_[p]} {n : ℕ}
section
omit [TopologicalSpace P]
def autPolynomialEnd (γ : MulAut P) (f : ℤ[X]) : Module.End ℤ (P → ℤ_[p]) := aeval (LinearMap.funLeft ℤ ℤ_[p] γ : Module.End ℤ (P → ℤ_[p])) f
theorem autPolynomialEnd_apply (f : ℤ[X]) (d) : autPolynomialEnd γ f E d = f.sum fun i x => x * E ((γ ^ i) d) := by
  have : ∀ (i : ℕ) d, ((LinearMap.funLeft ℤ ℤ_[p] γ : Module.End ℤ (P → ℤ_[p])) ^ i) E d = E ((γ ^ i) d) := fun i => i.rec (fun _ => rfl) fun i o d => by rw [pow_succ', pow_succ]; exact o (γ d)
  rw [autPolynomialEnd, aeval_endomorphism, sum_def, Finset.sum_apply, sum_def]
  simp only [Pi.smul_apply, this, zsmul_eq_mul]
theorem autPolynomialEnd_mul (f g : ℤ[X]) : autPolynomialEnd γ (f * g) E = autPolynomialEnd γ f (autPolynomialEnd γ g E) := by simp only [autPolynomialEnd, map_mul]; rfl
theorem autPolynomialEnd_eq_const_mul (k : ∀ d ∈ H, γ d ∈ H) {x : ℤ_[p]} (e : ∀ d ∈ H, E d = x * y d) (f : ℤ[X]) : ∀ d ∈ H, autPolynomialEnd γ f E d = x * autPolynomialEnd γ f y d := fun d m => by
  simp only [autPolynomialEnd_apply, sum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [e _ (mulAut_pow_apply_mem_of_maps_to k i d m), mul_left_comm]
theorem autPolynomialEnd_apply_eq_zero (k : ∀ d ∈ H, γ d ∈ H) (e : ∀ d ∈ H, E d = 0) (f : ℤ[X]) : ∀ d ∈ H, autPolynomialEnd γ f E d = 0 := fun d m => (autPolynomialEnd_eq_const_mul (y := E) k (fun d m => (e d m).trans (zero_mul _).symm) f d m).trans (zero_mul _)
theorem autPolynomialEnd_X_pow_sub_one (m : ℕ) (d) : autPolynomialEnd γ (X ^ m - 1) E d = E ((γ ^ m) d) - E d := by
  have := autPolynomialEnd_apply (E := E) (γ := γ) (monomial m 1) d
  rw [sum_monomial_index _ _ (by simp), monomial_one_right_eq_X_pow] at this
  simpa [autPolynomialEnd] using this
theorem exists_autPolynomialEnd_cyclotomic_projector (k : ∀ d ∈ H, γ d ∈ H) {m : ℕ} (v : n ∣ m) : ∃ f : ℤ[X], ∀ E : P → ℤ_[p], ((∀ d ∈ H, E ((γ ^ m) d) = E d) → ∀ d ∈ H, autPolynomialEnd γ (cyclotomic n ℤ) (autPolynomialEnd γ f E) d = 0) ∧
    ((∀ d ∈ H, autPolynomialEnd γ (cyclotomic n ℤ) E d = 0) → ∀ d ∈ H, autPolynomialEnd γ f E d = m * E d) := by
  obtain ⟨g, e⟩ := (cyclotomic.dvd_X_pow_sub_one n ℤ).trans (show _ ∣ X ^ m - 1 by obtain ⟨w, rfl⟩ := v; rw [pow_mul]; exact sub_one_dvd_pow_sub_one _ _)
  generalize cyclotomic n ℤ = Φ at e
  refine ⟨X * derivative Φ * g, fun E => ⟨fun h => ?_, fun h d m' => ?_⟩⟩
  · rw [← autPolynomialEnd_mul, mul_left_comm, ← e, autPolynomialEnd_mul]
    exact autPolynomialEnd_apply_eq_zero k (fun d m => by rw [autPolynomialEnd_X_pow_sub_one, h d m, sub_self]) _
  have e' := congrArg (X * derivative ·) e
  have e2 : (X : ℤ[X]) * derivative (X ^ m - 1) = (m : ℤ[X]) * X ^ m := by
    clear e e' h v
    cases m
    · simp
    simp only [derivative_sub, derivative_X_pow_succ, derivative_one, map_add, map_natCast, map_one]; push_cast; ring
  simp only [e2, derivative_mul] at e'
  have := autPolynomialEnd_apply_eq_zero k h ((m : ℤ[X]) * g - X * derivative g) d m'
  rw [← autPolynomialEnd_mul, show ((m : ℤ[X]) * g - X * derivative g) * Φ = X * derivative Φ * g - (m : ℤ[X]) by linear_combination e' - (m : ℤ[X]) * e, autPolynomialEnd, map_sub] at this
  simpa [autPolynomialEnd, sub_eq_zero] using this
theorem apply_pow_apply_eq_of_invariant (t : ∀ d, τ (γ d) = τ d) (i : ℕ) (d) : τ ((γ ^ i) d) = τ d := i.rec rfl fun i o => by rw [pow_succ']; exact (t _).trans o
theorem normalizesSubgroup_inf_lv (k : normalizesSubgroup V D) (j) : normalizesSubgroup V (D ⊓ LevelSubgroupAt τ j) := fun d m s o => ⟨k d m.1 s o, mem_level_iff_pow_dvd.2 (by simpa using mem_level_iff_pow_dvd.1 m.2)⟩
theorem normalizesSubgroup_self : normalizesSubgroup V V := fun _ m _ o => mul_mem (mul_mem (inv_mem o) m) o
theorem ker_le_level (j) : τ.ker ≤ LevelSubgroupAt τ j := fun d m => mem_level_iff_pow_dvd.2 (by simp [show τ d = 1 from m])
theorem isTransversalFamily_pow_lv {T : P} {j : ℕ} (l : W ≤ S) (m : T ∈ W) (e : (τ T).toAdd = p ^ j) : isTransversalFamily (W ⊓ LevelSubgroupAt τ j) (W ⊓ (S ⊓ LevelSubgroupAt τ (j + 1))) fun i : Fin p => T ^ i.1 := by
  have p0 : (p : ℤ_[p]) ^ j ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have : ∀ (i : ℕ) v x, (τ v).toAdd = p ^ j * x → ((T ^ i)⁻¹ * v ∈ LevelSubgroupAt τ (j + 1) ↔ PadicInt.toZMod x = i) := fun i v x o => by
    rw [mem_level_iff_pow_dvd, show (τ ((T ^ i)⁻¹ * v)).toAdd = p ^ j * (x - i) by simp [e, o]; ring, pow_succ, mul_dvd_mul_iff_left p0, ← FreeQuotientUniqueCurveFinGen.a2_z, map_sub, map_natCast, sub_eq_zero]
  refine ⟨fun i => (W ⊓ LevelSubgroupAt τ j).pow_mem ⟨m, mem_level_iff_pow_dvd.2 e.symm.dvd⟩ _, fun i i' o => Fin.ext ?_, fun v o => ?_⟩
  · have := (this i _ i' (by simp [e, mul_comm])).1 o.2.2
    rw [← ZMod.val_cast_of_lt i.2, ← this, map_natCast, ZMod.val_cast_of_lt i'.2]
  obtain ⟨x, z⟩ := mem_level_iff_pow_dvd.1 o.2
  have w := mul_mem (inv_mem (pow_mem m (PadicInt.toZMod x).val)) o.1
  exact ⟨⟨_, ZMod.val_lt (PadicInt.toZMod x)⟩, w, l w, (this _ v x z).2 (ZMod.natCast_zmod_val _).symm⟩
end
theorem autPolynomialEnd_mem_padicHomOn (h : E ∈ pmC p N H) (c : Continuous γ) (k : ∀ d ∈ H, γ d ∈ H) (n : ∀ d ∈ N, γ d ∈ N) (f : ℤ[X]) : autPolynomialEnd γ f E ∈ pmC p N H := by
  convert Submodule.sum_mem _ fun i (_ : i ∈ f.support) => Submodule.smul_mem _ (f.coeff i : ℤ_[p]) (padicHomOn_comp_aut_pow h c k n i)
  exact funext fun d => by rw [autPolynomialEnd_apply, Finset.sum_apply]; rfl
theorem pmC_apply_conj_eq_of_inv_mul_mem (h : E ∈ pmC p N D) (k : normalizesSubgroup V D) (m : d ∈ D) {v v' : P} (o : v ∈ V) (w : v⁻¹ * v' ∈ D) : E (v'⁻¹ * d * v') = E (v⁻¹ * d * v) := by
  rw [← pmC_apply_conj_mul h k m v o _ w, mul_inv_cancel_left]
theorem sum_mem_padicHomOn {ι : Type} (s : Finset ι) {F : ι → P → ℤ_[p]} (h : ∀ i, F i ∈ pmC p N H) : (fun d => ∑ i ∈ s, F i d) ∈ pmC p N H := by
  convert Submodule.sum_mem _ fun i (_ : i ∈ s) => h i
  exact (Finset.sum_apply _ _ _).symm
variable [IsTopologicalGroup P] [CompactSpace P]
theorem exists_cyclotomic_annihilated_eq_sum_conj_next_level (f : fewClassesModPrime p P) (fk : EveryKillingClassIsNorm p N O) (q : HasOrderPrimeToP p γ) (ct : Continuous τ) (tg : ∀ d, τ (γ d) = τ d) (o : IsOpen (W : Set P)) (l1 : N ≤ W) (l2 : W ≤ S) (l3 : W ≤ O) (l4 : N ≤ τ.ker)
    (n1 : normalizesSubgroup S W) (n2 : normalizesSubgroup S N) (g1 : ∀ d ∈ S, γ d ∈ S) (g2 : ∀ d ∈ N, γ d ∈ N) (r : ¬ p ∣ W.relIndex S) (pn : ¬ p ∣ n) {T : P} {j : ℕ} (m : T ∈ W) (e : (τ T).toAdd = p ^ j)
    (h : E ∈ pmC p N (S ⊓ LevelSubgroupAt τ j)) (z : ∀ d ∈ S ⊓ LevelSubgroupAt τ j, autPolynomialEnd γ (cyclotomic n ℤ) E d = 0) : ∃ E' ∈ pmC p N (S ⊓ LevelSubgroupAt τ (j + 1)), ∀ d ∈ S ⊓ LevelSubgroupAt τ (j + 1),
      autPolynomialEnd γ (cyclotomic n ℤ) E' d = 0 ∧ E d = ∑ i ∈ Finset.range p, E' ((T ^ i)⁻¹ * d * T ^ i) := by
  set S1 := S ⊓ LevelSubgroupAt τ (j + 1)
  have o1 : IsOpen (S1 : Set P) := (Subgroup.isOpen_mono l2 o).inter (isOpen_level_of_continuous ct)
  have o2 : IsOpen (↑(W ⊓ S1) : Set P) := o.inter o1
  have k1 : N ≤ S1 := le_inf (l1.trans l2) (l4.trans (ker_le_level _))
  have k2 : S1 ≤ S ⊓ LevelSubgroupAt τ j := fun d m => ⟨m.1, mem_level_iff_pow_dvd.2 ((pow_dvd_pow _ j.le_succ).trans (mem_level_iff_pow_dvd.1 m.2))⟩
  have n3 : normalizesSubgroup S S1 := normalizesSubgroup_inf_lv normalizesSubgroup_self _
  have n4 : normalizesSubgroup S (W ⊓ S1) := fun d m s o => ⟨n1 d m.1 s o, n3 d m.2 s o⟩
  have n5 : normalizesSubgroup S1 (W ⊓ S1) := fun d m s o => n4 d m s o.1
  have g3 : ∀ d ∈ S1, γ d ∈ S1 := fun d m => ⟨g1 d m.1, mem_level_iff_pow_dvd.2 (tg d ▸ mem_level_iff_pow_dvd.1 m.2)⟩
  have ts : ∀ i : ℕ, T ^ i ∈ S := fun i => pow_mem (l2 m) i
  obtain ⟨y, hy, ey⟩ := exists_pmC_eq_sum_conj_transversal fk (inf_le_left.trans l3) (isTransversalFamily_pow_lv l2 m e) o2 (le_inf l1 k1) (inf_le_inf_left _ (k2.trans inf_le_right)) (fun d m s o => n4 d m s (l2 o.1)) (mem_pmC_of_le h (inf_le_inf_right _ l2))
  have := finiteIndex_of_isOpen_subgroup₂ o2
  let _ := ((W ⊓ S1).subgroupOf S1).fintypeQuotientOfFiniteIndex
  obtain ⟨F, hF, eF⟩ := exists_padicHomOn_eq_sum_conj (isTransversalFamily_quotient_out S1 _) o2 (le_inf l1 k1) inf_le_right n5 (fun d m s o => n2 d m s o.1) hy
  replace r : ¬ p ∣ (W ⊓ S1).relIndex S1 := fun x => r (x.trans (by
    have := normal_subgroupOf_of_normalizesSubgroup n1
    rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_subgroupOf (inf_le_left : S1 ≤ S)]
    exact Subgroup.relIndex_dvd_index_of_normal _ _))
  have r0 : ((W ⊓ S1).relIndex S1 : ℤ_[p]) ≠ 0 := fun x => padicInt_not_dvd_natCast_of_not_dvd r (x ▸ dvd_zero _)
  have a : ∀ d ∈ S1, ∑ i ∈ Finset.range p, F ((T ^ i)⁻¹ * d * T ^ i) = (W ⊓ S1).relIndex S1 * E d := fun d x => mul_left_cancel₀ r0 (by
    rw [← padicHomOn_map_pow (sum_mem_padicHomOn _ fun i => padicHomOn_comp_conj hF n3 n2 (ts i)) x, ← padicHomOn_map_pow h (k2 x)]
    have x := pow_relIndex_mem_of_normalizesSubgroup n5 x
    generalize d ^ _ = d at x ⊢
    simp only [fun i => eF _ (n4 d x _ (ts i))]
    rw [Finset.sum_comm, Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card, ← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun s _ => ?_
    obtain ⟨s, u⟩ := s.out
    rw [← pmC_apply_conj h (k2 x.2) (k2 u), ey _ (n5 d x s u), Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have w : (s * T ^ i.1)⁻¹ * (T ^ i.1 * s) ∈ W := by simpa [mul_assoc] using mul_mem (inv_mem (pow_mem m i.1)) (n1 _ (pow_mem m i.1) s u.1)
    simpa [mul_assoc] using pmC_apply_conj_eq_of_inv_mul_mem hy n4 x (mul_mem u.1 (ts i)) ⟨w, l2 w, ker_le_level _ (by rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (τ s), inv_mul_cancel])⟩)
  obtain ⟨M, pM, hM⟩ := exists_coprime_aut_pow_fixes_padicHomOn f q o1 k1 g3 g2
  obtain ⟨g, hg⟩ := exists_autPolynomialEnd_cyclotomic_projector (p := p) g3 (dvd_mul_left n M)
  obtain ⟨v, hv⟩ := padicInt_isUnit_of_not_dvd (padicInt_not_dvd_natCast_of_not_dvd (hp.out.not_dvd_mul r (hp.out.not_dvd_mul pM pn)))
  refine ⟨v⁻¹.1 • autPolynomialEnd γ g F, Submodule.smul_mem _ _ (autPolynomialEnd_mem_padicHomOn hF q.1 g3 g2 g), fun d x => ⟨?_, ?_⟩⟩
  · rw [autPolynomialEnd_eq_const_mul (E := v⁻¹.1 • autPolynomialEnd γ g F) (x := v⁻¹.1) (y := autPolynomialEnd γ g F) g3 (fun _ _ => rfl) _ d x, (hg F).1 _ d x, mul_zero]
    exact fun d x => sub_eq_zero.1 (zero_dvd_iff.1 (pow_mul γ M n ▸ dvd_apply_pow_sub_of_dvd_apply_sub (mulAut_pow_apply_mem_of_maps_to g3 M) (fun d x => by rw [hM F hF d x, sub_self]) n d x))
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [Units.eq_inv_mul_iff_mul_eq, hv, Nat.cast_mul, mul_assoc, ← (hg E).2 (fun d x => z d (k2 x)) d x, ← autPolynomialEnd_eq_const_mul g3 a g d x]
  simp only [autPolynomialEnd_apply, sum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => congrArg _ ?_
  rw [map_mul, map_mul, map_inv]
  exact (pmC_apply_conj_eq_of_inv_mul_mem hF n3 (mulAut_pow_apply_mem_of_maps_to g3 l d x) (ts i) ⟨S.mul_mem (inv_mem (ts i)) (mulAut_pow_apply_mem_of_maps_to g1 l _ (ts i)), ker_le_level _ (by rw [MonoidHom.mem_ker, map_mul, map_inv, apply_pow_apply_eq_of_invariant tg, inv_mul_cancel])⟩).symm
end ProPGrothendieck.MotivicMarkedExtensions.T1.G

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part35
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part22

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlaceCondition PlacesInDistinctOrbits)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem conj_map_ofAdd_mul_mem_of_isClosed {N : Subgroup Q} (hN : IsClosed (N : Set Q)) (f : Multiplicative ℤ_[p] →ₜ* Q) (q : Q) {z : ℤ_[p]} (h : q * f (ofAdd z) * q⁻¹ ∈ N) (y : ℤ_[p]) : q * f (ofAdd (y * z)) * q⁻¹ ∈ N := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun y : ℤ_[p] => q * f (ofAdd (y * z)) * q⁻¹ ∈ N) y (hN.preimage ?_) fun n => ?_
  · exact (continuous_const.mul ((map_continuous f).comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))).mul continuous_const
  · rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, ← conj_pow]
    exact pow_mem h n
omit [IsTopologicalGroup Q] in
theorem padicHom_ofAdd_natCast (f : Multiplicative ℤ_[p] →ₜ* Q) (m : ℕ) : f (ofAdd (m : ℤ_[p])) = f (ofAdd 1) ^ m := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
omit [IsTopologicalGroup Q] in
theorem conj_padicHom_pow (f : Multiplicative ℤ_[p] →ₜ* Q) (q : Q) (x : Multiplicative ℤ_[p]) (m : ℕ) : (q * f x * q⁻¹) ^ m = q * f (ofAdd (x.toAdd * m)) * q⁻¹ := by
  rw [conj_pow, ← map_pow, mul_comm, ← nsmul_eq_mul, ofAdd_nsmul, ofAdd_toAdd]
theorem conj_padicHom_mul_mem_of_isClosed {N : Subgroup Q} (hN : IsClosed (N : Set Q)) (f : Multiplicative ℤ_[p] →ₜ* Q) (q : Q) {m : ℕ} (h : q * f (ofAdd 1) ^ m * q⁻¹ ∈ N) (y : ℤ_[p]) : q * f (ofAdd (y * m)) * q⁻¹ ∈ N :=
  conj_map_ofAdd_mul_mem_of_isClosed hN f q (by rw [padicHom_ofAdd_natCast f m]; exact h) y
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q)
theorem filledKernel_le_markPower_sup_closure (B : OpenSubgroup Y.Q) (J : Finset Y.Q) (a : ℕ) (h : ∀ q, cu S 0 q ∉ B) :
    Kf S B J a ≤ (CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure := by
  rw [show cu S 0 1 = S.c 0 (ofAdd 1) by simp only [cu, one_mul, inv_one, mul_one]]
  have cN := Subgroup.isClosed_topologicalClosure (CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {S.c 0 (ofAdd 1) ^ p})
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) cN
  rintro d ⟨dB, i, q, x, -, rfl⟩
  by_cases i0 : i = 0
  · subst i0
    rw [if_pos rfl, pow_one] at dB ⊢
    obtain ⟨y, hy⟩ : (p : ℤ_[p]) ∣ x.toAdd := by
      by_contra n
      obtain ⟨w, hw⟩ := (PadicInt.isUnit_iff.2 ((PadicInt.norm_le_one _).antisymm (not_lt.1 fun l => n (PadicInt.norm_lt_one_iff_dvd _ |>.1 l)))).exists_left_inv
      have := conj_map_ofAdd_mul_mem_of_isClosed B.isClosed (S.c 0) q (z := x.toAdd) dB w
      rw [hw] at this
      exact h q this
    have := conj_padicHom_mul_mem_of_isClosed cN (S.c 0) q (m := p) (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) q))) y
    rwa [mul_comm, ← hy, ofAdd_toAdd] at this
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 i0
    rw [if_neg i0, conj_padicHom_pow]
    exact conj_padicHom_mul_mem_of_isClosed cN _ q (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.le_topologicalClosure _ (Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure (Set.mem_range_self i)) q)))) _
theorem filledKernel_le_normal_and_le_ker {t : Y.Q →* Y.Q} (re : RetractsOnUnramifiedPart S t) (B : OpenSubgroup Y.Q) (J : Finset Y.Q) (a : ℕ) :
    Kf S B J a ≤ B ∧ ((Kf S B J a).subgroupOf B.toSubgroup).Normal ∧ Kf S B J a ≤ t.ker := by
  refine ⟨Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun d h => h.1) B.isClosed, ⟨fun n hn g => ?_⟩, ?_⟩
  · have cK : IsClosed (((Kf S B J a).comap (MulAut.conj g.1).toMonoidHom : Subgroup Y.Q) : Set Y.Q) :=
      (Subgroup.isClosed_topologicalClosure _).preimage ((continuous_const.mul continuous_id).mul continuous_const)
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) cK hn
    rintro d ⟨dB, i, q, x, k, rfl⟩
    refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨B.mul_mem (B.mul_mem g.2 dB) (B.inv_mem g.2), i, g.1 * q, x, fun ⟨i0, z, zJ, u, uB, c, e⟩ => k ⟨i0, z, zJ, g.1⁻¹ * u, B.mul_mem (B.inv_mem g.2) uB, c, ?_⟩, ?_⟩)
    · rw [mul_assoc, mul_assoc, ← mul_assoc u, ← e, inv_mul_cancel_left]
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← conj_pow]
      group
  · have ck : IsClosed ((t.ker : Subgroup Y.Q) : Set Y.Q) := isClosed_singleton.preimage re.2.1.1
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) ck
    rintro d ⟨-, i, q, x, -, rfl⟩
    have := conj_map_ofAdd_mul_mem_of_isClosed ck (S.c i) q (z := 1) (re.2.2.1 i q) x.toAdd
    rw [mul_one, ofAdd_toAdd] at this
    exact pow_mem this _
end
section
variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℕ → Qb p}
theorem norm_root_succ_sub_one_pow_eq (o : p ≠ 2) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (n : ℕ) : ‖ζ (n + 1) - 1‖ ^ p ^ n = ‖ζ 1 - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' p, pow_mul, ← ih]; congr 1; exact (U.norm_primitiveRoot_sub_one_bounds o z n).2.2
theorem exists_inv_le_norm_primitiveRoot_sub_one (o : p ≠ 2) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {c : ℝ} (c1 : 1 < c) : ∃ k ≠ 0, c⁻¹ ≤ ‖ζ (k + 1) - 1‖ := by
  have c0 : 0 < c := zero_lt_one.trans c1
  have h0 : 0 < ‖ζ 1 - 1‖ := lt_trans (by have := hp.out.pos; positivity) (U.norm_primitiveRoot_sub_one_bounds o z 0).1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 (inv_lt_one_of_one_lt₀ c1)
  refine ⟨n + 1, by omega, not_lt.1 fun l => ?_⟩
  have := pow_lt_pow_left₀ l (norm_nonneg _) (pow_ne_zero (n + 1) hp.out.ne_zero)
  rw [norm_root_succ_sub_one_pow_eq o z] at this
  exact lt_asymm hn (this.trans_le (pow_le_pow_of_le_one (inv_nonneg.2 c0.le) (inv_le_one_of_one_le₀ c1.le) ((Nat.lt_succ_self n).trans (Nat.lt_pow_self hp.out.one_lt)).le))
theorem norm_root_sub_one_pow_pow_eq (o : p ≠ 2) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (κ c k i : ℕ) : (‖ζ (κ + 1) - 1‖ ^ i) ^ p ^ (κ + c) = ‖ζ (k + 1) - 1‖ ^ (i * p ^ c * p ^ k) := by
  rw [mul_comm _ (p ^ k), pow_mul _ (p ^ k), norm_root_succ_sub_one_pow_eq o z, ← norm_root_succ_sub_one_pow_eq o z κ, ← pow_mul, ← pow_mul]
  congr 1
  ring
end
section
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v)
include na
theorem val_pow_sub_pow_lt_one {A B : F} (h : v (A - B) < 1) (k : v B ≤ 1) (M : ℕ) : v (A ^ M - B ^ M) < 1 := by
  have a1 : v A ≤ 1 := T.K.absoluteValue_le_of_sub_le na h.le k
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show A ^ (M + 1) - B ^ (M + 1) = A ^ M * (A - B) + (A ^ M - B ^ M) * B by ring]
    refine et_alt na ?_ ?_ <;> rw [map_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_right (by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) a1) (v.nonneg _) h
    · exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) ih k
theorem abv_sum_pow_prime_pow_sub_sum_lt_one {p : ℕ} [hp : Fact p.Prime] (vp : v p < 1) {ι : Type} (s : Finset ι) (f : ι → F) (hf : ∀ i, v (f i) ≤ 1) (n : ℕ) : v (∑ i ∈ s, f i) ≤ 1 ∧ v ((∑ i ∈ s, f i) ^ p ^ n - ∑ i ∈ s, f i ^ p ^ n) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.out.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨(na _ _).trans (max_le (hf a) ih.1), ?_⟩
    convert et_alt na (CurveTowers.S.frobenius_abv_add_pow_pow_sub_lt_one na vp (hf a) ih.1 n) ih.2 using 2
    ring
end
section
variable {K E ι : Type} [Field K] [Field E] {G : Subring (K × E)} (s : Finset ι) {f : ι → K} {g : ι → E}
theorem prod_pair_mem (h : ∀ i, (f i, g i) ∈ G) : (∏ i ∈ s, f i, ∏ i ∈ s, g i) ∈ G := by
  have := prod_mem (S := G) (t := s) fun i _ => h i
  rwa [show ∏ i ∈ s, (f i, g i) = (∏ i ∈ s, f i, ∏ i ∈ s, g i) from Prod.ext Prod.fst_prod Prod.snd_prod] at this
theorem sum_pair_mem (h : ∀ i, (f i, g i) ∈ G) : (∑ i ∈ s, f i, ∑ i ∈ s, g i) ∈ G := by
  have := sum_mem (S := G) (t := s) fun i _ => h i
  rwa [show ∑ i ∈ s, (f i, g i) = (∑ i ∈ s, f i, ∑ i ∈ s, g i) from Prod.ext Prod.fst_sum Prod.snd_sum] at this
end
def levelSubfield₂ {p : ℕ} (R : CurveTowers.S.CharPTower p) (V : Subgroup R.F) : Subfield R.E where
  carrier := {a | R.IsFixedBySubgroup₆ V a}
  mul_mem' := fun h k γ m => by rw [smul_mul', h γ m, k γ m]
  one_mem' := fun γ _ => smul_one γ
  add_mem' := fun h k γ m => by rw [smul_add, h γ m, k γ m]
  zero_mem' := fun γ _ => smul_zero γ
  neg_mem' := fun h γ m => by rw [smul_neg, h γ m]
  inv_mem' := fun _ h γ m => by rw [smul_inv'', h γ m]
theorem deriv_mem_levelSubfield {p : ℕ} {R : CurveTowers.S.CharPTower p} (ok : R.IsUnramifiedOrdinary) {V : Subgroup R.F} {a : R.E} (h : a ∈ levelSubfield₂ R V) : R.d a ∈ levelSubfield₂ R V := fun γ m => by
  rw [← ok.2.2.2.2.2.1, h γ m]
theorem algebraMap_mem_levelSubfield₂ {p : ℕ} (R : CurveTowers.S.CharPTower p) (V : Subgroup R.F) (c : R.k) : algebraMap R.k R.E c ∈ levelSubfield₂ R V := fun γ _ => smul_algebraMap γ c
theorem Xs_antitone {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {N N' : Subgroup Y.Q} (h : N' ≤ N) (ρ : ℝ) : LeadsOfSize T v D ζ N ρ ⊆ LeadsOfSize T v D ζ N' ρ :=
  fun _ ⟨O, e, a, b, c, d⟩ => ⟨O, e, h.trans a, b, ⟨h.trans c.1, c.2.1, fun x m => c.2.2 x (h m)⟩, d⟩
end ProPGrothendieck.CurveTowers.W

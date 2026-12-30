import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Steinberg
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
section
open scoped Matrix
open IsNilpotent hiding pow_succ
namespace WeilDeligneTheory

section exp
variable {A : Type} [Ring A] [Algebra ℚ A]
lemma exp_semi {g M M' : A} (h : g * M = M' * g) (hM : IsNilpotent M) (hM' : IsNilpotent M') :
    g * exp M = exp M' * g := by
  obtain ⟨a, ha⟩ := hM
  obtain ⟨b, hb⟩ := hM'
  rw [exp_eq_sum (k := a + b) (by rw [pow_add, ha, zero_mul]),
    exp_eq_sum (k := a + b) (by rw [pow_add, hb, mul_zero]), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right h i).eq]
lemma exp_expand {M : A} (h : IsNilpotent M) :
    ∃ Y, (∀ z, Commute z M → Commute z Y) ∧ exp M = 1 + M + M * M * Y := by
  obtain ⟨m, h0⟩ := h
  refine ⟨∑ i ∈ Finset.range m, ((i + 1 + 1).factorial : ℚ)⁻¹ • M ^ i,
    fun z c => Commute.sum_right _ _ _ fun i _ => (c.pow_right i).smul_right _, ?_⟩
  rw [exp_eq_sum (k := m + 1 + 1) (by rw [pow_succ, pow_succ, h0]; simp),
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Finset.mul_sum, mul_smul_comm, mul_assoc, ← pow_succ']
  simp; abel
lemma exists_log {y : A} (h : IsNilpotent y) :
    ∃ L, IsNilpotent L ∧ exp L = 1 + y ∧ ∀ z, Commute z y → Commute z L := by
  obtain ⟨j, hj⟩ := h
  replace hj : y ^ (j + 1) = 0 := by rw [pow_succ, hj, zero_mul]
  induction j generalizing y with
  | zero => exact ⟨0, IsNilpotent.zero, by simp [show y = 0 by simpa using hj], by simp⟩
  | succ j ih =>
    have hy : IsNilpotent y := ⟨_, hj⟩
    obtain ⟨Y, c, e⟩ := exp_expand hy.neg
    have cc : ∀ z, Commute z y → Commute z (-1 + Y + y * Y) := fun z h =>
      ((Commute.one_right z).neg_right.add_right (c z h.neg_right)).add_right
        (h.mul_right (c z h.neg_right))
    obtain ⟨L, h1, h2, h3⟩ := ih (y := y * y * (-1 + Y + y * Y)) (by
      rw [((cc y (.refl y)).mul_left (cc y (.refl y))).mul_pow, ← sq, ← pow_mul,
        pow_eq_zero_of_le (by omega) hj, zero_mul])
    have h4 : ∀ z, Commute z y → Commute z L := fun z h => h3 z ((h.mul_right h).mul_right (cc z h))
    refine ⟨L + y, (h4 y (.refl y)).symm.isNilpotent_add h1 hy, ?_, fun z h => (h4 z h).add_right h⟩
    rw [exp_add_of_commute (h4 y (.refl y)).symm h1 hy, h2,
      show 1 + y * y * (-1 + Y + y * Y) = (1 + y) * exp (-y) by rw [e]; noncomm_ring,
      mul_assoc, exp_neg_mul_exp_self hy, mul_one]
lemma exp_inj {a b : A} (ha : IsNilpotent a) (hb : IsNilpotent b) (h : exp a = exp b) : a = b := by
  obtain ⟨L, h1, h2, h3⟩ := exists_log (isNilpotent_exp_sub_one hb)
  rw [add_sub_cancel] at h2
  have : ∀ a, IsNilpotent a → exp a = exp b → a = L := fun a ha h => by
    have c : Commute a L := h3 a (h ▸ (TensorProductLifting.ST.commute_exp (.refl a)).sub_right (.one_right a))
    obtain ⟨m, hm⟩ := c.neg_right.isNilpotent_add ha h1.neg
    by_contra hne
    refine TensorProductLifting.ST.exp_sub_one_pow (j := 1) hm (by rwa [pow_one, ← sub_eq_add_neg, sub_ne_zero]) ?_
    rw [exp_add_of_commute c.neg_right ha h1.neg, h, ← h2, exp_mul_exp_neg_self h1]; simp
  rw [this a ha h, this b hb rfl]
lemma pow_ne_of_exp {M : A} (h : IsNilpotent M) {j : ℕ} (hj : (exp M - 1) ^ j ≠ 0) : M ^ j ≠ 0 := by
  obtain ⟨Y, c, e⟩ := exp_expand h
  intro z
  apply hj
  rw [show exp M - 1 = M * (1 + M * Y) by rw [e]; noncomm_ring,
    ((Commute.one_right M).add_right ((Commute.refl M).mul_right (c M (.refl M)))).mul_pow, z, zero_mul]
lemma exp_nsmul {M : A} (h : IsNilpotent M) (k : ℕ) : exp (k • M) = exp M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, exp_add_of_commute ((Commute.refl M).smul_left k) (h.smul k) h, ih, pow_succ]
lemma unip_fin {u : A} (h : IsNilpotent (u - 1)) {k : ℕ} (hk : k ≠ 0) (e : u ^ k = 1) : u = 1 := by
  obtain ⟨L, h1, h2, -⟩ := exists_log h
  rw [add_sub_cancel] at h2
  have : k • L = 0 := exp_inj (h1.smul k) .zero (by rw [exp_nsmul h1, h2, e, exp_zero])
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero_iff_right (by exact_mod_cast hk)] at this
  rw [← h2, this, exp_zero]
end exp

lemma norm_pow_sub_one {A : Type} [NormedRing A] [IsUltrametricDist A] {X : A} {m : ℕ} {c : ℝ}
    (hm : ‖m • (X - 1)‖ = c * ‖X - 1‖) (h : ‖X - 1‖ < c) (h1 : ‖X - 1‖ ≤ 1) :
    ‖X ^ m - 1‖ = c * ‖X - 1‖ := by
  set y := X - 1 with hy
  have a : ∀ i : ℕ, ‖X ^ i - 1‖ ≤ ‖y‖ ∧ ‖X ^ i - 1 - i • y‖ ≤ ‖y‖ * ‖y‖ := fun i => by
    induction i with
    | zero => simp [mul_self_nonneg]
    | succ i ih =>
      have b : ‖(X ^ i - 1) * y‖ ≤ ‖y‖ * ‖y‖ := (norm_mul_le _ _).trans (by gcongr; exact ih.1)
      constructor
      · rw [show X ^ (i + 1) - 1 = (X ^ i - 1) * y + (X ^ i - 1 + y) by rw [hy, pow_succ]; noncomm_ring]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b.trans ?_)
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih.1 le_rfl)))
        exact mul_le_of_le_one_left (norm_nonneg _) h1
      · rw [show X ^ (i + 1) - 1 - (i + 1) • y = (X ^ i - 1) * y + (X ^ i - 1 - i • y) by
          rw [succ_nsmul, pow_succ]; generalize i • y = w; rw [hy]; noncomm_ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le b ih.2)
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact le_antisymm ((a m).1.trans h0.ge) (norm_nonneg _)
  · have b : ‖X ^ m - 1 - m • y‖ < ‖m • y‖ := (a m).2.trans_lt (by rw [hm]; gcongr)
    rw [← sub_add_cancel (X ^ m - 1) (m • y),
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm b.ne, max_eq_right b.le, hm]

section mat
variable {E : Type} [NormedField E] [IsUltrametricDist E] {n : ℕ}
@[reducible] noncomputable def supRing : NormedRing (Mat n E) :=
  { Matrix.normedAddCommGroup, (inferInstance : Ring (Mat n E)) with
    norm_mul_le := fun A B => by
      let := Matrix.normedAddCommGroup (m := Fin n) (n := Fin n) (α := E)
      have h0 : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg A) (norm_nonneg B)
      refine (Matrix.norm_le_iff h0).2 fun i j => ?_
      rw [Matrix.mul_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg A) }
attribute [local instance] supRing
noncomputable def sn (A : Mat n E) : ℝ := ‖A‖
lemma continuous_matrixNorm : Continuous (sn : Mat n E → ℝ) := continuous_norm
lemma matrixNorm_eq_zero {A : Mat n E} : sn A = 0 ↔ A = 0 := norm_eq_zero
lemma matrixNorm_nonneg₃ (A : Mat n E) : 0 ≤ sn A := norm_nonneg A
lemma norm_entry_le_matrixNorm₃ (A : Mat n E) (i j) : ‖A i j‖ ≤ sn A := Matrix.norm_entry_le_entrywise_sup_norm A
lemma matrixNorm_smul (c : E) (A : Mat n E) : sn (c • A) = ‖c‖ * sn A :=
  norm_smul c (show Fin n → Fin n → E from A)
lemma matrixNorm_pow_sub_one {X : Mat n E} {m : ℕ} (hm : ‖(m : E)‖ = 1) (h : sn (X - 1) < 1) :
    sn (X ^ m - 1) = sn (X - 1) := by
  have : IsUltrametricDist (Mat n E) := inferInstanceAs (IsUltrametricDist (Fin n → Fin n → E))
  have := norm_pow_sub_one (X := X) (m := m) (c := 1) (by
    rw [← Nat.cast_smul_eq_nsmul E]; exact (matrixNorm_smul _ _).trans (by rw [hm]; rfl)) h h.le
  rwa [one_mul] at this
lemma spec_le {X : Mat n E} {a : E} (h : a ∈ spectrum E X) : ‖a - 1‖ ≤ sn (X - 1) := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have e : X *ᵥ v = a • v := hv.apply_eq_smul
  let V : Mat n E := Matrix.of fun i _ => v i
  have h1 : (X - 1) * V = (a - 1) • V := by
    ext i j
    have := congrFun e i
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply, sub_smul, one_smul]
    exact congrArg (· - v i) this
  have h2 : 0 < sn V := (matrixNorm_nonneg₃ V).lt_of_ne' fun z => hv.2 (funext fun i =>
    congrFun (congrFun (matrixNorm_eq_zero.1 z) i) i)
  have h3 : sn ((X - 1) * V) ≤ sn (X - 1) * sn V := norm_mul_le _ _
  rw [h1, matrixNorm_smul] at h3
  exact le_of_mul_le_mul_right h3 h2
end mat

lemma nil_of_spec {E : Type} [Field E] [IsAlgClosed E] {n : ℕ} {X : Mat n E}
    (h : ∀ a ∈ spectrum E X, a = 1) : IsNilpotent (X - 1) := by
  have h1 := (IsAlgClosed.splits X.charpoly).eq_prod_roots_of_monic X.charpoly_monic
  rw [Multiset.eq_replicate_card.2 fun a ha => h a (Matrix.mem_spectrum_iff_isRoot_charpoly.2
    (Polynomial.isRoot_of_mem_roots ha))] at h1
  have h2 := X.aeval_self_charpoly
  rw [h1] at h2
  exact ⟨_, by simpa using h2⟩

section pad
open AutomorphyLiftingStatement
variable {l : ℕ} [hl : Fact l.Prime]
lemma norm_nat (m : ℕ) : ‖(m : Ql l)‖ = ‖(m : ℚ_[l])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp
lemma norm_nat_one {m : ℕ} (h : ¬ l ∣ m) : ‖(m : Ql l)‖ = 1 := by
  rw [norm_nat, Padic.norm_natCast_eq_one_iff]; exact (Nat.Prime.coprime_iff_not_dvd hl.out).2 h
lemma norm_l_pos : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 (by exact_mod_cast hl.out.ne_zero)
lemma norm_l_le : ‖(l : Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
lemma root_one {m : ℕ} (hm : m ≠ 0) {a : Ql l} (h : ‖a - 1‖ < ‖(l : Ql l)‖) (e : a ^ m = 1) : a = 1 := by
  induction m using Nat.recOnMul generalizing a with
  | zero => exact (hm rfl).elim
  | one => simpa using e
  | prime p hp =>
    have h1 : ‖(l : Ql l)‖ ≤ ‖(p : Ql l)‖ := by
      by_cases c : l ∣ p
      · rw [← (Nat.prime_dvd_prime_iff_eq hl.out hp).1 c]
      · rw [norm_nat_one c]; exact norm_l_le
    have := norm_pow_sub_one (X := a) (m := p) (c := ‖(p : Ql l)‖) (by rw [nsmul_eq_mul, norm_mul])
      (h.trans_le h1) (h.le.trans norm_l_le)
    rw [e, sub_self, norm_zero, eq_comm, mul_eq_zero] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 (this.resolve_left (norm_l_pos.trans_le h1).ne'))
  | mul x y ihx ihy =>
    refine ihx (left_ne_zero_of_mul hm) h (ihy (right_ne_zero_of_mul hm) ?_ (by rw [← pow_mul, e]))
    refine lt_of_le_of_lt ?_ h
    rw [← geom_sum_mul, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_)
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    rw [← sub_add_cancel a 1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.le.trans norm_l_le) (by simp))
lemma unip_of_conj {n q : ℕ} (hq : 1 < q) {X : Mat n (Ql l)} (u : (Mat n (Ql l))ˣ)
    (h : sn (X - 1) < ‖(l : Ql l)‖) (e : u * X * (u⁻¹ : (Mat n (Ql l))ˣ) = X ^ q) : IsNilpotent (X - 1) := by
  refine nil_of_spec fun a ha => ?_
  have h1 : ∀ i : ℕ, a ^ q ^ i ∈ spectrum (Ql l) X := fun i => by
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      rw [pow_succ, pow_mul, ← spectrum.units_conjugate (u := u), e]
      exact spectrum.pow_mem_pow _ _ ih
  obtain ⟨i, j, hij, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem h1 X.finite_spectrum
  have h2 := (spec_le ha).trans_lt h
  have a0 : a ≠ 0 := by
    rintro rfl
    simp only [zero_sub, norm_neg, norm_one] at h2
    exact absurd norm_l_le (not_le.2 h2)
  have h3 := Nat.pow_lt_pow_right hq hij
  refine root_one (m := q ^ j - q ^ i) (by omega) h2 (mul_right_cancel₀ (pow_ne_zero (q ^ i) a0) ?_)
  rw [← pow_add, Nat.sub_add_cancel h3.le, one_mul, e]
end pad
end WeilDeligneTheory
end
section
open scoped NumberField Pointwise Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison IntermediateField
open IsNilpotent hiding pow_succ
namespace WeilDeligneTheory
variable {l : ℕ} [hl : Fact l.Prime] {k N : Fld} {P : Ideal Zb} {H : Subgroup G} {n : ℕ}

section hom
variable {M : Type} [Monoid M] {r : G → M} (h : IsHom H r) (h1 : r 1 = 1) {g : G} (hg : g ∈ H)
include h h1 hg
lemma hom_pow (i : ℕ) : r (g ^ i) = r g ^ i := by
  induction i with
  | zero => simpa using h1
  | succ i ih => rw [pow_succ, h _ (pow_mem hg i) _ hg, ih, pow_succ]
lemma hom_inv : r g * r g⁻¹ = 1 := by rw [← h _ hg _ (inv_mem hg), mul_inv_cancel, h1]
lemma hom_inv' : r g⁻¹ * r g = 1 := by rw [← h _ (inv_mem hg) _ hg, inv_mul_cancel, h1]
end hom

lemma exists_small {X : Type} [TopologicalSpace X] {f : G → X} (hf : ContinuousOn f H) {s : Set X}
    (hs : s ∈ 𝓝 (f 1)) (k : Fld) [FiniteDimensional ℚ k] :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ k ≤ N ∧ IsGaloisOverRat₂ N ∧ ∀ g ∈ H, g ∈ Gal N → f g ∈ s := by
  obtain ⟨u, hu, h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hf 1 H.one_mem hs)
  obtain ⟨E, hE, e⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb u).1 hu
  obtain ⟨N, a, b, c⟩ := exists_normal (k ⊔ E)
  exact ⟨N, a, le_sup_left.trans b, c, fun g hg h' =>
    h ⟨e (Gal_anti (le_sup_right.trans b) h'), hg⟩⟩
lemma exists_pow_Gal (N : Fld) [FiniteDimensional ℚ N] (g : G) : ∃ m : ℕ, 0 < m ∧ g ^ m ∈ Gal N := by
  obtain ⟨m, a, -, b⟩ := (Gal N).exists_pow_mem_of_index_ne_zero (finiteIndex_gal_of_finiteDimensional N).index_ne_zero g
  exact ⟨m, a, b⟩
lemma isOpen_smul (x : Zb) (Q : Zb → Prop) : IsOpen {g : G | Q (g • x)} := by
  refine isOpen_iff_mem_nhds.2 fun g hg => ?_
  have := fd_adjoin (x : Qb)
  have ho : IsOpen ((fun s => g⁻¹ * s) ⁻¹' (Gal ℚ⟮(x : Qb)⟯ : Set G)) :=
    (isOpen_Gal _).preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (by simp)] with s hs
  have : (g⁻¹ * s) • x = x := NumberField.RingOfIntegers.ext (mem_Gal_adjoin.1 hs)
  rw [mul_smul, inv_smul_eq_iff] at this
  change Q (s • x); rw [this]; exact hg
lemma isCompact_localInertiaGroup (k : Fld) (P : Ideal Zb) : IsCompact (LocalInertiaGroup k P : Set G) := by
  refine IsClosed.isCompact (IsClosed.inter ?_ (isClosed_Gal k))
  have : (Ine P : Set G) = ⋂ x : Zb, {g : G | g • x - x ∉ P}ᶜ := by ext g; simp [mem_Ine]
  change IsClosed (Ine P : Set G)
  rw [this]
  exact isClosed_iInter fun x => (isOpen_smul x fun y => y - x ∉ P).isClosed_compl

noncomputable def iQ (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* Ql l :=
  (algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom
lemma continuous_iQ : Continuous (iQ l) := (continuous_algebraMap ℚ_[l] (Ql l)).comp continuous_subtype_val
lemma rationalEmbedding_injective₅ : Function.Injective (iQ l) := (algebraMap ℚ_[l] (Ql l)).injective.comp Subtype.val_injective
lemma iQ_ne_zero {x : ℤ_[l]} (h : x ≠ 0) : iQ l x ≠ 0 := (map_ne_zero_iff _ rationalEmbedding_injective₅).2 h
lemma eps_eq (g : G) : eps l g = iQ l (padicCyclotomicCharacter₃ l g) := rfl
lemma exp_cont {M : Mat n (Ql l)} (hM : IsNilpotent M) : Continuous fun x : Ql l => exp (x • M) := by
  obtain ⟨j, hj⟩ := hM
  have : (fun x : Ql l => exp (x • M)) =
      fun x => ∑ i ∈ Finset.range j, (i.factorial : ℚ)⁻¹ • (x • M) ^ i :=
    funext fun x => exp_eq_sum (by rw [smul_pow, hj, smul_zero])
  rw [this]
  refine continuous_finsetSum _ fun i _ => ?_
  simp only [← algebraMap_smul (Ql l) (_ : ℚ) (_ : Mat n (Ql l))]
  fun_prop

namespace IsKum
variable {t : G → ℤ_[l]} (ht : IsKum l P t)
include ht
lemma gen (k : Fld) [FiniteDimensional ℚ k] :
    ∃ s ∈ LocalInertiaGroup k P, t s ≠ 0 ∧ ∀ σ ∈ LocalInertiaGroup k P, ∃ x, t σ = x * t s := by
  obtain ⟨s, hs, h⟩ := (isCompact_localInertiaGroup k P).exists_isMaxOn ⟨1, one_mem _⟩
    (continuous_norm.comp ht.cont).continuousOn
  obtain ⟨a, ha, h0⟩ := ht.ne k inferInstance
  have s0 : t s ≠ 0 := fun c => h0 (norm_le_zero_iff.1 (by simpa [c] using h ha))
  refine ⟨s, hs, s0, fun σ hσ => ?_⟩
  have h1 : ‖t σ‖ ≤ ‖t s‖ := h hσ
  have s1 : (t s : ℚ_[l]) ≠ 0 := fun c => s0 (Subtype.ext c)
  exact ⟨⟨(t σ : ℚ_[l]) / t s, by rw [norm_div]; exact div_le_one_of_le₀ h1 (norm_nonneg _)⟩,
    Subtype.ext (div_mul_cancel₀ _ s1).symm⟩
variable [hP : P.IsMaximal] (h : (l : Zb) ∉ P)
include h
lemma factor {M : Type} [TopologicalSpace M] [T2Space M] {f : G → M} (hc : ContinuousOn f (LocalInertiaGroup k P))
    (hf : ∀ σ ∈ LocalInertiaGroup k P, ∀ τ ∈ LocalInertiaGroup k P, t σ = t τ → f σ = f τ) {s : G} (hs : s ∈ LocalInertiaGroup k P)
    {e : ℤ_[l] → M} (he : Continuous e) (h0 : ∀ a : ℕ, e a = f (s ^ a)) {σ : G} (hσ : σ ∈ LocalInertiaGroup k P)
    {x : ℤ_[l]} (hx : t σ = x * t s) : f σ = e x := by
  have c := ((isCompact_localInertiaGroup k P).image_of_continuousOn (ht.cont.continuousOn.prodMk hc)).isClosed
  obtain ⟨τ, hτ, e'⟩ := PadicInt.denseRange_natCast.induction_on
    (p := fun x => (x * t s, e x) ∈ (fun g => (t g, f g)) '' LocalInertiaGroup k P) x
    (c.preimage ((continuous_id.mul continuous_const).prodMk he)) fun a =>
      ⟨s ^ a, pow_mem hs a, by simp only [ht.pow h (mem_inertia_of_mem_localInertiaGroup hs), h0]⟩
  rw [hf σ hσ τ hτ (hx.trans (congrArg Prod.fst e').symm)]
  exact congrArg Prod.snd e'
lemma quot {σ τ : G} (_ : σ ∈ Ine P) (hτ : τ ∈ Ine P) (e : t σ = t τ) : t (τ⁻¹ * σ) = 0 := by
  rw [ht.add h (inv_mem hτ), ht.inv h hτ, e, neg_add_cancel]
lemma isT [FiniteDimensional ℚ k] : IsTameInertiaHom k P fun g => iQ l (t g) :=
  ⟨fun a ha b _ => by simp only [ht.add h (mem_inertia_of_mem_localInertiaGroup ha), map_add], (continuous_iQ.comp ht.cont).continuousOn,
    (ht.ne k inferInstance).imp fun _ a => ⟨a.1, iQ_ne_zero a.2⟩⟩
lemma prop [FiniteDimensional ℚ k] {f : G → Ql l} (hf : IsTameInertiaHom k P f) :
    ∃ c ≠ 0, ∀ σ ∈ LocalInertiaGroup k P, f σ = c * iQ l (t σ) := by
  obtain ⟨h1, h2, a, ha, h3⟩ := hf
  have f1 : f 1 = 0 := by simpa using h1 1 (one_mem _) 1 (one_mem _)
  have fp : ∀ σ ∈ LocalInertiaGroup k P, ∀ m : ℕ, f (σ ^ m) = m * f σ := fun σ hσ m => by
    induction m with
    | zero => simpa using f1
    | succ m ih => rw [pow_succ, h1 _ (pow_mem hσ m) _ hσ, ih]; push_cast; ring
  have f0 : ∀ σ ∈ LocalInertiaGroup k P, t σ = 0 → f σ = 0 := fun σ hσ e => by
    refine norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
    obtain ⟨N, _, -, -, hN⟩ := exists_small h2 (Metric.ball_mem_nhds _ hε) k
    obtain ⟨m, hm, b⟩ := ht.ker σ (mem_inertia_of_mem_localInertiaGroup hσ) e N inferInstance
    simpa [f1, fp σ hσ, norm_nat_one hm] using hN _ (pow_mem hσ m) b
  obtain ⟨s, hs, s0, hg⟩ := ht.gen k
  have key : ∀ σ ∈ LocalInertiaGroup k P, f σ = f s / iQ l (t s) * iQ l (t σ) := fun σ hσ => by
    obtain ⟨x, hx⟩ := hg σ hσ
    rw [ht.factor h h2 (fun σ hσ τ hτ e => by
      have := h1 τ hτ _ (mul_mem (inv_mem hτ) hσ)
      rwa [mul_inv_cancel_left, f0 _ (mul_mem (inv_mem hτ) hσ) (ht.quot h (mem_inertia_of_mem_localInertiaGroup hσ) (mem_inertia_of_mem_localInertiaGroup hτ) e),
        add_zero] at this) hs (e := fun x => iQ l x * f s) (continuous_iQ.mul continuous_const)
      (fun a => by rw [fp s hs, map_natCast]) hσ hx, hx, map_mul]
    have := iQ_ne_zero s0
    field_simp
  exact ⟨_, fun c => h3 (by rw [key a ha, c, zero_mul]), key⟩

variable [FiniteDimensional ℚ k] [FiniteDimensional ℚ N] (hk : k ≤ N) (hN : IsGaloisOverRat₂ N)
  {r : G → Mat n (Ql l)} (hr : IsHom (AutomorphyLiftingStatement.loc k P) r) (r1 : r 1 = 1)
  (hc : ContinuousOn r (AutomorphyLiftingStatement.loc k P))
  (hs : ∀ g ∈ AutomorphyLiftingStatement.loc k P, g ∈ Gal N → sn (r g - 1) < ‖(l : Ql l)‖)
include hk hr r1 hc hs
lemma fac : ∀ σ ∈ LocalInertiaGroup N P, ∀ τ ∈ LocalInertiaGroup N P, t σ = t τ → r σ = r τ := by
  have le : LocalInertiaGroup N P ≤ AutomorphyLiftingStatement.loc k P := (inertia_le_of_le hk).trans localInertiaGroup_le_loc
  have f0 : ∀ σ ∈ LocalInertiaGroup N P, t σ = 0 → r σ = 1 := fun σ hσ e => by
    refine sub_eq_zero.1 (matrixNorm_eq_zero.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (matrixNorm_nonneg₃ _)))
    obtain ⟨N', _, -, -, hN'⟩ := exists_small (f := fun g => sn (r g - 1))
      (continuous_matrixNorm.comp_continuousOn (hc.sub continuousOn_const)) (s := Set.Iio ε)
      (Iio_mem_nhds (by simpa [r1, matrixNorm_eq_zero.2 rfl] using hε)) k
    obtain ⟨m, hm, b⟩ := ht.ker σ (mem_inertia_of_mem_localInertiaGroup hσ) e N' inferInstance
    have := hN' _ (pow_mem (le hσ) m) b
    rw [hom_pow hr r1 (le hσ), matrixNorm_pow_sub_one (norm_nat_one hm)
      ((hs _ (le hσ) (mem_gal_of_mem_localInertiaGroup hσ)).trans_le norm_l_le)] at this
    simpa using this
  intro σ hσ τ hτ e
  have := hr τ (le hτ) _ (le (mul_mem (inv_mem hτ) hσ))
  rwa [mul_inv_cancel_left, f0 _ (mul_mem (inv_mem hτ) hσ) (ht.quot h (mem_inertia_of_mem_localInertiaGroup hσ) (mem_inertia_of_mem_localInertiaGroup hτ) e),
    mul_one] at this
include hN
omit ht h hk hr r1 hc hs [FiniteDimensional ℚ k] [FiniteDimensional ℚ N] hP in
lemma conj_mem_localInertiaGroup₂ {g σ : G} (hg : g ∈ AutomorphyLiftingStatement.loc k P) (hσ : σ ∈ LocalInertiaGroup N P) : g * σ * g⁻¹ ∈ LocalInertiaGroup N P :=
  ⟨by simpa using conj_Ine (inv_mem (loc_Dec hg)) (mem_inertia_of_mem_localInertiaGroup hσ), hN g σ (mem_gal_of_mem_localInertiaGroup hσ)⟩
lemma unip {σ : G} (hσ : σ ∈ LocalInertiaGroup N P) : IsNilpotent (r σ - 1) := by
  have le : LocalInertiaGroup N P ≤ AutomorphyLiftingStatement.loc k P := (inertia_le_of_le hk).trans localInertiaGroup_le_loc
  obtain ⟨φ, hφ⟩ := ex_frob k P
  have hf := frob_loc hφ
  refine unip_of_conj (one_lt_residueCard₁₃ k P) ⟨r φ, r φ⁻¹, hom_inv hr r1 hf, hom_inv' hr r1 hf⟩
    (hs _ (le hσ) (mem_gal_of_mem_localInertiaGroup hσ)) ?_
  change r φ * r σ * r φ⁻¹ = _
  rw [← hr _ hf _ (le hσ), ← hr _ (mul_mem hf (le hσ)) _ (inv_mem hf), ← hom_pow hr r1 (le hσ)]
  refine ht.fac h hk hr r1 hc hs _ (conj_mem_localInertiaGroup₂ hN hf hσ) _ (pow_mem hσ _) ?_
  rw [ht.conj h _ (mem_inertia_of_mem_localInertiaGroup hσ), ht.pow h (mem_inertia_of_mem_localInertiaGroup hσ), padicCyclotomicCharacter_frobenius₂ h hφ]
lemma mono : ∃ M, IsNilpotent M ∧ (∀ σ ∈ LocalInertiaGroup N P, r σ = exp (iQ l (t σ) • M)) ∧
    ∀ g ∈ AutomorphyLiftingStatement.loc k P, r g * M = eps l g • (M * r g) := by
  have le : LocalInertiaGroup N P ≤ AutomorphyLiftingStatement.loc k P := (inertia_le_of_le hk).trans localInertiaGroup_le_loc
  obtain ⟨s, hs', s0, hg⟩ := ht.gen N
  obtain ⟨L, h1, h2, -⟩ := exists_log (ht.unip h hk hN hr r1 hc hs hs')
  rw [add_sub_cancel] at h2
  have s1 := iQ_ne_zero s0
  have hM := h1.smul (iQ l (t s))⁻¹
  have key : ∀ σ ∈ LocalInertiaGroup N P, r σ = exp (iQ l (t σ) • (iQ l (t s))⁻¹ • L) := fun σ hσ => by
    obtain ⟨x, hx⟩ := hg σ hσ
    rw [ht.factor h (hc.mono le) (ht.fac h hk hr r1 hc hs) hs' (e := fun x => exp (iQ l x • L))
      ((exp_cont h1).comp continuous_iQ) (fun a => by
        rw [map_natCast, Nat.cast_smul_eq_nsmul, exp_nsmul h1, h2, hom_pow hr r1 (le hs')]) hσ hx,
      hx, smul_smul, map_mul, mul_inv_cancel_right₀ s1]
  refine ⟨_, hM, key, fun g hg => ?_⟩
  generalize (iQ l (t s))⁻¹ • L = M at hM key
  have a := hom_inv hr r1 hg
  have b := hom_inv' hr r1 hg
  have c : r g * (iQ l (t s) • M) = (r g * (iQ l (t s) • M) * r g⁻¹) * r g := by
    rw [mul_assoc, b, mul_one]
  have d : IsNilpotent (r g * (iQ l (t s) • M) * r g⁻¹) :=
    (IsNilpotent.map (hM.smul _) (ConjAct.toConjAct (⟨r g, r g⁻¹, a, b⟩ : (Mat n (Ql l))ˣ) |>
      MulSemiringAction.toRingHom _ _))
  have e := exp_semi c (hM.smul _) d
  have e' : exp (r g * (iQ l (t s) • M) * r g⁻¹) = exp (iQ l (t (g * s * g⁻¹)) • M) := by
    rw [← key _ (conj_mem_localInertiaGroup₂ hN hg hs'), hr _ (mul_mem hg (le hs')) _ (inv_mem hg), hr _ hg _ (le hs'),
      key _ hs', e, mul_assoc (exp _), a, mul_one]
  rw [exp_inj d (hM.smul _) e', ht.conj h _ (mem_inertia_of_mem_localInertiaGroup hs'), map_mul, ← eps_eq, mul_comm (eps l g),
    mul_smul_comm, mul_smul, smul_mul_assoc, smul_mul_assoc] at c
  exact smul_right_injective _ s1 c
end IsKum

lemma exists_normal_field_matrixNorm_sub_one_lt {r : G → Mat n (Ql l)} (r1 : r 1 = 1) (hc : ContinuousOn r H) {c : ℝ} (c0 : 0 < c)
    (k : Fld) [FiniteDimensional ℚ k] : ∃ N : Fld, FiniteDimensional ℚ N ∧ k ≤ N ∧ IsGaloisOverRat₂ N ∧
      ∀ g ∈ H, g ∈ Gal N → sn (r g - 1) < c :=
  exists_small (f := fun g => sn (r g - 1)) (continuous_matrixNorm.comp_continuousOn (hc.sub continuousOn_const))
    (s := Set.Iio c) (Iio_mem_nhds (by simpa [r1, matrixNorm_eq_zero.2 rfl] using c0)) k
end WeilDeligneTheory
end

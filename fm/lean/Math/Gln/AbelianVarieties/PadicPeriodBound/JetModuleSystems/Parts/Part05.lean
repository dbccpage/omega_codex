import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.ModulesToLines

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Cu
open MvPolynomial
variable {τ μ R : Type} [Fintype τ] [Fintype μ] [CommRing R] {𝓜 : Finset (τ → ℕ)} {𝓝 : Finset (μ → ℕ)}
theorem expd {A : Type} [CommRing A] [Algebra R A] (h : IsLowerSet (𝓜 : Set (τ → ℕ))) (G : 𝓜 → R) (s : τ → ℤ) (Y : τ → A) :
    ∑ m, G m • ∏ v, (Y v + s v) ^ m.1 v = ∑ α, tay G s α • ∏ v, Y v ^ α.1 v := by
  simp only [tay, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [add_pow, Finset.prod_univ_sum, mul_comm _ (G m), mul_smul, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_coe_sort 𝓜 fun α => (∏ v, ((m.1 v).choose (α v) : R) * (s v : R) ^ (m.1 v - α v)) • ∏ v, Y v ^ α v]
  refine (Finset.sum_congr rfl fun α _ => ?_).trans (Finset.sum_subset
    (fun α k => h (fun v => Nat.le_of_lt_succ (Finset.mem_range.1 (mem_piFinset.1 k v))) m.2) fun α _ k => ?_)
  · rw [Algebra.smul_def, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by simp only [map_mul, map_pow, map_natCast, map_intCast]; ring
  · obtain ⟨v, k⟩ := not_forall.1 (mt mem_piFinset.2 k)
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [Nat.choose_eq_zero_of_lt (by simpa using k)]; simp), _root_.zero_smul]
abbrev fs (α : τ → ℕ) : τ →₀ ℕ := Finsupp.equivFunOnFinite.symm α
theorem cf (H : 𝓜 → R) (α : 𝓜) : (∑ β, H β • ∏ v, (X v : MvPolynomial τ R) ^ β.1 v).coeff (fs α) = H α := by
  have : ∀ β : τ → ℕ, ∏ v, (X v : MvPolynomial τ R) ^ β v = monomial (fs β) 1 := fun β => by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]; rfl
  simp only [this, coeff_sum, coeff_smul, coeff_monomial]; simp [Subtype.val_inj]
theorem tay_inj (h : IsLowerSet (𝓜 : Set (τ → ℕ))) {G G' : 𝓜 → R} {s} (e : tay G s = tay G' s) : G = G' := funext fun α => by
  have := expd (A := MvPolynomial τ R) h G s fun v => X v - (s v : MvPolynomial τ R)
  rw [e, ← expd h] at this
  simp only [sub_add_cancel] at this
  rw [← cf G, this, cf]
def Gd (P : MvPolynomial τ R) (l : ℕ) (m : τ → ℕ) : Prop := (∀ α ∈ P.support, l ≤ ∑ v, α v ∧ ⇑α ≤ m) ∧ P.coeff (fs m) = 1
theorem Gd.mul {P Q : MvPolynomial τ R} {l l' m m'} (a : Gd P l m) (b : Gd Q l' m') : Gd (P * Q) (l + l') (m + m') := by
  refine ⟨fun α k => ?_, ?_⟩
  · obtain ⟨x, p, y, q, rfl⟩ := Finset.mem_add.1 (support_mul _ _ k)
    exact ⟨by simpa [Finset.sum_add_distrib] using add_le_add (a.1 x p).1 (b.1 y q).1, add_le_add (a.1 x p).2 (b.1 y q).2⟩
  · rw [coeff_mul, Finset.sum_eq_single_of_mem (fs m, fs m') (by rw [Finset.HasAntidiagonal.mem_antidiagonal]; ext; simp), a.2, b.2, mul_one]
    refine fun x k n => by_contra fun z => n ?_
    have p : ∀ v, x.1 v ≤ m v := (a.1 _ (mem_support_iff.2 (left_ne_zero_of_mul z))).2
    have q : ∀ v, x.2 v ≤ m' v := (b.1 _ (mem_support_iff.2 (right_ne_zero_of_mul z))).2
    have e : ∀ v, x.1 v + x.2 v = m v + m' v := fun v => DFunLike.congr_fun (Finset.HasAntidiagonal.mem_antidiagonal.1 k) v
    ext v <;> have := p v <;> have := q v <;> have := e v <;> simp only [Finsupp.equivFunOnFinite_symm_apply_apply] <;> omega
theorem gd_one : Gd (1 : MvPolynomial τ R) 0 0 :=
  ⟨fun α k => ⟨Nat.zero_le _, by rw [Finset.mem_singleton.1 (support_monomial_subset k)]; exact le_rfl⟩, by rw [coeff_one, if_pos (by ext; simp)]⟩
theorem Gd.pow {P : MvPolynomial τ R} {l m} (a : Gd P l m) (n : ℕ) : Gd (P ^ n) (n * l) (n • m) := by
  induction n with
  | zero => simpa using gd_one
  | succ n ih => rw [pow_succ, add_one_mul, succ_nsmul]; exact ih.mul a
theorem parts_lemma80 (v : τ) (s : ℤ) {k : ℕ} (k0 : k ≠ 0) : Gd ((X v + (s : MvPolynomial τ R)) ^ k - ((s ^ k : ℤ) : MvPolynomial τ R)) 1 (Pi.single v k) := by
  have e : ∀ n, fs (Pi.single v n) = Finsupp.single v n := fun n => by ext u; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have c : ∀ (z : ℤ) α, (z : MvPolynomial τ R).coeff α = if 0 = α then (z : R) else 0 := fun z α => by rw [← map_intCast (C : R →+* _), coeff_C]
  have a : Gd (X v + (s : MvPolynomial τ R)) 0 (Pi.single v 1) := ⟨fun α h => ⟨Nat.zero_le _, by
    by_cases z : 0 = α
    · exact z ▸ fun _ => Nat.zero_le _
    · have : Finsupp.single v 1 = α := by_contra fun n => mem_support_iff.1 h (by simp [c, z, coeff_X, n])
      rw [← this, ← e]; exact le_rfl⟩, by simp [e, c, (Finsupp.single_ne_zero.2 one_ne_zero).symm]⟩
  have b := a.pow k
  rw [← Pi.single_smul, smul_eq_mul, mul_one] at b
  refine ⟨fun α h => ?_, by rw [coeff_sub, b.2, c, e, if_neg (Finsupp.single_ne_zero.2 k0).symm]; simp⟩
  rw [mem_support_iff] at h
  have z : 0 ≠ α := by rintro rfl; exact h (show constantCoeff ((X v + (s : MvPolynomial τ R)) ^ k - ((s ^ k : ℤ) : MvPolynomial τ R)) = 0 by simp)
  rw [coeff_sub, c, if_neg z] at h
  exact ⟨Nat.one_le_iff_ne_zero.2 fun n => z (by ext u; exact (Finset.sum_eq_zero_iff.1 n u (Finset.mem_univ u)).symm),
    (b.1 α (mem_support_iff.2 (by simpa using h))).2⟩
variable (v : μ → τ) (k : μ → ℕ)
def wt (I : μ → ℕ) : τ → ℕ := ∑ u, I u • Pi.single (v u) (k u)
def YY (R : Type) [CommRing R] (s : τ → ℤ) (I : μ → ℕ) : MvPolynomial τ R := ∏ u, ((X (v u) + (s (v u) : MvPolynomial τ R)) ^ k u - ((s (v u) ^ k u : ℤ) : MvPolynomial τ R)) ^ I u
theorem parts_lemma81 (k0 : ∀ u, k u ≠ 0) (s I) : Gd (YY v k R s I) (∑ u, I u) (wt v k I) := by
  unfold YY wt
  induction (Finset.univ : Finset μ) using Finset.induction_on with
  | empty => exact gd_one
  | insert u t n ih => simp only [Finset.sum_insert n, Finset.prod_insert n]; simpa only [mul_one] using ((parts_lemma80 (v u) _ (k0 u)).pow (I u)).mul ih
theorem tay_push (h : IsLowerSet (𝓜 : Set (τ → ℕ))) (h' : IsLowerSet (𝓝 : Set (μ → ℕ))) (r : 𝓝 → 𝓜) (hr : ∀ I, (r I).1 = wt v k I) (F : 𝓝 → R) (s α) :
    tay (fun m => ∑ I with r I = m, F I) s α = ∑ I : 𝓝, (YY v k R s I).coeff (fs α) * tay F (fun u => s (v u) ^ k u) I := by
  have a := expd h' F (fun u => s (v u) ^ k u) fun u => (X (v u) + (s (v u) : MvPolynomial τ R)) ^ k u - ((s (v u) ^ k u : ℤ) : MvPolynomial τ R)
  rw [← cf (tay _ s), ← expd h, show ∑ m, _ = _ from Eq.trans ?_ a]
  · simp only [coeff_sum, coeff_smul, YY, mul_comm, smul_eq_mul]
  rw [← Finset.sum_fiberwise Finset.univ r]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_smul.trans (Finset.sum_congr rfl fun I e => congrArg _ ?_)
  simp only [← (Finset.mem_filter.1 e).2, hr, wt, Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum, sub_add_cancel]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Finset.prod_eq_single (v u) (fun x _ n => by simp [n]) (by simp)]
  simp [← pow_mul, mul_comm]
def kw (w n : ℕ) : Fin w ⊕ Fin n → ℕ := Sum.elim (fun _ => 1) fun i => 2 ^ i.1
theorem digits (w n a : ℕ) (h : a < 2 ^ n) : ∃ I : Fin w ⊕ Fin n → ℕ, (∀ u, I u < 2) ∧ ∑ u, I u * kw w n u = a ∧ min a w ≤ ∑ u, I u := by
  obtain ⟨f, e⟩ := finFunctionFinEquiv.surjective ⟨a - w, (Nat.sub_le _ _).trans_lt h⟩
  have e' := (finFunctionFinEquiv_apply f).symm.trans (congrArg Fin.val e)
  have c : ∑ i : Fin w, (if (i : ℕ) < a then 1 else 0) = min a w := by
    rw [Fin.sum_univ_eq_sum_range fun i => if i < a then 1 else 0, ← Finset.card_filter, ← Finset.card_range (min a w)]
    congr 1; ext; simp [and_comm]
  refine ⟨Sum.elim (fun i => if (i : ℕ) < a then 1 else 0) fun i => f i, ?_, ?_, ?_⟩
  · rintro (i | i)
    · simp only [Sum.elim_inl]; split_ifs <;> simp
    · exact (f i).2
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, kw, mul_one, c, e']; omega
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, c]; omega
theorem few (τ : Type) [Fintype τ] (n : ℕ) : ∃ S : Finset (τ → ℕ), S.card ≤ (card τ + 1) ^ n ∧ ∀ α : τ → ℕ, ∑ v, α v ≤ n → α ∈ S := by
  induction n with
  | zero => exact ⟨{0}, by simp, fun α h => Finset.mem_singleton.2 (funext fun v => Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 h) v (Finset.mem_univ v))⟩
  | succ n ih =>
    obtain ⟨S, a, b⟩ := ih
    refine ⟨Finset.image₂ (fun α (o : Option τ) => α + o.elim 0 (Pi.single · 1)) S .univ, (Finset.card_image₂_le _ _ _).trans
      (by rw [pow_succ, Finset.card_univ, card_option]; exact Nat.mul_le_mul_right _ a), fun α h => Finset.mem_image₂.2 ?_⟩
    by_cases z : ∑ v, α v = 0
    · exact ⟨α, b _ (by omega), none, by simp, by simp⟩
    obtain ⟨v, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    have e : α - Pi.single v 1 + Pi.single v 1 = α := funext fun u => by by_cases k : u = v <;> simp [k]; omega
    refine ⟨_, b _ ?_, some v, by simp, e⟩
    rw [← e] at h
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true] at h
    omega
theorem dep_le (j : ℕ) : ∑ α : 𝓜, (j - ∑ v, α.1 v) ≤ j * (card τ + 1) ^ (j - 1) := by
  obtain ⟨S, a, b⟩ := few τ (j - 1)
  rw [Finset.sum_coe_sort 𝓜 fun α => j - ∑ v, α v]
  refine (Finset.sum_le_sum_of_ne_zero (t := S) fun α _ n => b α (by omega)).trans
    ((Finset.sum_le_card_nsmul _ _ j fun _ _ => Nat.sub_le _ _).trans ?_)
  rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ a
end Cu

end JetModuleSystems.U

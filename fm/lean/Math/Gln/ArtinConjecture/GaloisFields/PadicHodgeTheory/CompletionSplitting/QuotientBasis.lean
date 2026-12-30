import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.CircleModules
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Module
open scoped TensorProduct
namespace ArtinGaloisProofs.CircleQuotientSplitting
noncomputable section

section Rside
variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

abbrev TruncatedResidueRing (n : ℕ) : Type := R ⧸ Ideal.span {PolynomialVariableImage p R ^ n, (p : R)}

theorem p_smul_Rn (n : ℕ) (v : TruncatedResidueRing p R n) : p • v = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_nsmul, nsmul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right r _ (Ideal.subset_span (by simp))

instance instModRn (n : ℕ) : Module (ZMod p) (TruncatedResidueRing p R n) := AddCommGroup.zmodModule (p_smul_Rn p R n)

theorem zsmul_mk (n : ℕ) (c : ZMod p) (r : R) :
    c • (Ideal.Quotient.mk _ r : TruncatedResidueRing p R n) = Ideal.Quotient.mk _ ((c.val : R) * r) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul]

abbrev Idx : Type := Basis.ofVectorSpaceIndex (ZMod p) (TruncatedResidueRing p R 1)

def B1 : Basis (Idx p R) (ZMod p) (TruncatedResidueRing p R 1) := Basis.ofVectorSpace (ZMod p) (TruncatedResidueRing p R 1)

def bb (i : Idx p R) : R := Function.surjInv Ideal.Quotient.mk_surjective (B1 p R i)

theorem mk_liftedBasis_eq (i : Idx p R) : (Ideal.Quotient.mk _ (bb p R i) : TruncatedResidueRing p R 1) = B1 p R i :=
  Function.surjInv_eq _ _

variable {p R}

theorem mem_span_iff {n : ℕ} (hn : PolynomialVariableImage p R ^ n ∣ (p : R)) (r : R) :
    (Ideal.Quotient.mk _ r : TruncatedResidueRing p R n) = 0 ↔ ∃ w, r = PolynomialVariableImage p R ^ n * w := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have : Ideal.span {PolynomialVariableImage p R ^ n, (p : R)} = Ideal.span {PolynomialVariableImage p R ^ n} := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Ideal.subset_span rfl
      · exact Ideal.mem_span_singleton.2 hn
    · exact Ideal.span_mono (by simp)
  rw [this, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨w, mul_comm _ _⟩
  · rintro ⟨w, rfl⟩; exact ⟨w, mul_comm _ _⟩

theorem mk_Xn (n : ℕ) (w : R) : (Ideal.Quotient.mk _ (PolynomialVariableImage p R ^ n * w) : TruncatedResidueRing p R n) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right w _ (Ideal.subset_span (by simp))

theorem mk_sum_val {n : ℕ} {ι : Type} (s : Finset ι) (c : ι → ZMod p) (f : ι → R) :
    (Ideal.Quotient.mk _ (∑ i ∈ s, ((c i).val : R) * f i) : TruncatedResidueRing p R n) =
      ∑ i ∈ s, c i • (Ideal.Quotient.mk _ (f i) : TruncatedResidueRing p R n) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (zsmul_mk p R n _ _).symm

theorem decomp1 (hX : PolynomialVariableImage p R ∣ (p : R)) (w : R) :
    ∃ (d : Idx p R →₀ ZMod p) (w' : R), w = (∑ i ∈ d.support, ((d i).val : R) * bb p R i) + PolynomialVariableImage p R * w' := by
  set d := (B1 p R).repr (Ideal.Quotient.mk _ w)
  have h1 : (Ideal.Quotient.mk _ (w - ∑ i ∈ d.support, ((d i).val : R) * bb p R i) : TruncatedResidueRing p R 1) = 0 := by
    rw [map_sub, mk_sum_val]
    simp only [mk_liftedBasis_eq]
    rw [sub_eq_zero]
    have := (B1 p R).linearCombination_repr (Ideal.Quotient.mk _ w)
    rw [Finsupp.linearCombination_apply] at this
    exact this.symm
  obtain ⟨w', hw'⟩ := (mem_span_iff (by rwa [pow_one]) _).1 h1
  exact ⟨d, w', by rw [pow_one] at hw'; rw [← hw']; ring⟩

def ee (n : ℕ) (j : Fin n × Idx p R) : TruncatedResidueRing p R n := Ideal.Quotient.mk _ (PolynomialVariableImage p R ^ (j.1 : ℕ) * bb p R j.2)

theorem span_aux {n : ℕ} (hX : PolynomialVariableImage p R ∣ (p : R)) : ∀ k ≤ n, ∀ r : R, ∃ w : R,
    (Ideal.Quotient.mk _ r : TruncatedResidueRing p R n) - Ideal.Quotient.mk _ (PolynomialVariableImage p R ^ k * w) ∈
      Submodule.span (ZMod p) (Set.range (ee (p := p) (R := R) n)) := by
  intro k
  induction k with
  | zero => intro _ r; exact ⟨r, by simp⟩
  | succ k ih =>
    intro hk r
    obtain ⟨w, hw⟩ := ih (by omega) r
    obtain ⟨d, w', hd⟩ := decomp1 hX w
    refine ⟨w', ?_⟩
    have e1 : (Ideal.Quotient.mk _ (PolynomialVariableImage p R ^ k * w) : TruncatedResidueRing p R n) =
        (∑ i ∈ d.support, d i • ee (p := p) (R := R) n (⟨k, by omega⟩, i)) +
          Ideal.Quotient.mk _ (PolynomialVariableImage p R ^ (k+1) * w') := by
      have : PolynomialVariableImage p R ^ k * w = (∑ i ∈ d.support, ((d i).val : R) * (PolynomialVariableImage p R ^ k * bb p R i)) +
          PolynomialVariableImage p R ^ (k+1) * w' := by
        rw [hd, mul_add, Finset.mul_sum, pow_succ]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by ring
        · ring
      rw [this, map_add, mk_sum_val]
      rfl
    have hs : (∑ i ∈ d.support, d i • ee (p := p) (R := R) n (⟨k, by omega⟩, i)) ∈
        Submodule.span (ZMod p) (Set.range (ee (p := p) (R := R) n)) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    have := Submodule.add_mem _ hw hs
    rw [e1] at this
    convert this using 1
    abel

theorem span_top {n : ℕ} (hX : PolynomialVariableImage p R ∣ (p : R)) :
    ⊤ ≤ Submodule.span (ZMod p) (Set.range (ee (p := p) (R := R) n)) := by
  intro v _
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨w, hw⟩ := span_aux hX n le_rfl r
  rwa [mk_Xn, sub_zero] at hw

def Sk {n : ℕ} (s : Finset (Fin n × Idx p R)) (g : Fin n × Idx p R → ZMod p) (k : ℕ) : R :=
  ∑ j ∈ s.filter (fun j => k ≤ (j.1 : ℕ)), ((g j).val : R) * (PolynomialVariableImage p R ^ ((j.1 : ℕ) - k) * bb p R j.2)

theorem Sk_split {n : ℕ} (s : Finset (Fin n × Idx p R)) (g : Fin n × Idx p R → ZMod p) (k : ℕ) :
    Sk s g k = (∑ j ∈ s.filter (fun j => (j.1 : ℕ) = k), ((g j).val : R) * bb p R j.2) + PolynomialVariableImage p R * Sk s g (k+1) := by
  unfold Sk
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases ha : (j.1:ℕ) = k
  · have hb : ¬ (k+1 ≤ (j.1:ℕ)) := by omega
    have hd : k ≤ (j.1:ℕ) := by omega
    rw [if_pos hd, if_pos ha, if_neg hb, ha, Nat.sub_self, pow_zero, one_mul, mul_zero, add_zero]
  · by_cases hc : k + 1 ≤ (j.1:ℕ)
    · have hd : k ≤ (j.1:ℕ) := by omega
      rw [if_pos hd, if_neg ha, if_pos hc, zero_add, show (j.1:ℕ) - k = ((j.1:ℕ) - (k+1)) + 1 by omega, pow_succ]
      ring
    · have hd : ¬ k ≤ (j.1:ℕ) := by omega
      rw [if_neg hd, if_neg ha, if_neg hc]; ring

theorem indep {n : ℕ} (hn : PolynomialVariableImage p R ^ n ∣ (p : R)) (hnt : ∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) :
    LinearIndependent (ZMod p) (ee (p := p) (R := R) n) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  have key : ∀ k ≤ n, (∀ j ∈ s, (j.1 : ℕ) < k → g j = 0) ∧ ∃ w, Sk s g k = PolynomialVariableImage p R ^ (n - k) * w := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun j _ h => absurd h (Nat.not_lt_zero _), ?_⟩
      rw [Nat.sub_zero]
      apply (mem_span_iff hn _).1
      have : Sk s g 0 = ∑ j ∈ s, ((g j).val : R) * (PolynomialVariableImage p R ^ (j.1 : ℕ) * bb p R j.2) := by
        unfold Sk
        rw [Finset.filter_true_of_mem (fun _ _ => Nat.zero_le _)]
        simp only [Nat.sub_zero]
      rw [this, mk_sum_val]; exact hg
    | succ k ih =>
      intro hk
      obtain ⟨h1, w, hw⟩ := ih (by omega)
      have split := Sk_split s g k
      have hmk : ∑ j ∈ s.filter (fun j => (j.1 : ℕ) = k), g j • B1 p R j.2 = 0 := by
        have e2 : (∑ j ∈ s.filter (fun j => (j.1 : ℕ) = k), ((g j).val : R) * bb p R j.2) =
            PolynomialVariableImage p R ^ 1 * (PolynomialVariableImage p R ^ (n - k - 1) * w - Sk s g (k+1)) := by
          rw [pow_one, mul_sub, ← mul_assoc, ← pow_succ', show n - k - 1 + 1 = n - k by omega, ← hw, split]; ring
        have h0 : (Ideal.Quotient.mk _ (∑ j ∈ s.filter (fun j => (j.1 : ℕ) = k), ((g j).val : R) * bb p R j.2) :
            TruncatedResidueRing p R 1) = 0 := by rw [e2]; exact mk_Xn 1 _
        rw [mk_sum_val] at h0
        simpa only [mk_liftedBasis_eq] using h0
      have hz : ∀ j ∈ s, (j.1 : ℕ) = k → g j = 0 := by
        intro j hj hjk
        have li := linearIndependent_iff'.1 (B1 p R).linearIndependent
          ((s.filter fun j => (j.1:ℕ) = k).image Prod.snd) (fun i => g (⟨k, by omega⟩, i))
        have hsum : ∑ i ∈ (s.filter fun j => (j.1:ℕ) = k).image Prod.snd, g (⟨k, by omega⟩, i) • B1 p R i = 0 := by
          rw [Finset.sum_image]
          · rw [← hmk]
            refine Finset.sum_congr rfl fun j' hj' => ?_
            have e3 : ((⟨k, by omega⟩ : Fin n), j'.2) = j' := Prod.ext (Fin.ext (Finset.mem_filter.1 hj').2.symm) rfl
            rw [e3]
          · intro a ha b hb hab
            exact Prod.ext (Fin.ext ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)) hab
        have := li hsum j.2 (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, hjk⟩, rfl⟩)
        have e : ((⟨k, by omega⟩ : Fin n), j.2) = j := Prod.ext (Fin.ext hjk.symm) rfl
        rw [e] at this; exact this
      refine ⟨fun j hj hjk => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h | h
        · exact h1 j hj h
        · exact hz j hj h
      · refine ⟨w, ?_⟩
        have hzero : (∑ j ∈ s.filter (fun j => (j.1:ℕ) = k), ((g j).val : R) * bb p R j.2) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hz j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2]; simp
        have := hnt _ (show PolynomialVariableImage p R * (Sk s g (k+1) - PolynomialVariableImage p R ^ (n - (k+1)) * w) = 0 by
          rw [mul_sub, ← mul_assoc, ← pow_succ', show n - (k+1) + 1 = n - k by omega, ← hw, split, hzero, zero_add,
            sub_self])
        exact sub_eq_zero.1 this
  intro j hj
  exact (key n le_rfl).1 j hj j.1.2

def TruncatedResidueBasis {n : ℕ} (hn : PolynomialVariableImage p R ^ n ∣ (p : R)) (hnt : ∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) (hX : PolynomialVariableImage p R ∣ (p : R)) :
    Basis (Fin n × Idx p R) (ZMod p) (TruncatedResidueRing p R n) :=
  Basis.mk (indep hn hnt) (span_top hX)

theorem Bn_apply_eq_ee {n : ℕ} (hn : PolynomialVariableImage p R ^ n ∣ (p : R)) (hnt : ∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) (hX : PolynomialVariableImage p R ∣ (p : R))
    (j : Fin n × Idx p R) : TruncatedResidueBasis hn hnt hX j = ee n j := Basis.mk_apply _ _ _

end Rside
end
end ArtinGaloisProofs.CircleQuotientSplitting

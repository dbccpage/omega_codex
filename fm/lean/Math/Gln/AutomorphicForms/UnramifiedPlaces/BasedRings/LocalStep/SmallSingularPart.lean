import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.LocalStep.PairingsAroundMissingPoint
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.LocalStep.ChamberGrowth
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
namespace P
variable {D : BasedRingWithPoints n} {L : D.Lat n} {R : Rho D L} {e : ℝ} {g : ℤ} {σ : CoordinatePermutations n} {μ β β' : WeightLattice n} {K : Finset (Fin n)} {a b : Fin n} {r : ℕ}
def IsAdmissibleWeight₃ (K : Finset (Fin n)) (r : ℕ) (s : ℤ) (β : WeightLattice n) : Prop := (∀ i ∉ K, β i = 0) ∧ (∀ i, |β i| ≤ r) ∧ ∑ i, β i = s
def SubsetElement (L : D.Lat n) (μ : WeightLattice n) (K : Finset (Fin n)) (β : WeightLattice n) : D.A := D.x * L.J (μ + β) - ∑ i ∈ Kᶜ, L.J (μ + (β + e1 i))
def CoordinateElement (L : D.Lat n) (μ : WeightLattice n) (b : Fin n) (β : WeightLattice n) : D.A := D.s D.x * L.J (μ + (β + e1 b))
def LiesOverSumSmallSingularPart (R : Rho D L) (e : ℝ) (μ : WeightLattice n) (r : ℕ) (t : D.A) (s : Finset (Fin n)) (f : Fin n → WeightLattice n) : Prop :=
  L.Ψ t = ∑ i ∈ s, L.j (tm (μ + f i)) ∧ (∀ i j, |f i j| ≤ r + 2) ∧ R.N1 t t ≤ 4 * (n ^ 2 * e)
variable (F : R.Far e g) (l : 5 * (n ^ 2 * e) < 1) (p : 0 ≤ e) (c : bx μ (r + 2) ⊆ DeepChamber σ g) (N : Need L.BlockWeights₅ μ K b r)
theorem bd (h : ∀ i, |β i| ≤ r) (i j k : Fin n) : |β k| ≤ r + 2 ∧ |(β + e1 i) k| ≤ r + 2 ∧ |(β + e1 i - e1 j) k| ≤ r + 2 := by
  have := h k; simp only [e1, Pi.add_apply, Pi.sub_apply, Pi.single_apply, abs_le] at *; split_ifs <;> omega
include c in
theorem ch (h : ∀ i, |β i| ≤ r + 2) : μ + β ∈ DeepChamber σ g := c fun i => by simpa using h i
include F l p c
theorem pair {t t' : D.A} {s s' f f'} (h : LiesOverSumSmallSingularPart R e μ r t s f) (k : LiesOverSumSmallSingularPart R e μ r t' s' f') : D.ip t t' = ∑ i ∈ s, ∑ j ∈ s', if f i = f' j then 1 else 0 := by
  have : ∀ s : Finset (Fin n), (s.card : ℝ) ≤ n := fun s => by exact_mod_cast card_finset_fin_le s
  simpa only [add_right_inj] using F.pair h.1 k.1 (fun i _ => ch c (h.2.1 i)) (fun i _ => ch c (k.2.1 i)) h.2.2 k.2.2
    (by nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (this s) (this s') (by positivity) (by positivity)) p])
theorem ovJ (i : Fin n) (h : ∀ i, |β i| ≤ r + 2) (k : μ + β ∈ L.BlockWeights₅) : LiesOverSumSmallSingularPart R e μ r (L.J (μ + β)) {i} fun _ => β :=
  ⟨by simp [Br.Lat.pJ k], fun _ => h, (F.N k (ch c h)).trans (by have : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ (by exact_mod_cast i.pos); nlinarith)⟩
include N
theorem ovY (h : IsAdmissibleWeight₃ K r 0 β) : LiesOverSumSmallSingularPart R e μ r (CoordinateElement L μ b β) Finset.univ (fun j => β + e1 b - e1 j) ∧ HasConstantSign (CoordinateElement L μ b β) := by
  have k := (N β h.1 h.2.1).2 h.2.2
  refine ⟨⟨by simp only [CoordinateElement, map_mul, Br.Lat.pJ k, L.jy, add_sub_assoc μ], fun i j => (bd h.2.1 b i j).2.2, (R.N1_y _).trans ?_⟩, hasConstantSign_mul D.pos_y (Br.Lat.bJ k)⟩
  nlinarith [mul_le_mul_of_nonneg_left (F.N k (ch c fun j => (bd h.2.1 b b j).2.1)) (sq_nonneg (n : ℝ)), mul_nonneg (sq_nonneg (n : ℝ)) p]
theorem ovS (h : IsAdmissibleWeight₃ K r (-1) β) : LiesOverSumSmallSingularPart R e μ r (SubsetElement L μ K β) K (fun i => β + e1 i) ∧ HasConstantSign (SubsetElement L μ K β) ∧ ∀ i ∉ K, D.ip (SubsetElement L μ K β) (L.J (μ + (β + e1 i))) = 0 := by
  obtain ⟨k, m⟩ := (N β h.1 h.2.1).1 h.2.2
  have o : LiesOverSumSmallSingularPart R e μ r (SubsetElement L μ K β) K (fun i => β + e1 i) := by
    refine ⟨?_, fun i j => (bd h.2.1 i i j).2.1, (R.pN.sub _ _).trans ?_⟩
    · rw [SubsetElement, map_sub, map_mul, Br.Lat.pJ k, L.jx, map_sum, Finset.sum_congr rfl fun i u => Br.Lat.pJ (m i (Finset.mem_compl.1 u)), ← Finset.sum_add_sum_compl K]; simp only [add_assoc, add_sub_cancel_right]
    · have := R.pN.sum (s := Kᶜ) fun i u => F.N (m i (Finset.mem_compl.1 u)) (ch c fun j => (bd h.2.1 i i j).2.1)
      have := (R.N1_x _).trans (mul_le_mul_of_nonneg_left (F.N k (ch c fun j => (bd h.2.1 j j j).1)) (sq_nonneg _))
      have : ((Kᶜ).card : ℝ) ^ 2 * e ≤ n ^ 2 * e := by gcongr; exact card_finset_fin_le _
      linarith
  have z : ∀ i ∉ K, D.ip (SubsetElement L μ K β) (L.J (μ + (β + e1 i))) = 0 := fun i u => by simp [pair F l p c o (ovJ F l p c i (o.2.1 i) (m i u)), e_inj, u]
  exact ⟨o, sg_sub_sum_signed_basis (hasConstantSign_mul D.pos_x (Br.Lat.bJ k)) fun i u => ⟨Br.Lat.bJ (m i (Finset.mem_compl.1 u)), z i (Finset.mem_compl.1 u)⟩, z⟩
theorem sy (v : b ∉ K) (h : IsAdmissibleWeight₃ K r (-1) β) (k : IsAdmissibleWeight₃ K r 0 β') : D.ip (SubsetElement L μ K β) (CoordinateElement L μ b β') = ∑ i ∈ K, if β + e1 i = β' then 1 else 0 := by
  rw [pair F l p c (ovS F l p c N h).1 (ovY F l p c N k).1]
  refine Finset.sum_congr rfl fun i u => (Finset.sum_eq_single b (fun j _ w => if_neg fun z => ?_) (by simp)).trans (by simp)
  simpa [e1, h.1 b v, k.1 b v, w.symm, (ne_of_mem_of_not_mem u v).symm] using congrFun z b
theorem blk (u : a ∈ K) (v : b ∉ K) (w : 1 ≤ r) : ∃ U, (∃ u, U = D.b u ∨ U = -D.b u) ∧ ∀ β, IsAdmissibleWeight₃ K r (-1) β → D.ip (SubsetElement L μ K β) U = ∑ i ∈ K, if β + e1 i = 0 then 1 else 0 := by
  have o1 : ∀ i ∈ K, IsAdmissibleWeight₃ K r (-1) (-e1 i) := fun i m => ⟨fun j z => by simp [e1, (ne_of_mem_of_not_mem m z).symm], fun j => by simp only [e1, Pi.neg_apply, Pi.single_apply, abs_le]; split_ifs <;> omega, by simp [e1]⟩
  have o2 : ∀ i ∈ K, IsAdmissibleWeight₃ K r 0 (e1 i - e1 a) := fun i m => ⟨fun j z => by simp [e1, (ne_of_mem_of_not_mem m z).symm, (ne_of_mem_of_not_mem u z).symm],
    fun j => by simp only [e1, Pi.sub_apply, Pi.single_apply, abs_le]; split_ifs <;> omega, by simp [e1]⟩
  have S := fun i m => ovS F l p c N (o1 i m)
  have Y := fun i m => ovY F l p c N (o2 i m)
  have m0 := ((N _ (o1 a u).1 (o1 a u).2.1).1 (o1 a u).2.2).2 b v
  have s := fun i m j k => sy F l p c N v (o1 i m) (o2 j k)
  simp only [neg_add_eq_sub, sub_eq_sub_iff_add_eq_add, ee] at s
  suffices st : PairingsAroundMissingPoint K a (fun i => SubsetElement L μ K (-e1 i)) (fun i => CoordinateElement L μ b (e1 i - e1 a)) (L.J (μ + (-e1 a + e1 b))) by
    obtain ⟨U, h, x, y⟩ := star u st (Br.Lat.bJ m0)
    refine ⟨U, h, fun β k => ?_⟩
    have t := sy F l p c N v k (o2 a u)
    by_cases z : ∃ i ∈ K, β + e1 i = 0
    · obtain ⟨i, m, z⟩ := z
      obtain rfl := eq_neg_of_add_eq_zero_left z
      simp [x i m, neg_add_eq_zero, e_inj, m]
    · rw [Finset.sum_eq_zero fun i m => if_neg fun e => z ⟨i, m, by simpa using e⟩] at t ⊢
      exact y _ (ovS F l p c N k).2.1 t
  refine ⟨fun i m => ⟨(S i m).2.1, (Y i m).2, ?_, ?_, ?_, fun z => ?_, fun j k => ⟨fun z => ?_, fun z z' => ?_⟩⟩, ?_, (S a u).2.2 b v⟩
  · rw [s a u i m]; by_cases z : a = i <;> simp [z, m]
  · rw [s i m a u]; by_cases z : a = i <;> simp [z, m]
  · rw [pair F l p c (Y i m).1 (ovJ F l p c a ((S a u).1.2.1 b) m0)]; simp [sub_eq_iff_eq_add, sub_eq_neg_add (e1 i), add_right_comm _ (e1 i), e_inj]
  · rw [pair F l p c (S a u).1 (S i m).1]; simp [neg_add_eq_sub, sub_eq_sub_iff_add_eq_add, ee, z, ite_and, u, m]
  · rw [pair F l p c (Y i m).1 (Y j k).1]; simp [← sub_add_eq_add_sub, sub_right_comm _ (e1 a), sub_eq_sub_iff_add_eq_add, ee, z, ite_and]
  · simp [s i m j k, z.symm, z'.symm]
  · rw [pair F l p c (S a u).1 (S a u).1]; simp +contextual [e_inj]
end P
end UnramifiedPlaces.BasedRingRigidity

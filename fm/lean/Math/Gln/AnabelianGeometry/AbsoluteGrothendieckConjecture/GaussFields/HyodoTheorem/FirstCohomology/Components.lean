import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.ComponentsStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.ComponentMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.MonomialDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.EulerBound

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.KummerTowerAverages

def characterComponent {CC : Type*} [NontriviallyNormedField CC] {K : Subfield CC} {g : ℕ} (p k : ℕ)
    (r : Fin g → ℕ → CC) (m0 : ℕ) (s : Fin g → isometricAutFixing K) (b : Fin g → Fin (p ^ k)) (a : CC) :
    CC :=
  rootMonomial r (m0 + k) (fun i => (b i : ℕ)) *
    galoisMultiPowerMean p k s ((rootMonomial r (m0 + k) (fun i => (b i : ℕ)))⁻¹ * a)

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def closedRootLevelField (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (n : ℕ) : Subfield CC :=
  (Subfield.closure ((S.FF : Set CC) ∪ Set.range (fun i => r i n))).topologicalClosure

theorem mem_rootTowerLevel_iff_mem_closedRootLevelField {S : gaussFieldSetting p CC} {r : Fin S.g → ℕ → CC} {n : ℕ} {a : CC} :
    a ∈ rootTowerLevel S r n ↔ a ∈ closedRootLevelField S r n := Iff.rfl

theorem mem_rootTowerLevel_of_mem_FF (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (n : ℕ) {a : CC}
    (ha : a ∈ S.FF) : a ∈ rootTowerLevel S r n :=
  subset_closure (Subfield.subset_closure (Or.inl ha))

theorem root_mem_rootTowerLevel (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (n : ℕ) (i : Fin S.g) :
    r i n ∈ rootTowerLevel S r n :=
  subset_closure (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))

theorem rootMonomial_mem_rootTowerLevel (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) (n : ℕ) (b : Fin S.g → ℕ) :
    rootMonomial r n b ∈ rootTowerLevel S r n := by
  rw [mem_rootTowerLevel_iff_mem_closedRootLevelField]
  unfold rootMonomial
  exact prod_mem fun i _ => pow_mem (root_mem_rootTowerLevel S r n i) _

variable [CharZero CC] [IsUltrametricDist CC]

section setting

variable (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
  {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (h : isKummerData S ε r κ) {m0 : ℕ}
  {s : Fin S.g → isometricAutFixing S.FF} (hs : isKummerDualGenerators S κ m0 s)

include h hs in
theorem galoisMultiPower_rootMonomial (k : ℕ) (c : Fin S.g → Fin (p ^ k)) (b : Fin S.g → ℕ) :
    (galoisMultiPower s c).1 (rootMonomial r (m0 + k) b) =
      (∏ i, ε k ^ ((c i : ℕ) * b i)) * rootMonomial r (m0 + k) b := by
  unfold rootMonomial
  rw [map_prod]
  simp only [map_pow, galoisMultiPower_r S h hs k]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [mul_pow, ← pow_mul]

include h hs in
theorem apply_rootMonomial_eq_pow_mul (k : ℕ) (j : Fin S.g) (b : Fin S.g → ℕ) :
    (s j).1 (rootMonomial r (m0 + k) b) = ε k ^ b j * rootMonomial r (m0 + k) b := by
  unfold rootMonomial
  rw [map_prod]
  simp only [map_pow, (dualGeneratorsFixLevelAt_thm S ε r κ h m0 s hs j).2 _ k, mul_pow,
    Finset.prod_mul_distrib, ite_pow, one_pow]
  congr 1
  rw [Finset.prod_ite_eq' Finset.univ j (fun i => ε k ^ b i), if_pos (Finset.mem_univ _)]

include h hs in
theorem galoisMultiPowerMean_mem_rootTowerLevel (hD : rootMonomialDecompositionAt S) (hE : eulerExpansionTowerAt S) (k : ℕ) {a : CC}
    (ha : a ∈ rootTowerLevel S r (m0 + k)) : galoisMultiPowerMean p k s a ∈ rootTowerLevel S r m0 := by
  classical
  have hr : isGaussVariableRootSystem S r := fun i => (h.2 i).1
  obtain ⟨c, hc1, hc2⟩ := hE r hr (m0 + k) a ha
  have hci : ∀ i, galoisMultiPowerMean p k s (c i) ∈ rootTowerLevel S r m0 := by
    intro i
    obtain ⟨v, hv, he⟩ := hD r hr m0 k (c i) (hc1 i).1
    rw [he, galoisMultiPowerMean_sum, Finset.sum_congr rfl
      (fun b _ => (galoisMultiPowerMean_mono2 S h hs k b (baseRootTowerLevel_sub S r m0 (hv b))).1),
      Finset.sum_ite_eq' Finset.univ (0 : Fin S.g → Fin (p ^ k)) v, if_pos (Finset.mem_univ _)]
    exact baseRootTowerLevel_sub S r m0 (hv 0)
  have e := galoisMultiPowerMean_euler S s k hc2
  have hde := de_ne_zero S
  have e2 : galoisMultiPowerMean p k s a =
      S.de⁻¹ * ∑ i ∈ Finset.range S.F.natDegree, galoisMultiPowerMean p k s (c i) * S.x ^ i := by
    rw [← e, ← mul_assoc, inv_mul_cancel₀ hde, one_mul]
  rw [e2, mem_rootTowerLevel_iff_mem_closedRootLevelField]
  exact mul_mem (inv_mem (mem_rootTowerLevel_of_mem_FF S r m0 (de_mem_FF S)))
    (sum_mem fun i _ => mul_mem (hci i) (pow_mem (mem_rootTowerLevel_of_mem_FF S r m0 (gaussField_generator_mem S)) _))

end setting

theorem galoisMultiPower_zero_apply {K : Subfield CC} {g N : ℕ} [NeZero N] (s : Fin g → isometricAutFixing K) (a : CC) :
    (galoisMultiPower s (0 : Fin g → Fin N)).1 a = a := by
  simp [galoisMultiPower]

theorem characterComponentsExistAt_thm [CompleteSpace CC]
    (S : gaussFieldSetting p CC) : characterComponentsExistAt S := by
  intro ε r κ h m0 s hs k
  classical
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hD := rootMonomialDecompositionAt_holds S
  have hE := EulerTower_at_thm S
  have hr : isGaussVariableRootSystem S r := fun i => (h.2 i).1
  have hMn : ∀ b : Fin S.g → Fin (p ^ k), ‖rootMonomial r (m0 + k) (fun i => (b i : ℕ))‖ = 1 :=
    fun b => norm_rootMonomial_eq_one S hr _ _
  have hM0 : ∀ b : Fin S.g → Fin (p ^ k), rootMonomial r (m0 + k) (fun i => (b i : ℕ)) ≠ 0 :=
    fun b h0 => by
      have e := hMn b
      rw [h0, norm_zero] at e
      exact zero_ne_one e
  have hx : ∀ b : Fin S.g → Fin (p ^ k), ∀ a ∈ rootTowerLevel S r (m0 + k),
      (rootMonomial r (m0 + k) (fun i => (b i : ℕ)))⁻¹ * a ∈ rootTowerLevel S r (m0 + k) :=
    fun b a ha => by
      rw [mem_rootTowerLevel_iff_mem_closedRootLevelField] at ha ⊢
      exact mul_mem (inv_mem (rootMonomial_mem_rootTowerLevel S r _ _)) ha
  have hA : ∀ b : Fin S.g → Fin (p ^ k), ∀ a ∈ rootTowerLevel S r (m0 + k),
      galoisMultiPowerMean p k s ((rootMonomial r (m0 + k) (fun i => (b i : ℕ)))⁻¹ * a) ∈ rootTowerLevel S r m0 :=
    fun b a ha => galoisMultiPowerMean_mem_rootTowerLevel S h hs hD hE k (hx b a ha)
  have hεne : ε k ≠ 0 := (isCompatibleRootsOfUnity_isPrimitiveRoot h.1 k).ne_zero (pow_ne_zero _ hp.ne_zero)
  refine ⟨characterComponent p k r m0 s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b a ha
    refine ⟨?_, ?_⟩
    · rw [mem_rootTowerLevel_iff_mem_closedRootLevelField]
      exact mul_mem (rootMonomial_mem_rootTowerLevel S r _ _) (galoisMultiPowerMean_maps S h hs k _ (hx b a ha))
    · have hb := galoisMultiPowerMean_bound S h hs hD hE k (hx b a ha)
      rw [norm_mul, norm_mul, norm_inv, hMn b, inv_one, one_mul] at hb
      unfold characterComponent
      rw [norm_mul, hMn b, one_mul]
      have hd : 0 < ‖S.de‖ := norm_pos_iff.2 (de_ne_zero S)
      calc ‖galoisMultiPowerMean p k s ((rootMonomial r (m0 + k) (fun i => (b i : ℕ)))⁻¹ * a)‖ =
            ‖S.de‖⁻¹ * (‖S.de‖ *
              ‖galoisMultiPowerMean p k s ((rootMonomial r (m0 + k) (fun i => (b i : ℕ)))⁻¹ * a)‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
        _ ≤ ‖S.de‖⁻¹ * ‖a‖ := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hd.le)
  · intro b a _ a' _
    unfold characterComponent
    rw [mul_sub, sub_eq_add_neg, ← mul_neg, galoisMultiPowerMean_add, mul_neg, galoisMultiPowerMean_neg, mul_add,
      mul_neg, ← sub_eq_add_neg]
  · intro a _
    have hprim : IsPrimitiveRoot (ε k)⁻¹ (p ^ k) := (isCompatibleRootsOfUnity_isPrimitiveRoot h.1 k).inv
    have hc : ∀ b c : Fin S.g → Fin (p ^ k),
        rootMonomial r (m0 + k) (fun i => (b i : ℕ)) *
          (galoisMultiPower s c).1 ((rootMonomial r (m0 + k) (fun i => (b i : ℕ)))⁻¹ * a) =
        (∏ i, (ε k)⁻¹ ^ ((b i : ℕ) * (c i : ℕ))) * (galoisMultiPower s c).1 a := by
      intro b c
      rw [map_mul, map_inv₀, galoisMultiPower_rootMonomial S h hs k c]
      have e : ∏ i, (ε k)⁻¹ ^ ((b i : ℕ) * (c i : ℕ)) =
          (∏ i, ε k ^ ((c i : ℕ) * (b i : ℕ)))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [inv_pow, mul_comm]
      rw [e]
      calc rootMonomial r (m0 + k) (fun i => (b i : ℕ)) *
            (((∏ i, ε k ^ ((c i : ℕ) * (b i : ℕ))) * rootMonomial r (m0 + k) (fun i => (b i : ℕ)))⁻¹ *
              (galoisMultiPower s c).1 a) =
          (rootMonomial r (m0 + k) (fun i => (b i : ℕ)) *
            (rootMonomial r (m0 + k) (fun i => (b i : ℕ)))⁻¹) *
            ((∏ i, ε k ^ ((c i : ℕ) * (b i : ℕ)))⁻¹ * (galoisMultiPower s c).1 a) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (hM0 b), one_mul]
    have hsum : ∀ c : Fin S.g → Fin (p ^ k),
        ∑ b : Fin S.g → Fin (p ^ k), ∏ i, (ε k)⁻¹ ^ ((b i : ℕ) * (c i : ℕ)) =
          ∏ i, (if (c i : ℕ) = 0 then ((p ^ k : ℕ) : CC) else 0) := by
      intro c
      have e2 : ∑ b : Fin S.g → Fin (p ^ k), ∏ i, (ε k)⁻¹ ^ ((b i : ℕ) * (c i : ℕ)) =
          ∏ i, ∑ t : Fin (p ^ k), (ε k)⁻¹ ^ ((t : ℕ) * (c i : ℕ)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      rw [e2]
      exact Finset.prod_congr rfl (fun i _ => sum_primitiveRoot_pow_mul_eq_ite hprim (c i).2)
    unfold characterComponent galoisMultiPowerMean
    have e1 : ∀ b : Fin S.g → Fin (p ^ k),
        rootMonomial r (m0 + k) (fun i => (b i : ℕ)) * (((p ^ (k * S.g) : ℕ) : CC)⁻¹ *
          ∑ c : Fin S.g → Fin (p ^ k),
            (galoisMultiPower s c).1 ((rootMonomial r (m0 + k) (fun i => (b i : ℕ)))⁻¹ * a)) =
        ((p ^ (k * S.g) : ℕ) : CC)⁻¹ * ∑ c : Fin S.g → Fin (p ^ k),
          (∏ i, (ε k)⁻¹ ^ ((b i : ℕ) * (c i : ℕ))) * (galoisMultiPower s c).1 a := by
      intro b
      rw [mul_left_comm, Finset.mul_sum]
      simp only [hc]
    rw [Finset.sum_congr rfl (fun b _ => e1 b), ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, hsum]
    rw [Finset.sum_eq_single (0 : Fin S.g → Fin (p ^ k))]
    · simp only [Pi.zero_apply, Fin.val_zero, if_true, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, galoisMultiPower_zero_apply]
      have h0 : ((p ^ (k * S.g) : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hp.ne_zero)
      rw [← mul_assoc, show ((p ^ k : ℕ) : CC) ^ S.g = ((p ^ (k * S.g) : ℕ) : CC) by
        push_cast; rw [pow_mul], inv_mul_cancel₀ h0, one_mul]
    · intro c _ hc0
      have : ∃ i, (c i : ℕ) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hc0 (funext fun i => Fin.ext (by simp [hall i]))
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · intro b j a ha
    unfold characterComponent
    rw [map_mul, apply_rootMonomial_eq_pow_mul S h hs k j, (dualGeneratorsFixLevelAt_thm S ε r κ h m0 s hs j).1 _ (hA b a ha),
      mul_assoc]
  · intro b j a ha
    unfold characterComponent
    have e : (rootMonomial r (m0 + k) (fun i => (b i : ℕ)))⁻¹ * (s j).1 a =
        (s j).1 ((rootMonomial r (m0 + k) (fun i => (b i : ℕ)))⁻¹ * a) * ε k ^ (b j : ℕ) := by
      rw [map_mul, map_inv₀, apply_rootMonomial_eq_pow_mul S h hs k j]
      have h1 := hM0 b
      have h2 : ε k ^ (b j : ℕ) ≠ 0 := pow_ne_zero _ hεne
      field_simp
    rw [e, galoisMultiPowerMean_mul k s _ (pow_mem (eps_mem_FF S h k) _),
      galoisMultiPowerMean_shift S h hs k j _ (hx b a ha)]
    ring
  · intro a ha
    have hm1 : rootMonomial r (m0 + k) (fun i => ((0 : Fin S.g → Fin (p ^ k)) i : ℕ)) = 1 := by
      simp [rootMonomial]
    unfold characterComponent
    rw [mem_rootTowerLevel_iff_mem_closedRootLevelField]
    exact mul_mem (by rw [hm1]; exact one_mem _) (hA 0 a ha)

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end

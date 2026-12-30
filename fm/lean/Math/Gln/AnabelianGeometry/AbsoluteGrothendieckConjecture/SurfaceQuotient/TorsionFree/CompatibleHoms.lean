import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.Transfer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.Coordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.Compactness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.PadicDivision
import Mathlib.NumberTheory.Padics.ProperSpace

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_finite_descending_chain {Y : Type} (A : ℕ → Y → Prop) (B : ℕ → Y → Y → Prop)
    (hs : ∀ i y, A (i + 1) y → ∃ x, A i x ∧ B i x y) : ∀ (j : ℕ) (y : Y), A j y →
    ∃ F : ℕ → Y, F j = y ∧ (∀ i ≤ j, A i (F i)) ∧ ∀ i < j, B i (F i) (F (i + 1)) := by
  intro j
  induction j with
  | zero =>
    intro y hy
    exact ⟨fun _ => y, rfl, fun i hi => by rw [Nat.le_zero.1 hi]; exact hy,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ j ih =>
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hs j y hy
    obtain ⟨F, h1, h2, h3⟩ := ih x hx
    refine ⟨fun i => if i ≤ j then F i else y, if_neg (by omega), fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h : i ≤ j
      · simp only [if_pos h]; exact h2 i h
      · simp only [if_neg h]
        have e : i = j + 1 := by omega
        rw [e]; exact hy
    · have h : i ≤ j := by omega
      by_cases h' : i + 1 ≤ j
      · simp only [if_pos h, if_pos h']; exact h3 i h'
      · simp only [if_pos h, if_neg h']
        have e : i = j := by omega
        rw [e, h1]; exact hxy

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
  [T2Space Φ] [TotallyDisconnectedSpace Φ]

theorem exists_compatible_homs_mod (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (lam : ℕ → Φ → ℤ_[p])
    (hT : IsCofinalOpenNormalTower R U) (hFr : ∀ i, ∃ (n : ℕ) (a : Fin n → U i), FreeSys p (U i) n a)
    (hlam : Fam R U lam) (c : ℤ_[p])
    (hP : ∀ j, ∃ χ : Φ → ℤ_[p], IsContinuousHomOn (U j) χ ∧ ∀ r ∈ R, ∃ z, lam j r - χ r = c * z) :
    ∃ ch : ℕ → Φ → ℤ_[p], ∀ i, IsContinuousHomOn (U i) (ch i) ∧ (∀ r ∈ R, ∃ z, lam i r - ch i r = c * z) ∧
      ∀ r ∈ R, ch i r = cor (U i) (U (i + 1)) (ch (i + 1)) r := by
  have hRn : R.Normal := hT.1
  have hUn : ∀ i, (U i).Normal := fun i => (hT.2.2.2.1 i).1
  have hUo : ∀ i, IsOpen (U i : Set Φ) := fun i => (hT.2.2.2.1 i).2.1
  have hUU : ∀ i, U (i + 1) ≤ U i := fun i => (hT.2.2.2.1 i).2.2.1
  have hRU : ∀ i, R ≤ U i := fun i => (hT.2.2.2.1 i).2.2.2
  have hfin : ∀ i, Finite (U i ⧸ (U (i + 1)).subgroupOf (U i)) :=
    fun i => finite_quotient_subgroupOf_of_isOpen (U i) (U (i + 1)) (hUo (i + 1))
  choose n a ha using hFr
  choose E hE1 hE2 hE3 hE4 using fun i => exists_coordinates_hom_of_freeSys p (U i) (hUo i) (ha i)
  have hS : IsClosed (Set.range fun z : ℤ_[p] => c * z) :=
    (isCompact_range (continuous_const.mul continuous_id)).isClosed
  have hdown := exists_finite_descending_chain
    (fun i (χ : Φ → ℤ_[p]) => IsContinuousHomOn (U i) χ ∧ ∀ r ∈ R, ∃ z, lam i r - χ r = c * z)
    (fun i χ χ' => ∀ r ∈ R, χ r = cor (U i) (U (i + 1)) χ' r) (by
      intro i χ hχ
      haveI := hUn (i + 1)
      haveI := hfin i
      have hc : ∀ r ∈ R, subgroupTransfer (U (i + 1)) (U i) χ r = cor (U i) (U (i + 1)) χ r :=
        fun r hr => transfer_eq_corestriction _ _ (hUU i) χ (hRU _ hr)
      refine ⟨subgroupTransfer (U (i + 1)) (U i) χ, ⟨transfer_hom_of_isOpen _ _ (hUo _) hχ.1, fun r hr => ?_⟩, hc⟩
      have := Fintype.ofFinite (U i ⧸ (U (i + 1)).subgroupOf (U i))
      rw [hc r hr, hlam.2 i r hr, ← corestriction_sub]
      unfold cor
      rw [finsum_eq_sum_of_fintype]
      exact Finset.dvd_sum fun q _ => hχ.2 _ (inv_mul_mul_mem_of_normal hRn hr _))
  obtain ⟨k, hk⟩ := exists_compatible_seq_of_compactSpace (X := fun i => Fin (n i) → ℤ_[p])
    (fun i => {k | ∀ r ∈ R, ∃ z, lam i r - E i k r = c * z})
    (fun i => {k | ∀ r ∈ R, E i k.1 r = cor (U i) (U (i + 1)) (E (i + 1) k.2) r})
    (fun i => by
      have e : {k : Fin (n i) → ℤ_[p] | ∀ r ∈ R, ∃ z, lam i r - E i k r = c * z} =
          ⋂ r ∈ R, (fun k => lam i r - E i k r) ⁻¹' Set.range fun z : ℤ_[p] => c * z := by
        ext k
        simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_range, eq_comm]
      rw [e]
      exact isClosed_iInter fun r => isClosed_iInter fun _ =>
        hS.preimage (continuous_const.sub (hE3 i r)))
    (fun i => by
      haveI := hfin i
      have := Fintype.ofFinite (U i ⧸ (U (i + 1)).subgroupOf (U i))
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun r => isClosed_iInter fun _ =>
        isClosed_eq ((hE3 i r).comp continuous_fst) ?_
      unfold cor
      simp only [finsum_eq_sum_of_fintype]
      exact continuous_finset_sum _ fun q _ => (hE3 (i + 1) _).comp continuous_snd)
    (fun j => by
      obtain ⟨χ, hχ⟩ := hP j
      obtain ⟨F, -, h2, h3⟩ := hdown j χ hχ
      refine ⟨fun i m => F i (a i m), fun i hi r hr => ?_, fun i hi r hr => ?_⟩
      · rw [← hE4 i (F i) (h2 i hi).1 r (hRU i hr)]
        exact (h2 i hi).2 r hr
      · show E i (fun m => F i (a i m)) r =
          cor (U i) (U (i + 1)) (E (i + 1) fun m => F (i + 1) (a (i + 1) m)) r
        rw [← hE4 i (F i) (h2 i hi.le).1 r (hRU i hr), h3 i hi r hr]
        exact corestriction_congr _ _ fun v _ =>
          hE4 (i + 1) (F (i + 1)) (h2 (i + 1) hi).1 _ (hRU _ (inv_mul_mul_mem_of_normal hRn hr v)))
  exact ⟨fun i => E i (k i), fun i => ⟨hE1 i _, (hk i).1, (hk i).2⟩⟩

theorem exists_maximal_power_compatible_homs (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (x : Φ) (lam : ℕ → Φ → ℤ_[p])
    (hT : IsCofinalOpenNormalTower R U) (hxR : x ∈ R) (hFr : ∀ i, ∃ (n : ℕ) (a : Fin n → U i), FreeSys p (U i) n a)
    (hxk : ∀ l : Φ → ℤ_[p], IsHom p ⊤ l → l x = 0) (hlam : Fam R U lam) (h0 : lam 0 x ≠ 0) :
    ∃ (a : ℕ) (ch : ℕ → Φ → ℤ_[p]), (∀ i, IsContinuousHomOn (U i) (ch i) ∧
      (∀ r ∈ R, ∃ z, lam i r - ch i r = (p : ℤ_[p]) ^ a * z) ∧
      ∀ r ∈ R, ch i r = cor (U i) (U (i + 1)) (ch (i + 1)) r) ∧
    ¬ ∀ j, ∃ χ : Φ → ℤ_[p], IsContinuousHomOn (U j) χ ∧
      ∀ r ∈ R, ∃ z, lam j r - χ r = (p : ℤ_[p]) ^ (a + 1) * z := by
  let P : ℕ → Prop := fun a => ∀ j, ∃ χ : Φ → ℤ_[p], IsContinuousHomOn (U j) χ ∧
      ∀ r ∈ R, ∃ z, lam j r - χ r = (p : ℤ_[p]) ^ a * z
  have hP0 : P 0 := fun j => ⟨fun _ => 0, ⟨continuousOn_const, fun _ _ _ _ => (add_zero _).symm⟩,
    fun r _ => ⟨lam j r, by rw [sub_zero, pow_zero, one_mul]⟩⟩
  have hex : ∃ a, P a ∧ ¬ P (a + 1) := by
    by_contra hne
    have hall : ∀ a, P a := fun a => by
      induction a with
      | zero => exact hP0
      | succ a ih => exact by_contra fun h => hne ⟨a, ih, h⟩
    obtain ⟨a, ha⟩ := exists_not_prime_pow_dvd_of_ne_zero p h0
    obtain ⟨χ, hχ, hz⟩ := hall a 0
    rw [hT.2.2.1] at hχ
    have h1 := hz x hxR
    rw [hxk χ hχ, sub_zero] at h1
    exact ha h1
  obtain ⟨a, h1, h2⟩ := hex
  obtain ⟨ch, hch⟩ := exists_compatible_homs_mod p R U lam hT hFr hlam _ h1
  exact ⟨a, ch, hch, h2⟩
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

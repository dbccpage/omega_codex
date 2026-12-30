import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.TorsionFreeStatement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas
import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.MagnusWitt

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open NrLE

open Classical in
def lyndonWordsFinset (d j : ℕ) : Finset (List (Fin d)) :=
  (Finset.univ.image fun f : Fin j → Fin d => List.ofFn f).filter fun w => LyndonWordBrackets.IsLyndon w

theorem lyndonWordsList_eq_toList (d j : ℕ) : lyndonWordsList d j = (lyndonWordsFinset d j).toList := rfl

theorem isLyndon_and_length_eq_of_mem_lyndonWordsFinset {d j : ℕ} {w : List (Fin d)} (h : w ∈ lyndonWordsFinset d j) :
    LyndonWordBrackets.IsLyndon w ∧ w.length = j := by
  classical
  unfold lyndonWordsFinset at h
  rw [Finset.mem_filter, Finset.mem_image] at h
  obtain ⟨⟨f, -, rfl⟩, hL⟩ := h
  exact ⟨hL, List.length_ofFn⟩

theorem pow_dvd_of_pow_add_dvd_pow_mul_mul {l m k N' : ℕ} (hl : l.Prime) (hN' : ¬ l ∣ N') {a : ℤ}
    (h : ((l : ℤ) ^ (m + k)) ∣ ((l ^ k * N' : ℕ) : ℤ) * a) : (l : ℤ) ^ m ∣ a := by
  have hk : ((l : ℤ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hl.ne_zero)
  have h2 : (l : ℤ) ^ k * (l : ℤ) ^ m ∣ (l : ℤ) ^ k * ((N' : ℤ) * a) := by
    rw [← pow_add, add_comm k m, ← mul_assoc]; push_cast at h ⊢; exact h
  have h3 := (mul_dvd_mul_iff_left hk).mp h2
  have hc : Nat.Coprime (l ^ m) N' := ((Nat.Prime.coprime_iff_not_dvd hl).2 hN').pow_left m
  have hc' : IsCoprime ((l : ℤ) ^ m) (N' : ℤ) := by
    have := Nat.isCoprime_iff_coprime.mpr hc; push_cast at this; exact this
  exact hc'.dvd_of_dvd_mul_left h3

theorem freeProLGradedTorsionFree_of_magnus (hM : StandardCommutatorMemLowerCentral) (hS : StandardCommutatorsSpanGraded) (hG : MagnusMapOnLowerCentral) :
    FreeProLGradedTorsionFree := by
  intro l _ G _ _ _ _ _ _ d x hx hpro j hj y hy N hN hyN
  have hl : l.Prime := Fact.out
  have key : ∀ W : Subgroup G, IsOpen (W : Set G) → W.Normal →
      ∃ r ∈ ClosedLowerCentralTerm G (j + 1), ∃ w' ∈ W, y = r * w' := by
    intro W hWo hWn
    obtain ⟨m, hm⟩ := hpro W hWo hWn
    have hpow : ∀ g : G, g ^ (l ^ m) ∈ W := fun g => by
      rw [← hm]; exact Subgroup.pow_index_mem W g
    obtain ⟨k, N', hN', hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN l hl.ne_one
    obtain ⟨μ, U, hUo, hUn, hadd, hz1, hzU, hstd⟩ := hG l G d x hx hpro j hj (m + k)
    obtain ⟨a, r, hr, u, hu, hyeq⟩ := hS l G d x hx hpro j hj y hy (U ⊓ W)
      (hUo.inter hWo) (Subgroup.normal_inf_normal U W)
    have hrj : r ∈ ClosedLowerCentralTerm G j := closedLowerCentralSeries_antitone (by omega) hr
    have hsj : ∀ w ∈ lyndonWordsFinset d j, standardCommutator x w ∈ ClosedLowerCentralTerm G j := fun w hw => by
      obtain ⟨-, hlen⟩ := isLyndon_and_length_eq_of_mem_lyndonWordsFinset hw
      have hne : w ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen; omega
      have := hM G (Fin d) x w hne; rwa [hlen] at this
    have hμ1 : μ 1 = 0 := hz1 1 (Subgroup.one_mem _)
    have hμinv : ∀ g ∈ ClosedLowerCentralTerm G j, μ g⁻¹ = - μ g := fun g hg => by
      have := hadd g hg g⁻¹ ((ClosedLowerCentralTerm G j).inv_mem hg)
      rw [mul_inv_cancel, hμ1] at this; exact (neg_eq_of_add_eq_zero_right this.symm).symm
    have hμnpow : ∀ g ∈ ClosedLowerCentralTerm G j, ∀ n : ℕ, μ (g ^ n) = (n : ℤ) • μ g := fun g hg n => by
      induction n with
      | zero => simp [hμ1]
      | succ n ih =>
        rw [pow_succ, hadd _ ((ClosedLowerCentralTerm G j).pow_mem hg n) _ hg, ih]; push_cast; rw [add_smul, one_smul]
    have hμzpow : ∀ g ∈ ClosedLowerCentralTerm G j, ∀ z : ℤ, μ (g ^ z) = z • μ g := fun g hg z => by
      cases z with
      | ofNat n => simpa using hμnpow g hg n
      | negSucc n =>
        rw [zpow_negSucc, hμinv _ ((ClosedLowerCentralTerm G j).pow_mem hg _), hμnpow g hg, Int.negSucc_eq]
        push_cast; rw [neg_smul]
    set T := lyndonWordsFinset d j
    set P := ((lyndonWordsList d j).map fun w => standardCommutator x w ^ a w).prod with hP
    have hPmem : ∀ (L : List (List (Fin d))), (∀ w ∈ L, w ∈ T) →
        (L.map fun w => standardCommutator x w ^ a w).prod ∈ ClosedLowerCentralTerm G j ∧
        μ (L.map fun w => standardCommutator x w ^ a w).prod = (L.map fun w => a w • μ (standardCommutator x w)).sum := by
      intro L hL
      induction L with
      | nil => simp [hμ1]
      | cons w L ih =>
        have hw := hL w (List.mem_cons_self ..)
        obtain ⟨ih1, ih2⟩ := ih fun v hv => hL v (List.mem_cons_of_mem _ hv)
        have hwz : standardCommutator x w ^ a w ∈ ClosedLowerCentralTerm G j := (ClosedLowerCentralTerm G j).zpow_mem (hsj w hw) _
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        exact ⟨(ClosedLowerCentralTerm G j).mul_mem hwz ih1, by rw [hadd _ hwz _ ih1, ih2, hμzpow _ (hsj w hw)]⟩
    have hLT : ∀ w ∈ lyndonWordsList d j, w ∈ T := fun w hw => by
      rw [lyndonWordsList_eq_toList, Finset.mem_toList] at hw; exact hw
    obtain ⟨hPj, hμP⟩ := hPmem _ hLT
    have huj : u ∈ ClosedLowerCentralTerm G j := by
      have : u = (P * r)⁻¹ * y := by rw [hyeq]; group
      rw [this]; exact (ClosedLowerCentralTerm G j).mul_mem ((ClosedLowerCentralTerm G j).inv_mem ((ClosedLowerCentralTerm G j).mul_mem hPj hrj)) hy
    have hμy : μ y = (T.sum fun w => a w • LyndonWordBrackets.std (FreeAlgebra.ι (ZMod (l ^ (m + k)))) w) := by
      rw [hyeq, hadd _ ((ClosedLowerCentralTerm G j).mul_mem hPj hrj) _ huj, hadd _ hPj _ hrj, hz1 r hr, hzU u hu.1,
        add_zero, add_zero, ← hP, hμP, lyndonWordsList_eq_toList, Finset.sum_map_toList]
      · refine Finset.sum_congr rfl fun w hw => ?_
        obtain ⟨h1, h2⟩ := isLyndon_and_length_eq_of_mem_lyndonWordsFinset hw
        rw [hstd w h1 h2]
    have hμyN : (N : ℤ) • μ y = 0 := by
      rw [← hμnpow y hy N]; exact hz1 _ hyN
    let R := ZMod (l ^ (m + k))
    let fs : List (Fin d) →₀ R := T.sum fun w => Finsupp.single w (((N : ℤ) * a w : ℤ) : R)
    have hfs0 : Finsupp.linearCombination R (LyndonWordBrackets.std (FreeAlgebra.ι R)) fs = 0 := by
      simp only [fs, map_sum, Finsupp.linearCombination_single]
      rw [hμy, Finset.smul_sum] at hμyN
      rw [← hμyN]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [smul_smul, ← Int.cast_smul_eq_zsmul R, Int.cast_mul]
    have hsupp : ∀ w ∈ fs.support, LyndonWordBrackets.IsLyndon w := by
      intro w hw
      have := Finsupp.support_finsetSum hw
      rw [Finset.mem_biUnion] at this
      obtain ⟨v, hv, hw'⟩ := this
      have := Finsupp.support_single_subset hw'
      rw [Finset.mem_singleton] at this
      subst this; exact (isLyndon_and_length_eq_of_mem_lyndonWordsFinset hv).1
    have hfs := LyndonWordBrackets.leaves.indep R (Fin d) fs hsupp hfs0
    have hcoef : ∀ w ∈ T, (l : ℤ) ^ m ∣ a w := by
      intro w hw
      have h1 : fs w = (((N : ℤ) * a w : ℤ) : R) := by
        simp only [fs, Finsupp.finsetSum_apply, Finsupp.single_apply]
        rw [Finset.sum_eq_single w (fun v _ hv => if_neg hv) (fun h => absurd hw h), if_pos rfl]
      rw [hfs, Finsupp.coe_zero, Pi.zero_apply] at h1
      have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1.symm
      push_cast at h2
      rw [hNe] at h2
      exact pow_dvd_of_pow_add_dvd_pow_mul_mul hl hN' (by push_cast at h2 ⊢; exact h2)
    have hPW : P ∈ W := by
      rw [hP]
      refine W.list_prod_mem fun g hg => ?_
      rw [List.mem_map] at hg
      obtain ⟨w, hw, rfl⟩ := hg
      obtain ⟨t, ht⟩ := hcoef w (hLT w hw)
      rw [ht, zpow_mul]
      have : standardCommutator x w ^ ((l : ℤ) ^ m) = standardCommutator x w ^ (l ^ m) := by
        rw [← zpow_natCast]; push_cast; rfl
      rw [this]; exact W.zpow_mem (hpow _) t
    refine ⟨r, hr, r⁻¹ * P * r * u, W.mul_mem ?_ hu.2, ?_⟩
    · have := hWn.conj_mem P hPW r⁻¹; simpa using this
    · rw [hyeq]; group
  by_contra hny
  have hO : IsOpen {g : G | y * g ∉ ClosedLowerCentralTerm G (j + 1)} :=
    (closedLowerCentralSeries_isClosed (G := G) (j + 1)).isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h1O : (1 : G) ∈ {g : G | y * g ∉ ClosedLowerCentralTerm G (j + 1)} := by simpa using hny
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1O
  obtain ⟨r, hr, w', hw', hyw⟩ := key V.toSubgroup V.isOpen V.isNormal'
  have := hV (V.toSubgroup.inv_mem hw')
  apply this
  show y * w'⁻¹ ∈ ClosedLowerCentralTerm G (j + 1)
  rw [hyw, mul_inv_cancel_right]; exact hr

end GenusZeroPrimeToP
end G
end PadicSections

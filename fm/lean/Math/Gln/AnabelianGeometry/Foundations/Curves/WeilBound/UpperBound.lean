import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.DominantTerm

noncomputable section

namespace PadicSections
namespace G
namespace FixedPlaceUpperBoundProof

open PadicSections.B PadicSections.G.UniformizerSeriesValues PadicSections.G.WeilBoundSetting

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem reg {P x : HPlace k L} (hunif : ∀ V : HPlace k L, ∃ t : L, IsUnif V t) (hxP : x ≠ P)
    {j : ℤ} {f : L} (hf : f ∈ LSp (Finsupp.single P j)) : x.1.valuation f ≤ 1 := by
  classical
  obtain ⟨tx, htx⟩ := hunif x
  have := (RiemannRochSpaceDimensionCount.mem_riemannRochSpace_iff_inL₉.1 hf) x tx htx
  rwa [Finsupp.single_apply, if_neg (Ne.symm hxP), neg_zero, zpow_zero] at this

theorem core {p : ℕ} {g d : ℕ} {s : ConstantPreservingAut₃ k L} (fr : Frob p k L g d s) {r e : ℕ} (hre : r = p ^ e)
    (hQ : p ^ d = r ^ 2) (hr : g ^ 2 + 3 * g + 1 < r) {P : HPlace k L} (hP : HPlace.push s P = P)
    (S : Finset (HPlace k L)) (hS : ∀ x ∈ S, HPlace.push s x = x) (hPS : P ∉ S) :
    S.card ≤ (r - 1) + r * (r + 2 * g) := by
  classical
  haveI := fr.closed
  haveI : Fact p.Prime := ⟨fr.prime⟩
  haveI : CharP k p := fr.char
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨-, hunif, -, h0, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k L fr.fun_field
  have hg := fr.genus
  obtain ⟨t, ht⟩ := hunif P
  obtain ⟨n1, hn1⟩ : ∃ n1, r = n1 + 1 := ⟨r - 1, by omega⟩
  have hrsub : r - 1 = n1 := by omega
  rw [hrsub]
  obtain ⟨M, sv, eo, hinj, hle, hex, hM⟩ := RiemannRochSpaceDimensionCount.family hg h0 hdeg hunif P (r + 2 * g)
  haveI : FiniteDimensional k (LSp (Finsupp.single P (n1 : ℤ))) := (hg.1 _).1
  haveI : FiniteDimensional k (LSp (Finsupp.single P ((r * n1 + (r + 2 * g) : ℕ) : ℤ))) := (hg.1 _).1
  have hs : ∀ i, ∀ h ∈ LSp (Finsupp.single P (n1 : ℤ)), h ^ (p ^ e) * sv i ∈
      LSp (Finsupp.single P ((r * n1 + (r + 2 * g) : ℕ) : ℤ)) := by
    intro i h hh
    rw [← hre]
    have h1 := RiemannRochSpaceDimensionCount.inL_pow (RiemannRochSpaceDimensionCount.mem_riemannRochSpace_iff_inL₉.1 hh) r
    have h2 := RiemannRochSpaceDimensionCount.mem_riemannRochSpace_iff_inL₉.1 (RiemannRochSpaceDimensionCount.mono
      (show ((eo i : ℕ) : ℤ) ≤ ((r + 2 * g : ℕ) : ℤ) by exact_mod_cast hle i) (hex i).1)
    have h3 := RiemannRochSpaceMul.inL_mul h1 h2
    rw [Finsupp.smul_single, ← Finsupp.single_add] at h3
    apply RiemannRochSpaceDimensionCount.mem_riemannRochSpace_iff_inL₉.2
    have e' : (Finsupp.single P ((r * n1 + (r + 2 * g) : ℕ) : ℤ) : HDiv k L) =
        Finsupp.single P (r • (n1 : ℤ) + ((r + 2 * g : ℕ) : ℤ)) := by
      congr 1 <;> (rw [nsmul_eq_mul]; push_cast; try ring)
    rw [e']; exact h3
  have hdim : Module.finrank k (LSp (Finsupp.single P ((r * n1 + (r + 2 * g) : ℕ) : ℤ))) <
      M * Module.finrank k (LSp (Finsupp.single P (n1 : ℤ))) := by
    have hT := RiemannRochSpaceDimensionCount.upper hg h0 hdeg hunif P (r * n1 + (r + 2 * g))
    have hR := RiemannRochSpaceDimensionCount.lower hg hdeg P (n1 : ℤ)
    have hm := RiemannRochSpaceDimensionCount.lower hg hdeg P ((r + 2 * g : ℕ) : ℤ)
    have hMz : (Module.finrank k (LSp (Finsupp.single P ((r + 2 * g : ℕ) : ℤ))) : ℤ) ≤ M := by
      exact_mod_cast hM
    have hTz : (Module.finrank k (LSp (Finsupp.single P ((r * n1 + (r + 2 * g) : ℕ) : ℤ))) : ℤ) ≤
        r * n1 + (r + 2 * g) + 1 := by exact_mod_cast hT
    have hrz : ((g : ℤ) ^ 2 + 3 * g + 1 < r) := by exact_mod_cast hr
    have hn1z : (r : ℤ) = n1 + 1 := by exact_mod_cast hn1
    push_cast at hm hR
    set a := (Module.finrank k (LSp (Finsupp.single P (n1 : ℤ))) : ℤ) with ha
    have hpos : (0 : ℤ) ≤ r - g := by nlinarith
    have h5 : ((r : ℤ) + g + 1) * (r - g) ≤ M * a := by
      have : ((r : ℤ) + g + 1) ≤ M := by linarith
      have : (r : ℤ) - g ≤ a := by linarith
      nlinarith
    have : (Module.finrank k (LSp (Finsupp.single P ((r * n1 + (r + 2 * g) : ℕ) : ℤ))) : ℤ) <
        M * a := by nlinarith
    rw [ha] at this
    exact_mod_cast this
  obtain ⟨h, hhR, ⟨i1, hi1⟩, hsum⟩ := ValuationDominantTerm.kernel _ _ sv hs hdim
  rw [← hre] at hsum
  set σi : L → L := fun y => s.σ.symm y with hσi
  have hPi : HPlace.push s.inv P = P := ValuationDominantTerm.push_fix_inv s hP
  have hsim : ∀ i, σi (sv i) ∈ LSp (Finsupp.single P (eo i : ℤ)) := fun i =>
    ValuationDominantTerm.push_mem s.inv hPi _ (hex i).1
  have hsin : ∀ i, σi (sv i) ∉ LSp (Finsupp.single P ((eo i : ℤ) - 1)) := by
    intro i hm
    have := ValuationDominantTerm.push_mem s hP _ hm
    simp only [hσi, RingEquiv.apply_symm_apply] at this
    exact (hex i).2 this
  have hGmem : ∑ i, h i * σi (sv i) ^ r ∈ LSp (Finsupp.single P ((n1 + r * (r + 2 * g) : ℕ) : ℤ)) := by
    apply Submodule.sum_mem
    intro i _
    have h1 := RiemannRochSpaceDimensionCount.mem_riemannRochSpace_iff_inL₉.1 (hhR i)
    have h2 := RiemannRochSpaceDimensionCount.inL_pow (RiemannRochSpaceDimensionCount.mem_riemannRochSpace_iff_inL₉.1 (RiemannRochSpaceDimensionCount.mono
      (show ((eo i : ℕ) : ℤ) ≤ ((r + 2 * g : ℕ) : ℤ) by exact_mod_cast hle i) (hsim i))) r
    have h3 := RiemannRochSpaceMul.inL_mul h1 h2
    rw [Finsupp.smul_single, ← Finsupp.single_add] at h3
    apply RiemannRochSpaceDimensionCount.mem_riemannRochSpace_iff_inL₉.2
    have e' : (Finsupp.single P ((n1 + r * (r + 2 * g) : ℕ) : ℤ) : HDiv k L) =
        Finsupp.single P ((n1 : ℤ) + r • ((r + 2 * g : ℕ) : ℤ)) := by
      congr 1 <;> (rw [nsmul_eq_mul]; push_cast; try ring)
    rw [e']; exact h3
  have hexh : ∀ i, h i ≠ 0 → ∃ j : ℕ, j ≤ n1 ∧ h i ∈ LSp (Finsupp.single P (j : ℤ)) ∧
      h i ∉ LSp (Finsupp.single P ((j : ℤ) - 1)) := fun i hi =>
    RiemannRochSpaceDimensionCount.exists_exact h0 hunif n1 (hhR i) hi
  choose! eh heh using hexh
  have hw0 := Voc_unif_ne_zero P ht
  have hw1 := ht.1
  have hval : ∀ i, h i ≠ 0 → P.1.valuation (h i * σi (sv i) ^ r) =
      P.1.valuation t ^ (-((eh i + r * eo i : ℕ) : ℤ)) := by
    intro i hi
    rw [map_mul, map_pow, RiemannRochSpaceDimensionCount.exact_val ht _ (heh i hi).2.1 (heh i hi).2.2,
      RiemannRochSpaceDimensionCount.exact_val ht _ (hsim i) (hsin i)]
    exact ValuationDominantTerm.zpow_comb hw0 _ _ _
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => h i ≠ 0))
    (fun i => eh i + r * eo i) ⟨i1, by simp [hi1]⟩
  have hi0' : h i0 ≠ 0 := (Finset.mem_filter.1 hi0).2
  have hsv0 : σi (sv i0) ≠ 0 := by
    intro h0'; apply hsin i0; rw [h0']; exact Submodule.zero_mem _
  have hG0 : ∑ i, h i * σi (sv i) ^ r ≠ 0 := by
    apply ValuationDominantTerm.sum_ne_zero P.1.valuation Finset.univ _ (Finset.mem_univ i0)
      (mul_ne_zero hi0' (pow_ne_zero _ hsv0))
    intro i _ hne
    rw [hval i0 hi0']
    by_cases hi : h i = 0
    · rw [hi, zero_mul, map_zero]; exact zero_lt_iff.2 (zpow_ne_zero _ hw0)
    · rw [hval i hi]
      apply ValuationDominantTerm.zpow_neg_lt hw0 hw1
      have hle' : eh i + r * eo i ≤ eh i0 + r * eo i0 := hmax i (by simp [hi])
      rcases lt_or_eq_of_le hle' with hlt | heq
      · exact hlt
      · exfalso; apply hne
        apply hinj
        have hr0 : 0 < r := by omega
        have a1 := (heh i hi).1
        have a2 := (heh i0 hi0').1
        have d1 : (eh i + r * eo i) / r = eo i := by
          rw [Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt (by omega), zero_add]
        have d2 : (eh i0 + r * eo i0) / r = eo i0 := by
          rw [Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt (by omega), zero_add]
        rw [← d1, ← d2, heq]
  have hz : ∀ x ∈ S, x.1.valuation (∑ i, h i * σi (sv i) ^ r) < 1 := by
    intro x hx
    have hxP : x ≠ P := fun h' => hPS (h' ▸ hx)
    have ha : ∀ i, HValAt x (h i) (ev x (h i)) := fun i =>
      ev_spec (hdeg x) (reg hunif hxP (hhR i))
    have hc : ∀ i, HValAt x (σi (sv i)) (ev x (σi (sv i))) := fun i =>
      ev_spec (hdeg x) (reg hunif hxP (hsim i))
    have hc' : ∀ i, HValAt x (sv i) (ev x (σi (sv i)) ^ (p ^ d)) := by
      intro i
      have := ValuationDominantTerm.val_push s (hS x hx) fr.const (hc i)
      simpa [hσi] using this
    have hS1 := ValuationDominantTerm.val_sum Finset.univ (fun i => h i ^ r * sv i)
      (fun i => ev x (h i) ^ r * ev x (σi (sv i)) ^ (p ^ d))
      (fun i _ => val_mul (ValuationDominantTerm.val_pow (ha i) r) (hc' i))
    rw [hsum] at hS1
    have hzero : ∑ i, ev x (h i) ^ r * ev x (σi (sv i)) ^ (p ^ d) = 0 :=
      val_unique hS1 (by simpa using val_const x (0 : k))
    have hG := ValuationDominantTerm.val_sum Finset.univ (fun i => h i * σi (sv i) ^ r)
      (fun i => ev x (h i) * ev x (σi (sv i)) ^ r)
      (fun i _ => val_mul (ha i) (ValuationDominantTerm.val_pow (hc i) r))
    have hfr : (∑ i, ev x (h i) * ev x (σi (sv i)) ^ r) ^ r =
        ∑ i, ev x (h i) ^ r * ev x (σi (sv i)) ^ (p ^ d) := by
      rw [hQ, hre, sum_pow_char_pow]
      congr 1; funext i
      rw [mul_pow, ← pow_mul, sq]
    rw [hzero] at hfr
    have h00 : ∑ i, ev x (h i) * ev x (σi (sv i)) ^ r = 0 :=
      (pow_eq_zero_iff (by omega)).1 hfr
    rw [h00] at hG
    unfold HValAt at hG
    simpa using hG
  exact RiemannRochSpaceDimensionCount.zeros_le hg h0 hdeg hunif P _ hGmem hG0 S hPS hz

end FixedPlaceUpperBoundProof

open PadicSections.B in
theorem fixed_place_upper_bound : FixedPlaceUpperBound := by
  intro p k L _ _ _ g d s fr r e hre hQ hr
  classical
  have key : ∀ S : Finset (HPlace k L), (↑S : Set (HPlace k L)) ⊆ WeilBoundSetting.PlacesFixedByIterate s 1 →
      S.card ≤ r ^ 2 + (2 * g + 1) * r := by
    intro S hS
    rcases S.eq_empty_or_nonempty with h | ⟨P, hP⟩
    · simp [h]
    · have hfix : ∀ x ∈ S, HPlace.push s x = x := fun x hx => by
        have := hS hx; simpa [WeilBoundSetting.PlacesFixedByIterate] using this
      have h1 := FixedPlaceUpperBoundProof.core fr hre hQ hr (hfix P hP) (S.erase P)
        (fun x hx => hfix x (Finset.mem_of_mem_erase hx)) (Finset.notMem_erase P S)
      have hc := Finset.card_erase_add_one hP
      obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel] at h1
      nlinarith
  have hfin : (WeilBoundSetting.PlacesFixedByIterate s 1).Finite := by
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (r ^ 2 + (2 * g + 1) * r + 1)
    have := key S hS
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact key _ (by simp)

end G
end PadicSections

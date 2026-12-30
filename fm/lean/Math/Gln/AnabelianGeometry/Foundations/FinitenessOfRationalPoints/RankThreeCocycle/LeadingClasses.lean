import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.LeadingClassDigitStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketWeights

namespace PadicSections
namespace B

theorem length_mul_le_wordWeight {E : Type} (wt : E → ℕ) (w : ℕ) (hw : ∀ e, w ≤ wt e) (l : List E) :
    l.length * w ≤ wordWeight wt l := by
  induction l with
  | nil => simp [wordWeight]
  | cons e l ih =>
    rw [wordWeight_cons, List.length_cons, Nat.succ_mul]
    have := hw e
    omega

theorem wordLengthLemma_holds : WordLengthWeightBound := by
  intro p w₁ Λ n d hn y
  rw [memFil]
  intro l
  unfold prj
  rw [Finsupp.filter_apply]
  split_ifs with h
  · have := length_mul_le_wordWeight Λ.wt w₁ Λ.wt_ge l
    rw [h] at this
    rw [show n - wordWeight Λ.wt l = 0 by omega, pow_zero]; exact one_dvd _
  · exact dvd_zero _

theorem rankThreeMinorLemma_holds : WedgeMinorAnnihilates := by
  intro q E t a b ha hb e e' e₀
  have h := ((hb e e').mul_left (a e₀)).add
    (((ha e₀ e).mul_left (b e')).sub ((ha e₀ e').mul_left (b e)))
  have e : (a e * b e' - a e' * b e) * t e₀ = a e₀ * (t e * b e' - t e' * b e) +
      (b e' * (t e₀ * a e - t e * a e₀) - b e * (t e₀ * a e' - t e' * a e₀)) := by ring
  rw [e]; exact h

theorem zsmul_mem_fil_add_of_pow_dvd {E : Type} (p : ℕ) [Fact p.Prime] (wt : E → ℕ) (m r : ℕ) (c : ℤ)
    (hc : (p : ℤ) ^ r ∣ c) (T : WordCombination₃ E) (hT : T ∈ Fil p wt m) : c • T ∈ Fil p wt (m + r) := by
  obtain ⟨w, rfl⟩ := hc
  rw [mul_smul]
  exact (weightOfMultiple_holds p wt m r _).2 (zsmul_mem_fil p wt m w T hT)

theorem adWord_sub_add_eq_sum {E : Type} (x : Fin 3 → E) (U U' U'' : Fin 3 → ℤ) (y : WordCombination₃ E) :
    wordBracket₂ x U y - (wordBracket₂ x U' y + wordBracket₂ x U'' y) =
      ∑ k, (U k - U' k - U'' k) • (y.mapDomain (fun l => x k :: l) -
        y.mapDomain (fun l => l ++ [x k])) := by
  unfold wordBracket₂
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [sub_smul, sub_smul]
  abel

theorem derivationAdditiveModRaising_holds : DerivationAdditiveModRaising := by
  intro p _ w₁ r v j Λ F _ Φ δ G _ α s hv g h n y hy
  have hX : (s.a (g * h) 0 - s.a g 0 - s.a h 0) • δ.der 0 y +
      (s.a (g * h) 1 - s.a g 1 - s.a h 1) • δ.der 1 y ∈ Fil p Λ.wt (n + r) := by
    refine δ.der_cong (fun k => s.a (g * h) k - s.a g k - s.a h k) (fun e e' => ?_) n y hy
    have := s.a_mul g h e e'
    rwa [Fin.sum_univ_two] at this
  have hX' := (weightOfMultiple_holds p Λ.wt (n + r) v _).2 hX
  have hY : wordBracket₂ Λ.x (s.u (g * h)) y - (wordBracket₂ Λ.x (s.u g) y + wordBracket₂ Λ.x (s.u h) y) ∈
      Fil p Λ.wt (n + w₁ + r) := by
    rw [adWord_sub_add_eq_sum]
    refine AddSubgroup.sum_mem _ (fun k _ => ?_)
    refine zsmul_mem_fil_add_of_pow_dvd p Λ.wt _ r _ ?_ _ (AddSubgroup.sub_mem _ ?_ ?_)
    · exact s.u_mul g h k
    · exact mapDomain_mem_fil_add p Λ.wt _ List.cons_injective w₁ n
        (fun l => by rw [wordWeight_cons, Λ.x_wt]) y hy
    · exact mapDomain_mem_fil_add p Λ.wt _ (List.append_left_injective [Λ.x k]) w₁ n
        (fun l => by rw [wordWeight_append_singleton, Λ.x_wt]) y hy
  have hY' := (weightOfMultiple_holds p Λ.wt (n + w₁ + r) j _).2 hY
  have e1 : n + r + v = n + v + r := by omega
  have e2 : n + w₁ + r + j = n + v + r := by omega
  rw [e1] at hX'
  rw [e2] at hY'
  have := AddSubgroup.add_mem _ hX' hY'
  convert this using 1
  unfold WordDerivationPair.D
  module


theorem lead_apply_eq_ite {E : Type} (p : ℕ) (wt : E → ℕ) (n : ℕ) (f : WordCombination₃ E) (l : List E) :
    lead p wt n f l = if wordWeight wt l ≤ n then ((f l / (p : ℤ) ^ (n - wordWeight wt l) : ℤ) : ZMod p)
      else 0 := by
  unfold lead
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single l]
  · split_ifs <;> simp
  · intro b _ hb
    split_ifs <;> simp [hb]
  · intro hl
    rw [Finsupp.notMem_support_iff.1 hl]
    split_ifs <;> simp

theorem lead_eq_zero_iff_mem_fil_succ {E : Type} (p : ℕ) [Fact p.Prime] (wt : E → ℕ) (n : ℕ) (f : WordCombination₃ E)
    (hf : f ∈ Fil p wt n) : lead p wt n f = 0 ↔ f ∈ Fil p wt (n + 1) := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [memFil] at hf ⊢
  constructor
  · intro h l
    have h1 := congrArg (fun g => g l) h
    simp only [lead_apply_eq_ite, Finsupp.coe_zero, Pi.zero_apply] at h1
    by_cases hw : wordWeight wt l ≤ n
    · rw [if_pos hw, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      obtain ⟨q, hq⟩ := hf l
      rw [hq, Int.mul_ediv_cancel_left _ (pow_ne_zero _ hp)] at h1
      rw [hq, show n + 1 - wordWeight wt l = (n - wordWeight wt l) + 1 by omega, pow_succ]
      exact mul_dvd_mul_left _ h1
    · rw [show n + 1 - wordWeight wt l = 0 by omega, pow_zero]; exact one_dvd _
  · intro h
    ext l
    simp only [lead_apply_eq_ite, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs with hw
    · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      obtain ⟨q, hq⟩ := hf l
      have h2 := h l
      rw [hq, show n + 1 - wordWeight wt l = (n - wordWeight wt l) + 1 by omega, pow_succ] at h2
      rw [hq, Int.mul_ediv_cancel_left _ (pow_ne_zero _ hp)]
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp)).1 h2
    · rfl

theorem lead_add_of_mem_fil {E : Type} (p : ℕ) (wt : E → ℕ) (n : ℕ) (f f' : WordCombination₃ E)
    (_hf : f ∈ Fil p wt n) (hf' : f' ∈ Fil p wt n) :
    lead p wt n (f + f') = lead p wt n f + lead p wt n f' := by
  rw [memFil] at hf'
  ext l
  simp only [lead_apply_eq_ite, Finsupp.coe_add, Pi.add_apply]
  split_ifs
  · rw [Int.add_ediv_of_dvd_right (hf' l)]; push_cast; rfl
  · simp

theorem lead_sub_of_mem_fil {E : Type} (p : ℕ) (wt : E → ℕ) (n : ℕ) (f f' : WordCombination₃ E)
    (hf : f ∈ Fil p wt n) (hf' : f' ∈ Fil p wt n) :
    lead p wt n (f - f') = lead p wt n f - lead p wt n f' := by
  have h := lead_add_of_mem_fil p wt n (f - f') f' (AddSubgroup.sub_mem _ hf hf') hf'
  rw [sub_add_cancel] at h
  rw [h]; abel

theorem lead_zsmul_of_mem_fil {E : Type} (p : ℕ) (wt : E → ℕ) (n : ℕ) (c : ℤ) (f : WordCombination₃ E)
    (hf : f ∈ Fil p wt n) : lead p wt n (c • f) = (c : ZMod p) • lead p wt n f := by
  rw [memFil] at hf
  ext l
  simp only [lead_apply_eq_ite, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Int.mul_ediv_assoc _ (hf l)]; push_cast; rfl
  · simp

theorem lead_mapDomain {E : Type} (p : ℕ) (wt : E → ℕ) (g : List E → List E)
    (hg : Function.Injective g) (w n : ℕ) (hw : ∀ l, wordWeight wt (g l) = wordWeight wt l + w)
    (f : WordCombination₃ E) : lead p wt (n + w) (f.mapDomain g) = (lead p wt n f).mapDomain g := by
  ext l'
  by_cases h : l' ∈ Set.range g
  · obtain ⟨l, rfl⟩ := h
    rw [Finsupp.mapDomain_apply_of_injective hg, lead_apply_eq_ite, lead_apply_eq_ite, Finsupp.mapDomain_apply_of_injective hg,
      hw, show n + w - (wordWeight wt l + w) = n - wordWeight wt l by omega]
    by_cases hl : wordWeight wt l ≤ n
    · rw [if_pos (by omega), if_pos hl]
    · rw [if_neg (by omega), if_neg hl]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ h, lead_apply_eq_ite,
      Finsupp.mapDomain_of_notMem_range _ _ h]
    simp


theorem lead_adWord (p : ℕ) [Fact p.Prime] (w₁ : ℕ) (Λ : WeightedWordData p w₁) (n : ℕ) (u : Fin 3 → ℤ)
    (f : WordCombination₃ Λ.E) (hf : f ∈ Fil p Λ.wt n) : lead p Λ.wt (n + w₁) (wordBracket₂ Λ.x u f) =
      wordBracket₂ Λ.x (fun k => (u k : ZMod p)) (lead p Λ.wt n f) := by
  have hM : ∀ k, f.mapDomain (fun l => Λ.x k :: l) ∈ Fil p Λ.wt (n + w₁) := fun k =>
    mapDomain_mem_fil_add p Λ.wt _ List.cons_injective w₁ n (fun l => by rw [wordWeight_cons, Λ.x_wt]) f hf
  have hN : ∀ k, f.mapDomain (fun l => l ++ [Λ.x k]) ∈ Fil p Λ.wt (n + w₁) := fun k =>
    mapDomain_mem_fil_add p Λ.wt _ (List.append_left_injective [Λ.x k]) w₁ n
      (fun l => by rw [wordWeight_append_singleton, Λ.x_wt]) f hf
  have hT : ∀ k, f.mapDomain (fun l => Λ.x k :: l) - f.mapDomain (fun l => l ++ [Λ.x k]) ∈
      Fil p Λ.wt (n + w₁) := fun k => AddSubgroup.sub_mem _ (hM k) (hN k)
  have hU : ∀ k, u k • (f.mapDomain (fun l => Λ.x k :: l) -
      f.mapDomain (fun l => l ++ [Λ.x k])) ∈ Fil p Λ.wt (n + w₁) := fun k =>
    zsmul_mem_fil p Λ.wt _ (u k) _ (hT k)
  have lM : ∀ k, lead p Λ.wt (n + w₁) (f.mapDomain (fun l => Λ.x k :: l)) =
      (lead p Λ.wt n f).mapDomain (fun l => Λ.x k :: l) := fun k =>
    lead_mapDomain p Λ.wt _ List.cons_injective w₁ n (fun l => by rw [wordWeight_cons, Λ.x_wt]) f
  have lN : ∀ k, lead p Λ.wt (n + w₁) (f.mapDomain (fun l => l ++ [Λ.x k])) =
      (lead p Λ.wt n f).mapDomain (fun l => l ++ [Λ.x k]) := fun k =>
    lead_mapDomain p Λ.wt _ (List.append_left_injective [Λ.x k]) w₁ n
      (fun l => by rw [wordWeight_append_singleton, Λ.x_wt]) f
  unfold wordBracket₂
  rw [Fin.sum_univ_three, Fin.sum_univ_three,
    lead_add_of_mem_fil _ _ _ _ _ (AddSubgroup.add_mem _ (hU 0) (hU 1)) (hU 2),
    lead_add_of_mem_fil _ _ _ _ _ (hU 0) (hU 1),
    lead_zsmul_of_mem_fil _ _ _ _ _ (hT 0), lead_zsmul_of_mem_fil _ _ _ _ _ (hT 1),
    lead_zsmul_of_mem_fil _ _ _ _ _ (hT 2),
    lead_sub_of_mem_fil _ _ _ _ _ (hM 0) (hN 0), lead_sub_of_mem_fil _ _ _ _ _ (hM 1) (hN 1),
    lead_sub_of_mem_fil _ _ _ _ _ (hM 2) (hN 2), lM, lM, lM, lN, lN, lN]

theorem lead_prime_pow_smul (p : ℕ) [Fact p.Prime] {E : Type} (wt : E → ℕ) (n k : ℕ) (f : WordCombination₃ E)
    (hf : f ∈ Fil p wt n) : lead p wt (n + k) ((p : ℤ) ^ k • f) = lead p wt n f := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [memFil] at hf
  ext l
  simp only [lead_apply_eq_ite, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hw : wordWeight wt l ≤ n
  · rw [if_pos (by omega), if_pos hw]
    obtain ⟨q, hq⟩ := hf l
    rw [hq, show n + k - wordWeight wt l = k + (n - wordWeight wt l) by omega, pow_add, ← mul_assoc,
      Int.mul_ediv_cancel_left _ (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hp)),
      Int.mul_ediv_cancel_left _ (pow_ne_zero _ hp)]
  · by_cases hw2 : wordWeight wt l ≤ n + k
    · rw [if_pos hw2, if_neg hw]
      have e : (p : ℤ) ^ k * f l =
          (p : ℤ) ^ (n + k - wordWeight wt l) * ((p : ℤ) ^ (wordWeight wt l - n) * f l) := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega
      rw [e, Int.mul_ediv_cancel_left _ (pow_ne_zero _ hp), ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    · rw [if_neg hw2, if_neg hw]


theorem mem_P_of_pow_smul_mem {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (k : ℕ) :
    ∀ g : WordCombination₃ Λ.E, (p : ℤ) ^ k • g ∈ Λ.P → g ∈ Λ.P := by
  induction k with
  | zero => intro g h; simpa using h
  | succ k ih =>
    intro g h
    rw [pow_succ, mul_smul] at h
    exact Λ.P_sat g (ih _ h)

noncomputable def leadingClassLift {E : Type} (p : ℕ) (wt : E → ℕ) (n : ℕ) (f : WordCombination₃ E) : WordCombination₃ E :=
  ∑ m ∈ Finset.range (n + 1),
    (wordWeightPart₂ wt m f).mapRange (fun c => c / (p : ℤ) ^ (n - m)) (by simp)

theorem leadingClassLift_apply {E : Type} (p : ℕ) (wt : E → ℕ) (n : ℕ) (f : WordCombination₃ E) (l : List E) :
    leadingClassLift p wt n f l = if wordWeight wt l ≤ n then f l / (p : ℤ) ^ (n - wordWeight wt l) else 0 := by
  unfold leadingClassLift
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.mapRange_apply, wordWeightPart₂, Finsupp.filter_apply]
  split_ifs with hw
  · rw [Finset.sum_eq_single (wordWeight wt l)]
    · rw [if_pos rfl]
    · intro m _ hm; rw [if_neg (Ne.symm hm)]; simp
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · refine Finset.sum_eq_zero (fun m hm => ?_)
    have := Finset.mem_range.1 hm
    rw [if_neg (by omega)]; simp

theorem leadingClassLift_mem {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (n : ℕ) (f : WordCombination₃ Λ.E) (hP : f ∈ Λ.P)
    (hf : f ∈ Fil p Λ.wt n) : leadingClassLift p Λ.wt n f ∈ Λ.P := by
  rw [memFil] at hf
  unfold leadingClassLift
  refine AddSubgroup.sum_mem _ (fun m _ => mem_P_of_pow_smul_mem Λ (n - m) _ ?_)
  have e : (p : ℤ) ^ (n - m) • (wordWeightPart₂ Λ.wt m f).mapRange (fun c => c / (p : ℤ) ^ (n - m))
      (by simp) = wordWeightPart₂ Λ.wt m f := by
    ext l
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, wordWeightPart₂,
      Finsupp.filter_apply]
    split_ifs with h
    · subst h; exact Int.mul_ediv_cancel' (hf l)
    · simp
  rw [e]; exact Λ.P_wt f hP m

theorem exists_homog_lead_eq_red (p : ℕ) [Fact p.Prime] (w₁ : ℕ) (Λ : WeightedWordData p w₁) (n d : ℕ) (f : WordCombination₃ Λ.E)
    (hP : f ∈ Λ.P) (hd : Homog d f) (hf : f ∈ Fil p Λ.wt n) :
    ∃ f' ∈ Λ.P, Homog d f' ∧ lead p Λ.wt n f = red p f' := by
  refine ⟨leadingClassLift p Λ.wt n f, leadingClassLift_mem Λ n f hP hf, ?_, ?_⟩
  · intro l hl
    apply hd l
    rw [Finsupp.mem_support_iff] at hl ⊢
    intro h0
    apply hl
    rw [leadingClassLift_apply, h0]; simp
  · ext l
    rw [lead_apply_eq_ite]
    unfold red
    rw [Finsupp.mapRange_apply, leadingClassLift_apply]
    split_ifs <;> simp

theorem leadingClassLemma_holds : LeadingClassProperties := by
  intro p _ w₁ Λ n
  exact ⟨fun f hf => lead_eq_zero_iff_mem_fil_succ p Λ.wt n f hf,
    fun f hf f' hf' => lead_add_of_mem_fil p Λ.wt n f f' hf hf',
    fun u f hf => lead_adWord p w₁ Λ n u f hf,
    fun k f hf => lead_prime_pow_smul p Λ.wt n k f hf,
    fun d f hP hd hf => exists_homog_lead_eq_red p w₁ Λ n d f hP hd hf⟩

end B
end PadicSections

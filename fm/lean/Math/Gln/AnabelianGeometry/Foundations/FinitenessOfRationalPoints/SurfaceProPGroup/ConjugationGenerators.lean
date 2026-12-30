import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.ConjugationGeneratorsStatement

open Matrix

namespace PadicSections
namespace B
namespace ConjugationGenerators

open Classical

theorem pow_dvd_of_intCast_eq_padicInt_pow_mul {p : ℕ} [Fact p.Prime] (k : ℤ) (n : ℕ) (z : ℤ_[p])
    (h : (k : ℤ_[p]) = (p : ℤ_[p]) ^ n * z) : (p : ℤ) ^ n ∣ k := by
  have h1 : ‖(k : ℤ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
    rw [h, norm_mul, PadicInt.norm_p_pow]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one z)
  exact_mod_cast (PadicInt.norm_int_le_pow_iff_dvd (p := p)).1 h1

theorem wtw_eq_length_mul {E : Type} (wt : E → ℕ) (w : ℕ) (hwt : ∀ a, wt a = w) (l : List E) :
    wordWeight wt l = l.length * w := by
  induction l with
  | nil => simp [wordWeight]
  | cons a l ih =>
    simp only [wordWeight, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hwt, List.length_cons]; ring

theorem vec_apply {E : Type} (x : Fin 3 → E) (u : Fin 3 → ℤ) (b : E) :
    vec x u [b] = ∑ k, if x k = b then u k else 0 := by
  simp only [vec, Finsupp.finsetSum_apply, Finsupp.single_apply, List.cons.injEq, and_true]

theorem vec_apply_ne {E : Type} (x : Fin 3 → E) (u : Fin 3 → ℤ) (l : List E)
    (hl : l.length ≠ 1) : vec x u l = 0 := by
  simp only [vec, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.single_apply, if_neg]; rintro rfl; exact hl rfl

theorem single_mem_fil {E : Type} (p : ℕ) (wt : E → ℕ) (a : E) :
    Finsupp.single [a] (1 : ℤ) ∈ Fil p wt (wt a) := by
  intro l
  by_cases h : [a] = l
  · subst h; simp [wordWeight]
  · simp [Finsupp.single_apply, h]

theorem main : ConjugationGeneratorCondition := by
  intro p _ w r j Λ F _ _ Φ ι κ ab gen mulN der hr1 hjr hw hwt hcl hab hcomm hgen hcoef hmulF
    hmulx hcsg hsmul φ t u₀ ht hφ
  have memw : ∀ f : F, f ∈ Φ.S w := DeviationSymbols.mem_w Φ
  have hL : ((⊤ : Subgroup F).lowerCentralSeries 2) ≤ Φ.S (w + w + w) := by
    change ⁅⁅(⊤ : Subgroup F), ⊤⁆, ⊤⁆ ≤ _
    have h1 : ⁅(⊤ : Subgroup F), ⊤⁆ ≤ Φ.S (w + w) := by
      rw [← Φ.top]; exact hcomm w w le_rfl le_rfl
    calc ⁅⁅(⊤ : Subgroup F), ⊤⁆, ⊤⁆ ≤ ⁅Φ.S (w + w), Φ.S w⁆ :=
          Subgroup.commutator_mono h1 (by rw [Φ.top])
      _ ≤ Φ.S (w + w + w) := hcomm _ _ (by omega) le_rfl
  have hC3 : ∀ f, (t * f * t⁻¹)⁻¹ * φ f ∈ Φ.S (w + w + w) := fun f =>
    (closure_minimal (fun y hy => hL hy) (hcl (w + w + w))) (hφ f)
  have hκ : ∀ b, κ (ab t) b = (((p : ℤ) ^ j * vec Λ.x u₀ [b] : ℤ) : ℤ_[p]) := by
    intro b
    rw [ht, vec_apply]
    simp [Finset.mul_sum, Pi.single_apply, eq_comm]
  have hcoefZ : ∀ m, w ≤ m → t ∈ Φ.S m → ∀ b,
      (p : ℤ) ^ (m - w + r) ∣ Φ.sg m t [b] - (p : ℤ) ^ j * vec Λ.x u₀ [b] := by
    intro m hm htm b
    obtain ⟨z, hz⟩ := hcoef m hm t htm b
    refine pow_dvd_of_intCast_eq_padicInt_pow_mul _ _ z ?_
    rw [hκ b] at hz
    push_cast at hz ⊢
    exact hz
  have hwl := wtw_eq_length_mul Λ.wt w hwt
  have hts : ∀ s, s ≤ j → t ∈ Φ.S (w + s) := by
    intro s
    induction s with
    | zero => intro _; simpa using memw t
    | succ s ih =>
      intro hs
      have h0 := ih (by omega)
      refine (Φ.auxiliary_compat (w + s) (w + s + 1) (by omega) (by omega) (by omega) t h0).1 ?_
      intro l
      rcases l with _ | ⟨b, _ | ⟨b', l⟩⟩
      · rw [Λ.P_nil _ (Φ.symbol_mem_P _ (by omega) t h0)]; exact dvd_zero _
      · have h1 := hcoefZ (w + s) (by omega) h0 b
        rw [hwl, show w + s + 1 - [b].length * w = s + 1 by simp only [List.length_singleton, one_mul]; omega]
        have h2 : (p : ℤ) ^ (s + 1) ∣ (p : ℤ) ^ (w + s - w + r) :=
          pow_dvd_pow _ (by omega)
        have h3 : (p : ℤ) ^ (s + 1) ∣ (p : ℤ) ^ j * vec Λ.x u₀ [b] :=
          Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
        have := dvd_add (h2.trans h1) h3
        simpa using this
      · rw [hwl, show w + s + 1 - (b :: b' :: l).length * w = 0 by
          simp only [List.length_cons]
          have : 2 * w ≤ (l.length + 1 + 1) * w := Nat.mul_le_mul_right w (by omega)
          omega]
        simp
  have htj := hts j le_rfl
  intro a
  have hymem : Φ.sg (w + j) t ∈ Fil p Λ.wt (w + j) := Φ.auxElement_mem (w + j) (by omega) t htj
  have hamem : Finsupp.single [a] (1 : ℤ) ∈ Fil p Λ.wt w := by
    have := single_mem_fil p Λ.wt a; rwa [hwt] at this
  have hCmem : (gen a)⁻¹ * t * (gen a)⁻¹⁻¹ * t⁻¹ ∈ Φ.S (w + (w + j)) := by
    have h := Subgroup.commutator_mem_commutator (memw (gen a)⁻¹) htj
    rw [commutatorElement_def] at h
    exact hcomm w (w + j) le_rfl (by omega) h
  have hc3 : (t * gen a * t⁻¹)⁻¹ * φ (gen a) ∈ Φ.S (w + (w + j)) :=
    Φ.anti (by omega) (hC3 (gen a))
  have heq : (gen a)⁻¹ * φ (gen a) =
      ((gen a)⁻¹ * t * (gen a)⁻¹⁻¹ * t⁻¹) * ((t * gen a * t⁻¹)⁻¹ * φ (gen a)) := by group
  rw [heq]
  refine ⟨mul_mem hCmem hc3, ?_⟩
  have hD : DeviationSymbols.LeadingPartOperator der (w + j) j 0 u₀ (Finsupp.single [a] 1) =
      (p : ℤ) ^ j • wordBracket₂ Λ.x u₀ (Finsupp.single [a] 1) := by
    simp [DeviationSymbols.LeadingPartOperator, DeviationSymbols.der_zero der hsmul]
  rw [hD]
  have m1 := Φ.symbolMul (w + (w + j)) (by omega) _ hCmem _ hc3
  have m2 := DeviationSymbols.sg_mem_Fil_of_mem_deeper_level Φ (show w ≤ w + (w + j) by omega)
    (show w + (w + j) + r ≤ w + w + w by omega) (hC3 (gen a))
  have m3 := hcsg w (w + j) le_rfl (by omega) (gen a)⁻¹ (memw _) t htj
  have he1 : Φ.sg w (gen a)⁻¹ + Finsupp.single [a] 1 ∈ Fil p Λ.wt (w + r) := by
    have := DeviationSymbols.symbol_inv_add_mem_fil Φ le_rfl (memw (gen a)); rwa [hgen a] at this
  have hnil : Φ.sg (w + j) t [] = 0 := Λ.P_nil _ (Φ.symbol_mem_P _ (by omega) t htj)
  set y := Φ.sg (w + j) t with hy
  set E1 := prj 1 y - (p : ℤ) ^ j • vec Λ.x u₀ with hE1d
  set Y := y - prj 1 y with hYd
  have hE1 : E1 ∈ Fil p Λ.wt (w + j + r) := by
    intro l
    simp only [hE1d, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, prj, Finsupp.filter_apply]
    by_cases hl : l.length = 1
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hl
      rw [if_pos List.length_singleton, hwl, show w + j + r - [b].length * w = w + j - w + r by
        simp only [List.length_singleton, one_mul]; omega]
      exact hcoefZ (w + j) (by omega) htj b
    · rw [if_neg hl, vec_apply_ne _ _ _ hl]; simp
  have hY : Y ∈ Fil p Λ.wt (w + w) := by
    intro l
    simp only [hYd, Finsupp.sub_apply, prj, Finsupp.filter_apply]
    rcases l with _ | ⟨b, _ | ⟨b', l⟩⟩
    · simp [hnil]
    · simp
    · rw [hwl, show w + w - (b :: b' :: l).length * w = 0 by
        simp only [List.length_cons]
        have : 2 * w ≤ (l.length + 1 + 1) * w := Nat.mul_le_mul_right w (by omega)
        omega]
      simp
  have hyd : y = (p : ℤ) ^ j • vec Λ.x u₀ + E1 + Y := by rw [hE1d, hYd]; abel
  have hv' : (p : ℤ) ^ j • vec Λ.x u₀ =
      ∑ k, ((p : ℤ) ^ j * u₀ k) • Finsupp.single [Λ.x k] (1 : ℤ) := by
    rw [vec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one]
  have hL1 : mulN ((p : ℤ) ^ j • vec Λ.x u₀) (Finsupp.single [a] 1) =
      ∑ k, ((p : ℤ) ^ j * u₀ k) • Finsupp.single [Λ.x k, a] (1 : ℤ) := by
    rw [hv', map_sum, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, AddMonoidHom.zsmul_apply, (hmulx k a).1]
  have hL2 : mulN (Finsupp.single [a] 1) ((p : ℤ) ^ j • vec Λ.x u₀) =
      ∑ k, ((p : ℤ) ^ j * u₀ k) • Finsupp.single [a, Λ.x k] (1 : ℤ) := by
    rw [hv', map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, (hmulx k a).2]
  have hR : (p : ℤ) ^ j • wordBracket₂ Λ.x u₀ (Finsupp.single [a] 1) =
      ∑ k, ((p : ℤ) ^ j * u₀ k) •
        (Finsupp.single [Λ.x k, a] (1 : ℤ) - Finsupp.single [a, Λ.x k] 1) := by
    rw [wordBracket₂, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, List.singleton_append, smul_smul]
  have hzero : mulN ((p : ℤ) ^ j • vec Λ.x u₀) (Finsupp.single [a] 1) -
      mulN (Finsupp.single [a] 1) ((p : ℤ) ^ j • vec Λ.x u₀) =
      (p : ℤ) ^ j • wordBracket₂ Λ.x u₀ (Finsupp.single [a] 1) := by
    rw [hL1, hL2, hR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_sub]
  have key : mulN (Φ.sg w (gen a)⁻¹) y - mulN y (Φ.sg w (gen a)⁻¹) -
      (p : ℤ) ^ j • wordBracket₂ Λ.x u₀ (Finsupp.single [a] 1) =
      (mulN (Φ.sg w (gen a)⁻¹ + Finsupp.single [a] 1) y -
        mulN y (Φ.sg w (gen a)⁻¹ + Finsupp.single [a] 1)) -
      mulN (Finsupp.single [a] 1) E1 - mulN (Finsupp.single [a] 1) Y +
      mulN E1 (Finsupp.single [a] 1) + mulN Y (Finsupp.single [a] 1) := by
    rw [← hzero]
    have h3 : mulN (Finsupp.single [a] 1) y = mulN (Finsupp.single [a] 1) ((p : ℤ) ^ j • vec Λ.x u₀) +
        mulN (Finsupp.single [a] 1) E1 + mulN (Finsupp.single [a] 1) Y := by
      conv_lhs => rw [hyd]
      rw [map_add, map_add]
    have h4 : mulN y (Finsupp.single [a] 1) = mulN ((p : ℤ) ^ j • vec Λ.x u₀) (Finsupp.single [a] 1) +
        mulN E1 (Finsupp.single [a] 1) + mulN Y (Finsupp.single [a] 1) := by
      conv_lhs => rw [hyd]
      rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply]
    rw [map_add, AddMonoidHom.add_apply, map_add (mulN y), h3, h4]
    abel
  have fa : ∀ {n : ℕ} {z : WordCombination₃ Λ.E}, w + (w + j) + r ≤ n → z ∈ Fil p Λ.wt n →
      z ∈ Fil p Λ.wt (w + (w + j) + r) := fun h hz => LeadingPartWeight.Fil_anti p Λ.wt h hz
  have n1 := hmulF (w + r) (w + j) _ he1 _ hymem
  have n2 := hmulF (w + j) (w + r) _ hymem _ he1
  have n3 := hmulF w (w + j + r) _ hamem _ hE1
  have n4 := hmulF w (w + w) _ hamem _ hY
  have n5 := hmulF (w + j + r) w _ hE1 _ hamem
  have n6 := hmulF (w + w) w _ hY _ hamem
  have hK : mulN (Φ.sg w (gen a)⁻¹) y - mulN y (Φ.sg w (gen a)⁻¹) -
      (p : ℤ) ^ j • wordBracket₂ Λ.x u₀ (Finsupp.single [a] 1) ∈ Fil p Λ.wt (w + (w + j) + r) := by
    rw [key]
    exact add_mem (add_mem (sub_mem (sub_mem (sub_mem (fa (by omega) n1) (fa (by omega) n2))
      (fa (by omega) n3)) (fa (by omega) n4)) (fa (by omega) n5)) (fa (by omega) n6)
  have := add_mem (add_mem (add_mem m1 m2) m3) hK
  convert this using 1
  abel

end ConjugationGenerators

theorem conjugationGeneratorCondition_holds : ConjugationGeneratorCondition := ConjugationGenerators.main

end B
end PadicSections

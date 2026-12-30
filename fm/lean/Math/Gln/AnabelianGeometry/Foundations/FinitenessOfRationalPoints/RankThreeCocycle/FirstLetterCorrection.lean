import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.LeadingClassModP

namespace PadicSections
namespace B
namespace DigitInduction

open BracketStrictness

theorem homog_prj {E : Type} (d : ℕ) (f : WordCombination₃ E) : Homog d (prj d f) := by
  intro l hl
  rw [Finsupp.mem_support_iff, prj_apply] at hl
  by_contra h
  exact hl (if_neg h)

theorem prj_one_vec {E : Type} (x : Fin 3 → E) (u : Fin 3 → ℤ) : prj 1 (vec x u) = vec x u := by
  ext l; rw [prj_apply]; split_ifs with hl
  · rfl
  · have := congrArg (fun f => f l) (prj_vec x u l.length hl)
    simpa [prj_apply] using this.symm

theorem vec_single0 {E R : Type} [Semiring R] (x : Fin 3 → E) :
    vec x (Pi.single 0 (1 : R)) = Finsupp.single [x 0] 1 := by
  simp [vec, Fin.sum_univ_three, Pi.single_apply]

section Tests
variable {p : ℕ} [Fact p.Prime] {w₁ r v j i i₁ : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F]
  {Φ : WordSymbolFiltration Λ r F} {δ : WordDerivationPair Λ r} {G : Type} [Group G] {α : G →* MulAut F}

theorem exists_ubar_eq_and_test_mul (hn : RankThreeNumericalBounds p w₁ r v j i i₁) (hδ : CConst δ i i₁) (s : PencilAction Φ δ v j G α)
    (u₀ : Fin 3 → ZMod p) (hu₀ : u₀ ≠ 0) (g₀ : G) (hg₀ : vectorModP s g₀ = 0) :
    ∃ g, vectorModP s g = u₀ ∧ s.Test g ∧ s.Test (g * g₀) := by
  have hp5 := hn.p5
  have hir : i + 1 ≤ r := by have := hn.hi; omega
  have hr1 : 1 ≤ r := by omega
  let ut : Fin 3 → ℤ := fun k => ((u₀ k).val : ℤ)
  let t : ℤ := if (s.a g₀ 0 : ZMod p) = -1 then 2 else 1
  obtain ⟨g, hgu, hga⟩ := s.onto ut ![t, 0]
  have hub : vectorModP s g = u₀ := by
    funext k
    simp only [vectorModP]
    rw [cast_eq r hr1 _ _ (hgu k)]
    simp [ut]
  have ha : (s.a g 0 : ZMod p) = t := by
    have := a0_dvd hδ hir (fun k => s.a g k - ![t, 0] k) hga
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 this
    push_cast at h2
    simpa [sub_eq_zero] using h2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    have := (cast_ne (p := p) 2).2 (fun h => by
      have := Int.le_of_dvd (by norm_num) h; omega)
    simpa using this
  have ht : (t : ZMod p) ≠ 0 ∧ (t : ZMod p) + s.a g₀ 0 ≠ 0 := by
    by_cases hx : (s.a g₀ 0 : ZMod p) = -1
    · simp only [t, if_pos hx, hx]
      refine ⟨by exact_mod_cast h2ne, ?_⟩
      push_cast; ring_nf; exact one_ne_zero
    · simp only [t, if_neg hx]
      refine ⟨by push_cast; exact one_ne_zero, fun h => hx ?_⟩
      push_cast at h
      linear_combination h
  refine ⟨g, hub, (test_of s g).2 ⟨hub ▸ hu₀, ha ▸ ht.1⟩, (test_of s _).2 ⟨?_, ?_⟩⟩
  · rw [ubar_mul_eq_add s hr1, hub, hg₀, add_zero]; exact hu₀
  · rw [a0_mul s hδ hir, ha]; exact ht.2

end Tests

section DL
variable {p : ℕ} [Fact p.Prime] {w₁ r : ℕ} {Λ : WeightedWordData p w₁}

theorem pres_high (hsm : PrimePowSmulWeightShift) (had : BracketRaisesWeight) (δ : WordDerivationPair Λ r) (v j : ℕ) (hv : v = w₁ + j)
    (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (n T : ℕ) (y : WordCombination₃ Λ.E)
    (hy : ∀ e, T ≤ e → prj e y ∈ Fil p Λ.wt (n + 1)) :
    ∀ e, T + 1 ≤ e → prj e (δ.D v j u a y) ∈ Fil p Λ.wt (n + 1 + v) := by
  intro e he
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [prj_D]
  refine AddSubgroup.add_mem _ ((hsm p Λ.wt (n + 1) v _).2 (AddSubgroup.add_mem _ ?_ ?_)) ?_
  · exact zsmul_mem_fil p Λ.wt _ _ _ (δ.der_fil 0 _ _ (hy _ (by omega)))
  · exact zsmul_mem_fil p Λ.wt _ _ _ (δ.der_fil 1 _ _ (hy _ (by omega)))
  · rw [hv, show n + 1 + (w₁ + j) = n + 1 + w₁ + j by omega]
    exact (hsm p Λ.wt (n + 1 + w₁) j _).2 (had p w₁ Λ u _ _ (hy e' (by omega)))

theorem D_lead (hl : LeadingClassProperties) (hsm : PrimePowSmulWeightShift) (had : BracketRaisesWeight) (δ : WordDerivationPair Λ r) (v j : ℕ)
    (hv : v = w₁ + j) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (n M d : ℕ) (hM : n + v = M) (hd : 2 ≤ d)
    (y : WordCombination₃ Λ.E) (hy : y ∈ Fil p Λ.wt n) (hyd : prj d y ∈ Fil p Λ.wt (n + 1)) (A : WordCombination₃ Λ.E)
    (hA : A ∈ Fil p Λ.wt M) (hAD : A - prj d (δ.D v j u a y) ∈ Fil p Λ.wt (M + 1)) :
    lead p Λ.wt M A = wordBracket₂ Λ.x (fun k => (u k : ZMod p)) (lead p Λ.wt n (prj (d - 1) y)) := by
  subst hM
  have hPD := prj_D δ v j u a (d - 1) y
  rw [show d - 1 + 1 = d by omega] at hPD
  have hX : (p : ℤ) ^ v • (a 0 • δ.der 0 (prj d y) + a 1 • δ.der 1 (prj d y)) ∈
      Fil p Λ.wt (n + v + 1) := by
    rw [show n + v + 1 = n + 1 + v by omega]
    refine (hsm p Λ.wt (n + 1) v _).2 (AddSubgroup.add_mem _ ?_ ?_)
    · exact zsmul_mem_fil p Λ.wt _ _ _ (δ.der_fil 0 _ _ hyd)
    · exact zsmul_mem_fil p Λ.wt _ _ _ (δ.der_fil 1 _ _ hyd)
  have hz := had p w₁ Λ u n _ (prj_fil (d - 1) hy)
  have hZ : (p : ℤ) ^ j • wordBracket₂ Λ.x u (prj (d - 1) y) ∈ Fil p Λ.wt (n + v) := by
    rw [hv, show n + (w₁ + j) = n + w₁ + j by omega]
    exact (hsm p Λ.wt (n + w₁) j _).2 hz
  have hAZ : A - (p : ℤ) ^ j • wordBracket₂ Λ.x u (prj (d - 1) y) ∈ Fil p Λ.wt (n + v + 1) := by
    have := AddSubgroup.add_mem _ hAD hX
    rw [hPD] at this
    convert this using 1
    abel
  rw [lead_eq hl (n + v) hA hZ hAZ]
  rw [hv, show n + (w₁ + j) = n + w₁ + j by omega, (hl p w₁ Λ (n + w₁)).2.2.2.1 j _ hz,
    (hl p w₁ Λ n).2.2.1 u _ (prj_fil (d - 1) hy)]

theorem lead_vec (hl : LeadingClassProperties) (n d : ℕ) (hn : w₁ ≤ n) (hd : 2 ≤ d) (c0 : ZMod p)
    (hc0 : 3 ≤ d → c0 = 0) :
    lead p Λ.wt n (prj (d - 1) (((c0.val : ℤ) * (p : ℤ) ^ (n - w₁)) • vec Λ.x (Pi.single 0 1))) =
      c0 • vec Λ.x (Pi.single 0 (1 : ZMod p)) := by
  by_cases h2 : d = 2
  · subst h2
    rw [show 2 - 1 = 1 by rfl, prj_smul, prj_one_vec, mul_comm, mul_smul]
    have hX : ((c0.val : ℤ) • vec Λ.x (Pi.single 0 1)) ∈ Fil p Λ.wt w₁ :=
      vec_fil _ _ _ (by simp)
    obtain ⟨t, rfl⟩ : ∃ t, n = w₁ + t := ⟨n - w₁, by omega⟩
    rw [Nat.add_sub_cancel_left, (hl p w₁ Λ w₁).2.2.2.1 t _ hX,
      vec_single0, vec_single0, Finsupp.smul_single, Finsupp.smul_single]
    unfold lead
    rw [Finsupp.sum_single_index (by simp)]
    have hw : wordWeight Λ.wt [Λ.x 0] = w₁ := by simp [wordWeight, Λ.x_wt]
    simp [hw]
  · rw [hc0 (by omega), prj_smul, prj_vec _ _ _ (by omega), smul_zero, zero_smul]
    exact lead_zero hl n

end DL

end DigitInduction
end B
end PadicSections

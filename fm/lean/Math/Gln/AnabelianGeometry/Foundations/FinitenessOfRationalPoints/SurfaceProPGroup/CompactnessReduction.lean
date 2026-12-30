import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.PencilDerivations

set_option linter.unusedSectionVars false

open Matrix

namespace PadicSections
namespace B
namespace DeviationSymbols

theorem QP_map_pow_smul {p : ℕ} [Fact p.Prime] {w r : ℕ} {Λ : WeightedWordData p w} {F : Type} [Group F]
    [TopologicalSpace F] {Φ : WordSymbolFiltration Λ r F} {v j : ℕ} (D : GeneratorWordData Λ Φ v j)
    {Γ : Type} [Group Γ] (α : Γ →* MulAut F) (hαc : ∀ γ, Continuous (α γ)) {γ : Γ}
    {u : Fin 3 → ℤ} {M : Matrix Λ.E Λ.E ℤ} (H : HasLeadingPart Φ D.gen D.der v j (α γ) u M) (n : ℕ) :
    HasLeadingPart Φ D.gen D.der v j (α (γ ^ n)) ((n : ℤ) • u) ((n : ℤ) • M) := by
  induction n with
  | zero =>
    simp only [pow_zero, map_one, Nat.cast_zero, zero_smul]
    exact QP_zero_of_deviation_mem Φ D.gen D.der D.der_smul_matrix (fun a => by simp)
  | succ n ih =>
    rw [pow_succ, map_mul, Nat.cast_succ, add_smul, one_smul, add_smul, one_smul]
    exact QP_mul_add Φ D.gen D.der D.hsgen D.der_mem_fil D.der_add_matrix D.hact D.hr D.hv (hαc _) ih H

theorem int_toNat_emod (q z : ℤ) (hq : q ≠ 0) : q ∣ ((z % q).toNat : ℤ) - z := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hq)]
  exact ⟨-(z / q), by linear_combination Int.emod_def z q⟩

theorem pureGroupTheoremOfRankThree_of_pencil_constants (hC : PadicPencilConstants) (hK : ConjugationGeneratorCondition) : PureGroupTheoremOfRankThree := by
  intro hcore hlim hsurf p _ hp5 g hg F _ _ x hpres Γ _ α hαc ab habc hab habx ρ hρ e he j h A
    hh1 hhpow hinj hwedge hKK
  obtain ⟨e', he'mod, he'span, ⟨i, hi⟩, ⟨s, hs⟩⟩ := hC p (Fin g × Bool) e A he hinj hwedge
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, i₁ = i + 1 + s := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 3 * i + i₁ + 2 + j := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r + j + 1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = w + j := ⟨_, rfl⟩
  have he' : LinearIndependent (ZMod p) (fun k i => PadicInt.toZMod (e' k i)) := by
    have : (fun k i => PadicInt.toZMod (e' k i)) = (fun k i => PadicInt.toZMod (e k i)) := by
      funext k i; exact he'mod k i
    rw [this]; exact he
  obtain ⟨Λ, Φ, κ, gen, mulN, der, hwt, hS, hbot, hcommS, hκe, hκgen, hsgen, hsym, hmulFil,
    hmulS, hcomm, der_single, der_mem_fil, der_homog, der_add_matrix, der_smul_matrix, hraise, hact, hpow⟩ :=
    hsurf p hp5 g hg F x hpres ab habc hab habx e' he' w r (by omega)
  choose A0i hA0i using fun (b a : Λ.E) =>
    exists_int_pow_dvd_padicInt_sub (p := p) (κ (A 0 *ᵥ κ.symm (Pi.single a 1)) b) r
  choose A1i hA1i using fun (b a : Λ.E) =>
    exists_int_pow_dvd_padicInt_sub (p := p) (κ (A 1 *ᵥ κ.symm (Pi.single a 1)) b) r
  have hAct : ActCl Φ gen der := fun φ hφ v' j' u M h1 h2 H m hm f hf =>
    hact φ hφ v' j' u M h1 h2 H m hm f hf
  let D : GeneratorWordData Λ Φ v j := ⟨gen, der, hsgen, der_single, der_mem_fil, der_homog, der_add_matrix, der_smul_matrix, hwt, hAct,
    by omega, hv⟩
  let A'0 : Matrix Λ.E Λ.E ℤ := Matrix.of A0i
  let A1' : Matrix Λ.E Λ.E ℤ := Matrix.of A1i
  let A'1 : Matrix Λ.E Λ.E ℤ := (p : ℤ) ^ (i + 1) • A1'
  have hconst : CConst (mkDer (r := r) Λ der der_single der_mem_fil der_homog der_add_matrix der_smul_matrix hwt A'0 A'1)
      i i₁ := by
    rw [hi₁]
    exact mk_const Λ der der_single der_mem_fil der_homog der_add_matrix der_smul_matrix hwt κ e' hκe A i s hi hs A'0 A1'
      hA0i hA1i (by omega) (by omega)
  have hs_a : ∀ a, ab (gen a) = κ.symm (Pi.single a 1) := fun a => by
    rw [← hκgen a, κ.symm_apply_apply]
  have hraise1 : ∀ k, ∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * α (h k) f ∈ Φ.S (m + 1) := by
    intro k
    refine hraise (α (h k)) (hαc _) 1 (fun a => ?_)
    obtain ⟨M, hM⟩ := hh1 k
    refine S_of_ab Φ κ ab hwt hsym (by omega) (by omega) _ (fun b => ?_)
    rw [hab, ab_inv ab hab, hρ, hM, hs_a, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [neg_add_cancel_left, map_smul, Pi.smul_apply, smul_eq_mul, pow_one]
    exact dvd_mul_right _ _
  have hQPh : ∀ (k : Fin 2) (n : ℕ), r ≤ n → v ≤ n → ∀ Aint : Matrix Λ.E Λ.E ℤ,
      (∀ b a, (p : ℤ_[p]) ^ r ∣ κ (A k *ᵥ κ.symm (Pi.single a 1)) b - Aint b a) →
      HasLeadingPart Φ gen der v j (α (h k ^ p ^ n)) 0 ((p : ℤ) ^ (n - v) • Aint) := by
    intro k n hn hvn Aint hA a
    obtain ⟨M, hM⟩ := hhpow k n (by omega)
    have hR : ∀ f, ab (α (h k ^ p ^ n) f) =
        (1 + (p : ℤ_[p]) ^ n • A k + (p : ℤ_[p]) ^ (2 * n) • M) *ᵥ ab f := fun f => by
      rw [hρ, hM]
    have hdeg : ∀ a, (gen a)⁻¹ * α (h k ^ p ^ n) (gen a) ∈ Φ.S (w + n) ∧
        Φ.sg (w + n) ((gen a)⁻¹ * α (h k ^ p ^ n) (gen a)) -
          prj 1 (Φ.sg (w + n) ((gen a)⁻¹ * α (h k ^ p ^ n) (gen a))) ∈
          Fil p Λ.wt (w + n + r) := fun a => by
      have := hpow (α (h k)) (hαc _) (hraise1 k) n a
      rwa [← map_pow] at this
    have key := hasLeadingPart_pow Φ κ ab gen der der_single hwt hab hκgen hsym hn (A k) M hR hdeg Aint hA a
    obtain ⟨hX, -⟩ := hdeg a
    refine ⟨Φ.anti (by omega) hX, ?_⟩
    have hX' : (gen a)⁻¹ * α (h k ^ p ^ n) (gen a) ∈ Φ.S (w + v + (n - v)) := by
      rw [show w + v + (n - v) = w + n by omega]; exact hX
    have hfar := sg_sub_sg_add_mem_Fil Φ (a := w + v) (by omega) (n - v) _ hX'
    rw [show w + v + (n - v) = w + n by omega] at hfar
    have hDx : LeadingPartOperator der v j ((p : ℤ) ^ (n - v) • Aint) 0 (Finsupp.single [a] 1) =
        (p : ℤ) ^ n • der Aint (Finsupp.single [a] 1) := by
      simp only [LeadingPartOperator, der_smul_matrix, adw_zero_vector, smul_zero, add_zero, smul_smul, ← pow_add]
      congr 2; omega
    rw [hDx]
    have := AddSubgroup.add_mem _ hfar
      (LeadingPartWeight.Fil_anti p Λ.wt (show w + v + r ≤ w + n + r by omega) key)
    convert this using 1; abel
  have hQP0 : HasLeadingPart Φ gen der v j (α (h 0 ^ p ^ v)) 0 A'0 := by
    have := hQPh 0 v (by omega) le_rfl A'0 hA0i
    rwa [Nat.sub_self, pow_zero, one_smul] at this
  have hQP1 : HasLeadingPart Φ gen der v j (α (h 1 ^ p ^ (v + i + 1))) 0 A'1 := by
    have := hQPh 1 (v + i + 1) (by omega) (by omega) A1' hA1i
    rwa [show v + i + 1 - v = i + 1 by omega] at this
  have hQPK : ∀ u₀ : Fin 3 → ℤ, ∃ γ, HasLeadingPart Φ gen der v j (α γ) u₀ 0 := by
    intro u₀
    obtain ⟨γ, t, ht, hconj⟩ := hKK (∑ k, (u₀ k : ℤ_[p]) • e' k)
      (Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (he'span k)))
    refine ⟨γ, ?_⟩
    have hκt : κ (ab t) = (p : ℤ_[p]) ^ j •
        ∑ k, (u₀ k : ℤ_[p]) • (Pi.single (Λ.x k) (1 : ℤ_[p]) : Λ.E → ℤ_[p]) := by
      rw [ht, map_smul, map_sum]
      simp only [map_smul, hκe]
    have := hK p w r j Λ F Φ (Fin g × Bool) κ ab gen mulN der (by omega) (by omega) (by omega)
      hwt (fun m => (hS m).2.2.1) hab hcommS hsgen hsym hmulFil hmulS hcomm der_smul_matrix (α γ) t u₀
      hκt hconj
    rw [hv]; exact this
  have hpr : (p : ℤ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have honto : ∀ (u₀ : Fin 3 → ℤ) (a₀ : Fin 2 → ℤ), ∃ γ : Γ, ∃ a : Fin 2 → ℤ,
      HasLeadingPart Φ D.gen D.der v j (α γ) u₀ (Mx A'0 A'1 a) ∧
      ∀ e e', (p : ℤ) ^ r ∣ ∑ k, (a k - a₀ k) * ![A'0, A'1] k e e' := by
    intro u₀ a₀
    obtain ⟨γK, hγK⟩ := hQPK u₀
    refine ⟨γK * (h 0 ^ p ^ v) ^ (a₀ 0 % (p : ℤ) ^ r).toNat *
      (h 1 ^ p ^ (v + i + 1)) ^ (a₀ 1 % (p : ℤ) ^ r).toNat,
      ![((a₀ 0 % (p : ℤ) ^ r).toNat : ℤ), ((a₀ 1 % (p : ℤ) ^ r).toNat : ℤ)], ?_, ?_⟩
    · have P0 := QP_map_pow_smul D α hαc hQP0 (a₀ 0 % (p : ℤ) ^ r).toNat
      have P1 := QP_map_pow_smul D α hαc hQP1 (a₀ 1 % (p : ℤ) ^ r).toNat
      have H1 := QP_mul_add Φ gen der hsgen der_mem_fil der_add_matrix hAct (by omega) hv (hαc γK) hγK P0
      rw [← map_mul] at H1
      have H := QP_mul_add Φ gen der hsgen der_mem_fil der_add_matrix hAct (by omega) hv (hαc _) H1 P1
      rw [← map_mul] at H
      convert H using 2
      · simp
      · simp [Mx]
    · intro e₁ e₂
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact dvd_add ((int_toNat_emod _ _ hpr).mul_right _) ((int_toNat_emod _ _ hpr).mul_right _)
  have hp := hpres.prop
  have := hp.grp
  have := hp.compact
  refine ⟨mkG D α hαc A'0 A'1, Φ.S (v + r + w), Φ.S (w + v + r), r, (hS _).1, (hS _).2.1,
    (hS _).2.2.2, (hS _).1, (hS _).2.1, fun γ hγ => mem_mkG_of_acts_trivially D α hαc A'0 A'1 hγ, ?_⟩
  intro c hc hc0 hcov
  have hcore' := hcore p hp5 w r v j i i₁ w Λ (fun e => (hwt e).le) hv (by omega) (by omega)
    (by omega) F Φ (mkDer (r := r) Λ der der_single der_mem_fil der_homog der_add_matrix der_smul_matrix hwt A'0 A'1)
    hconst (mkG D α hαc A'0 A'1) (α.comp (mkG D α hαc A'0 A'1).subtype)
    ⟨mkAct D α hαc A'0 A'1 honto⟩ c hc (fun m => hcov _ (hS m).1 (hS m).2.1) hc0
  exact hlim F Φ.S Φ.anti (fun m => (hS m).2.2.1) hbot (mkG D α hαc A'0 A'1)
    (α.comp (mkG D α hαc A'0 A'1).subtype) (fun g => hαc g) c hcore'

end DeviationSymbols
end B
end PadicSections

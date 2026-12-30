import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.PowersNearOne

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem exists_norm_prime_pow_mul_le_one₂ {h : ℕ} (a : Fin h → ℚ_[p]) :
    ∃ N : ℕ, ∀ i, ‖(p : ℚ_[p]) ^ N * a i‖ ≤ 1 := by
  have hp1 := one_lt_prime_cast_real₅ (p := p)
  choose M hM using fun i => pow_unbounded_of_one_lt ‖a i‖ hp1
  refine ⟨∑ i, M i, fun i => ?_⟩
  have hle : (p : ℝ) ^ M i ≤ (p : ℝ) ^ (∑ i, M i) :=
    pow_le_pow_right₀ hp1.le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast,
    inv_mul_le_iff₀ (pow_pos (lt_trans zero_lt_one hp1) _), mul_one]
  exact ((hM i).le.trans hle)

theorem lin_scale (ι : ℤ_[p] →+* Cp) (hι : Continuous ι) {h : ℕ}
    (F : (Fin h → ℚ_[p]) →+ Cp) (hF : Continuous F) (a : Fin h → ℚ_[p]) (N : ℕ)
    (hN : ∀ i, ‖(p : ℚ_[p]) ^ N * a i‖ ≤ 1) :
    (p : Cp) ^ N * F a = ∑ i, unitBallEmbeddingExtend ι ((p : ℚ_[p]) ^ N * a i) * F (Pi.single i 1) := by
  have e : (fun i => (p : ℚ_[p]) ^ N * a i) = (p ^ N) • a := by
    funext i
    simp [nsmul_eq_mul]
  rw [← lin_ball ι hι F hF _ hN, e, map_nsmul, nsmul_eq_mul]
  push_cast
  rfl

theorem exists_hodgeTate_matrix_dual (S : W4Base p Cp G) :
    ∃ (N1 : Fin S.h → Fin (S.d + 1) → Cp) (N2 : Fin S.h → Fin S.e → Cp),
      (∀ i j, N1 i j ∈ S.C) ∧ (∀ i l, N2 i l ∈ S.C) ∧
      ∀ i i', ∑ j, S.c j (Pi.single i 1) * N1 i' j + ∑ l, S.up l (Pi.single i 1) * N2 i' l =
        if i' = i then 1 else 0 := by
  classical
  let cC : Fin (S.d + 1) → Fin S.h → S.C := fun j i => ⟨S.c j (Pi.single i 1), S.c_mem j _⟩
  let uC : Fin S.e → Fin S.h → S.C := fun l i => ⟨S.up l (Pi.single i 1), S.up_mem l _⟩
  let Φ : ((Fin (S.d + 1) → S.C) × (Fin S.e → S.C)) →ₗ[S.C] (Fin S.h → S.C) :=
    { toFun := fun u i => ∑ j, u.1 j * cC j i + ∑ l, u.2 l * uC l i
      map_add' := by
        intro u v
        funext i
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c u
        funext i
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, ← Finset.mul_sum, mul_add] }
  have hΦ : ∀ u i, ((Φ u i : S.C) : Cp) =
      ∑ j, (u.1 j : Cp) * S.c j (Pi.single i 1) + ∑ l, (u.2 l : Cp) * S.up l (Pi.single i 1) := by
    intro u i
    change ((∑ j, u.1 j * cC j i + ∑ l, u.2 l * uC l i : S.C) : Cp) = _
    push_cast
    rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h0 : ∀ i, ∑ j, (u.1 j : Cp) * S.c j (Pi.single i 1) +
        ∑ l, (u.2 l : Cp) * S.up l (Pi.single i 1) = 0 := by
      intro i
      rw [← hΦ, hu]
      rfl
    have hall : ∀ a, ∑ j, (u.1 j : Cp) * S.c j a + ∑ l, (u.2 l : Cp) * S.up l a = 0 := by
      intro a
      obtain ⟨N, hN⟩ := exists_norm_prime_pow_mul_le_one₂ a
      have hpN : (p : Cp) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      refine (mul_eq_zero.1 ?_).resolve_left hpN
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      simp_rw [mul_left_comm ((p : Cp) ^ N)]
      simp_rw [lin_scale S.ι S.ι_cont (S.c _) (S.c_cont _) a N hN,
        lin_scale S.ι S.ι_cont (S.up _) (S.up_cont _) a N hN]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun l i => (u.2 l : Cp) * (unitBallEmbeddingExtend S.ι ((p : ℚ_[p]) ^ N * a i) *
          S.up l (Pi.single i 1))), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := h0 i
      calc ∑ j, (u.1 j : Cp) * (unitBallEmbeddingExtend S.ι ((p : ℚ_[p]) ^ N * a i) * S.c j (Pi.single i 1)) +
            ∑ l, (u.2 l : Cp) * (unitBallEmbeddingExtend S.ι ((p : ℚ_[p]) ^ N * a i) *
              S.up l (Pi.single i 1))
          = unitBallEmbeddingExtend S.ι ((p : ℚ_[p]) ^ N * a i) *
            (∑ j, (u.1 j : Cp) * S.c j (Pi.single i 1) +
              ∑ l, (u.2 l : Cp) * S.up l (Pi.single i 1)) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    obtain ⟨h1, h2⟩ := S.ht_indep (fun j => (u.1 j : Cp)) (fun l => (u.2 l : Cp))
      (fun j => (u.1 j).2) (fun l => (u.2 l).2) hall
    ext j
    · exact congrFun h1 j
    · exact congrFun h2 j
  have hsurj : Function.Surjective Φ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun, S.h_eq]
  choose u hu using fun i' => hsurj (Pi.single i' 1)
  refine ⟨fun i' j => ((u i').1 j : Cp), fun i' l => ((u i').2 l : Cp), fun i j => ((u i).1 j).2,
    fun i l => ((u i).2 l).2, fun i i' => ?_⟩
  have := hΦ (u i') i
  rw [hu i'] at this
  simp_rw [mul_comm (S.c _ _), mul_comm (S.up _ _)]
  rw [← this]
  by_cases hii : i' = i
  · subst hii; simp
  · rw [if_neg hii, Pi.single_eq_of_ne (Ne.symm hii)]
    rfl

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters

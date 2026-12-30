import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Module Filter Topology
open scoped Pointwise
theorem IC_holds : IC := by
  intro K V _ _ _ _ _ _ _ t p e hp h1 h2 h3 v hv
  obtain ⟨P, hP⟩ : ∃ P : V →L[K] V, P = t - e • 1 := ⟨_, rfl⟩
  rw [← hP]
  have e1 : ‖e‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_add_le_max (e - 1) 1).trans (max_le h2.le norm_one.le)
  let S : Subring (V →L[K] V) :=
    { carrier := {A | Commute A t ∧ ∀ x, ‖A x‖ ≤ ‖x‖}
      mul_mem' := fun a b => ⟨a.1.mul_left b.1, fun x => (a.2 _).trans (b.2 x)⟩
      one_mem' := ⟨.one_left _, fun _ => le_rfl⟩
      add_mem' := fun a b => ⟨a.1.add_left b.1, fun x => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a.2 x) (b.2 x))⟩
      zero_mem' := ⟨.zero_left _, fun x => by simp⟩
      neg_mem' := fun a => ⟨a.1.neg_left, fun x => by simpa using a.2 x⟩ }
  have sm : ∀ (c : K) x, ‖c‖ ≤ 1 → ‖c • x‖ ≤ ‖(x : V)‖ := fun c x h => by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) h
  let E : S := ⟨e • 1, (Commute.one_left t).smul_left e, fun x => sm e x e1⟩
  let Q : S := ⟨t, .refl t, h3⟩ - E
  have hQ : Q.1 = P := hP.symm
  obtain ⟨ρ, r1, r2, r3⟩ : ∃ ρ < 1, ‖(p : K)‖ ≤ ρ ∧ ‖e - 1‖ ≤ ρ := ⟨_, max_lt h1 h2, le_max_left _ _, le_max_right _ _⟩
  have r0 := (norm_nonneg _).trans r2
  have st : ∀ ε > 0, ∃ n, ∀ N, ‖(P ^ (n + N)) v‖ ≤ max ε (ρ * ‖(P ^ N) v‖) := fun ε h => by
    obtain ⟨k, hk⟩ := hv ε h
    obtain ⟨R, hR⟩ := Commute.exists_add_pow_prime_pow_eq hp (show Commute Q E from Subtype.ext ((Commute.one_right _).smul_right e)) k
    obtain ⟨D, hD⟩ := (Commute.one_right E).sub_dvd_pow_sub_pow (p ^ k)
    refine ⟨p ^ k, fun N => ?_⟩
    have c := ((Q ^ N).2.1.pow_right (p ^ k)).eq
    have : P ^ (p ^ k + N) = P ^ N * (t ^ p ^ k - 1) - (e - 1) • (D.1 * P ^ N) - (p : K) • ((Q * E * R).1 * P ^ N) := by
      have a := congrArg Subtype.val hR
      have b := congrArg Subtype.val hD
      simp only [Q, sub_add_cancel] at a
      simp only [Subring.coe_pow, Subring.coe_add, Subring.coe_mul, AddSubgroupClass.coe_sub, Subring.coe_one, Subring.coe_natCast, one_pow, hQ, E, ← hP] at a b c ⊢
      rw [mul_sub, c, a, sub_eq_iff_eq_add.1 b, pow_add, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, sub_smul]
      simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, mul_one, one_smul, mul_assoc]
      abel
    have b : ∀ (c : K) (A : S), ‖c‖ ≤ ρ → ‖(c • (A.1 * P ^ N)) v‖ ≤ max ε (ρ * ‖(P ^ N) v‖) := fun c A l =>
      le_max_of_le_right ((norm_smul c _).le.trans (mul_le_mul l (A.2.2 _) (norm_nonneg _) r0))
    have u : ∀ x y : V, ‖x - y‖ ≤ max ‖x‖ ‖y‖ := fun x y => by simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)
    rw [this]
    refine (u _ _).trans (max_le ((u _ _).trans (max_le (le_max_of_le_left ((((hQ ▸ Q.2 : P ∈ S) |> (pow_mem · N)).2 _).trans ?_)) (b _ _ r3))) (b _ _ r2))
    rwa [← ContinuousLinearMap.coe_pow'] at hk
  have an : Antitone fun N => ‖(P ^ N) v‖ := antitone_nat_of_succ_le fun N => by rw [pow_succ']; exact (hQ ▸ Q.2.2 :) _
  have bd : BddBelow (Set.range fun N => ‖(P ^ N) v‖) := ⟨0, by rintro _ ⟨N, rfl⟩; exact norm_nonneg _⟩
  have li := tendsto_atTop_ciInf an bd
  have l0 : 0 ≤ ⨅ N, ‖(P ^ N) v‖ := le_ciInf fun _ => norm_nonneg _
  have : ⨅ N, ‖(P ^ N) v‖ = 0 := l0.antisymm' (le_of_forall_pos_le_add fun ε h => by
    obtain ⟨n, hn⟩ := st ε h
    have := ge_of_tendsto' (tendsto_const_nhds.max (li.const_mul ρ)) fun N => (ciInf_le bd (n + N)).trans (hn N)
    rcases le_max_iff.1 this with q | q <;> nlinarith)
  simp only [← ContinuousLinearMap.coe_pow']
  exact tendsto_zero_iff_norm_tendsto_zero.2 (this ▸ li)
end ProPGrothendieck.KummerCharacters₂.E

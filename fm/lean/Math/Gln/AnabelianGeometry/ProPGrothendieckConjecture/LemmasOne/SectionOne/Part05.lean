import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part07

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open PadicSections.G.LocalCurveModels PadicSections.G.LtL_L1_A PadicSections.G.LtL_L1_B PadicSections.G.LtL_L1_C Filter ProPGrothendieck.AbsoluteGenusZero.N
open scoped Classical
section
variable {K : Type} [NormedCommRing K] {T : Subring K} {w w' z : K}
theorem un_mul₂ (hw : Un T w) (hw' : Un T w') : Un T (w * w') := by
  obtain ⟨y, hy, e, n⟩ := hw
  obtain ⟨y', hy', e', n'⟩ := hw'
  exact ⟨y * y', T.mul_mem hy hy', by linear_combination (w' * y') * e + e', (norm_mul_le _ _).trans (mul_le_one₀ n (norm_nonneg _) n')⟩
theorem un_neg₂ (hw : Un T w) : Un T (-w) := by
  obtain ⟨y, hy, e, n⟩ := hw
  exact ⟨-y, T.neg_mem hy, by linear_combination e, by rwa [norm_neg]⟩
theorem un_of_un_mul (hz : z ∈ T) (nz : ‖z‖ ≤ 1) (hw : Un T (z * w)) : Un T w := by
  obtain ⟨y, hy, e, n⟩ := hw
  exact ⟨z * y, T.mul_mem hz hy, by linear_combination e, (norm_mul_le _ _).trans (mul_le_one₀ nz (norm_nonneg _) n)⟩
theorem un_add_of_norm_lt_one (C : Ce K) (hT : IsClosed (T : Set K)) (hw : Un T w) (hz : z ∈ T) (nz : ‖z‖ < 1) : Un T (w + z) := by
  obtain ⟨y, hy, e, n⟩ := hw
  have nyz : ‖y * z‖ < 1 := (norm_mul_le_of_le_one_of_le n le_rfl).trans_lt nz
  obtain ⟨v, hv, e', n'⟩ := exists_oneUnit_inverse_mem_closed_subring C T hT (u := 1 + y * z) (by
    show ‖1 + y * z - 1‖ < 1
    rwa [add_sub_cancel_left]) (T.add_mem T.one_mem (T.mul_mem hy hz))
  rw [add_sub_cancel_left] at n'
  exact ⟨y * v, T.mul_mem hy hv, by linear_combination v * e + e',
    (norm_mul_le _ _).trans (mul_le_one₀ n (norm_nonneg _) (norm_le_one_of_norm_sub_one_le_one₂ C (n'.trans nyz.le)))⟩
end
theorem legendreCurveClaim_holds : DL := by
  intro l _ Ω κ _ _ b a ε k Λ r' S' x y e hSh _
  obtain ⟨-, -, hx, hy, hc, hco⟩ := hSh
  have h0 : 0 ≤ Λ.ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) Λ.P.ul.2.2.1
  have h1 : Λ.ρ < 1 := Λ.P.ul.2.2.2.1
  obtain ⟨hla, hla1⟩ := norm_lift_parameter_eq_one Λ.E
  have h2 : ‖(2 : ℂ_[l])‖ = 1 := norm_two_eq_one_of_residue_ne_zero b Λ.E.ok.2.1.1.1
  have hsm : ∀ c : ℂ_[l], c ∈ k.1 → ‖c‖ < 1 → ‖c‖ ≤ Λ.ρ := fun c hc h => (Λ.P.cs ⟨c, hc⟩).2.2.2.1 h
  obtain ⟨d⟩ := nonempty_padicCoefficientData S'.C Λ.E.la.1 Λ.ρ x y e h0 h1 hla hla1 h2 hx hy hc (fun j n hn => hsm _ ((hco j).1 n).1 (((hco j).1 n).2.2.1 hn))
    (fun j n hn => hsm _ ((hco j).1 n).2.1 (((hco j).1 n).2.2.2 hn)) fun j => (hco j).2
  have hLd : ∀ u v, derivativeAddHom S'.C.toLr (u * v) = u * derivativeAddHom S'.C.toLr v + v * derivativeAddHom S'.C.toLr u := laurentDerivative_mul S'.C.toLr
  refine ⟨d.α + d.β * d.s, -(d.β * d.q * d.s ^ 2), -(d.q * d.s), d.ω, d.ωB, d.dx.trans_lt h1, d.dy.trans_lt h1, legendre_translate_two_torsion _ _ _ _ _ _ d.h0 d.hβ d.hs d.hc,
    derivation_add_mul_inverse_eq (derivativeAddHom S'.C.toLr) hLd _ _ _ _ _ _ d.dα.1 d.dα.2 d.hs d.hp, ?_, ?_⟩
  · have e1 : S'.C.de (-(d.q * d.s)) - (d.α + d.β * d.s) * d.ω = -(d.p * d.ω) :=
      derivation_neg_mul_sub_eq_on_legendre_curve (derivativeAddHom S'.C.toLr) hLd _ _ _ _ _ _ _ d.h0 d.hβ d.dα.1 d.hs d.hc d.hp d.hq
    rw [e1]; exact S'.C.B.neg_mem (S'.C.B.mul_mem d.pB.1 d.ωB)
  intro r S T W hTx hTe
  have hA : IsClosed (S.C.A : Set S.K) := isClosed_A_of_ck S.C
  have hψ : ∀ z j n, W.C.co (W.ψ z) j n = S.C.c (S'.C.co z j n) := W.ok.2
  have hcA : ∀ s, S.C.c s ∈ S.C.A := coverConst_mem_subring S.C
  have hcn : ∀ s : ℂ_[l], ‖S.C.c s‖ = ‖s‖ := boundedLaurentRing_norm_const S.C.toLr
  have hψK : ∀ z, W.ψ z ∈ CoeffSubringSeries W.C S.C.A hA := fun z j n => by rw [hψ]; exact hcA _
  have hψB : ∀ z ∈ S'.C.B, W.ψ z ∈ W.C.B := fun z hz => mem_B_of_co_neg_eq_zero W.C fun j n hn => by rw [hψ, co_neg_eq_zero_of_mem_B S'.C hz j hn, map_zero]
  have hψn : ∀ z, ‖z‖ ≤ 1 → ‖W.ψ z‖ ≤ 1 := fun z hz => (W.C.nr _ 1 zero_le_one).2 fun j n => by
    rw [hψ, hcn]; exact (norm_laurentCoeff_le S'.C.toLr z j n).trans hz
  have hCK : ∀ s ∈ S.C.A, W.C.c s ∈ CoeffSubringSeries W.C S.C.A hA := fun s hs j n => by
    rw [W.C.cs]; split_ifs
    exacts [hs, S.C.A.zero_mem]
  have hCB : ∀ s, W.C.c s ∈ W.C.B := fun s => mem_B_of_co_neg_eq_zero W.C fun j n hn => by rw [W.C.cs, if_neg (by omega)]
  have hCn : ∀ s, ‖s‖ ≤ 1 → ‖W.C.c s‖ ≤ 1 := fun s hs => (W.C.nr _ 1 zero_le_one).2 fun j n => by
    rw [W.C.cs]; split_ifs
    exacts [hs, by simp]
  have hαB : d.α ∈ S'.C.B := mem_B_of_co_neg_eq_zero S'.C fun j n hn => by rw [d.coα, if_neg (by omega)]
  have hα1 : ‖d.α‖ ≤ 1 := (S'.C.nr _ 1 zero_le_one).2 fun j n => by
    rw [d.coα]; split_ifs
    exacts [d.a1 j, by simp]
  have hUS : IsUltrametricDist S'.K := S'.C.um.1
  have hpα1 : ‖d.p - d.α‖ ≤ 1 := by rw [sub_eq_add_neg]; exact ultrametric_norm_add_le_of_le₂ hUS d.pB.2.1 (by rwa [norm_neg])
  have hpαB : d.p - d.α ∈ S'.C.B := S'.C.B.sub_mem d.pB.1 hαB
  set t0 := (T.p 0).1 with ht0
  have ht0A : t0 ∈ S.C.A := T.sh.2.1
  have ht01 : ‖t0‖ ≤ 1 := (T.on 0).1.1
  let Bw := ClosedUnitBallSubring₅ W.C.um.1 W.C.um.2.2.1
  obtain ⟨E, hE⟩ : ∃ E : W.K, E = (W.ψ d.α - W.C.c t0) * W.ψ (d.p - d.α) + W.ψ d.β := ⟨_, rfl⟩
  have hA0B : W.ψ d.α - W.C.c t0 ∈ W.C.B := W.C.B.sub_mem (hψB _ hαB) (hCB _)
  have hEB : E ∈ W.C.B := hE ▸ W.C.B.add_mem (W.C.B.mul_mem hA0B (hψB _ hpαB)) (hψB _ d.βB.1)
  have hEK : E ∈ CoeffSubringSeries W.C S.C.A hA := hE ▸ Subring.add_mem _ (Subring.mul_mem _ (Subring.sub_mem _ (hψK _) (hCK _ ht0A)) (hψK _)) (hψK _)
  have hE1 : E ∈ Bw := hE ▸ Bw.add_mem (Bw.mul_mem (Bw.sub_mem (hψn _ hα1) (hCn _ ht01)) (hψn _ hpα1)) (hψn _ d.βB.2.1)
  have hE0 : ∀ j, W.C.co E j 0 = (S.C.c (d.a j) - t0) * S.C.c (S'.C.co (d.p - d.α) j 0) + S.C.c (S'.C.co d.β j 0) := fun j => by
    rw [hE, laurentCoeff_add₃, co_zero_mul_of_polar_part_eq_zero W.C.toLr (((W.C.ft _).2.1).1 hA0B) (((W.C.ft _).2.1).1 (hψB _ hpαB)), ← laurentCoeff_sub_laurentCoeff, hψ, hψ, hψ, d.coα, W.C.cs, if_pos rfl, if_pos rfl]
  have hbb : ∀ j, S'.C.co d.β j 0 * S'.C.co d.β' j 0 = 1 := fun j => by
    rw [← co_zero_mul_of_polar_part_eq_zero S'.C.toLr (((S'.C.ft _).2.1).1 d.βB.1) (((S'.C.ft _).2.1).1 d.βB.2.2.1), d.hββ, laurentCoeff_one, if_pos rfl]
  have hUb : ∀ j, Un S.C.A (S.C.c (S'.C.co d.β j 0)) := fun j => ⟨S.C.c (S'.C.co d.β' j 0), hcA _, by rw [← map_mul, hbb, map_one],
    by rw [hcn]; exact (norm_laurentCoeff_le S'.C.toLr _ j 0).trans d.βB.2.2.2⟩
  have hat : ∀ j, S.C.c (d.a j) - t0 ∈ S.C.A ∧ ‖S.C.c (d.a j) - t0‖ ≤ 1 := fun j => ⟨S.C.A.sub_mem (hcA _) ht0A, by
    rw [sub_eq_add_neg]; exact ultrametric_norm_add_le_of_le₂ S.C.um.1 (by rw [hcn]; exact d.a1 j) (by rwa [norm_neg])⟩
  have hu : ∀ j, Un S.C.A (W.C.co E j 0) := fun j => by
    rw [hE0, add_comm]
    rcases Nat.eq_zero_or_pos (e j) with h | h
    · obtain ⟨n1, n2⟩ := d.c0 j h
      have hT0 : Un S.C.A (t0 - S.C.c (S'.C.co x j 0)) := by
        have := (T.on 0).2.2.2.2 j (by rw [hTe]; exact h)
        rwa [if_pos rfl, hTx] at this
      refine un_of_un_mul (hcA (S'.C.co x j 0 - d.a j)) (by rw [hcn, n1]) ?_
      have e2 : S.C.c (S'.C.co x j 0 - d.a j) * (S.C.c (S'.C.co d.β j 0) + (S.C.c (d.a j) - t0) * S.C.c (S'.C.co (d.p - d.α) j 0)) =
          S.C.c (S'.C.co d.β j 0) * -(t0 - S.C.c (S'.C.co x j 0)) +
            (S.C.c (d.a j) - t0) * S.C.c ((S'.C.co x j 0 - d.a j) * S'.C.co (d.p - d.α) j 0 - S'.C.co d.β j 0) := by
        simp only [map_sub, map_mul]; ring
      rw [e2]
      exact un_add_of_norm_lt_one S.C.toCe hA (un_mul₂ (hUb j) (un_neg₂ hT0)) (S.C.A.mul_mem (hat j).1 (hcA _))
        ((norm_mul_le_of_le_one_of_le (hat j).2 (by rw [hcn]; exact n2)).trans_lt h1)
    · exact un_add_of_norm_lt_one S.C.toCe hA (hUb j) (S.C.A.mul_mem (hat j).1 (hcA _)) ((norm_mul_le_of_le_one_of_le (hat j).2 (by rw [hcn]; exact d.c1 j h)).trans_lt h1)
  obtain ⟨z, hEz, hz1, hzK, hzn⟩ := exists_inverse_series_without_polar_part W.C.toLr S.C.A (W.C.co E) (fun j n hn => co_neg_eq_zero_of_mem_B W.C hEB j hn) (fun j n => (norm_laurentCoeff_le W.C.toLr E j n).trans hE1) hEK hu
  rw [of_eq_of_laurentCoeff_eq W.C.toLr rfl, hE] at hEz
  have hzB : z ∈ W.C.B := mem_B_of_co_neg_eq_zero W.C hzn
  have hσ : W.ψ (d.p - d.α) * W.ψ d.s = 1 := by rw [← map_mul, d.hs, map_one]
  refine ⟨W.ψ (d.p - d.α) * z, ?_, (norm_mul_le _ _).trans (mul_le_one₀ (hψn _ hpα1) (norm_nonneg _) hz1),
    Subring.mul_mem (CoeffSubringSeries W.C S.C.A hA) (hψK _) hzK, ?_⟩
  · rw [map_add, map_mul]
    linear_combination (W.ψ d.β * z) * hσ + hEz
  · have e3 : (W.ψ (-(d.β * d.q * d.s ^ 2)) + W.C.c (T.p 0).2) * (W.ψ (d.p - d.α) * z) - W.ψ (-(d.q * d.s)) =
        W.ψ d.q * (W.ψ d.α - W.C.c t0) * z + W.C.c (T.p 0).2 * (W.ψ (d.p - d.α) * z) := by
      simp only [map_neg, map_mul, map_pow]
      linear_combination (-(W.ψ d.β * W.ψ d.q * W.ψ d.s * z) + W.ψ d.q * (W.ψ d.α - W.C.c t0) * z) * hσ - (W.ψ d.q * W.ψ d.s) * hEz
    rw [e3]
    exact W.C.B.add_mem (W.C.B.mul_mem (W.C.B.mul_mem (hψB _ d.pB.2.2.1) hA0B) hzB) (W.C.B.mul_mem (hCB _) (W.C.B.mul_mem (hψB _ hpαB) hzB))
end ProPGrothendieck.ProPGrothendieckLemmas

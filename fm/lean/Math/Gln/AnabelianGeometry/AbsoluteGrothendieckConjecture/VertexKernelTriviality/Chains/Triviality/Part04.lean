import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Chains.FixedVertices

namespace AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {S : Sys F 0} {a : Act S} {g : ℕ}

theorem ch0_four (p : ℕ) [Fact p.Prime] (hCo : Core_Cut p) (hU : Ult_Cut p) (hC : Cnt_Cut p) (hPE : PrimeToLPowerHasPPowerOrder p)
    (hLi : LeglessGraphSystems.Lift_Cut p) (hNC : CommutatorGroupsNotCyclic p) : VertexKernelFourthProperty p := by
  intro l _ F _ _ _ _ _ _ g α β S a σ B N A T c e hl hg hP hS ok hsm hd hCy hR hL hs hT hFx hSt hBig he hc
  by_contra hbe
  push Not at hbe
  have hAN : Nle A N := normalIn_of_le_of_le hs.aB hs.aN hs.nB.1
  have sm := small_aut_of_small_operator ok hsm
  let I : Type := {x : (S.X A).V × (F ⧸ (A : Subgroup F)) × Fin (p ^ c + 1) // x.2.1.out ∈ N ∧
    (x.2.2.1 = p ^ c ∨ x.2.2.1 = 0 ∧ x.2.1.out ^ p ^ e ∉ A) ∧ a.ev A (a.ι x.2.1.out * σ ^ x.2.2.1) x.1 = x.1}
  have : Finite (F ⧸ (A : Subgroup F)) := Subgroup.quotient_finite_of_isOpen _ A.isOpen
  have : Finite I := Subtype.finite
  have h0 := fun i : I => hNC l F g S a σ B N A T c e i.1.1 (a.ι i.1.2.1.out * σ ^ i.1.2.2.1) hl hS ok hsm hd hs hT hFx
    hBig he (hbe _) ⟨_, i.2.1, i.2.2.1.symm.imp (fun h => ⟨by rw [h.1, pow_zero, mul_one], h.2⟩) fun h => by rw [h]⟩
  choose f f1 f2 using h0
  obtain ⟨M', m1, m2⟩ := levelRelation_lam_fin hs.aB f fun i => (f1 i).1
  obtain ⟨M0, m3, m4⟩ := hCo l F (a.κ σ) B B A M' sm hs.kB hs.kA hs.aB m1 hs.aB.1
  have h1 : ∀ (i : I) (M : OpenSubgroup F), ∃ D : Subgroup F, IsInvariantNormalWithLGroupQuotient l (a.κ σ) B A M →
      Dat a l A M (a.ι i.1.2.1.out * σ ^ i.1.2.2.1) i.1.1 (p ^ e) D := by
    intro i M
    by_cases hM : IsInvariantNormalWithLGroupQuotient l (a.κ σ) B A M
    · exact (ch0_dat hPE hLi hl hS ok hsm hCy hs he hM (hs.nB.1 i.2.1) _ i.2.2.2).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hM⟩
  choose C hCC using h1
  obtain ⟨M1, x, n1, -, x1, x2, x3, x4, x5, x6⟩ := hU l F g α β (a.κ σ) B A M0 I C hl hg hP sm hs.kB hs.kA hs.aB hs.pp
    m3 fun i M hM hle => by
      obtain ⟨b, v, q1, q2, q3, q4⟩ := hCC i M hM
      have k1 := operator_pow_preserves (preserves_inclusion_mul_pow ok i.1.2.2.1 hM.1.1 hM.2 (hs.nB.1 i.2.1)) (l ^ b)
      have k2 := operator_pow_preserves (preserves_inclusion_mul_pow ok i.1.2.2.1 hs.aB hs.kA (hs.nB.1 i.2.1)) (l ^ b)
      rw [q4]
      refine ⟨(kernelCommutator_le_vertexKernel_inf (hS.1 M) ok hM.1.2.1 (operator_pow_preserves k1 _) (operator_pow_preserves k2 _)
        (vertexOperator_pow_fixed ok k1 q3 _)).trans inf_le_right, fun ⟨z, hz, h⟩ => ?_⟩
      exact f2 i M hM (le_trans hle (le_trans m4 (m2 i))) b v (dvd_of_eq q1) q2 q3
        ⟨z, hz, h.trans (sup_le_sup_left (show (M0 : Subgroup F) ≤ f i from le_trans m4 (m2 i)) _)⟩
  have hA1 : Nle M1 A := normalIn_of_le_of_le n1.1.1 n1.1.2.1 hs.aB.1
  have key : ∀ (v : (S.X M1).V) (y : F) (t : ℕ), y ∈ N → (t = p ^ c ∨ t = 0 ∧ y ^ p ^ e ∉ A) →
      a.ev M1 (a.ι y * σ ^ t) v = v → x ∈ (S.X M1).K v := by
    intro v y t hy ht hv
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (A : Subgroup F) y
    have hu1 : y * u * y⁻¹ ∈ A := conj_mem_of_mem_normaliser₃ (hAN.2 hy) u.2
    have ho : ((y : F ⧸ (A : Subgroup F))).out = y * u * y⁻¹ * y := by rw [hu]; group
    have hoN : ((y : F ⧸ (A : Subgroup F))).out ∈ N := by rw [ho]; exact N.toSubgroup.mul_mem (hs.aN hu1) hy
    have ht1 : t < p ^ c + 1 := by omega
    refine ch0_back hPE hLi hl hS ok hsm hCy hR hs he n1 (hs.nB.1 hoN) t x4 ⟨_, hu1, ?_⟩ fun w hw => ?_
    · rw [ho, map_mul a.ι _ y, mul_assoc (a.ι _), ok.ev_mul M1 _ _ (inner_operator_preserves_of_mem_normalizer ok (hA1.2 hu1))
        (preserves_inclusion_mul_pow ok t n1.1.1 n1.2 (hs.nB.1 hy)), hv, ok.ev_ι M1 _ (hA1.2 hu1)]
    · have h2 : t = p ^ c ∨ t = 0 ∧ ((y : F ⧸ (A : Subgroup F))).out ^ p ^ e ∉ A :=
        ht.imp_right fun h => ⟨h.1, fun h' => h.2 (pow_mem_of_mul_pow_mem (hAN.2 hy) hu1 _ (by rwa [ho] at h'))⟩
      obtain ⟨M, hM, hle, hx⟩ := x6 ⟨(w, (y : F ⧸ (A : Subgroup F)), ⟨t, ht1⟩), hoN, h2, hw⟩
      exact ⟨M, _, hM, hle, hx, hCC ⟨(w, (y : F ⧸ (A : Subgroup F)), ⟨t, ht1⟩), hoN, h2, hw⟩ M hM⟩
  obtain ⟨v, hv, y, hy, h | h⟩ := ch0_short hC hl ok hsm hL (hS.1 M1)
    (⟨normalIn_of_le_of_le n1.1.1 (le_trans hA1.1 hs.aN) hs.nB.1, n1.1.2⟩ : Lam l N A M1) hAN hs.kN n1.2 x1 x2 x3
    (fun f hf => x4 f (hs.nB.1 hf)) x5 hc
  · obtain h7 | ⟨t, ht, m, hm, s, hs1, hs2⟩ := hSt M1 v n1.1.1 hA1.1
    · exact h.1 (h7 ⟨⟨n1.1.1.2 (hs.nB.1 hy), h.2⟩, hs.nB.1 hy⟩)
    obtain ⟨i, i1, i2, -⟩ := hBig t ht m hm
    have hw : m * t * m⁻¹ ∈ B := B.toSubgroup.mul_mem (B.toSubgroup.mul_mem hm (hT t ht)) (B.toSubgroup.inv_mem hm)
    generalize m * t * m⁻¹ = w at hs2 i1 i2 hw
    have u1 : s * (s⁻¹ * w) * s⁻¹ ∈ A := conj_mem_of_mem_normaliser₃ (hs.aB.2 hs1.2) hs2
    have hiN : s ^ i ∈ N := pow_mem_of_mul_pow_mem (hs.nB.2 hs1.2) (hs.aN u1) i (by simpa [mul_assoc] using i1)
    refine hv (key v (s ^ i) 0 hiN (Or.inr ⟨rfl, fun h8 => i2 ?_⟩) ?_)
    · have h9 : w ^ (i * p ^ e) ∈ A := pow_mem_of_mul_pow_mem (hs.aB.2 hw) (A.toSubgroup.inv_mem u1) _ (by
        simpa [mul_assoc, pow_mul] using h8)
      rw [add_comm, pow_add, pow_mul, ← pow_mul w]
      exact A.toSubgroup.pow_mem h9 _
    · have h9 := ((S.X M1).VertexStabiliser v).pow_mem hs1.1 i
      rw [pow_zero, mul_one, ok.ev_ι M1 _ h9.1]
      exact h9.2
  · exact hv (key v y _ hy (Or.inl rfl) h)

end
end AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains

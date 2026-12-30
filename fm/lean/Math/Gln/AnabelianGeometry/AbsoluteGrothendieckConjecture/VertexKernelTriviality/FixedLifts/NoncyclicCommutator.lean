import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.CyclicCommutatorTrivial
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.TrivialPowers

namespace AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)

theorem exists_dart_tgt_eq {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {N : Subgroup F} {X : LevelGraphWithLegs N 0}
    {p g : ℕ} (hX : X.IsAdmissibleLevelGraph p (nil F) g) (hD : Nonempty X.Dt) (w : X.V) : ∃ d : X.Dt, X.tgt d = w := by
  obtain ⟨d⟩ := hD
  rcases (hX.2.2.2.2.1 (X.tgt d) w).cases_tail with h | ⟨_, -, d', -, h, -⟩
  · exact ⟨d, h.symm⟩
  · exact ⟨d', h⟩

theorem commutator_not_cyclic_of_core (p : ℕ) [Fact p.Prime] (hC : Core_Cut p) : CommutatorGroupsNotCyclic p := by
  intro l _ F _ _ _ _ _ _ g S a σ B N A T c e w γ0 hl hS ok hs hD h0 hT hF hBig he hn hL
  obtain ⟨M', hM', hn⟩ : ∃ M' : OpenSubgroup F, Lam l N A M' ∧ ∀ v : (S.X M').V, S.ov M' A v w →
      ∀ y ∈ N, y ∉ A → ¬ Cen S N M' v y := by
    by_contra hx
    refine hn fun M hM => ?_
    by_contra hy
    exact hx ⟨M, hM, fun v hv y h1 h2 h3 => hy ⟨v, hv, y, h1, h2, h3⟩⟩
  obtain ⟨M0, hM0, hle⟩ := hC l F (a.κ σ) N B A M' (small_aut_of_small_operator ok hs) h0.kB h0.kA h0.aB hM' h0.aN
  refine ⟨M0, hM0, fun M hM hMM b v hb ho hv => ?_⟩
  rintro ⟨z, hz, hc⟩
  obtain ⟨y, hy, hL⟩ := hL
  obtain ⟨i, hi⟩ : ∃ i : ℕ, γ0 = a.ι y * σ ^ i := by
    rcases hL with h | h
    · exact ⟨0, by rw [h.1, pow_zero, mul_one]⟩
    · exact ⟨_, h⟩
  have kp : ∀ U : OpenSubgroup F, Nle U B → PreservesSubgroup (a.κ σ) U → PreservesSubgroup (a.κ (γ0 ^ l ^ b)) U := fun U h1 h2 =>
    operator_pow_preserves (by rw [hi]; exact operator_mul_preserves (inner_operator_preserves_of_mem_normalizer ok (h1.2 (h0.nB.1 hy))) (operator_pow_preserves h2 i)) _
  have AB : A ≤ B := h0.aB.1
  have NB : N ≤ B := h0.nB.1
  have nAN : Nle A N := normalIn_of_le_of_le h0.aB h0.aN NB
  have nMA : Nle M A := normalIn_of_le_of_le hM.1.1 hM.1.2.1 AB
  have n0A : Nle M0 A := normalIn_of_le_of_le hM0.1.1 hM0.1.2.1 AB
  have n0N : Nle M0 N := normalIn_of_le_of_le hM0.1.1 (le_trans hM0.1.2.1 h0.aN) NB
  have nM0 : Nle M M0 := normalIn_of_le_of_le hM.1.1 hMM hM0.1.1.1
  have k0 := kp M0 hM0.1.1 hM0.2
  obtain ⟨v0, o1, o2⟩ := (hS.2.2.1 M M0 A nM0 n0A nMA v w).1 ho
  have hv0 := operator_fixes_vertex_below hS ok nM0 (kp M hM.1.1 hM.2) k0 o1 hv
  have hc0 : Cv a A M0 ((γ0 ^ l ^ b) ^ p ^ e) v0 ≤ Subgroup.zpowers z ⊔ (M0 : Subgroup F) := by
    rw [← kernelCommutator_sup_eq_of_over hS nM0 nMA n0A (operator_pow_preserves k0 _) o1]
    exact sup_le hc le_sup_right
  obtain ⟨-, j, hj⟩ := trivialPowers_holds p l F S a σ B A M0 y i b ok hs h0.kB h0.kA h0.aB h0.pp hM0 (NB hy)
    ((Subgroup.relIndex_dvd_of_le_left _ nM0.1).trans hb)
  rw [← hi] at hj
  have descentField1 := vertexKernel_fixed_mod_of_commutator_cyclic hl (hS.1 M0) ok n0A hM0.1.2.2 (kp A h0.aB h0.kA) k0 (trivialOperator_mono hj AB) he hv0 hz hc0
  obtain ⟨q, hq⟩ := h0.pp
  have hpw : ∀ k ∈ N, k ^ p ^ q ∈ (A : Subgroup F) := fun k hk => by
    rw [← hq]; exact pow_relIndex_mem_of_le_normaliser h0.aB.2 (NB hk)
  have hKA : ∀ k ∈ (S.X M0).K v0, k ∈ N → k ∈ A := fun k hk hkN => mem_of_pow_prime_pow_mem_of_mem_K (hS.1 M0) n0A.1 hk (hpw k hkN)
  have hcp : Nat.Coprime l p := (Nat.coprime_primes Fact.out Fact.out).2 hl
  have hv1 := vertexOperator_pow_fixed ok k0 hv0 (p ^ e)
  suffices h : ∃ y' ∈ N, y' ∉ A ∧ Cen S N M0 v0 y' by
    obtain ⟨y', h1, h2, h3⟩ := h
    have n1 : Nle M0 M' := normalIn_of_le_of_le n0N hle hM'.1.1
    obtain ⟨v', o3, o4⟩ := (hS.2.2.1 M0 M' A n1 (normalIn_of_le_of_le hM'.1 hM'.2.1 h0.aN) n0A v0 w).1 o2
    exact hn v' o4 y' h1 h2 (centralises_descends_level hS n1 n0N hM'.1 o3 h1 h3)
  rcases hL with ⟨h, hyA⟩ | h
  · have h1 : (y ^ l ^ b) ^ p ^ e ∈ N := N.toSubgroup.pow_mem (N.toSubgroup.pow_mem hy _) _
    rw [h, ← map_pow, ← map_pow] at hv1 descentField1
    refine ⟨_, h1, fun h2 => hyA ?_, ?_, fun k hk hkN => ?_⟩
    · rw [← pow_mul, mul_comm, pow_mul] at h2
      exact mem_of_coprime_pow_mem₂ (A := (A : Subgroup F)) (hcp.pow b q) h2 (hpw _ (N.toSubgroup.pow_mem hy _))
    · rwa [ok.ev_ι M0 _ (n0N.2 h1)] at hv1
    · have := descentField1 k ⟨hk, hKA k hk hkN⟩
      rw [ok.inn] at this
      convert this using 1
      group
  · obtain ⟨d, hd⟩ := exists_dart_tgt_eq (hS.1 A) hD w
    obtain ⟨t, ht, m, hm, hfx⟩ := hF d
    obtain ⟨r, hsN, -, hsA⟩ := hBig t ht m hm
    have hB : m * t * m⁻¹ ∈ B := B.mul_mem (B.mul_mem hm (hT t ht)) (B.inv_mem hm)
    have hfs := dart_fixed_pow (S.X A) (h0.aB.2 hB) hfx r
    generalize (m * t * m⁻¹) ^ r = s at hsN hsA hfs
    have hP := hS.2.1 M0 A n0A
    have o5 := hP.2.2.1 s ⟨n0N.2 hsN, nAN.2 hsN⟩ v0 w o2
    rw [← hd, ((hS.1 A).2.1 s (nAN.2 hsN) d).2, hfs, hd] at o5
    obtain ⟨u, hu, hus⟩ := hP.2.2.2.1 _ _ _ o5 o2
    rw [← (S.X M0).vertexActionMul _ (n0A.2 hu) _ (n0N.2 hsN)] at hus
    have hdN : u * s ∈ N := N.mul_mem (h0.aN hu) hsN
    have kN := operator_pow_preserves (kp N h0.nB h0.kN) (p ^ e)
    refine ⟨_, N.mul_mem hdN (N.inv_mem ((kN _).2 hdN)), fun h2 => hsA ?_,
      mul_operator_inv_centralises (hS.1 M0) ok n0N nAN (operator_pow_preserves k0 _) kN hv1 hKA descentField1 hdN hus⟩
    obtain ⟨x, hx, e1⟩ := exists_mul_operator_pow_eq_mul_pow ok (operator_pow_preserves h0.kN (p ^ c)) hy (l ^ b * p ^ e)
    have e2 : (σ ^ p ^ c) ^ (l ^ b * p ^ e) = (σ ^ p ^ (c + e)) ^ l ^ b := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [h, ← pow_mul, e1, e2, map_mul a.κ, MulAut.mul_apply, ok.inn, map_pow, map_pow, map_mul] at h2
    obtain ⟨j1, hj1⟩ := hs A
    have kA1 := mulAut_pow_preserves h0.kA (p ^ (c + e))
    refine apply_mul_inv_mem_of_coprime_pow (hcp.pow b j1) kA1 ?_ ?_
    · have hU := (mulAut_pow_preserves kA1 (l ^ b) u).2 hu
      have hX := (mulAut_pow_preserves (mulAut_pow_preserves h0.kN (p ^ (c + e))) (l ^ b) s).2 hsN
      have h3 := Subgroup.mul_mem _ (h0.ab _ hX x hx) (Subgroup.inv_mem _ (Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) h2) (conj_mem_of_mem_normaliser₃ (nAN.2 hx) hU)))
      convert h3 using 1
      group
    · have := (trivialOperator_pow ok hj1 (p ^ (c + e))).2.2.2 s trivial
      rwa [← pow_mul, mul_comm, pow_mul, map_pow, map_pow] at this

end AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts

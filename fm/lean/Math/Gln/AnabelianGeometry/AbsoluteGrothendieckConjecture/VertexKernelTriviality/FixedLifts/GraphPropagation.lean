import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.FixedLifts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
variable {F : Type} [Group F]

theorem pow_relIndex_mem_of_le_normalizer {M A : Subgroup F} (h : A ≤ Subgroup.normalizer (M : Set F)) {s : F} (hs : s ∈ A) :
    s ^ M.relIndex A ∈ M := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer h
  exact Subgroup.pow_index_mem (H := M.subgroupOf A) (⟨s, hs⟩ : A)

theorem mem_of_cop {A : Subgroup F} {s : F} {i j : ℕ} (h : Nat.Coprime i j) (hi : s ^ i ∈ A) (hj : s ^ j ∈ A) :
    s ∈ A := by
  have e := Nat.gcd_eq_gcd_ab i j
  rw [h] at e
  have : s = (s ^ i) ^ Nat.gcdA i j * (s ^ j) ^ Nat.gcdB i j := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← e]
    simp
  rw [this]
  exact A.mul_mem (A.zpow_mem hi _) (A.zpow_mem hj _)

variable [TopologicalSpace F] [IsTopologicalGroup F]

omit [IsTopologicalGroup F] in
theorem coprime_relIndex_and_exists_pow_pow_mem {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hl : l ≠ p) {N A M : OpenSubgroup F} (hA : Nle A N)
    (hp : HasPrimePowerIndex p A N) (hM : Lam l N A M) : Nat.Coprime p ((M : Subgroup F).relIndex A) ∧
    ∃ a i : ℕ, ∀ s ∈ N, s ∉ A → s ^ i ∉ A ∧ (s ^ i) ^ p ^ a ∈ M := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hM.2.2
  have hc : Nat.Coprime p l := (Nat.coprime_primes Fact.out Fact.out).2 hl.symm
  refine ⟨by rw [hb]; exact hc.pow_right b, a, l ^ b, fun s hs hsA => ?_⟩
  have h1 : s ^ p ^ a ∈ (A : Subgroup F) := by
    rw [← ha]
    exact pow_relIndex_mem_of_le_normalizer hA.2 hs
  refine ⟨fun h => hsA (mem_of_cop (A := (A : Subgroup F)) (hc.pow a b) h1 h), ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, ← hb]
  exact pow_relIndex_mem_of_le_normalizer (hA.1.trans hM.1.2) h1

omit [IsTopologicalGroup F] in
theorem centralises_of_commutatorWithElement_eq {n : ℕ} (S : Sys F n) {N M : OpenSubgroup F} {v v' : (S.X M).V} {y : F}
    (hv : ∀ k ∈ (S.X M).K v, k ∈ N → k * y * k⁻¹ * y⁻¹ ∈ M) (hf : (S.X M).av y v' = v')
    (he : CommutatorWithElement ((S.X M).K v ⊓ N) y ⊔ (M : Subgroup F) = CommutatorWithElement ((S.X M).K v' ⊓ N) y ⊔ (M : Subgroup F)) :
    Cen S N M v' y := by
  refine ⟨hf, fun k hk hkN => ?_⟩
  have h : CommutatorWithElement ((S.X M).K v' ⊓ N) y ⊔ (M : Subgroup F) ≤ (M : Subgroup F) := by
    rw [← he]
    exact sup_le (commutatorWithElement_le fun k hk => hv k hk.1 hk.2) le_rfl
  exact h (Subgroup.mem_sup_left (commutator_mem_commutatorWithElement ⟨hk, hkN⟩))

theorem vertexKernelThirdStep_of_fixedLifts (p : ℕ) [Fact p.Prime] (hL : Lift_Cut p) : VertexKernelThirdStep p := by
  intro l _ F _ _ _ _ _ _ g n x S N A hl hn hS hA hp hF hT w
  have hov : ∀ M : OpenSubgroup F, Lam l N A M → ∀ (v : (S.X M).V) (u : (S.X A).V), S.ov M A v u → ∀ m ∈ A,
      S.ov M A ((S.X M).av m v) u := by
    intro M hM v u h m hm
    have := (hS.2.1 M A ⟨hM.2.1, hA.1.trans hM.1.2⟩).2.2.1 m ⟨hM.1.2 (hA.1 hm), hA.2 (hA.1 hm)⟩ v u h
    rwa [(S.X A).vertexAction_trivial m hm] at this
  have h0 : Triv S l N A ((S.X A).leg ⟨0, hn⟩ 1) := by
    refine hT _ fun M hM => ?_
    obtain ⟨hc, a, i, hi⟩ := coprime_relIndex_and_exists_pow_pow_mem hl hA hp hM
    obtain ⟨s, hs, hsA, hsC⟩ := hF.2 ⟨0, hn⟩ 1
    have hy : s ^ i ∈ (N : Subgroup F) := (N : Subgroup F).pow_mem hs i
    have hyC : s ^ i ∈ Cyc (x ⟨0, hn⟩) := Subgroup.pow_mem _ (by simpa [InC] using hsC) i
    obtain ⟨v, hv, hch⟩ := (hS.2.1 M A ⟨hM.2.1, hA.1.trans hM.1.2⟩).2.2.2.2.2.2.2 ⟨0, hn⟩ 1
    have h1 : (S.X M).av 1 ((S.X M).leg ⟨0, hn⟩ 1) = (S.X M).leg ⟨0, hn⟩ 1 := (S.X M).vertexAction_trivial 1 (one_mem _) _
    obtain ⟨m', hm', hf, he⟩ := (hL F g n x M A N (S.X M) (s ^ i) a (hS.1 M) hM.1 hA hM.2.1 hc hy
      (hi s hs hsA).2).2 _ _ v ⟨⟨hM.1.2 hy, hA.2 hy⟩, by simpa [InC] using hyC⟩ (Or.inr hch) 1 (one_mem _) (by
        rw [h1, (hS.1 M).2.2.1 _ (hM.1.2 hy), mul_one, ← (hS.1 M).2.2.2.1 _ 1 _ hyC, one_mul])
    rw [h1] at he
    refine ⟨_, hov M hM v _ hv m' hm', s ^ i, hy, (hi s hs hsA).1, centralises_of_commutatorWithElement_eq S (fun k hk _ => ?_) hf he⟩
    obtain ⟨u, hu, huk⟩ := (hS.1 M).2.2.2.2.2.2.2.1 _ _ k hk
    have hcm : u * k * s ^ i = s ^ i * (u * k) := CuspedSurfaceGroupWeights.CuspGroups₂.grp_cyc_comm (by simpa [InC] using huk) hyC
    have e : k * s ^ i * k⁻¹ * (s ^ i)⁻¹ = u⁻¹ * (s ^ i * u * (s ^ i)⁻¹) := by
      calc k * s ^ i * k⁻¹ * (s ^ i)⁻¹ = u⁻¹ * (u * k * s ^ i) * k⁻¹ * (s ^ i)⁻¹ := by group
        _ = u⁻¹ * (s ^ i * u * (s ^ i)⁻¹) := by rw [hcm]; group
    rw [e]
    exact (M : Subgroup F).mul_mem ((M : Subgroup F).inv_mem hu)
      ((Subgroup.mem_normalizer_iff.1 (hM.1.2 hy) u).1 hu)
  have hcon := (hS.1 A).2.2.2.2.1 ((S.X A).leg ⟨0, hn⟩ 1) w
  induction hcon with
  | refl => exact h0
  | tail _ e ih =>
    obtain ⟨e, rfl, rfl, -⟩ := e
    refine hT _ fun M hM => ?_
    obtain ⟨hc, a, i, hi⟩ := coprime_relIndex_and_exists_pow_pow_mem hl hA hp hM
    obtain ⟨s, hs, hsA, hse⟩ := hF.1 e
    have hy : s ^ i ∈ (N : Subgroup F) := (N : Subgroup F).pow_mem hs i
    have hye : (S.X A).ad (s ^ i) e = e := by
      rw [← iterate_action_eq_action_pow (SubgroupNormaliser (A : Subgroup F)) (S.X A).ad s (hA.2 hs) ((S.X A).ad_N 1 (one_mem _)) (S.X A).ad_mul]
      exact Function.iterate_fixed hse i
    have hP := hS.2.1 M A ⟨hM.2.1, hA.1.trans hM.1.2⟩
    obtain ⟨v, v', hv, hv', hch⟩ := (hP.2.2.2.2.2.2.1 e).2
    obtain ⟨L1, L2⟩ := hL F g n x M A N (S.X M) (s ^ i) a (hS.1 M) hM.1 hA hM.2.1 hc hy (hi s hs hsA).2
    have h3 := hP.2.2.1 (s ^ i) ⟨hM.1.2 hy, hA.2 hy⟩ v _ hv
    rw [vertexAction_src_eq_src_dartAction (hS.1 A) (hA.2 hy), hye] at h3
    obtain ⟨u, hu, h4⟩ := hP.2.2.2.1 v _ _ hv h3
    obtain ⟨m, hm, hf⟩ := L1 v ⟨u, hu, h4.symm⟩
    obtain ⟨m', hm', hf', he⟩ := L2 _ v v' ⟨⟨hM.1.2 hy, hA.2 hy⟩, hye⟩ (Or.inl hch) m hm hf
    refine ⟨_, hov M hM v' _ hv' m' hm', s ^ i, hy, (hi s hs hsA).1, centralises_of_commutatorWithElement_eq S (fun k hk hkN => ?_) hf' he⟩
    have hkM : k ∈ (M : Subgroup F) := ih M hM _ (hov M hM v _ hv m hm) k hk hkN
    have e : k * s ^ i * k⁻¹ * (s ^ i)⁻¹ = k * (s ^ i * k⁻¹ * (s ^ i)⁻¹) := by group
    rw [e]
    exact (M : Subgroup F).mul_mem hkM
      ((Subgroup.mem_normalizer_iff.1 (hM.1.2 hy) _).1 ((M : Subgroup F).inv_mem hkM))

theorem vertexKernelThirdStep_of_prime (p : ℕ) [Fact p.Prime] : VertexKernelThirdStep p := vertexKernelThirdStep_of_fixedLifts p (fixedLifts_of_prime p)

end AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts

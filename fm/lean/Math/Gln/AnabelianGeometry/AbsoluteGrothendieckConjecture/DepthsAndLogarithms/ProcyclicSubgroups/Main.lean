import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.PadicPairingVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms

namespace AbsoluteGrothendieck.ConfigurationProductFibres.MaximalProcyclicClasses
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ConfigurationProductFibres
noncomputable section

theorem exists_pairwise_not_rel_of_finite (r : ℕ → ℕ → Prop) (hs : ∀ i j, r i j → r j i) (hf : ∀ i, {j | r i j}.Finite) (k : ℕ) :
    ∃ f : Fin k → ℕ, ∀ a b, a ≠ b → ¬ r (f a) (f b) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun a => a.elim0⟩
  | succ k ih =>
    obtain ⟨f, h⟩ := ih
    obtain ⟨j, hj⟩ := (Set.finite_iUnion fun a => hf (f a)).infinite_compl.nonempty
    have hj' : ∀ a, ¬ r (f a) j := fun a h' => hj (Set.mem_iUnion.2 ⟨a, h'⟩)
    refine ⟨Fin.cons j f, fun a b => ?_⟩
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;> intro hab
    · exact absurd rfl hab
    · exact fun h' => hj' b (hs _ _ h')
    · exact hj' a
    · exact h a b fun e => hab (by rw [e])

variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem pow_mem_Cyc_pow {a z : F} (h : z ∈ Cyc a) (K : ℕ) : z ^ K ∈ Cyc (a ^ K) := by
  have hc : IsClosed {z : F | z ^ K ∈ Cyc (a ^ K)} :=
    (Subgroup.isClosed_topologicalClosure _).preimage (continuous_pow K)
  refine closure_minimal ?_ hc h
  rintro _ ⟨n, rfl⟩
  show (a ^ n) ^ K ∈ Cyc (a ^ K)
  rw [show (a ^ n) ^ K = (a ^ K) ^ n by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]]
  exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ n)

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_pow_mem_Cyc_of_proP (hP : ProP p F) {c d : F} (h : d ∈ Cyc c) (hd : d ≠ 1) : ∃ M, 0 < M ∧ c ^ M ∈ Cyc d := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨N0, h0o, h0n, hd0⟩ := exists_open_normal_not_mem_of_ne_one hd
  obtain ⟨n, hn⟩ := hP N0 h0o h0n
  refine ⟨p ^ n, pow_pos hp.pos n, ?_⟩
  by_contra hc
  obtain ⟨N1, h1o, h1n, hc1⟩ := exists_open_normal_not_mem_closure hc
  have hNo : IsOpen ((N0 ⊓ N1 : Subgroup F) : Set F) := h0o.inter h1o
  obtain ⟨t, ht⟩ := hP (N0 ⊓ N1) hNo inferInstance
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (mk_mem_zpowers_mk_of_mem_cyc (N0 ⊓ N1) hNo h)
  have hm : (c ^ k)⁻¹ * d ∈ N0 ⊓ N1 := QuotientGroup.eq.1 (by simpa using hk)
  have hct : c ^ p ^ t ∈ N0 ⊓ N1 := ht ▸ Subgroup.pow_index_mem _ c
  have hcn : c ^ p ^ n ∈ N0 := hn ▸ Subgroup.pow_index_mem _ c
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1
    (show Int.gcd k (p ^ t : ℕ) ∣ p ^ t from Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _))
  rcases le_or_gt j n with hjn | hjn
  · apply hc1
    set S := Subgroup.closure ({d} ∪ (N1 : Set F))
    have a1 : N1 ≤ S := fun y hy => Subgroup.subset_closure (Or.inr hy)
    have a2 : d ∈ S := Subgroup.subset_closure (Or.inl rfl)
    have a3 : c ^ k ∈ S := by
      have := S.mul_mem a2 (S.inv_mem (a1 hm.2))
      simpa using this
    have a4 : c ^ p ^ j ∈ S := by
      rw [← hj, ← zpow_natCast, Int.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast]
      exact S.mul_mem (S.zpow_mem a3 _) (S.zpow_mem (a1 hct.2) _)
    rw [show p ^ n = p ^ j * p ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hjn], pow_mul]
    exact S.pow_mem a4 _
  · apply hd0
    obtain ⟨w, hw⟩ : ((p ^ n : ℕ) : ℤ) ∣ k :=
      (Int.natCast_dvd_natCast.2 (hj ▸ pow_dvd_pow p hjn.le)).trans (Int.gcd_dvd_left _ _)
    have a3 : c ^ k ∈ N0 := by
      rw [hw, zpow_mul, zpow_natCast]
      exact N0.zpow_mem hcn _
    simpa using N0.mul_mem a3 hm.1

theorem infinitelyManyProcyclicClasses_holds : InfinitelyManyProcyclicClasses p := by
  intro F _ _ _ _ _ _ g a b N U L L' x y hP hS hN hU hNU hL hL' hx hy hdet k
  have hUc : IsClosed (U : Set F) := U.isClosed_of_isOpen hU
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hWn : U.normalCore.Normal := Subgroup.normalCore_normal U
  set K := U.normalCore.index with hK
  have hK0 : (K : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  have hdN : ∀ i : ℕ, x ^ i * y ∈ N := fun i => N.mul_mem (N.pow_mem hx i) hy
  have hval : ∀ l, IsHom p U l → ∀ i : ℕ, l (x ^ i * y) = i * l x + l y := fun l hl i => by
    rw [hl.2 _ (U.pow_mem (hNU hx) i) _ (hNU hy), padicHom_map_pow p hl (hNU hx)]
  have hnz : ∀ i : ℕ, L (x ^ i * y) = 0 → L' (x ^ i * y) = 0 → False := fun i h1 h2 => by
    rw [hval L hL] at h1
    rw [hval L' hL'] at h2
    exact hdet (by linear_combination L x * h2 - L' x * h1)
  have hd1 : ∀ i : ℕ, x ^ i * y ≠ 1 := fun i h =>
    hnz i (by rw [h, padicHom_map_one p hL]) (by rw [h, padicHom_map_one p hL'])
  choose c hdc hc using fun i => exists_mem_cyc_maxCyc p hP (hd1 i)
  have hfin : ∀ i, {j | ConjCyc (c i) (c j)}.Finite := by
    intro i
    choose! t ht using fun j (h : ConjCyc (c i) (c j)) => h
    refine Set.Finite.of_finite_image (f := fun j => (QuotientGroup.mk (t j)⁻¹ : F ⧸ U)) (Set.toFinite _) ?_
    intro j hj j' hj' e
    have hu : t j * (t j')⁻¹ ∈ U := by simpa using QuotientGroup.eq.1 e
    set w := (t j' * c i * (t j')⁻¹) ^ K
    have hwU : w ∈ U := U.normalCore_le (Subgroup.pow_index_mem _ _)
    have hw : Cyc w ≤ U := cyc_le_of_isClosed₂ hUc hwU
    have m1 : (x ^ j' * y) ^ K ∈ Cyc w := pow_mem_Cyc_pow (ht j' hj' ▸ hdc j') K
    have m2 : ((t j * (t j')⁻¹)⁻¹ * (x ^ j * y) * (t j * (t j')⁻¹)⁻¹⁻¹) ^ K ∈ Cyc w := by
      refine pow_mem_Cyc_pow ?_ K
      have := conj_mem_cyc_conj₄ (t j * (t j')⁻¹)⁻¹ (ht j hj ▸ hdc j)
      rwa [show (t j * (t j')⁻¹)⁻¹ * (t j * c i * (t j)⁻¹) * (t j * (t j')⁻¹)⁻¹⁻¹ =
        t j' * c i * (t j')⁻¹ by group] at this
    have v1 : ∀ l, IsHom p U l → l w = 0 → l (x ^ j' * y) = 0 ∧ l (x ^ j * y) = 0 := fun l hl h0 => by
      have e1 := padicHom_eq_zero_on_cyc p hl hw h0 _ m1
      have e2 := padicHom_eq_zero_on_cyc p hl hw h0 _ m2
      have hi := U.inv_mem hu
      rw [padicHom_map_pow p hl (hNU (hdN j'))] at e1
      rw [padicHom_map_pow p hl (U.mul_mem (U.mul_mem hi (hNU (hdN j))) (U.inv_mem hi)),
        hl.2 _ (U.mul_mem hi (hNU (hdN j))) _ (U.inv_mem hi), hl.2 _ hi _ (hNU (hdN j)),
        padicHom_map_inv p hl hi] at e2
      refine ⟨(mul_eq_zero.1 e1).resolve_left hK0, ?_⟩
      linear_combination (mul_eq_zero.1 e2).resolve_left hK0
    have hl : IsHom p U fun z => L' w * L z - L w * L' z :=
      ⟨(continuousOn_const.mul hL.1).sub (continuousOn_const.mul hL'.1), fun a ha b hb => by
        simp only [hL.2 a ha b hb, hL'.2 a ha b hb]; ring⟩
    obtain ⟨e1, e2⟩ := v1 _ hl (by ring)
    simp only [hval L hL, hval L' hL'] at e1 e2
    by_contra hjj
    have hne : ((j : ℤ_[p]) - j') * (L x * L' y - L y * L' x) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 fun h => hjj (Nat.cast_injective h)) (sub_ne_zero.2 hdet)
    have z1 : L w = 0 := (mul_eq_zero.1 (show L w * _ = 0 by
      linear_combination (j' * L x + L y) * e2 - (j * L x + L y) * e1)).resolve_right hne
    have z2 : L' w = 0 := (mul_eq_zero.1 (show L' w * _ = 0 by
      linear_combination (j' * L' x + L' y) * e2 - (j * L' x + L' y) * e1)).resolve_right hne
    exact hnz j (v1 L hL z1).2 (v1 L' hL' z2).2
  obtain ⟨f, hf⟩ := exists_pairwise_not_rel_of_finite (fun i j => ConjCyc (c i) (c j)) (fun _ _ => conjCyc_symm₂) hfin k
  refine ⟨fun a => c (f a), fun a => hc _, hf, fun a => ?_⟩
  obtain ⟨M, hM, h⟩ := exists_pow_mem_Cyc_of_proP p hP (hdc (f a)) (hd1 _)
  exact ⟨M, hM, cyc_le_of_isClosed₂ hN (hdN _) h⟩

end
end AbsoluteGrothendieck.ConfigurationProductFibres.MaximalProcyclicClasses

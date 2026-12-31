import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspCount.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.CuspCount.CuspNumberBound


namespace AbsoluteGrothendieck.W83.C2
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem c2_rank_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hz : z.Alg A) (hM : M.IsFull)
    {N : ℕ} {c : Fin N → Fin X.n} {t : Fin N → X.F} (hD : RepresentsCuspsAtEveryPrime X M.V c t) :
    N ≤ Module.finrank z.G.CC (cuSAtEveryPrime z) + 1 := by
  classical
  obtain ⟨-, N', c', t', hrep, hy⟩ := h.w.cuspCondition₂ X A M.V M.ex.1
  have hNN := c2_le_atEveryPrime hD hrep
  set y : Fin N' → X.F := fun i => (t' i * X.x (c' i) * (t' i)⁻¹) ^
    M.V.relIndex (Cyc (t' i * X.x (c' i) * (t' i)⁻¹)) with hydef
  obtain ⟨hcyc, -, hr⟩ := hy y fun i => rfl
  have hyC : ∀ i, y i ∈ Cyc (t' i * X.x (c' i) * (t' i)⁻¹) ⊓ M.V := fun i => by
    rw [← hcyc i]; exact CoordinateOnTheLine.self_mem_cyc₅ _
  let u : Fin N' → Fin (M.d + 1) → z.G.CC := fun i j => z.G.io (form (z.c j) (M.ab (y i)))
  have hmem : ∀ i, u i ∈ cuSAtEveryPrime z := fun i =>
    Submodule.subset_span ⟨y i, (hyC i).2, ⟨c' i, t' i, (hyC i).1⟩, rfl⟩
  rcases Nat.eq_zero_or_pos N' with h0 | hpos
  · omega
  let i0 : Fin N' := ⟨0, hpos⟩
  have hK : ∀ ρ : Fin N' → z.G.CC, (∑ i, ρ i • u i) = 0 → ∀ i, ρ i = ρ i0 := by
    intro ρ hρ i
    by_cases hi : i = i0
    · rw [hi]
    let r : Fin N' → ℤ_[p] := Pi.single i 1 - Pi.single i0 1
    have hr0 : ∑ k, r k = 0 := by simp [r, Finset.sum_sub_distrib]
    obtain ⟨-, w, hw, hwy⟩ := hr r hr0
    obtain ⟨a, ha⟩ := (algebraicFormsSpan_holds₉_atEveryPrime p h.w X A M z hz).2 w hw (Or.inl hM)
    have h1 : ∀ k, z.G.io (GaussFieldAbelConverse.zc p (r k)) = ∑ j, z.G.io (algebraMap (Qb p) ℂ_[p] (a j)) * u k j := by
      intro k; rw [← hwy k, ha _ (hyC k).2]; simp only [u, map_sum, map_mul]
    have h2 : ∑ k, ρ k * z.G.io (GaussFieldAbelConverse.zc p (r k)) = 0 := by
      simp only [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have e := congrFun hρ j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
      calc ∑ k, ρ k * (z.G.io (algebraMap (Qb p) ℂ_[p] (a j)) * u k j)
          = z.G.io (algebraMap (Qb p) ℂ_[p] (a j)) * ∑ k, ρ k * u k j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [e, mul_zero]
    have hs : ∀ i1, ∑ k, ρ k * z.G.io (GaussFieldAbelConverse.zc p ((Pi.single i1 (1 : ℤ_[p]) : Fin N' → ℤ_[p]) k)) = ρ i1 := by
      intro i1
      rw [Finset.sum_eq_single i1 (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero, map_zero, mul_zero])
        (by simp), Pi.single_eq_same, map_one, map_one, mul_one]
    have h3 : ∑ k, ρ k * z.G.io (GaussFieldAbelConverse.zc p (r k)) = ρ i - ρ i0 := by
      simp only [r, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib, hs]
    exact sub_eq_zero.mp (h3.symm.trans h2)
  have hli : LinearIndependent z.G.CC (fun i : {i // i ∈ Finset.univ.erase i0} => u i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro ρ' hρ' i
    let ρ : Fin N' → z.G.CC := fun k => if hk : k ∈ Finset.univ.erase i0 then ρ' ⟨k, hk⟩ else 0
    have hsum : ∑ k, ρ k • u k = 0 := by
      have e1 : ∑ k, ρ k • u k = ∑ k ∈ Finset.univ.erase i0, ρ k • u k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; simp [ρ]
      have e2 : ∑ k ∈ Finset.univ.erase i0, ρ k • u k =
          ∑ k : {i // i ∈ Finset.univ.erase i0}, ρ' k • u k.1 := by
        rw [← Finset.sum_coe_sort]; exact Finset.sum_congr rfl fun k _ => by simp [ρ, (Finset.mem_erase.mp k.2).1]
      rw [e1, e2, hρ']
    have h1 := hK ρ hsum i.1
    have h2 : ρ i0 = 0 := by simp [ρ]
    have h3 : ρ i.1 = ρ' i := by simp [ρ, (Finset.mem_erase.mp i.2).1]
    rw [← h3, h1, h2]
  have hli' : LinearIndependent z.G.CC
      (fun i : {i // i ∈ Finset.univ.erase i0} => (⟨u i.1, hmem i.1⟩ : cuSAtEveryPrime z)) :=
    LinearIndependent.of_comp (cuSAtEveryPrime z).subtype hli
  have hc := hli'.fintype_card_le_finrank
  rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem c2_main_atEveryPrime (h : InAtEveryPrime p) : CuspClassesSpanDimAndRelationsAtEveryPrime p := by
  intro X A T M z g N c t hF hM hz hg hD
  exact ⟨c2_rank_atEveryPrime h z hz hM hD, fun v hv a ha => c2_rel_atEveryPrime h T z g hF hz hg a ha v hv⟩

end

end AbsoluteGrothendieck.W83.C2

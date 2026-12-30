import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FiniteGeneration
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FamilyImage.ClosedSubrings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClosedGeneratedSubring
open IsLocalRing ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_gens (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] : ∃ S : Set 𝒦.fixingSubgroup, S.Finite ∧
    ∀ {B : Type} [CommRing B] [IsDomain B] [CA.IsCNL B] (x : 𝒦.fixingSubgroup → Mat n B), IsLift x →
      ∀ v : B, v ≠ 0 → v ∈ maximalIdeal B →
        ∀ X : 𝒦.fixingSubgroup → Mat n B, (∀ s, X s ∈ {y : Mat n B | ∀ i j, y i j ∈ maximalIdeal B}) →
          (∀ s i j, (x s - 1) i j = v * X s i j) →
          ∀ Q : Subring B, v ∈ Q → (∀ s ∈ S, ∀ i j, X s i j ∈ Q) →
            ∀ k s i j, ∃ q ∈ Q, X s i j - q ∈ maximalIdeal B ^ k := by
  obtain ⟨S, fS, gen⟩ := P.TatePairingIwasawaCycle.exists_abGens 𝒦
  refine ⟨S, fS, fun {B} _ _ _ x hx v v0 vm X Xm hX Q vQ hS k => ?_⟩
  obtain ⟨c, hc⟩ := exists_shift v0
  induction k with
  | zero => exact fun s i j => ⟨0, Q.zero_mem, by simp⟩
  | succ k ih =>
    intro s i j
    let N : AddSubgroup B := Q.toAddSubgroup ⊔ (maximalIdeal B ^ (k + 1)).toAddSubgroup
    letI : TopologicalSpace (Multiplicative (B ⧸ N)) := ⊥
    haveI : DiscreteTopology (Multiplicative (B ⧸ N)) := ⟨rfl⟩
    let φ : 𝒦.fixingSubgroup → Multiplicative (B ⧸ N) := fun t => .ofAdd (QuotientAddGroup.mk (X t i j))
    have mul : ∀ a b, φ (a * b) = φ a * φ b := fun a b => by
      have e : X (a * b) i j = X a i j + X b i j + v * (X a * X b) i j := mul_left_cancel₀ v0 <| by
        have h : x (a * b) - 1 = (x a - 1) + (x b - 1) + (x a - 1) * (x b - 1) := by rw [hx.mul]; noncomm_ring
        have := congrFun (congrFun h i) j
        simp only [Matrix.add_apply, Matrix.mul_apply, hX] at this ⊢
        rw [this, Finset.mul_sum, mul_add, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun l _ => by ring
      show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
      refine congrArg _ (QuotientAddGroup.eq_iff_sub_mem.2 ?_)
      rw [e, add_sub_cancel_left, Matrix.mul_apply, Finset.mul_sum]
      refine sum_mem fun l _ => ?_
      obtain ⟨q, qQ, hq⟩ := ih a i l
      obtain ⟨q', qQ', hq'⟩ := ih b l j
      rw [show v * (X a i l * X b l j) = v * (q * q') + (v * (X a i l - q) * X b l j + v * (X b l j - q') * q) by ring]
      refine AddSubgroup.mem_sup.2 ⟨_, Q.mul_mem vQ (Q.mul_mem qQ qQ'), _, ?_, rfl⟩
      exact add_mem (Ideal.mul_mem_right _ _ (pow_succ' (maximalIdeal B) k ▸ Ideal.mul_mem_mul vm hq))
        (Ideal.mul_mem_right _ _ (pow_succ' (maximalIdeal B) k ▸ Ideal.mul_mem_mul vm hq'))
    have cont : Continuous φ := by
      refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_)
      filter_upwards [isCont_self_iff.1 (DomainFamilyAlgebra.isCont_mat.1 hx.cont i j) (k + 1 + c) t] with t' ht
      refine congrArg Multiplicative.ofAdd (QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_sup_right (hc (k + 1) _ ?_)))
      rw [mul_sub, ← hX, ← hX, Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_cancel_right]
      exact ht
    have h1 : φ s = 1 := gen ⟨MonoidHom.mk' φ mul, cont⟩
      (fun t m => congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_sup_left (hS t m i j)))) s
    have h2 : X s i j ∈ N := (QuotientAddGroup.eq_zero_iff _).1 (congrArg Multiplicative.toAdd h1)
    obtain ⟨q, hq, e, he, eq⟩ := AddSubgroup.mem_sup.1 h2
    exact ⟨q, hq, by rw [← eq, add_sub_cancel_left]; exact he⟩

end ArtinAllFieldsProofs.ClosedGeneratedSubring

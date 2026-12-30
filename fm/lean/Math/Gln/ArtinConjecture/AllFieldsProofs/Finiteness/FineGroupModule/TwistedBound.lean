import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Bound
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.TwistedCoefficientModule
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta ArtinAllFields.Ch ArtinAllFields.EF.Op.DualOperator ArtinAllFields.Cx.Bd

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R F : Type} [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup F] [Module R F]

omit [Algebra ℤ_[p] R] in
theorem indicator_twist (X : Side p K) (χ : (Af K)ˣ →* Rˣ) (D : Set (GA K n)) (f : GA K n → F) :
    D.indicator (tf X χ f) = tf X χ (D.indicator f) := by
  classical
  funext a
  simp only [Set.indicator_apply, twistFun_apply]
  split_ifs <;> simp

theorem grpFree_tw (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S T : Set (Pl K)} (lS : IsLev p S) (le : S ⊆ T) {Z : Set (Pl K)}
    (hZ : Z ⊆ wild p K) (w : GA K n → Rˣ) {χ : (Af K)ˣ →* Rˣ} (c : IsClassFn T χ) :
    GrpFree p Z (coef T (cong p K n) (piTw X S T χ (piZero X 𝔫 S R F w))) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have fin : B.V.Finite := (finite_wild p K).subset 𝔫.wild
  have back (g : GA K n → F) (hg : g ∈ coef T (cong p K n) (piTw X S T χ (piZero X 𝔫 S R F w))) :
      tf X χ⁻¹ g ∈ coef S (cong p K n) (piZero X 𝔫 S R F w) := by
    rw [← twist_mem_piTw X le c]
    change tf X χ (tf X χ⁻¹ g) ∈ _
    rwa [tf_tf_inv_cancel]
  refine grpFree_of X 𝔫 lS fin hZ (fun g hg => ?_) fun D cD sD g hg => ?_
  · obtain ⟨C, hC, hCf⟩ := cpt X 𝔫 fin (back g hg)
    refine ⟨C, hC, fun a ha => hCf a fun e => ha ?_⟩
    have : tf X χ (tf X χ⁻¹ g) a = 0 := by rw [twistFun_apply, e, smul_zero]
    rwa [tf_tf_inv_cancel] at this
  · have k := cut X 𝔫 fin cD sD (back g hg)
    rw [← twist_mem_piTw X le c] at k
    change tf X χ (D.indicator (tf X χ⁻¹ g)) ∈ _ at k
    rwa [← indicator_twist, tf_tf_inv_cancel] at k

theorem exists_bound_low_tw (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (s : ℕ) : ∃ Bd, ∀ (R F : Type) [CommRing R] [Algebra ℤ_[p] R]
    [AddCommGroup F] [Module R F] (S T : Set (Pl K)) (w : GA K n → Rˣ) (χ : (Af K)ˣ →* Rˣ), (p : R) = 0 → IsLev p S → IsLev p T → S ⊆ T →
    T.ncard ≤ s → IsClassFn T χ →
    ExactAbove (Hyp.low (⟨F, piTw X S T χ (piZero X 𝔫 S R F w), ∅, ∅⟩ : Hyp n R X T)).Ch Bd := by
  obtain ⟨Bd, hBd⟩ := bounded_smooth n s (deg K)
  refine ⟨Bd, fun R F _ _ _ _ S T w χ hp lS lT le hs c => ?_⟩
  obtain ⟨v, hv⟩ := X.nonempty.1
  have nil : IsNilpotent (p : R) := ⟨1, by simp [hp]⟩
  have := hBd p K R F X T lT nil hs le_rfl (cong p K n) (piTw X S T χ (piZero X 𝔫 S R F w)) v isLv_congruence_group
    (grpFree_tw X 𝔫 lS le (Set.singleton_subset_iff.2 (X.nonempty.2.1 hv)) w c) ∅ (Or.inl rfl)
  show ExactAbove (X.sys (coef T (cong p K n) (piTw X S T χ (piZero X 𝔫 S R F w))) (X.allow T ⟨∅, ∅⟩)).Ch Bd
  rw [allow_empty]
  exact this

theorem exists_bound_high_tw (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (pos : n ≠ 0) (R F : Type) [CommRing R] [Algebra ℤ_[p] R]
    [AddCommGroup F] [Module R F] (S T : Set (Pl K)) (w : GA K n → Rˣ) (χ : (Af K)ˣ →* Rˣ) (hp : (p : R) = 0) (lS : IsLev p S)
    (lT : IsLev p T) (le : S ⊆ T) (c : IsClassFn T χ) :
    ∃ b, ExactAbove ((⟨F, piTw X S T χ (piZero X 𝔫 S R F w), ∅, ∅⟩ : Hyp n R X T).high 1 {true}).Ch b := by
  obtain ⟨b, hb⟩ := control_smooth n T.ncard (deg K)
  have nil : IsNilpotent (p : R) := ⟨1, by simp [hp]⟩
  exact ⟨b, hb p K R F X T lT nil le_rfl le_rfl (piTw X S T χ (piZero X 𝔫 S R F w)) (grpFree_tw X 𝔫 lS le X.nonempty.2.1 w c)
    ⟨∅, ∅⟩ true pos (by simp [IsProper]) rfl⟩

end ArtinAllFieldsProofs.FineGroupModule

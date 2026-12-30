import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Basic
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.ParabolicInduction
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.CharacterTwist
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.TwistedCoefficientModule
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Ind ArtinAllFields.Zeta ArtinAllFields.Ch ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Cx.Lc

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem tw_triv (X : Side p K) {R : Type} [CommRing R] {T : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ} (sχ : IsLocallyConstant (χ ∘ part T)) :
    ∃ k : ℕ, ∀ x ∈ cong k.factorial K n, twChr T X χ x = 1 := by
  have lu : IsLocallyConstant (twChr T X χ (N := n)) := sχ.comp_continuous (ArtinAllFields.Cx.Lc.continuous_cls (N := n) X)
  obtain ⟨k, hk⟩ := ArtinAllFields.Cx.BorelIwasawa.tower.small _ (lu.eventually_eq 1)
  exact ⟨k, fun x m => (hk x m).trans (map_one _)⟩

variable (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (R F : Type) [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup F] [Module R F] [Module.Free R F] {S T : Set (Pl K)} {w : GA K n → Rˣ} (χ : (Af K)ˣ →* Rˣ) (c : IsClassFn T χ)
  (lS : IsLev p S) (lT : IsLev p T) (le : S ⊆ T)
  (mul : ∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, w (a * b) = w a * w b)
  (sm : ∃ U ∈ nhds 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U → w a = 1) (q : ℕ) [NeZero q]
include c lS lT le mul sm

theorem isIndAt_piTw : IsIndAt T (piTw X S T χ (piZero X 𝔫 S R F w)) (piGrp X 𝔫 lS T)
    (piChr X 𝔫 lS mul T * (twChr T X χ).comp (piGrp X 𝔫 lS T).subtype) :=
  isIndAt_twist X (isIndAt_pi X 𝔫 lS mul sm le (F := F)) (lc_classFn c) fun f => mem_piTw X S T χ _ f

theorem piTw_triv : ∃ j : ℕ, ∀ h : piGrp X 𝔫 lS T, (h : GA K n) ∈ cong j.factorial K n →
    (piChr X 𝔫 lS mul T * (twChr T X χ).comp (piGrp X 𝔫 lS T).subtype) h = 1 := by
  obtain ⟨m, t1⟩ := pi_triv X 𝔫 lS mul sm (T := T)
  obtain ⟨k, t2⟩ := tw_triv X (n := n) (lc_classFn c)
  refine ⟨max m k, fun h hv => ?_⟩
  have a1 : (h : GA K n) ∈ cong m.factorial K n := cong_anti (Nat.factorial_dvd_factorial (le_max_left m k)) hv
  have a2 : (h : GA K n) ∈ cong k.factorial K n := cong_anti (Nat.factorial_dvd_factorial (le_max_right m k)) hv
  rw [MonoidHom.mul_apply, t1 h a1, MonoidHom.comp_apply, Subgroup.coe_subtype, t2 _ a2, mul_one]

theorem deforms_tw : FrameConstruction.Deforms q (⟨F, piTw X S T χ (piZero X 𝔫 S R F w), ∅, ∅⟩ : Hyp n R X T) := by
  obtain ⟨j, triv⟩ := piTw_triv X 𝔫 R χ c lS lT le mul sm
  have : NeZero j.factorial := ⟨j.factorial_ne_zero⟩
  exact deforms_gen _ (isIndAt_piTw X 𝔫 R F χ c lS lT le mul sm) isOpen_cong isCompact_cong triv (exists_high X lT _)

theorem deforms_ext_tw : FrameConstruction.Deforms q ((⟨F, piTw X S T χ (piZero X 𝔫 S R F w), ∅, ∅⟩ : Hyp n R X T).ext q) := by
  obtain ⟨j, triv⟩ := piTw_triv X 𝔫 R χ c lS lT le mul sm
  have : NeZero j.factorial := ⟨j.factorial_ne_zero⟩
  have : Module.Projective (Cyc R q) ((⟨F, piTw X S T χ (piZero X 𝔫 S R F w), ∅, ∅⟩ : Hyp n R X T).ext q).W :=
    inferInstanceAs (Module.Projective (Cyc R q) (Cyc R q ⊗[R] F))
  exact deforms_gen (A := Cyc R q) _ (isIndAt_ext q (isIndAt_piTw X 𝔫 R F χ c lS lT le mul sm)) isOpen_cong isCompact_cong
    (fun h m => by rw [MonoidHom.comp_apply, triv h m, map_one]) (exists_high X lT _)

end ArtinAllFieldsProofs.FineGroupModule

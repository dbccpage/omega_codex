import Gln.ArtinConjecture.AllFieldsProofs.Operators.WildBoundarySums.Basic
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Local
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.WildPlaceContraction
open ArtinAllFields.EF.Op
open ArtinSoluble.C.Rec (Pole)
open ArtinSoluble.L.Loc (Curve Model Z2)
open scoped Weak
set_option linter.unusedSectionVars false

theorem det_rad {B : Type} [CommRing B] {a b : ℕ} (m : Matrix (Fin a) (Fin b) B) : (rad m).det = 1 := by
  ext; simp [rad, tri, blk]

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L]
  (F : Model 𝔈 L) (s : Bool) {a b : ℕ} [NeZero a] [NeZero b]

def Kills (e : Pole p (F.Idx (a + b)) → Witt p) : Prop := ∀ t t', IsTerm F s t t' → ∑' α, (e α : ℂ_[p]) * t α = 0

theorem summable_term (e : Pole p (F.Idx (a + b)) → Witt p) {t t'} (ht : IsTerm F s t t') :
    Summable fun α => (e α : ℂ_[p]) * t α := by
  obtain ⟨T, -, -, -, -, -, rfl, -⟩ := ht
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun α => (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (WittRing.norm_le _))) ((tendsto_norm_zero (E := ℂ_[p])).comp ?_))
  exact ArtinSoluble.C.Rec.M.tendsto _

theorem isRow_add {β} {γ e : Pole p (F.Idx (a + b)) → Witt p} (hγ : IsRow F s β γ) (he : Kills F s e) :
    IsRow F s β (γ + e) := fun t t' ht => by
  have : (fun α => ((γ + e) α : ℂ_[p]) * t α) = fun α => (γ α : ℂ_[p]) * t α + (e α : ℂ_[p]) * t α :=
    funext fun α => by simp only [Pi.add_apply, Subring.coe_add]; ring
  rw [this, (summable_term F s γ ht).tsum_add (summable_term F s e ht), hγ t t' ht, he t t' ht, add_zero]

variable {G : Type} [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G] {E : ArtinSoluble.L.Edge p G} (S : ArtinSoluble.L.Vec.Site L E)
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ]
  [Algebra (Z2 p) Λ] [Algebra (Witt p) Λ] [Agree p Λ] {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈)
  (root : ∃ ζ : L, IsPrimitiveRoot ζ p)
include Q root

theorem wSum_witt_smul_mu_zero {e : Pole p (F.Idx (a + b)) → Witt p} (he : Kills F s e) {f : GL (Fin (a + b)) L → ArtinSoluble.L.Edge.𝔸 Λ E}
    (hf : IsCont (ArtinSoluble.L.Edge.𝕀 Λ E) f) (inv : RadInv f) :
    HasAdicSumModPowers (fun α => algebraMap (Witt p) Λ (e α) • mu F s S Λ f α) 0 := by
  obtain ⟨γ, hγ, -⟩ := exists_gamma F s a b Q
  have β : Pole p (F.Idx a) × Pole p (F.Idx b) := (⟨fun _ => 1, fun _ => one_pos⟩, ⟨fun _ => 1, fun _ => one_pos⟩)
  have κ := isKappa F s a b S Λ Q root
  have h1 := κ.eq β (γ β) (hγ β) f hf inv
  have h2 := κ.eq β (γ β + e) (isRow_add F s (hγ β) he) f hf inv
  rw [wSum_iff_hasSum] at h1 h2 ⊢
  have := h2.sub h1
  simp only [sub_self, Pi.add_apply, map_add, add_smul, add_sub_cancel_left] at this
  exact this

section Bd
variable {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Algebra (Witt p) Λ]
  [CommRing A] [Algebra Λ A] (𝔟 : Bd Λ A L) {χ : Lˣ →* Aˣ} (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u)
include hχ

theorem formalSum_witt_smul_mu_zero {e : Pole p (F.Idx (a + b)) → Witt p} (he : Kills F s e) {f : GL (Fin (a + b)) L → A}
    (hf : ArtinSoluble.L.Loc.IsCc f) (inv : RadInv f) :
    FSum Λ (fun α => algebraMap (Witt p) Λ (e α) • 𝔟.mu F s χ f α) 0 := by
  set h : GL (Fin (a + b)) L → A := fun g => ↑(𝔟.char g.det / χ g.det) • f g with hh
  have sh : ArtinAllFields.Cx.Lc.IsSch Set.univ h := ArtinAllFieldsProofs.FiniteSubmoduleSum.isSchwartz_twist 𝔟 hχ hf
  have hinv : ∀ m ∈ radInt L a b, ∀ g, h (rad m * g) = h g := fun m hm g => by
    simp only [hh, map_mul, det_rad, one_mul, inv m hm g]
  have each : ∀ w ∈ sh.finite.toFinset,
      FSum Λ (fun α => algebraMap (Witt p) Λ (e α) • (ArtinAllFieldsProofs.FiniteSubmoduleSum.bdMeas 𝔟 F s α (h ⁻¹' {w}) • w)) 0 := by
    intro w _
    by_cases w0 : w = 0
    · simpa [w0] using ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_zero₃ (Λ := Λ) (ι := Pole p (F.Idx (a + b))) (M := A)
    have t := sh.fibre w0
    have W := wSum_witt_smul_mu_zero F s 𝔟.S 𝔟.Λ₀ Q root he (f := fun x => if x ∈ h ⁻¹' {w} then 1 else 0)
      (IsCont.of_isSchwartz (ArtinAllFields.Cx.Lc.IsSch.ite t 1)) (fun m hm g => by simp only [Set.mem_preimage, Set.mem_singleton_iff, hinv m hm g])
    have := ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_map_linear (ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_map_of_wSum 𝔟 W) (LinearMap.mulRight Λ w)
    rw [map_zero, map_zero] at this
    refine ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_congr₂ this fun α => ?_
    rw [ArtinAllFieldsProofs.FiniteSubmoduleSum.bd_witt, mu, adic_ite ((isMeas F s (a + b) 𝔟.S 𝔟.Λ₀).dist α) t, mul_one, LinearMap.mulRight_apply]
    simp only [ArtinAllFieldsProofs.FiniteSubmoduleSum.bdMeas, Function.comp_apply, smul_eq_mul, Algebra.smul_def, mul_assoc]
  have := ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_finset_sum₃ _ each
  rw [Finset.sum_const_zero] at this
  refine ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_congr₂ this fun α => ?_
  rw [← Finset.smul_sum, ArtinAllFieldsProofs.FiniteSubmoduleSum.mu_eq_integral_boundaryMeasure]
  exact congrArg _ (sh.integ_eq (ArtinAllFieldsProofs.FiniteSubmoduleSum.dist_bdMeas 𝔟 F s α).empty)

end Bd

end ArtinAllFieldsProofs.WildPlaceContraction

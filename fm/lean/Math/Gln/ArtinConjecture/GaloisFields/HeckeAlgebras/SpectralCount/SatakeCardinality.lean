import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralCount.HeckeOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.HeckeData
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
open ArtinGalois.UnitaryFormCount ArtinGalois.DC
noncomputable section
namespace ArtinGaloisProofs.B3spec

section per
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}
  {A : UnitaryTraceComparison.Arch N (E := k) B}

def Pσ (F : Frame N B C S) (l : HighestWeightDatum A) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w))
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (w : Pl k) (σ : Rp (GLv (Fin N) w)) : Prop :=
  (w ∈ S → LocalJacquetLanglandsComponent π w σ ∧ IsUnramifiedTwist σ (σ₀ w)) ∧ ∀ hw : w ∉ S, conjPlace k w ≠ w → Comp t1 π (F.ψ w hw) σ

def σf (F : Frame N B C S) (l : HighestWeightDatum A) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w))
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) : ∀ w : Pl k, Rp (GLv (Fin N) w) := fun w =>
  if h : ∃ σ, Pσ F l σ₀ π w σ then h.choose else σ₀ w

theorem σf_spec (F : Frame N B C S) (l : HighestWeightDatum A) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w)) {d : ℕ}
    (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ) {w₁ : Pl k} (h₁ : w₁ ∉ S) (m : ℕ) (θ : GLv (Fin N) w₁ → ℂ) (hθ1 : θ 1 = 1)
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (hπ : ConstA l π)
    (hne : ∃ φ ∈ LevelEquivariantHom F l Λ h₁ m θ π, φ ≠ 0)
    (hty : ∀ π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), ConstA l π → ∀ φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), φ ≠ 0 →
      (∀ v, φ v ∈ π) → (∀ u ∈ F.K, (∀ w ∉ S, prG C w u = 1) → ∀ v, act t1 u (φ v) = φ (Λ u *ᵥ v)) →
      ∀ w ∈ S, ∃ σ' : Rp (GLv (Fin N) w), LocalJacquetLanglandsComponent π w σ' ∧ IsUnramifiedTwist σ' (σ₀ w))
    (hex : ∀ w (hw : w ∉ S), conjPlace k w ≠ w → ∃ σ : Rp (GLv (Fin N) w), Comp t1 π (F.ψ w hw) σ)
    (w : Pl k) : Pσ F l σ₀ π w (σf F l σ₀ π w) := by
  have hE : ∃ σ, Pσ F l σ₀ π w σ := by
    by_cases hwS : w ∈ S
    · obtain ⟨φ, hφ, hφ0⟩ := hne
      obtain ⟨σ', h1, h2⟩ := hty π hπ φ hφ0 hφ.1 (fun u hu hoff v => by
        have hp1 : prG C w₁ u = 1 := hoff w₁ h₁
        have hiw : splitPlaceProjection C (F.ψ w₁ h₁) u = 1 := by simp [DefiniteUnitaryGroup.splitPlaceProjection, hp1]
        rw [hφ.2 u hu (by rw [hiw]; exact one_mem _) v, hiw, hθ1, one_smul]) w hwS
      exact ⟨σ', fun _ => ⟨h1, h2⟩, fun hw => absurd hwS hw⟩
    · by_cases hs : conjPlace k w ≠ w
      · obtain ⟨σ, hσ⟩ := hex w hwS hs
        exact ⟨σ, fun h => absurd h hwS, fun hw _ => hσ⟩
      · exact ⟨σ₀ w, fun h => absurd h hwS, fun hw h => absurd h hs⟩
  have : σf F l σ₀ π w = hE.choose := dif_pos hE
  rw [this]; exact hE.choose_spec

theorem reps_ex (w : Pl k) (g : GLv (Fin N) w) : ∃ J, DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) g J :=
  DefiniteUnitaryGroup.exists_isReps _ SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact g

theorem isReps_rp₂ (w : Pl k) (g : GLv (Fin N) w) : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) g (rp w g) := by
  have h := reps_ex w g
  have : rp w g = h.choose := dif_pos h
  rw [this]; exact h.choose_spec

end per
section hk
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}
  {A : UnitaryTraceComparison.Arch N (E := k) B}

theorem exists_ne_zero_fixed_vector (F : Frame N B C S) (l : HighestWeightDatum A) {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ) {w₁ : Pl k} (h₁ : w₁ ∉ S)
    (m : ℕ) (θ : GLv (Fin N) w₁ → ℂ) (hθ1 : θ 1 = 1) (hΛ : ∀ g, (∀ w ∈ S, prG C w g = 1) → Λ g = 1)
    (hspl : ∀ w ∈ S, conjPlace k w ≠ w ∧ conjPlace k w ∈ S) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ))
    (hne : ∃ φ ∈ LevelEquivariantHom F l Λ h₁ m θ π, φ ≠ 0) {w : Pl k} (hw : w ∉ S) (hw1 : w₁ ≠ w) (hw2 : w₁ ≠ conjPlace k w) :
    ∃ F₀ ∈ π, F₀ ≠ 0 ∧ ∀ u ∈ F.K ⊓ LocalUnitarySubgroup₂ B C w, act t1 u F₀ = F₀ := by
  obtain ⟨φ, hφ, hφ0⟩ := hne
  obtain ⟨v, hv⟩ := ne_zero_app hφ0
  exact ⟨φ v, hφ.1 v, hv, fun u hu => act_homU_apply_eq_of_mem_inf F l Λ h₁ m θ π hθ1 hΛ hspl hφ hw hw1 hw2 hu v⟩

theorem ne_c {w₁ w : Pl k} (h : w ≠ conjPlace k w₁) : w₁ ≠ conjPlace k w := fun e => h (by rw [e, AutomorphyLiftingStatement.cPl_cPl])

theorem top_eig (hH : HeckeP) (F : Frame N B C S) (l : HighestWeightDatum A) (hU : UnitaryLift.Unr k) (hOdd : Odd N) (h1N : 1 < N)
    (hD : Datum B N C S) (hHy : ∀ w, conjPlace k w = w → Hyp B N C w (F.K ⊓ LocalUnitarySubgroup₂ B C w))
    (p : ℕ) (w₀ : Pl k) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w)) {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ)
    {w₁ : Pl k} (h₁ : w₁ ∉ S) (m : ℕ) (θ : GLv (Fin N) w₁ → ℂ) (hθ1 : θ 1 = 1)
    (hΛ : ∀ g, (∀ w ∈ S, prG C w g = 1) → Λ g = 1)
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (hπ : ConstA l π) (hne : ∃ φ ∈ LevelEquivariantHom F l Λ h₁ m θ π, φ ≠ 0)
    (hpσ : ∀ w, Pσ F l σ₀ π w (σf F l σ₀ π w)) (b : Pl k × ℕ) (hb : IsAdmissibleHeckeIndex (N := N) (S := S) p w₀ w₁ b)
    (x : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (hx : x ∈ Submodule.span ℂ (LevelEquivariantHom F l Λ h₁ m θ π)) :
    HeckeOperatorLinearMap F w₀ b x = ev0 w₀ (σf F l σ₀ π) b • CoeFunLinearMap x := by
  obtain ⟨hbS, hsp, hb1, hb1c, hbN, -⟩ := hb
  have HH := hH k B N C S A F l hU hOdd h1N hD hHy
  obtain ⟨-, H2⟩ := HH π hπ b.1 hbS hsp
  have hfix := exists_ne_zero_fixed_vector F l Λ h₁ m θ hθ1 hΛ hD.spl π hne hbS (Ne.symm hb1) (ne_c hb1c)
  obtain ⟨-, -, heig⟩ := H2 (σf F l σ₀ π b.1) ((hpσ b.1).2 hbS hsp) hfix
  induction hx using Submodule.span_induction with
  | mem φ hφ =>
    funext v
    show ArtinGalois.DC.Top F w₀ b φ v = ev0 w₀ (σf F l σ₀ π) b • φ v
    have hv : ∀ u ∈ F.K ⊓ LocalUnitarySubgroup₂ B C b.1, act t1 u (φ v) = φ v :=
      fun u hu => act_homU_apply_eq_of_mem_inf F l Λ h₁ m θ π hθ1 hΛ hD.spl hφ hbS (Ne.symm hb1) (ne_c hb1c) hu v
    have hR := isReps_rp₂ b.1 (tg (N := N) w₀ b.1 b.2)
    unfold ArtinGalois.DC.Top ev0
    rw [dif_pos hbS]
    by_cases h0 : b.1 = w₀
    · rw [if_pos h0]
      have ht : tg (N := N) w₀ b.1 b.2 = (UnitaryTraceFormula.tk b.1 N b.2)⁻¹ := if_pos h0
      rw [ht] at hR ⊢
      exact (heig (φ v) (hφ.1 v) hv b.2 hbN _).2 hR
    · rw [if_neg h0]
      have ht : tg (N := N) w₀ b.1 b.2 = UnitaryTraceFormula.tk b.1 N b.2 := if_neg h0
      rw [ht] at hR ⊢
      exact (heig (φ v) (hφ.1 v) hv b.2 hbN _).1 hR
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, map_smul, hx, smul_comm]

theorem sph_card (hH : HeckeP) (F : Frame N B C S) (l : HighestWeightDatum A) (hU : UnitaryLift.Unr k) (hOdd : Odd N) (h1N : 1 < N)
    (hD : Datum B N C S) (hHy : ∀ w, conjPlace k w = w → Hyp B N C w (F.K ⊓ LocalUnitarySubgroup₂ B C w))
    (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w)) {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ)
    {w₁ : Pl k} (h₁ : w₁ ∉ S) (m : ℕ) (θ : GLv (Fin N) w₁ → ℂ) (hθ1 : θ 1 = 1)
    (hΛ : ∀ g, (∀ w ∈ S, prG C w g = 1) → Λ g = 1)
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (hπ : ConstA l π) (hne : ∃ φ ∈ LevelEquivariantHom F l Λ h₁ m θ π, φ ≠ 0)
    (hpσ : ∀ w, Pσ F l σ₀ π w (σf F l σ₀ π w)) (w : Pl k) (hw : w ∉ S) (hsp : conjPlace k w ≠ w) (hw1 : w ≠ w₁)
    (hw1c : w ≠ conjPlace k w₁) : (σf F l σ₀ π w).Sph ∧ Multiset.card (AutomorphicTensorProduct.sat (σf F l σ₀ π w)) = N := by
  have HH := hH k B N C S A F l hU hOdd h1N hD hHy
  obtain ⟨-, H2⟩ := HH π hπ w hw hsp
  have hfix := exists_ne_zero_fixed_vector F l Λ h₁ m θ hθ1 hΛ hD.spl π hne hw (Ne.symm hw1) (ne_c hw1c)
  obtain ⟨h1, h2, -⟩ := H2 (σf F l σ₀ π w) ((hpσ w).2 hw hsp) hfix
  exact ⟨h1, h2⟩

theorem card_satake_eq_of_split (hH : HeckeP) (F : Frame N B C S) (l : HighestWeightDatum A) (hU : UnitaryLift.Unr k) (hOdd : Odd N) (h1N : 1 < N)
    (hD : Datum B N C S) (hHy : ∀ w, conjPlace k w = w → Hyp B N C w (F.K ⊓ LocalUnitarySubgroup₂ B C w))
    (π₀ : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (σ₀ : ∀ w : Pl k, Rp (GLv (Fin N) w)) {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B C →* WeilDeligneTheory.Mat d ℂ)
    (hΛ : ∀ g, (∀ w ∈ S, prG C w g = 1) → Λ g = 1) (hCst : Cst F l π₀ σ₀)
    (hφ₀ : ∃ φ₀ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), φ₀ ≠ 0 ∧ (∀ v, φ₀ v ∈ π₀) ∧
      ∀ u ∈ F.K, ∀ v, act t1 u (φ₀ v) = φ₀ (Λ u *ᵥ v))
    (w : Pl k) (hw : w ∉ S) (hsp : conjPlace k w ≠ w) : Multiset.card (AutomorphicTensorProduct.sat (σ₀ w)) = N := by
  have HH := hH k B N C S A F l hU hOdd h1N hD hHy
  obtain ⟨-, H2⟩ := HH π₀ hCst.1 w hw hsp
  obtain ⟨φ₀, hne, hin, heq⟩ := hφ₀
  obtain ⟨v, hv⟩ := ne_zero_app hne
  have hfix : ∃ F₀ ∈ π₀, F₀ ≠ 0 ∧ ∀ u ∈ F.K ⊓ LocalUnitarySubgroup₂ B C w, act t1 u F₀ = F₀ := by
    refine ⟨φ₀ v, hin v, hv, fun u hu => ?_⟩
    have hL : Λ u = 1 := hΛ u (fun x hx => prG_eq_one_of_mem_Gv hu.2 x (fun e => hw (e ▸ hx)) (fun e => by
      have := (hD.spl x hx).2
      rw [e, AutomorphyLiftingStatement.cPl_cPl] at this
      exact hw this))
    rw [heq u hu.1 v, hL, Matrix.one_mulVec]
  exact (H2 (σ₀ w) (hCst.2.2.1 w hw hsp) hfix).2.1

end hk
end ArtinGaloisProofs.B3spec

import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Filter IsLocalRing
namespace ArtinAllFieldsProofs.BoxDecompositionLift
open ArtinAllFields.EF.Op

variable {Λ M ι : Type} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup M] [Module Λ M]

theorem formalSum_congr {x x' : ι → M} {y : M} (h : FSum Λ x y) (e : ∀ i, x i = x' i) : FSum Λ x' y := by
  rwa [← funext e]

theorem formalSum_zero₂ : FSum Λ (fun _ : ι => (0 : M)) 0 :=
  ⟨⊥, Submodule.fg_bot, fun n => Eventually.of_forall fun s => by simp⟩

theorem formalSum_add₂ {x x' : ι → M} {y y' : M} (h : FSum Λ x y) (h' : FSum Λ x' y') : FSum Λ (x + x') (y + y') := by
  obtain ⟨B, hB, hx⟩ := h
  obtain ⟨B', hB', hx'⟩ := h'
  refine ⟨B ⊔ B', hB.sup hB', fun n => ((hx n).and (hx' n)).mono fun s hs => ?_⟩
  have e : y + y' - ∑ i ∈ s, (x + x') i = (y - ∑ i ∈ s, x i) + (y' - ∑ i ∈ s, x' i) := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]; abel
  rw [e]
  exact add_mem (Submodule.smul_mono le_rfl le_sup_left hs.1) (Submodule.smul_mono le_rfl le_sup_right hs.2)

theorem formalSum_zsmul (z : ℤ) {x : ι → M} {y : M} (h : FSum Λ x y) : FSum Λ (fun i => z • x i) (z • y) := by
  obtain ⟨B, hB, hx⟩ := h
  refine ⟨B, hB, fun n => (hx n).mono fun s hs => ?_⟩
  rw [← Finset.smul_sum, ← smul_sub]
  exact Submodule.smul_of_tower_mem _ z hs

theorem formalSum_finset_sum₂ {κ : Type} (t : Finset κ) {x : κ → ι → M} {y : κ → M} (h : ∀ j ∈ t, FSum Λ (x j) (y j)) :
    FSum Λ (fun i => ∑ j ∈ t, x j i) (∑ j ∈ t, y j) := by
  induction t using Finset.induction_on with
  | empty => simpa using (formalSum_zero₂ (Λ := Λ) (M := M) (ι := ι))
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    have := formalSum_add₂ (h j (Finset.mem_insert_self j t)) (ih fun j' hj' => h j' (Finset.mem_insert_of_mem hj'))
    refine formalSum_congr this fun i => ?_
    simp [Finset.sum_insert hj]

variable [IsNoetherianRing Λ]

theorem eq_zero_of_mem_pow (B : Submodule Λ M) (hB : B.FG) {z : M} (h : ∀ n : ℕ, z ∈ maximalIdeal Λ ^ n • B) : z = 0 := by
  have : Module.Finite Λ B := Module.Finite.iff_fg.2 hB
  have hz : z ∈ B := by simpa using h 0
  have key := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := B) (maximalIdeal Λ) (maximalIdeal.isMaximal Λ).ne_top
  have : (⟨z, hz⟩ : B) ∈ ⨅ i, maximalIdeal Λ ^ i • (⊤ : Submodule Λ B) := by
    refine Submodule.mem_iInf _ |>.2 fun n => ?_
    have hm : z ∈ (maximalIdeal Λ ^ n • (⊤ : Submodule Λ B)).map B.subtype := by
      rw [Submodule.map_smul'', Submodule.map_subtype_top]; exact h n
    obtain ⟨w, hw, hwz⟩ := hm
    have : w = ⟨z, hz⟩ := Subtype.ext hwz
    rwa [← this]
  rw [key] at this
  simpa using this

theorem formalSum_unique₂ {x : ι → M} {y y' : M} (h : FSum Λ x y) (h' : FSum Λ x y') : y = y' := by
  obtain ⟨B, hB, hx⟩ := h
  obtain ⟨B', hB', hx'⟩ := h'
  refine sub_eq_zero.1 (eq_zero_of_mem_pow (B ⊔ B') (hB.sup hB') fun n => ?_)
  obtain ⟨s, hs, hs'⟩ := ((hx n).and (hx' n)).exists
  have e : y - y' = (y - ∑ i ∈ s, x i) - (y' - ∑ i ∈ s, x i) := by abel
  rw [e]
  exact sub_mem (Submodule.smul_mono le_rfl le_sup_left hs) (Submodule.smul_mono le_rfl le_sup_right hs')

theorem eq_zero_of_formalSum_zero {y : M} (h : FSum Λ (fun _ : ι => (0 : M)) y) : y = 0 :=
  formalSum_unique₂ h formalSum_zero₂

end ArtinAllFieldsProofs.BoxDecompositionLift

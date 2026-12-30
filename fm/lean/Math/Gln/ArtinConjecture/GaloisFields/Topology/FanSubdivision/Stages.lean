import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.DerivedSubdivisionFan

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.FanDerivedSubdivision
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def avg (τ : Finset E) : E := ((τ.card : ℝ)⁻¹) • ∑ v ∈ τ, v

theorem avg_pos {τ : Finset E} (h : τ.Nonempty) : Pos τ (avg τ) :=
  ⟨fun _ => ((τ.card : ℝ)⁻¹), fun _ _ => inv_pos.2 (Nat.cast_pos.2 h.card_pos),
    by simp [avg, Finset.smul_sum]⟩

theorem avg_mem {τ : Finset E} {X : Set E} (hX : Convex ℝ X) (h : τ.Nonempty)
    (hτ : ∀ v ∈ τ, v ∈ X) : avg τ ∈ X := by
  unfold avg
  rw [Finset.smul_sum]
  refine hX.sum_mem (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) ?_ hτ
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 h.card_pos.ne')

theorem convex_cl (H : Finset E) : Convex ℝ {x | MemClosedCone H x} := by
  intro x hx y hy a c ha hc _
  exact (MemClosedCone.smul hx ha).add (MemClosedCone.smul hy hc)

theorem hull_cl {H : Finset E} {v : E} (hv : v ∈ convexHull ℝ (↑H : Set E)) : MemClosedCone H v :=
  convexHull_min (fun u hu => cl_of_mem (Finset.mem_coe.1 hu)) (convex_cl H) hv

def car (𝒜 : Set (Finset E)) (x : E) : Finset E :=
  if h : ∃ H ∈ 𝒜, Pos H x then h.choose else ∅

theorem carrier_eq_of_pos {Ω : Set E} {𝒜 : Set (Finset E)} (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) {H : Finset E}
    (hH : H ∈ 𝒜) {x : E} (hx : Pos H x) : car 𝒜 x = H := by
  have h : ∃ H ∈ 𝒜, Pos H x := ⟨H, hH, hx⟩
  rw [car, dif_pos h]
  exact hA.uniq hΩ h.choose_spec.1 hH h.choose_spec.2 hx

def cr (𝒜 : Set (Finset E)) (ρ : Finset E) : Finset E := car 𝒜 (avg ρ)

def Up (𝒜 : Set (Finset E)) (n : E → ℕ) (s : ℕ) (ρ : Finset E) : Prop :=
  ∃ v ∈ cr 𝒜 ρ, s + 1 ≤ n v

def K (𝒜 : Set (Finset E)) (n : E → ℕ) : ℕ → Set (Finset E)
  | 0 => 𝒜
  | s + 1 => RelativeDerivedSubdivision (K 𝒜 n s) (Up 𝒜 n s) avg

def Spec (𝒜 𝒦 : Set (Finset E)) : Prop :=
  ∀ ρ ∈ 𝒦, cr 𝒜 ρ ∈ 𝒜 ∧ (∀ v ∈ ρ, v ∈ convexHull ℝ (↑(cr 𝒜 ρ) : Set E)) ∧
    ∀ x, Pos ρ x → Pos (cr 𝒜 ρ) x

variable {Ω : Set E} {𝒜 : Set (Finset E)}

theorem Spec.mono (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) {𝒦 : Set (Finset E)} (hK : SetFan Ω 𝒦)
    (P : Spec 𝒜 𝒦) {τ τ' : Finset E} (hτ : τ ∈ 𝒦) (hτ' : τ' ∈ 𝒦) (hs : τ ⊆ τ') :
    cr 𝒜 τ ⊆ cr 𝒜 τ' := by
  obtain ⟨m, -, p⟩ := P τ hτ
  obtain ⟨m', h', -⟩ := P τ' hτ'
  have hp := p _ (avg_pos (hK.ne τ hτ))
  have hc : MemClosedCone (cr 𝒜 τ') (avg τ) :=
    hull_cl (avg_mem (convex_convexHull ℝ _) (hK.ne τ hτ) fun v hv => h' v (hs hv))
  obtain ⟨D, hD, hDs, hDp⟩ := hA.support m' subset_rfl hc (hK.pos_ne hΩ hτ (avg_pos (hK.ne τ hτ)))
  rw [← hA.uniq hΩ hD m hDp hp]
  exact hDs

theorem stage (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) (n : E → ℕ) :
    ∀ s, SetFan Ω (K 𝒜 n s) ∧ Spec 𝒜 (K 𝒜 n s) := by
  intro s
  induction s with
  | zero =>
    refine ⟨hA, fun ρ hρ => ?_⟩
    have e : cr 𝒜 ρ = ρ := carrier_eq_of_pos hΩ hA hρ (avg_pos (hA.ne ρ hρ))
    rw [e]
    exact ⟨hρ, fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.2 hv), fun x hx => hx⟩
  | succ s ih =>
    obtain ⟨F, P⟩ := ih
    have C : Ctx Ω (K 𝒜 n s) (Up 𝒜 n s) avg := by
      refine ⟨hΩ, F, fun τ hτ hU τ' hτ' hs => ?_, fun τ hτ _ => avg_pos (F.ne τ hτ)⟩
      obtain ⟨v, hv, hnv⟩ := hU
      exact ⟨v, Spec.mono hΩ hA F P hτ hτ' hs hv, hnv⟩
    refine ⟨C.setFan, ?_⟩
    rintro _ ⟨hne, σ, l, h, rfl⟩
    have hT := h.top_mem hne
    obtain ⟨m, hh, hp⟩ := P _ hT
    obtain ⟨hσ, hl⟩ := h.sub_top
    have e : cr 𝒜 (S avg σ l) = cr 𝒜 (top σ l) :=
      carrier_eq_of_pos hΩ hA m (hp _ (C.pos_top h (avg_pos hne)))
    rw [e]
    refine ⟨m, fun v hv => ?_, fun x hx => hp x (C.pos_top h hx)⟩
    have hv' := hv
    unfold S at hv'
    rcases Finset.mem_union.1 hv' with hv' | hv'
    · exact hh v (hσ hv')
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv')
      exact avg_mem (convex_convexHull ℝ _) (F.ne d (h.mem d hd).1) fun u hu => hh u (hl d hd hu)

end ArtinGaloisProofs.FanDerivedSubdivision

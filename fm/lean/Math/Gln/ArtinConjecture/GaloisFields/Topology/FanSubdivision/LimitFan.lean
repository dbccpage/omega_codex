import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.Stages

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.FanDerivedSubdivision
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Set E} {𝒜 : Set (Finset E)}

theorem cr_S_eq_cr_top (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) (n : E → ℕ) (s : ℕ) {σ : Finset E}
    {l : List (Finset E)} (h : Rep (K 𝒜 n s) (Up 𝒜 n s) σ l) (hne : (S avg σ l).Nonempty) :
    cr 𝒜 (S avg σ l) = cr 𝒜 (top σ l) := by
  obtain ⟨F, P⟩ := stage hΩ hA n s
  have C : Ctx Ω (K 𝒜 n s) (Up 𝒜 n s) avg := by
    refine ⟨hΩ, F, fun τ hτ hU τ' hτ' hs => ?_, fun τ hτ _ => avg_pos (F.ne τ hτ)⟩
    obtain ⟨v, hv, hnv⟩ := hU
    exact ⟨v, Spec.mono hΩ hA F P hτ hτ' hs hv, hnv⟩
  obtain ⟨m, -, hp⟩ := P _ (h.top_mem hne)
  exact carrier_eq_of_pos hΩ hA m (hp _ (C.pos_top h (avg_pos hne)))

theorem keep (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) (n : E → ℕ) (s : ℕ) {ρ : Finset E}
    (hρ : ρ ∈ K 𝒜 n s) (hU : ¬ Up 𝒜 n s ρ) : ρ ∈ K 𝒜 n (s + 1) :=
  ⟨(stage hΩ hA n s).1.ne ρ hρ, ρ, [], ⟨Or.inr ⟨hρ, hU⟩, List.Pairwise.nil, by simp, by simp⟩,
    (S_nil _ _).symm⟩

theorem back (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) (n : E → ℕ) (s : ℕ) {ρ : Finset E}
    (hρ : ρ ∈ K 𝒜 n (s + 1)) (hU : ¬ Up 𝒜 n s ρ) : ρ ∈ K 𝒜 n s := by
  obtain ⟨hne, σ, l, h, rfl⟩ := hρ
  rcases l with _ | ⟨τ, l⟩
  · rw [S_nil] at hne ⊢
    rcases h.base with rfl | ⟨hσ, -⟩
    · exact absurd hne (by simp)
    · exact hσ
  · exfalso
    apply hU
    unfold Up
    rw [cr_S_eq_cr_top hΩ hA n s h hne]
    exact h.head.2.1

def MaxOverSimplex (n : E → ℕ) (H : Finset E) : ℕ := H.sup n

theorem stable (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) (n : E → ℕ) {ρ : Finset E} :
    ∀ k, ρ ∈ K 𝒜 n (MaxOverSimplex n (cr 𝒜 ρ) + k) ↔ ρ ∈ K 𝒜 n (MaxOverSimplex n (cr 𝒜 ρ)) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    have hU : ¬ Up 𝒜 n (MaxOverSimplex n (cr 𝒜 ρ) + k) ρ := by
      rintro ⟨v, hv, hnv⟩
      have := Finset.le_sup (f := n) hv
      unfold MaxOverSimplex at hnv
      omega
    exact ⟨fun h => back hΩ hA n _ h hU, fun h => keep hΩ hA n _ h hU⟩

theorem stable' (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) (n : E → ℕ) {ρ : Finset E} {s : ℕ}
    (hs : MaxOverSimplex n (cr 𝒜 ρ) ≤ s) : ρ ∈ K 𝒜 n s ↔ ρ ∈ K 𝒜 n (MaxOverSimplex n (cr 𝒜 ρ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  exact stable hΩ hA n k

def Lim (𝒜 : Set (Finset E)) (n : E → ℕ) : Set (Finset E) := {ρ | ρ ∈ K 𝒜 n (MaxOverSimplex n (cr 𝒜 ρ))}

theorem stage_simplex_carrier_eq_of_pos (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) (n : E → ℕ) {ρ H : Finset E} {s : ℕ}
    (hρ : ρ ∈ K 𝒜 n s) (hH : H ∈ 𝒜) {x : E} (hx : Pos ρ x) : Pos H x → cr 𝒜 ρ = H := by
  intro hHx
  obtain ⟨F, P⟩ := stage hΩ hA n s
  obtain ⟨m, -, hp⟩ := P ρ hρ
  exact hA.uniq hΩ m hH (hp x hx) hHx

theorem lim_setFan (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) (n : E → ℕ) : SetFan Ω (Lim 𝒜 n) := by
  have F := fun s => (stage hΩ hA n s).1
  have P := fun s => (stage hΩ hA n s).2
  refine ⟨fun ρ hρ => (F _).ne ρ hρ, fun ρ hρ => (F _).sub ρ hρ, fun ρ hρ => (F _).li ρ hρ, ?_, ?_, ?_⟩
  · intro ρ hρ D hD hne
    have hDK := (F _).down ρ hρ D hD hne
    have hm : MaxOverSimplex n (cr 𝒜 D) ≤ MaxOverSimplex n (cr 𝒜 ρ) :=
      Finset.sup_mono (Spec.mono hΩ hA (F _) (P _) hDK hρ hD)
    exact (stable' hΩ hA n hm).1 hDK
  · intro x hx
    obtain ⟨H, ⟨hH, hxH⟩, -⟩ := hA.cover x hx
    obtain ⟨ρ, ⟨hρ, hxρ⟩, hu⟩ := (F (MaxOverSimplex n H)).cover x hx
    have e := stage_simplex_carrier_eq_of_pos hΩ hA n hρ hH hxρ hxH
    refine ⟨ρ, ⟨show ρ ∈ K 𝒜 n (MaxOverSimplex n (cr 𝒜 ρ)) by rw [e]; exact hρ, hxρ⟩, ?_⟩
    rintro ρ' ⟨hρ', hxρ'⟩
    have e' := stage_simplex_carrier_eq_of_pos hΩ hA n hρ' hH hxρ' hxH
    have hρ'' : ρ' ∈ K 𝒜 n (MaxOverSimplex n (cr 𝒜 ρ')) := hρ'
    rw [e'] at hρ''
    exact hu ρ' ⟨hρ'', hxρ'⟩
  · intro x hx
    obtain ⟨N0, hN0, hfin⟩ := hA.locfin x hx
    have hl : ∀ A, ∃ N ∈ nhds x, {ρ | ρ ∈ K 𝒜 n (MaxOverSimplex n A) ∧ ∃ y ∈ N, MemClosedCone ρ y}.Finite :=
      fun A => (F (MaxOverSimplex n A)).locfin x hx
    choose NN hNN hfinN using hl
    set Φ := {A | A ∈ 𝒜 ∧ ∃ y ∈ N0, MemClosedCone A y} with hΦ
    refine ⟨N0 ∩ ⋂ A ∈ Φ, NN A, Filter.inter_mem hN0 ((Filter.biInter_mem hfin).2 fun A _ => hNN A),
      (hfin.biUnion fun A _ => hfinN A).subset ?_⟩
    rintro ρ ⟨hρ, y, hy, hc⟩
    have hcr := P _ ρ hρ
    have hcA : cr 𝒜 ρ ∈ Φ := ⟨hcr.1, y, hy.1, cl_trans (fun v hv => hull_cl (hcr.2.1 v hv)) hc⟩
    exact Set.mem_biUnion hcA ⟨hρ, y, Set.mem_iInter₂.1 hy.2 _ hcA, hc⟩

end ArtinGaloisProofs.FanDerivedSubdivision

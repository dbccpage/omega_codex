import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isCoc_map_one₂ {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] {ψ : V →* Rˣ}
    {φ : V → R} (h : IsCoc ψ φ) : φ 1 = 0 := by
  have e := h.2 1 1
  rw [mul_one, map_one, Units.val_one, one_mul] at e
  linear_combination -e

theorem isCoc_map_inv₂ {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] {ψ : V →* Rˣ}
    {φ : V → R} (h : IsCoc ψ φ) (v : V) : φ v⁻¹ = -((ψ v⁻¹ : R) * φ v) := by
  have e := h.2 v⁻¹ v
  rw [inv_mul_cancel, isCoc_map_one₂ h] at e
  linear_combination -e

variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] {g : ℕ} {s : Gen g 0 → V}

theorem sh_nat (hP : ProP p V) (hs : Pres p s) {R R' : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [CommRing R'] [TopologicalSpace R'] [IsTopologicalRing R'] [T2Space R']
    [CompactSpace R'] (π : R' →+* R) (hπ : Continuous π) (ψ' : V →* R'ˣ) (ψ : V →* Rˣ)
    (h : ∀ v, π (ψ' v) = ψ v) (z : V) :
    ∃ c : Gen g 0 → R', (∀ φ, IsCoc ψ' φ → φ z = (φ ∘ s) ⬝ᵥ c) ∧ ∀ γ, IsCoc ψ γ → γ z = (γ ∘ s) ⬝ᵥ (π ∘ c) := by
  classical
  let Q : V → (Gen g 0 → R') → Prop := fun z c =>
    (∀ φ, IsCoc ψ' φ → φ z = (φ ∘ s) ⬝ᵥ c) ∧ ∀ γ, IsCoc ψ γ → γ z = (γ ∘ s) ⬝ᵥ (π ∘ c)
  have hsm : ∀ (a : R') (c : Gen g 0 → R'), π ∘ (a • c) = π a • (π ∘ c) := fun a c => by
    funext j; simp
  have had : ∀ c c' : Gen g 0 → R', π ∘ (c + c') = π ∘ c + π ∘ c' := fun c c' => by
    funext j; simp
  let H : Subgroup V :=
    { carrier := {z | ∃ c, Q z c}
      one_mem' := ⟨0, fun φ hφ => by rw [isCoc_map_one₂ hφ, dotProduct_zero], fun γ hγ => by
        rw [isCoc_map_one₂ hγ, show π ∘ (0 : Gen g 0 → R') = 0 from funext fun _ => map_zero π, dotProduct_zero]⟩
      mul_mem' := by
        rintro a b ⟨c, h1, h2⟩ ⟨c', h1', h2'⟩
        refine ⟨c + (ψ' a : R') • c', fun φ hφ => ?_, fun γ hγ => ?_⟩
        · rw [hφ.2, h1 φ hφ, h1' φ hφ, dotProduct_add, dotProduct_smul, smul_eq_mul]
        · rw [hγ.2, h2 γ hγ, h2' γ hγ, had, hsm, h, dotProduct_add, dotProduct_smul, smul_eq_mul]
      inv_mem' := by
        rintro a ⟨c, h1, h2⟩
        refine ⟨(-(ψ' a⁻¹ : R')) • c, fun φ hφ => ?_, fun γ hγ => ?_⟩
        · rw [isCoc_map_inv₂ hφ, h1 φ hφ, dotProduct_smul, smul_eq_mul, neg_mul]
        · rw [isCoc_map_inv₂ hγ, h2 γ hγ, hsm, map_neg, h, dotProduct_smul, smul_eq_mul, neg_mul] }
  have hcl : IsClosed {x : V × (Gen g 0 → R') | Q x.1 x.2} := by
    have e : {x : V × (Gen g 0 → R') | Q x.1 x.2} =
        (⋂ φ : {φ // IsCoc ψ' φ}, {x | φ.1 x.1 = (φ.1 ∘ s) ⬝ᵥ x.2}) ∩
          ⋂ γ : {γ // IsCoc ψ γ}, {x | γ.1 x.1 = (γ.1 ∘ s) ⬝ᵥ (π ∘ x.2)} := by
      ext x
      simp only [Q, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
    rw [e]
    refine (isClosed_iInter fun φ => isClosed_eq (φ.2.1.comp continuous_fst) ?_).inter
      (isClosed_iInter fun γ => isClosed_eq (γ.2.1.comp continuous_fst) ?_)
    · exact continuous_finset_sum _ fun j _ => continuous_const.mul ((continuous_apply j).comp continuous_snd)
    · exact continuous_finset_sum _ fun j _ =>
        continuous_const.mul (hπ.comp ((continuous_apply j).comp continuous_snd))
  have hH : IsClosed (H : Set V) := by
    have e : (H : Set V) = Prod.fst '' {x : V × (Gen g 0 → R') | Q x.1 x.2} := by
      ext z
      exact ⟨fun ⟨c, hc⟩ => ⟨(z, c), hc, rfl⟩, fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩⟩
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ hcl
  have h1 : Subgroup.closure (Set.range s) ≤ H := (Subgroup.closure_le H).2 (by
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, fun φ _ => by simp, fun γ _ => ?_⟩
    have : π ∘ (Pi.single j 1 : Gen g 0 → R') = Pi.single j 1 := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    rw [this]; simp)
  exact closure_minimal h1 hH (surfaceDuality_generators_dense p V g 0 s hP hs z)

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover

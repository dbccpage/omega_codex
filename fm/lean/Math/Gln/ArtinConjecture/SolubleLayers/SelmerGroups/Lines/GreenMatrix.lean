import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers

namespace ArtinSoluble.MatRep
open Matrix Lines Charts

variable {p : ℕ} [Fact p.Prime] {A A' R R' ι ι' ν : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A']
  [IsAdicComplete (IsLocalRing.maximalIdeal A') A'] [CommRing R] [CommRing R'] [Algebra A R]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ν] [DecidableEq ν]
  {E : ImagQuad p} {K : LimitField p} {ρ : MatRep K.toSubgroup ν R} {S Z : Set (Place p)} {Q : ι → Marked p}
  {ℓ : ι → ν → R}

theorem green_eq {G : Matrix ι ι R} (h : ρ.lineSpace A S Z Q ℓ = graph ∅ G) : ρ.green A S Z Q ℓ = G := by
  have H : ∃ G, ρ.lineSpace A S Z Q ℓ = graph ∅ G := ⟨G, h⟩
  rw [green, dif_pos H]; exact graph_injective _ (H.choose_spec.symm.trans h)

namespace Lined

theorem isUnit_galVec_inl (h : ρ.Lined A E S Z Q ℓ) : IsUnit (ρ.galVec A S Z Q ℓ Sum.inl) ↔ IsUnit (ρ.selmerDetGenerator A S Z) := by
  rw [← Ideal.span_singleton_eq_top, ← Ideal.span_singleton_eq_top, h.rep.span_selDet h.bal, h.selIdeal_eq]

theorem lineSpace_eq_green (h : ρ.Lined A E S Z Q ℓ) (hΞ : IsUnit (ρ.selmerDetGenerator A S Z)) :
    ρ.lineSpace A S Z Q ℓ = graph ∅ (ρ.green A S Z Q ℓ) := by
  obtain ⟨G, a, -⟩ := h.exists_chart (J := ∅) (by rwa [chartCoordinate_empty, h.isUnit_galVec_inl])
  rwa [green_eq a]

theorem galVec_eq_green (h : ρ.Lined A E S Z Q ℓ) (hΞ : IsUnit (ρ.selmerDetGenerator A S Z)) :
    ρ.galVec A S Z Q ℓ = ρ.galVec A S Z Q ℓ Sum.inl • pluckerVector₂ (frame ∅ (ρ.green A S Z Q ℓ)) := by
  obtain ⟨G, a, b⟩ := h.exists_chart (J := ∅) (by rwa [chartCoordinate_empty, h.isUnit_galVec_inl])
  rwa [green_eq a, ← chartCoordinate_empty]

theorem galVec_eq_mul_principalMinor (h : ρ.Lined A E S Z Q ℓ) (hΞ : IsUnit (ρ.selmerDetGenerator A S Z)) (J : Finset ι) :
    ρ.galVec A S Z Q ℓ (sel J) = ρ.galVec A S Z Q ℓ Sum.inl * pminor (ρ.green A S Z Q ℓ) J := by
  rw [← pluckerVector₂_frame_empty]; exact congrFun (h.galVec_eq_green hΞ) _

theorem exists_greenClass (h : ρ.Lined A E S Z Q ℓ) (hΞ : IsUnit (ρ.selmerDetGenerator A S Z)) (w : ι) :
    ∃ k ∈ ρ.selmerCocyclesTrivialOn A (S ∪ (Q w).w.prime K) Z, ℓ w ⬝ᵥ k (inK K (Q w).τ) = 1 := by
  obtain ⟨k, hk, e⟩ := ((h.comp (Function.Embedding.punit w : Unit ↪ ι)).lineSpace_eq_green hΞ).ge (frame_mulVec_mem _ _ 1)
  rw [show primes K (Q ∘ (Function.Embedding.punit w : Unit ↪ ι)) = (Q w).w.prime K from Set.iUnion_const ((Q w).w.prime K)] at hk
  exact ⟨k, hk, (congrFun e (.inl ())).trans (by simp [mulVec])⟩

theorem green_apply (h : ρ.Lined A E S Z Q ℓ) (hΞ : IsUnit (ρ.selmerDetGenerator A S Z)) {w : ι} {k : K.toSubgroup → ν → R}
    (hk : k ∈ ρ.selmerCocyclesTrivialOn A (S ∪ (Q w).w.prime K) Z) (h1 : ℓ w ⬝ᵥ k (inK K (Q w).τ) = 1) (z : ι) :
    ρ.green A S Z Q ℓ z w = ℓ z ⬝ᵥ k (inK K (Q z).φ) := by
  have le : S ∪ (Q w).w.prime K ⊆ S ∪ primes K Q := fun _ a => a.imp_right fun a => Set.mem_iUnion.2 ⟨w, a⟩
  have m : sf K Q ℓ k ∈ ρ.lineSpace A S Z Q ℓ := ⟨k, ⟨IsContCocycle.anti hk.1 (inertiaOff_anti le), hk.2⟩, rfl⟩
  have := mem_graph'.1 ((h.lineSpace_eq_green hΞ).le m) z
  rw [Fintype.sum_eq_single w fun i hi => ?_] at this
  · simpa [h1] using this.symm
  · simp [hk.1.unr _ (τ_mem_inertiaOff (h.new.deep i) fun a => a.elim (h.new.not_mem i)
      fun ⟨g, hg, e⟩ => hi (h.new.inj _ _ g hg e).symm)]

theorem green_comp (h : ρ.Lined A E S Z Q ℓ) (hΞ : IsUnit (ρ.selmerDetGenerator A S Z)) (e : ι' ↪ ι) :
    ρ.green A S Z (Q ∘ e) (ℓ ∘ e) = (ρ.green A S Z Q ℓ).submatrix e e := by
  ext z w
  obtain ⟨k, hk, h1⟩ := h.exists_greenClass hΞ (e w)
  exact ((h.comp e).green_apply hΞ hk h1 z).trans (h.green_apply hΞ hk h1 (e z)).symm

theorem green_map [Algebra A' R'] (h : ρ.Lined A E S Z Q ℓ) (hΞ : IsUnit (ρ.selmerDetGenerator A S Z)) (f : R →+* R')
    (j : A →+* A') [IsLocalHom j] (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) :
    (ρ.map f).green A' S Z Q (fun i => f ∘ ℓ i) = (ρ.green A S Z Q ℓ).map f := by
  have h' := h.map f j hf
  have hΞ' : IsUnit ((ρ.map f).selmerDetGenerator A' S Z) := by
    rw [← Ideal.span_singleton_eq_top] at hΞ ⊢
    rw [h'.rep.span_selDet h.bal, h.rep.selmerDetIdeal_map h.bal j f hf, ← h.rep.span_selDet h.bal, hΞ, Ideal.map_top]
  ext z w
  obtain ⟨k, hk, h1⟩ := h.exists_greenClass hΞ w
  rw [Matrix.map_apply, h.green_apply hΞ hk h1, f.map_dotProduct]
  refine h'.green_apply hΞ' (k := fun g => f ∘ k g) ⟨⟨fun g g' => ?_, ?_, fun g hg => ?_⟩, fun v hv => ?_⟩
    (by rw [← f.map_dotProduct, h1, map_one]) z
  · ext; simp [hk.1.mul, f.map_mulVec]
  · algebraize [f, j, f.comp (algebraMap A R)]
    have : IsScalarTower A R R' := .of_algebraMap_eq fun _ => rfl
    have : IsScalarTower A A' R' := .of_algebraMap_eq hf
    exact .pi fun i => ((hk.1.cont.apply i).algebraMap R').extend (IsCont.jacobson_le j)
  · simp [hk.1.unr g hg]
  · obtain ⟨x, hx⟩ := hk.2 v hv
    exact ⟨f ∘ x, fun g hg => by ext; simp [hx g hg, f.map_mulVec]⟩

end Lined
end ArtinSoluble.MatRep

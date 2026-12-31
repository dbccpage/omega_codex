import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Arrangement.PartialFractions
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Arrangement.Cech
namespace ArtinAllFields.SphereSpectrum.PerfectRings.Arr.Valid
open Module
open ArtinSoluble.Z.K (cob ExactAt)
variable {E V k A ι : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Field k] [CommRing A] [Algebra k A] {𝒜 : Arr E V k A} (h : 𝒜.Valid)
  {u : ι → V} {n : ℕ} {X : Set V → Subalgebra k A}
include h

theorem isMayerVietoris_arrangement (hX : X = 𝒜.ArrangementSubalgebra ∨ X = 𝒜.R) : ArrangementCech.IsMayerVietoris E fun S => (X S).toSubmodule := by
  obtain ⟨m, ins, le⟩ : Monotone X ∧ (∀ v S, X (insert v S) = X S ⊔ 𝒜.K v) ∧ ∀ S, 𝒜.R S ≤ X S := by
    rcases hX with rfl | rfl
    exacts [⟨fun _ _ => ArrangementCech.arrangementFunctions_mono, fun _ _ => ArrangementCech.Oh_insert_eq_sup, fun _ => ArrangementCech.R_le⟩, ⟨fun _ _ => ArrangementCech.R_mono, fun _ _ => ArrangementCech.R_insert, fun _ => le_rfl⟩]
  refine ⟨fun _ _ l => ArrangementCech.up (m l), fun S v hv a => ?_, fun S v w hS => ?_, fun S v w d f hf => ?_⟩
  · rw [ins]; exact ArrangementCech.up (sup_le le_rfl ((h.K_smul a v).trans ((ArrangementCech.K_le hv).trans (le S))))
  · simp only [ins]; exact ArrangementCech.fay_identity h 1 ((ArrangementCech.K_le (by rwa [one_smul])).trans (le S))
  · rcases hX with rfl | rfl
    exacts [ArrangementCech.mem_Oh_of_mem_insert_of_mem_insert h d hf.1 hf.2, ArrangementCech.rational h hf.1 (ArrangementCech.mem_Oh_of_mem_insert_of_mem_insert h d (ArrangementCech.R_le hf.1) (ArrangementCech.R_le hf.2))]

theorem exists_isPoleRemoval (b : Basis (Fin n) E V) : ∃ ρ, ∀ X, X = 𝒜.ArrangementSubalgebra ∨ X = 𝒜.R → ArrangementCech.IsPoleRemoval b ρ fun S => (X S).toSubmodule := by
  choose ρ H using fun j => ArrangementCech.exists_ret h (v := b j) (ξ := b.coord j) (by simp)
  exact ⟨ρ, fun X hX j S hS => H j X hX S (hS.trans (Set.image_subset_iff.2 fun i (hi : i ≠ j) => by simp [hi]))⟩

theorem excision (ne : ∀ i, u i ≠ 0) (sp : Submodule.span E (.range u) = ⊤) (r : ℕ) : ExactAt (cech 𝒜.ArrangementSubalgebra u) (cech 𝒜.R u) r := by
  intro c c1 c2
  obtain ⟨b, e, he⟩ := ArrangementCech.exists_basis sp
  obtain ⟨ρ, R⟩ := h.exists_isPoleRemoval b
  obtain ⟨d, d1, d2⟩ := ArrangementCech.main (h.isMayerVietoris_arrangement (.inl rfl)) (h.isMayerVietoris_arrangement (.inr rfl)) (fun _ => ArrangementCech.up ArrangementCech.R_le) ne b e he (R _ (.inl rfl)) (R _ (.inr rfl))
    c c1 c2 fun _ m => ArrangementCech.top_le h b m
  exact ⟨d, fun s _ => d1 s, d2⟩

theorem depth (hX : X = 𝒜.ArrangementSubalgebra ∨ X = 𝒜.R) (ne : ∀ i, u i ≠ 0) (sp : Submodule.span E (.range u) = ⊤) {r : ℕ} (hr : r ≠ finrank E V) :
    ExactAt (cech X u) (fun _ => {0}) r := by
  intro c c1 c2
  obtain ⟨b, e, he⟩ := ArrangementCech.exists_basis sp
  obtain ⟨ρ, R⟩ := h.exists_isPoleRemoval b
  obtain ⟨d, d1, d2⟩ := ArrangementCech.main (h.isMayerVietoris_arrangement hX) ArrangementCech.isMayerVietoris_bot bot_le ne b e he (R _ hX) (by simp [ArrangementCech.IsPoleRemoval]) c c1 c2 (absurd · hr)
  exact ⟨d, fun s _ => d1 s, d2⟩

theorem mem_lower (b : Basis (Fin n) E V) {f : A} (mem : f ∈ 𝒜.R (.range b)) (z : f ∈ lower 𝒜.ArrangementSubalgebra b) : f ∈ lower 𝒜.R b := by
  obtain ⟨ρ, R⟩ := h.exists_isPoleRemoval b
  exact ArrangementCech.lower_inj (h.isMayerVietoris_arrangement (.inl rfl)).mono (h.isMayerVietoris_arrangement (.inr rfl)).mono (R _ (.inl rfl)) (R _ (.inr rfl)) mem .univ (by simpa [lower] using z)

theorem exact_of_lower (hX : X = 𝒜.ArrangementSubalgebra ∨ X = 𝒜.R) (ne : ∀ i, u i ≠ 0) (b : Basis (Fin n) E V) (e : Fin n → ι) (he : ∀ i, u (e i) = b i) {c : List ι → A}
    (mem : ∀ s, s.length = n → c s ∈ cech X u s) (cl : ∀ s, s.length = n + 1 → cob c s = 0) (z : c (.ofFn e) ∈ lower 𝒜.ArrangementSubalgebra b) :
    ∃ c' : List ι → A, (∀ s, c' s ∈ cech X u s) ∧ ∀ s, s.length = n → c s = cob c' s := by
  obtain ⟨ρ, R⟩ := h.exists_isPoleRemoval b
  obtain ⟨d, d1, d2⟩ := ArrangementCech.main (h.isMayerVietoris_arrangement hX) ArrangementCech.isMayerVietoris_bot bot_le ne b e he (R _ hX) (by simp [ArrangementCech.IsPoleRemoval]) c mem cl fun _ m =>
    Submodule.mem_sup_right (by rcases hX with rfl | rfl; exacts [z, h.mem_lower b m z])
  exact ⟨d, d1, fun s l => sub_eq_zero.1 (d2 s l)⟩

end ArtinAllFields.SphereSpectrum.PerfectRings.Arr.Valid

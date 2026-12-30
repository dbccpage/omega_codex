import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PowerSeriesRetract.Presentation
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.FiniteVariableRetract
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA
variable {O : Type} [CommRing O] [IsCNL O] {σ τ : Type}

theorem exists_retract (e : σ → τ) (he : Function.Injective e) (f : Ser O σ →ₐ[O] Ser O τ) (hf : ∀ a, f (Ser.X O a) = Ser.X O (e a))
    (𝔠 : Ideal (Ser O σ)) (I : Ideal (Ser O τ)) [IsCNL (Ser O σ ⧸ 𝔠)] [IsCNL (Ser O τ ⧸ I)] (hc : 𝔠 ≤ I.comap f) :
    ∃ (F : Finset τ) (πσ : Ser O σ →ₐ[O] Ser O σ) (πτ : Ser O τ →ₐ[O] Ser O τ),
      πτ.comp f = f.comp πσ ∧ (∀ c, c - πσ c ∈ 𝔠) ∧ (∀ r, r - πτ r ∈ I) ∧ (∀ b ∈ F, πτ (Ser.X O b) = Ser.X O b) ∧
        ∀ r, πτ r ∈ (Ser.ev O (fun b : F => Ser.X O (b : τ)) : Ser O F →ₐ[O] Ser O τ).range := by
    classical
    have hc𝔠 : 𝔠 ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
    have hcI : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
    obtain ⟨t, -, ht⟩ := Pres.exists_pres I ∅
    obtain ⟨s, hs0, hs⟩ := Pres.exists_pres 𝔠 (t.preimage e fun _ _ _ _ h => he h)
    have hq : ∀ a : σ, ∃ x : MvPowerSeries s O,
        Ser.X O a - SerAux.inc O s x ∈ 𝔠 ∧ (a ∈ s → SerAux.inc O s x = Ser.X O a) := by
      intro a
      by_cases h : a ∈ s
      · exact ⟨MvPowerSeries.X ⟨a, h⟩, by rw [SerAux.inc_X, sub_self]; exact zero_mem _, fun _ => SerAux.inc_X _⟩
      · obtain ⟨x, hx⟩ := hs (Ser.X O a)
        exact ⟨x, hx, fun h' => absurd h' h⟩
    choose q hq using hq
    have hQm : ∀ a, SerAux.inc O s (q a) ∈ IsLocalRing.maximalIdeal (Ser O σ) := fun a =>
      (Submodule.sub_mem_iff_right _ (Ser.X_mem a)).1 (IsLocalRing.le_maximalIdeal hc𝔠 (hq a).1)
    let πσ : Ser O σ →ₐ[O] Ser O σ := Ser.ev O fun a => SerAux.inc O s (q a)
    have hπσ : ∀ a, πσ (Ser.X O a) = SerAux.inc O s (q a) := Ser.ev_X hQm
    let F : Finset τ := s.image e ∪ t
    let E : Ser O F →ₐ[O] Ser O τ := Ser.ev O (fun b : F => Ser.X O (b : τ))
    have hE : ∀ b : F, E (Ser.X O b) = Ser.X O (b : τ) := Ser.ev_X fun b => Ser.X_mem _
    have hp : ∀ b : τ, ∃ y : Ser O τ, Ser.X O b - y ∈ I ∧ (∀ a, e a = b → y = f (SerAux.inc O s (q a))) ∧
        (b ∈ F → y = Ser.X O b) ∧ y ∈ E.range := by
      intro b
      by_cases h : ∃ a, e a = b
      · obtain ⟨a, rfl⟩ := h
        refine ⟨f (SerAux.inc O s (q a)), ?_, fun a' h' => by rw [he h'], fun hb => ?_, ?_⟩
        · rw [← hf, ← map_sub]; exact hc (hq a).1
        · have ha : a ∈ s := by
            rcases Finset.mem_union.1 hb with hb | hb
            · obtain ⟨a', ha', h'⟩ := Finset.mem_image.1 hb
              exact he h' ▸ ha'
            · exact hs0 (Finset.mem_preimage.2 hb)
          rw [(hq a).2 ha, hf]
        · exact Pres.mem_range F (f.comp (SerAux.inc O s))
            (fun i => ⟨e i, Finset.mem_union_left _ (Finset.mem_image_of_mem e i.2)⟩)
            (fun i => by rw [AlgHom.comp_apply, SerAux.inc_X, hf]) (q a)
      · by_cases hb : b ∈ t
        · exact ⟨Ser.X O b, by rw [sub_self]; exact zero_mem _, fun a h' => absurd ⟨a, h'⟩ h, fun _ => rfl,
            ⟨Ser.X O ⟨b, Finset.mem_union_right _ hb⟩, hE _⟩⟩
        · obtain ⟨y, hy⟩ := ht (Ser.X O b)
          refine ⟨SerAux.inc O t y, hy, fun a h' => absurd ⟨a, h'⟩ h, fun hF => ?_,
            Pres.mem_range F (SerAux.inc O t) (fun i => ⟨i, Finset.mem_union_right _ i.2⟩) (fun i => SerAux.inc_X i) y⟩
          rcases Finset.mem_union.1 hF with hF | hF
          · obtain ⟨a, -, h'⟩ := Finset.mem_image.1 hF
            exact absurd ⟨a, h'⟩ h
          · exact absurd hF hb
    choose P hP using hp
    have hPm : ∀ b, P b ∈ IsLocalRing.maximalIdeal (Ser O τ) := fun b =>
      (Submodule.sub_mem_iff_right _ (Ser.X_mem b)).1 (IsLocalRing.le_maximalIdeal hcI (hP b).1)
    let πτ : Ser O τ →ₐ[O] Ser O τ := Ser.ev O P
    have hπτ : ∀ b, πτ (Ser.X O b) = P b := Ser.ev_X hPm
    refine ⟨F, πσ, πτ, ?_, fun c => ?_, fun r => ?_, fun b hb => ?_, fun r => ?_⟩
    · exact Ser.hom_ext _ _ fun a => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, hf, hπτ, hπσ, (hP (e a)).2.1 a rfl]
    · exact Ser.sub_mem (AlgHom.id O (Ser O σ)) πσ (fun a => by rw [AlgHom.id_apply, hπσ]; exact (hq a).1) c
    · exact Ser.sub_mem (AlgHom.id O (Ser O τ)) πτ (fun b => by rw [AlgHom.id_apply, hπτ]; exact (hP b).1) r
    · rw [hπτ]; exact (hP b).2.2.1 hb
    · choose p' hp' using fun b => (AlgHom.mem_range E).1 (hP b).2.2.2
      have hp'm : ∀ b, p' b ∈ IsLocalRing.maximalIdeal (Ser O F) := fun b => by
        have k := hPm b
        rw [← hp' b, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at k
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact fun u => k (u.map E)
      have key : πτ = E.comp (Ser.ev O p') := Ser.hom_ext _ _ fun b => by
        rw [AlgHom.comp_apply, Ser.ev_X hp'm, hp' b, hπτ]
      exact ⟨Ser.ev O p' r, by rw [key]; rfl⟩

end ArtinAllFieldsProofs.FiniteVariableRetract

import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.DeepFibre
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

section twist
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem unrTw_of_iso {σ τ : LocalCorrespondence.Irr x n} (h : LocalCorrespondence.Irr.Iso σ τ) : ArtinGalois.AutomorphicHeckeAnalysis.UnrTw σ τ :=
  ⟨1, fun z _ => rfl, h⟩

theorem unrTw_symm {σ τ : LocalCorrespondence.Irr x n} (h : ArtinGalois.AutomorphicHeckeAnalysis.UnrTw σ τ) : ArtinGalois.AutomorphicHeckeAnalysis.UnrTw τ σ := by
  obtain ⟨χ, hχ, e, he⟩ := h
  refine ⟨χ⁻¹, fun z hz => by simp [hχ z hz], e.symm, fun g b => ?_⟩
  have := he g (e.symm b)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [this, LinearEquiv.map_smul, LinearEquiv.symm_apply_apply, smul_smul]
  simp

theorem unrTw_trans {σ τ ρ : LocalCorrespondence.Irr x n} (h : ArtinGalois.AutomorphicHeckeAnalysis.UnrTw σ τ) (h' : ArtinGalois.AutomorphicHeckeAnalysis.UnrTw τ ρ) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnrTw σ ρ := by
  obtain ⟨χ, hχ, e, he⟩ := h
  obtain ⟨χ', hχ', e', he'⟩ := h'
  refine ⟨χ * χ', fun z hz => by simp [hχ z hz, hχ' z hz], e.trans e', fun g a => ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [he' g (e a), he g a, LinearEquiv.map_smul, smul_smul]
  simp [mul_comm]

end twist

theorem cls_card_le {α : Type*} (s : Finset α) (R : α → α → Prop)
    (hr : ∀ a ∈ s, R a a) (hs : ∀ a ∈ s, ∀ b ∈ s, R a b → R b a)
    (ht : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, R a b → R b c → R a c) (A : ℝ)
    (hA : ∀ u ⊆ s, (∀ a ∈ u, ∀ b ∈ u, R a b → a = b) → (u.card : ℝ) ≤ A) :
    ((s.image (fun a => s.filter (R a ·))).card : ℝ) ≤ A := by
  set cls : α → Finset α := fun a => s.filter (R a ·) with hcls
  have key : ∀ a ∈ s, ∀ b ∈ s, R a b → cls a = cls b := by
    intro a ha b hb hab
    ext x
    simp only [hcls, Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, ht b hb a ha x hx (hs a ha b hb hab) h⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, ht a ha b hb x hx hab h⟩
  set I := s.image cls
  let rep : I → α := fun c => (Finset.mem_image.1 c.2).choose
  have hrep : ∀ c : I, rep c ∈ s ∧ cls (rep c) = c.1 := fun c => (Finset.mem_image.1 c.2).choose_spec
  have hinj : Function.Injective rep := by
    intro c d h
    apply Subtype.ext
    rw [← (hrep c).2, ← (hrep d).2, h]
  set u := I.attach.image rep
  have hu : u ⊆ s := by
    intro a ha
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha
    exact (hrep c).1
  have hcard : u.card = I.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hp : ∀ a ∈ u, ∀ b ∈ u, R a b → a = b := by
    intro a ha b hb hab
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hb
    have := key _ (hrep c).1 _ (hrep d).1 hab
    rw [(hrep c).2, (hrep d).2] at this
    rw [Subtype.ext this]
  have := hA u hu hp
  rwa [hcard] at this

theorem prod_count {α β : Type*} (u : Finset α) (H : Finset β) (R : β → α → α → Prop)
    (hr : ∀ w ∈ H, ∀ a ∈ u, R w a a) (hs : ∀ w ∈ H, ∀ a ∈ u, ∀ b ∈ u, R w a b → R w b a)
    (ht : ∀ w ∈ H, ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, R w a b → R w b c → R w a c)
    (hsep : ∀ a ∈ u, ∀ b ∈ u, (∀ w ∈ H, R w a b) → a = b) (A : β → ℝ)
    (hA : ∀ w ∈ H, ∀ v ⊆ u, (∀ a ∈ v, ∀ b ∈ v, R w a b → a = b) → (v.card : ℝ) ≤ A w) :
    (u.card : ℝ) ≤ ∏ w ∈ H, A w := by
  let t : β → Finset (Finset α) := fun w => u.image (fun a => u.filter (R w a ·))
  let Φ : α → (∀ w ∈ H, Finset α) := fun a w _ => u.filter (R w a ·)
  have hmem : ∀ w ∈ H, ∀ a ∈ u, a ∈ u.filter (R w a ·) := fun w hw a ha => by simp [ha, hr w hw a ha]
  have hinj : Set.InjOn Φ u := by
    intro a ha b hb h
    apply hsep a ha b hb
    intro w hw
    have h1 : u.filter (R w a ·) = u.filter (R w b ·) := congrFun (congrFun h w) hw
    have : b ∈ u.filter (R w a ·) := h1 ▸ hmem w hw b hb
    exact (Finset.mem_filter.1 this).2
  have hsub : u.image Φ ⊆ H.pi t := by
    intro F hF
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hF
    exact Finset.mem_pi.2 fun w hw => Finset.mem_image_of_mem _ ha
  have h1 : u.card ≤ ∏ w ∈ H, (t w).card := by
    rw [← Finset.card_image_of_injOn hinj, ← Finset.card_pi]
    exact Finset.card_le_card hsub
  calc (u.card : ℝ) ≤ ((∏ w ∈ H, (t w).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∏ w ∈ H, ((t w).card : ℝ) := by push_cast; rfl
    _ ≤ ∏ w ∈ H, A w := Finset.prod_le_prod₀ (fun w _ => Nat.cast_nonneg _)
        (fun w hw => cls_card_le u (R w) (hr w hw) (hs w hw) (ht w hw) (A w) (hA w hw))

end ArtinGaloisProofs.FamilyCount

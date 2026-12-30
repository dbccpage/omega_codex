import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

theorem dense_frob {D : Setting p} (A : D.Cls) {Sset : Set (Place p)} (hS : (Place.char '' Sset).Finite)
    (P : D.K.G → Prop) (hP : ∃ M : LimitField p, ∀ g u : D.K.G, (u : 𝔾 p) ∈ M → (P (g * u) ↔ P g))
    (h : ∀ w ∈ A.set, w ∉ Sset → ∀ φ : D.K.G, Place.IsFrob D.K.G w φ → P φ) :
    ∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → P g := by
  intro g hg
  obtain ⟨M, hM⟩ := hP
  obtain ⟨w, hwA, hwX, -, φ, hφ, hgφ⟩ := A.dense (g : 𝔾 p) hg M (Place.char '' Sset) hS
  have hwS : w ∉ Sset := fun hw => hwX ⟨w, hw, rfl⟩
  have hsplit : Place.Split ⊤ D.K.G w := fun x hx => D.Γ_le_K (A.split w hwA hx.1)
  have hFK : Place.IsFrob D.K.G w φ := (Place.Split.isFrob_iff hsplit le_top).2 (Place.isFrob_top.2 hφ)
  set φ' : D.K.G := ⟨φ, hFK.1⟩ with hφ'
  have hPφ := h w hwA hwS φ' hFK
  have e : φ' = g * (g⁻¹ * φ') := by group
  rw [e] at hPφ
  exact (hM g _ (by simpa [hφ'] using hgφ)).1 hPφ

end ArtinAllFieldsProofs.UniformLevel

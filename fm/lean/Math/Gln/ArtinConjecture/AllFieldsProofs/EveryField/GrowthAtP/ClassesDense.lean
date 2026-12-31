import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.InitialPoints
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.GrowthAtP.ClassesAnti
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP.ClsDense
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinAllFields.Gal Filter ArtinAllFieldsProofs.GrowthAtP.ClsHom ArtinAllFieldsProofs.GrowthAtP.ClsAnti

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem isFrob_frob' (v : D.K.Prime) : v.place.IsFrob D.K.G (frob v) := by
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob D.K.K v.place
  exact Classical.epsilon_spec (p := fun g : D.K.G => v.place.IsFrob D.K.G g) ⟨⟨φ, hφ.1⟩, hφ⟩

theorem ne_of_conj {Q : Set (Place p)} {γ : 𝔾 p → ℤ_[p]} (s : Seeds D) (a : IsAnti D s.F' Q γ)
    {u : Place p} (hu : u ∉ pPlaces p ∪ Q) {h y f : 𝔾 p} (hh : h ∈ D.F) (yΓ : y ∈ D.Γ)
    (fT : f ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E) (hi : (h * y * h⁻¹)⁻¹ * f ∈ u.I) (hy : γ y ≠ 0) : γ f ≠ 0 := by
  have cT : h * y * h⁻¹ ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E := Γ_le s (D.galois_Γ.conj_mem h hh y yΓ)
  have iT : (h * y * h⁻¹)⁻¹ * f ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E := mul_mem (inv_mem cT) fT
  have e : f = (h * y * h⁻¹) * ((h * y * h⁻¹)⁻¹ * f) := (mul_inv_cancel_left _ _).symm
  rw [e, a.add _ cT _ iT, a.unr u hu _ iT hi, add_zero]
  exact conj_ne a (s.galois.le D.c_mem) (s.galois.le hh) (Γ_le s yΓ) hy

theorem ne_near {γ : 𝔾 p → ℤ_[p]} (s : Seeds D) {g₀ φ : 𝔾 p}
    (m₀ : g₀ ∈ D.Γ) (hφ : φ ∈ D.Γ) {U : LimitField p}
    (hU : ∀ x ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E, x ∈ U → γ (g₀ * x) ≠ 0) (hm : g₀⁻¹ * φ ∈ U) : γ φ ≠ 0 := by
  have := hU _ (Γ_le s (mul_mem (inv_mem m₀) hφ)) hm
  rwa [mul_inv_cancel_left] at this

theorem dense (s : Seeds D) {g : 𝔾 p} (hg : g ∈ D.Γ) (M : LimitField p) (X : Set (Germ (NatHyperfilter : Filter ℕ) ℕ))
    (fin : X.Finite) : ∃ w, (w ∈ D.all.set ∧ ∀ v : D.K.Prime, (∃ h ∈ D.F, v.place = h • w) →
      s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) ∧
      w.char ∉ X ∧ w.I ≤ M ∧ ∃ φ, w.IsFrobQ φ ∧ g⁻¹ * φ ∈ M := by
  obtain ⟨g₀, m₀, gM, n1, n2, n3⟩ := exists_point s hg M
  obtain ⟨U₁, hU₁⟩ := exists_small s.anti.add s.anti.cont (Γ_le s m₀) n1
  obtain ⟨U₂, hU₂⟩ := exists_small s.anti'.add s.anti'.cont (Γ_le s m₀) n2
  obtain ⟨U₃, hU₃⟩ := exists_small s.anti₁.add s.anti₁.cont (Γ_le s m₀) n3
  have Sfin : (Place.char '' s.S.set).Finite := s.S.isLevel.finite
  obtain ⟨w, φ, mov, hX, fq, gq, hM⟩ := chebotarevQ g₀ (𝓜 := {M ⊓ U₁ ⊓ U₂ ⊓ U₃})
    (Set.countable_singleton _) (fin.union Sfin).countable
  obtain ⟨wI, φM⟩ := hM _ rfl
  have φΓ : φ ∈ D.Γ := Place.Aux.mem m₀ (D.fixed_Γ _ (by simp [gq]))
  have wD : w.D ≤ D.Γ := fun x h => Place.IsFrob.D_le (K := ⊤) (Place.isFrob_top.2 fq) D.isClosed_Γ
    (fun y k => D.fixed_Γ y (mov.toAbsoluteGalois_eq_one_of_mem_inertia k.1)) φΓ ⟨h, trivial⟩
  have wS : w ∉ s.S.set := fun k => hX (Or.inr ⟨w, k, rfl⟩)
  have φ1 : s.γ φ ≠ 0 := ne_near s m₀ φΓ hU₁ φM.1.1.2
  have φ2 : s.γ' φ ≠ 0 := ne_near s m₀ φΓ hU₂ φM.1.2
  have φ3 : s.γ₁ φ ≠ 0 := ne_near s m₀ φΓ hU₃ φM.2
  refine ⟨w, ⟨⟨mov, wD⟩, ?_⟩, fun k => hX (.inl k), fun x hx => (wI hx).1.1.1, φ, fq, ?_⟩
  · rintro v ⟨h, hh, e⟩
    have hfr : (h • w).IsFrob D.K.G (frob v) := e ▸ isFrob_frob' v
    have uD : (h • w).D ≤ D.Γ := fun x hx => by
      have k := D.galois_Γ.conj_mem h hh _ (wD (Place.Aux.mem_D_smul.1 hx))
      simpa [mul_assoc] using k
    have hfr' : (h • w).IsFrob ⊤ (frob v) :=
      (Place.Split.isFrob_iff (K := ⊤) (L := D.K.G) (fun x hx => D.Γ_le_K (uD hx.1)) le_top).1 hfr
    have hφu : (h • w).IsFrob ⊤ (h * φ * h⁻¹) :=
      (Place.isFrob_top.2 fq).conj (fun _ => ⟨fun _ => trivial, fun _ => trivial⟩)
    have hi := (hφu.isFrob_iff.1 hfr').1
    have fT : (frob v : 𝔾 p) ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E :=
      ⟨s.galois.le (D.K_le_F (frob v).2), D.K.le (frob v).2⟩
    have up : h • w ∉ pPlaces p := fun k => mov ⟨p, (Place.Aux.char_smul h w).symm.trans k⟩
    have uS : h • w ∉ s.S.set := fun k => wS (by
      simpa [smul_smul] using s.level.stable _ (inv_mem hh) _ k)
    exact ⟨ne_of_conj s s.anti (by simpa using up) hh φΓ fT hi φ1,
      ne_of_conj s s.anti' (fun k => k.elim up uS) hh φΓ fT hi φ2,
      ne_of_conj s s.anti₁ (by simpa using up) hh φΓ fT hi φ3⟩
  · have e : g⁻¹ * φ = (g⁻¹ * g₀) * (g₀⁻¹ * φ) := by group
    rw [e]
    exact mul_mem gM φM.1.1.1

end ArtinAllFieldsProofs.GrowthAtP.ClsDense

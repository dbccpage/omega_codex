import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.LocalComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Uniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.SatakeParametersOfVectors
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinGaloisProofs.SphericalReciprocityUnramified
open LocalCorrespondence (lf)

def Good {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (a : Multiset ℂ) : Prop :=
  V.Unr ∧ ∀ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a

theorem iso_symm {x : LocalCorrespondence.LF} {n : ℕ} {V U : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.Iso V U) : LocalCorrespondence.WD.Iso U V := by
  obtain ⟨X, hN, hρ⟩ := h
  have key : ∀ A B : Matrix (Fin n) (Fin n) ℂ, A * X.val = X.val * B → B * (X⁻¹).val = (X⁻¹).val * A := by
    intro A B e
    calc B * (X⁻¹).val = (X⁻¹).val * (X.val * B) * (X⁻¹).val := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (X⁻¹).val * A := by rw [← e, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  exact ⟨X⁻¹, key _ _ hN, fun w => key _ _ (hρ w)⟩

theorem good_iso {x : LocalCorrespondence.LF} {n : ℕ} {V U : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.Iso V U) {a : Multiset ℂ} (hV : Good V a) :
    Good U a := by
  obtain ⟨X, hN, hρ⟩ := h
  obtain ⟨⟨hN0, hinv⟩, hroot⟩ := hV
  have key : ∀ A B : Matrix (Fin n) (Fin n) ℂ, A * X.val = X.val * B → A = X.val * B * (X⁻¹).val :=
    fun A B e => by rw [← e, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨⟨?_, ?_⟩, fun Φ hΦ => ?_⟩
  · rw [key _ _ hN, hN0, mul_zero, zero_mul]
  · unfold LocalCorrespondence.WD.inv at hinv ⊢
    rw [eq_top_iff]
    intro y _
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at *
    intro w hw
    have h1 : V.ρ w = 1 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      have e : Pi.single j (1 : ℂ) ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := trivial
      rw [← hinv] at e
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at e
      exact e w hw
    rw [key _ _ (hρ w), h1, mul_one, Units.mul_inv, sub_self, Matrix.zero_mulVec]
  · rw [key _ _ (hρ Φ), Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    exact hroot Φ hΦ

theorem good_zero {x : LocalCorrespondence.LF} (V : LocalCorrespondence.WD x 0) : Good V 0 := by
  refine ⟨⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun Φ _ => ?_⟩
  simp [Matrix.charpoly]

theorem good_of_sat (X : ArtinGalois.TopN2.X2) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (F : Type) [Field F] [NumberField F] (n : ℕ) (hn : 0 < n)
    (φ : RamanujanSelberg.G F n → ℂ) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ)
    (ha : RamanujanSelberg.Sat v φ a) (a' : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a' ε r) (V : LocalCorrespondence.WD (lf v) n)
    (hV : ArtinGalois.Aut.HasFiniteLocalParameter r v φ V) : Good V a := by
  obtain ⟨hLLC, hck, hck2, hwd⟩ := X
  have hfl : AutomorphicRepresentation.FormLink := hck.2.1
  have hsl : AutomorphicRepresentation.SatLink := hck2.2.2.1
  let f : RamanujanSelberg.Form F := ⟨n, hn, φ, hc⟩
  obtain ⟨π, hπc, hπu, hπs⟩ := (hfl F).2 f
  have hπ : ArtinGalois.Par.RepOf f π := ⟨hπc, hπu, hs.mono fun u ⟨b, hb⟩ => ⟨b, hb, hπs u b hb⟩⟩
  obtain ⟨ψ, hψ⟩ := (hwd a' ε r hL F f.n π hπc).2.1
  obtain ⟨σ₀, hσ₀, hi₀⟩ := hψ.1 v
  obtain ⟨σ, hσ, hi⟩ := hV
  have hloc := ArtinGaloisProofs.FormLocalComponentsFinite.loc_of_rep hfl (ArtinGaloisProofs.FormLocalComponentsFinite.vecSat L2) f hs π hπ v σ₀ hσ₀
  have hiso : σ₀.Iso σ := ArtinGaloisProofs.FormLocalComponentsFinite.loc_uniq hn hloc hσ
  have hr : LocalCorrespondence.WD.Iso (r _ n σ₀) (r _ n σ) := (hL.2.2.inj _ n σ₀ σ).1 hiso
  obtain ⟨hu, hroot⟩ := hsl a' ε r hL F f.n π ψ hψ.1 v
  have hb := hπs v a ha
  have hg : Good (ψ.fin v) a := ⟨hu.2 ⟨a, hb⟩, hroot a hb⟩
  exact good_iso hi (good_iso hr (good_iso (iso_symm hi₀) hg))

end ArtinGaloisProofs.SphericalReciprocityUnramified

theorem ArtinGalois.TopN3.nSatRec2_holds : ArtinGalois.TopN3.NSatRec2 := by
  unfold ArtinGalois.TopN3.NSatRec2
  intro X L2 F _ _ n φ v a hc hs ha a' ε r hL V hV
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    obtain rfl : a = 0 := Multiset.card_eq_zero.1 ha.1
    exact ArtinGaloisProofs.SphericalReciprocityUnramified.good_zero V
  · exact ArtinGaloisProofs.SphericalReciprocityUnramified.good_of_sat X L2 F n hn φ v a hc hs ha a' ε r hL V hV

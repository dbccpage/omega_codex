import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.MeasureDivisibilityDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.UniversalRoot
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}
variable {B₀ B R₀ R₁ : Type} [CommRing B₀] [IsCNL B₀] [Algebra O B₀] [CommRing B] [IsCNL B] [Algebra O B] [CommRing R₀] [CommRing R₁] {E : LocalAtP.Scal O} {R : ArtinLocalAlgebra E.κ}

theorem minor {k : Kind O D} (τ : Line k S) {χ : τ.T.LevelClassGroup →* Oˣ} (sm : Line.IsSmall χ) (le : τ.T ≤ τ.T') (g : 𝕋 O D.K n →ₐ[O] B₀) [IsLocalHom g] (φ : B₀ →ₐ[O] B) [IsLocalHom φ]
    {j₀ : B₀ →+* R₀} (inj₀ : Function.Injective j₀) {j : B →+* R₁} (inj : Function.Injective j) {μ₀ : MC.𝔸 B₀ τ.T'.LevelClassGroup} {μ μ' : MC.𝔸 B τ.T'.LevelClassGroup}
    (nm : Divides j₀ (eulerAt k.dual g.toRingHom τ.T τ.q) (MC.down le μ₀)) (e : meas μ = φ ∘ meas μ₀) (dv : Divides j μ μ') (y : Tay E B R) [IsLocalHom y.pt] {Q α}
    (hQ : Q = ((uT O D.K n).Q τ.q).map ((y.f.comp φ).comp g).toRingHom) (s : LocalAtP.Simple Q α) :
    τ.der χ (y.f ∘ meas μ') Q α τ.ξ * τ.der χ (y.f ∘ meas μ) Q α τ.lam = τ.der χ (y.f ∘ meas μ) Q α τ.ξ * τ.der χ (y.f ∘ meas μ') Q α τ.lam := by
  have : IsLocalHom (algebraMap O B₀) := ⟨fun a u => .of_map (algebraMap O E.Λ) a (by simpa using (u.map φ).map y.pt)⟩
  have : IsLocalHom φ.toRingHom := ⟨fun a => .of_map φ a⟩
  obtain ⟨-, -, root, res⟩ := (τ.twist_eq_iff sm s _).1 rfl
  generalize τ.twist χ Q α _ = a at root res
  obtain ⟨C, _, _, _, _, _, r, gen, lift, ψ, small, ker, val, zero⟩ := UniversalRootMinor.exists_zero τ sm le g φ inj₀ nm
  obtain rfl : μ = MC.measureRingMap φ.toRingHom μ₀ := MC.BoundaryRing₂.eq_of_forall_cf_eq fun U => QuotientGroup.forall_mk.2 fun q k => (congrFun e (U, q, k)).trans (MC.BoundaryRing₂.cf_amap_eq_map_cf φ.toRingHom _ _).symm
  let _ : Algebra O C := Algebra.compHom _ (algebraMap O B)
  have : IsScalarTower O B C := .of_algebraMap_eq' rfl
  have := UniversalRootMinor.complete p (((algebraMap B C).comp φ.toRingHom).comp (algebraMap O B₀))
  obtain ⟨z, _, hz, zr⟩ := UniversalRootMinor.exists_tay y gen lift s.small res (by rw [Polynomial.eval₂_map, ← Polynomial.eval_map]; rw [hQ] at root; exact root)
  have tw := (τ.twist_eq_iff sm s (z.f.toMonoidHom.comp ((Units.coeHom C).comp ψ))).2 ⟨UniversalRootMinor.tay_cont z (TrivialZeros₂.GenericTwists.isCont_small small),
    fun g h => (congrArg z.f (ker g h)).trans (z.f.commutes _), by
      have : z.f (ψ (τ.T'.toCl (TrivialZeros₂.TrivialZeroProductFormula.elt τ))) = a := by simp [val, zr]
      subst this; exact ⟨root, res⟩⟩
  have E (θ : MC.𝔸 B τ.T'.LevelClassGroup) : y.f ∘ meas θ = z.f ∘ meas (MC.measureRingMap (algebraMap B C) θ) := funext fun _ =>
    (hz _).symm.trans (congrArg z.f (MC.BoundaryRing₂.cf_amap_eq_map_cf _ _ _).symm)
  simp only [Line.der, tw, E]
  exact UniversalRootMinor.minor_jet z inj dv small zero τ.ξ τ.lam

end ArtinAllFields.EF.Rat.CompressionFaces

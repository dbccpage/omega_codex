import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.PrincipalUnits
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
open scoped Valued
noncomputable section
namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F ArtinGaloisProofs.HeckeCharacterOfForm

section xi
variable {K : Type} [Field K] [NumberField K]

def xi0 (v : HeightOneSpectrum (𝓞 K)) (ℓ : ℕ) (hℓ : (ℓ : 𝓞 K) ∈ v.asIdeal) (hℓ0 : ℓ ≠ 0)
    (ψ : AddChar (FinitePlaceCompletion v) Circle) (hψ : ∀ y, Valued.v y ≤ 1 → ψ y = 1) (β : FinitePlaceCompletion v) (hβ : Valued.v β ≤ 1) :
    U1 v ℓ →* Circle where
  toFun u := ψ (β * (((u : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1) * ((ℓ : FinitePlaceCompletion v) ^ 2)⁻¹)
  map_one' := by simp
  map_mul' x y := by
    have hx := (mem_U1 hℓ hℓ0).1 x.2
    have hy := (mem_U1 hℓ hℓ0).1 y.2
    have hl : Valued.v (ℓ : FinitePlaceCompletion v) ≠ 0 := by simpa using hℓ0
    set a := ((x : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1 with ha
    set b := ((y : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1 with hb
    have e : (((x * y : U1 v ℓ) : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1 = a + b + a * b := by
      simp only [ha, hb, Subgroup.coe_mul, Units.val_mul]; ring
    rw [e, show β * (a + b + a * b) * ((ℓ : FinitePlaceCompletion v) ^ 2)⁻¹ = β * a * ((ℓ : FinitePlaceCompletion v) ^ 2)⁻¹ +
      β * b * ((ℓ : FinitePlaceCompletion v) ^ 2)⁻¹ + β * (a * b) * ((ℓ : FinitePlaceCompletion v) ^ 2)⁻¹ by ring, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul, hψ (β * (a * b) * ((ℓ : FinitePlaceCompletion v) ^ 2)⁻¹), mul_one]
    rw [map_mul, map_mul, map_mul, map_inv₀, map_pow]
    calc Valued.v β * (Valued.v a * Valued.v b) * (Valued.v (ℓ : FinitePlaceCompletion v) ^ 2)⁻¹
        ≤ 1 * (Valued.v (ℓ : FinitePlaceCompletion v) * Valued.v (ℓ : FinitePlaceCompletion v)) * (Valued.v (ℓ : FinitePlaceCompletion v) ^ 2)⁻¹ := by
          gcongr
      _ = 1 := by rw [one_mul, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hl)]

theorem continuous_xi0 (v : HeightOneSpectrum (𝓞 K)) (ℓ : ℕ) (hℓ : (ℓ : 𝓞 K) ∈ v.asIdeal) (hℓ0 : ℓ ≠ 0)
    (ψ : AddChar (FinitePlaceCompletion v) Circle) (hψ : ∀ y, Valued.v y ≤ 1 → ψ y = 1) (β : FinitePlaceCompletion v) (hβ : Valued.v β ≤ 1) :
    Continuous (xi0 v ℓ hℓ hℓ0 ψ hψ β hβ) := by
  have hc : Continuous ψ := cont_of_triv (n := 0) fun y hy => hψ y (by rwa [exp_zero] at hy)
  exact hc.comp ((continuous_const.mul ((Units.continuous_val.comp continuous_subtype_val).sub
    continuous_const)).mul continuous_const)

end xi
end ArtinGaloisProofs.e_adapt

namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F ArtinGaloisProofs.HeckeCharacterOfForm
section exchi
variable {K : Type} [Field K] [NumberField K]

theorem valβ (v : HeightOneSpectrum (𝓞 K)) (β : 𝓞 K) : Valued.v (algebraMap K (FinitePlaceCompletion v) (β : K)) ≤ 1 := by
  rw [val_alg]; exact v.valuation_le_one β

open Classical in
theorem Phi_comp (T : Finset (HeightOneSpectrum (𝓞 K))) (ℓ : HeightOneSpectrum (𝓞 K) → ℕ) (d : Dom T ℓ) (v : T) :
    (((Phi T ℓ d : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 v.1 : FinitePlaceCompletion v.1) = ((d v : (FinitePlaceCompletion v.1)ˣ) : FinitePlaceCompletion v.1) := by
  show (((rho T ℓ d : (R K)ˣ) : R K) v.1 : FinitePlaceCompletion v.1) = _
  rw [rho_apply, dif_pos v.2]
  rfl

theorem exists_chi (hD : ArtinGalois.LocalGlobalCompatibilityInputs.Dens) (T : Finset (HeightOneSpectrum (𝓞 K))) (ℓ : HeightOneSpectrum (𝓞 K) → ℕ)
    (hℓT : ∀ v ∈ T, (ℓ v : 𝓞 K) ∈ v.asIdeal) (hℓ0 : ∀ v, ℓ v ≠ 0) (ψ : ∀ v : HeightOneSpectrum (𝓞 K), AddChar (FinitePlaceCompletion v) Circle)
    (hψ : ∀ v, Std (ψ v)) (β : 𝓞 K) :
    ∃ χ : RamanujanSelberg.Form K, χ.n = 1 ∧ ArtinGalois.Aut.Sph χ.φ ∧ ∀ v ∈ T, ∀ u : (FinitePlaceCompletion v)ˣ,
      Valued.v ((u : FinitePlaceCompletion v) - 1) ≤ Valued.v (ℓ v : FinitePlaceCompletion v) →
      ArtinGalois.EL.loc χ v u = (ψ v (algebraMap K (FinitePlaceCompletion v) (β : K) * ((u : FinitePlaceCompletion v) - 1) * ((ℓ v : FinitePlaceCompletion v) ^ 2)⁻¹) : ℂ) := by
  classical
  have hcU : ∀ v : T, CompactSpace (U1 v.1 (ℓ v.1)) := fun v => isCompact_iff_compactSpace.1 (compact_U1 v.1 (ℓ v.1))
  let x0 : ∀ v : T, U1 v.1 (ℓ v.1) →* Circle := fun v =>
    xi0 v.1 (ℓ v.1) (hℓT v.1 v.2) (hℓ0 v.1) (ψ v.1) (hψ v.1).1 _ (valβ v.1 β)
  let xD : Dom T ℓ →* Circle := ∏ v : T, (x0 v).comp (Pi.evalMonoidHom (fun v : T => U1 v.1 (ℓ v.1)) v)
  have xD_apply : ∀ d, xD d = ∏ v : T, x0 v (d v) := fun d => by simp [xD, MonoidHom.finsetProd_apply]
  have xD_cont : Continuous xD := by
    rw [show (xD : Dom T ℓ → Circle) = fun d => ∏ v : T, x0 v (d v) from funext xD_apply]
    exact continuous_finsetProd _ fun v _ => (continuous_xi0 _ _ _ _ _ _ _ _).comp (continuous_apply v)
  have xD_single : ∀ (v : T) (x : U1 v.1 (ℓ v.1)), xD (Pi.mulSingle v x) = x0 v x := fun v x => by
    rw [xD_apply, Finset.prod_eq_single v]
    · rw [Pi.mulSingle_eq_same]
    · intro b _ hb; rw [Pi.mulSingle_eq_of_ne hb, map_one]
    · simp
  let e : Dom T ℓ ≃* (Phi T ℓ).range := MonoidHom.ofInjective (Phi_inj T ℓ)
  have he : Continuous e := (Phi_cont T ℓ).subtype_mk _
  have hT2 : T2Space (Phi T ℓ).range := by
    refine T2Space.of_injective_continuous (Y := ∀ v : T, FinitePlaceCompletion v.1)
      (f := fun y v => (((y.1 : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 v.1 : FinitePlaceCompletion v.1)) ?_ ?_
    · rintro ⟨_, d, rfl⟩ ⟨_, d', rfl⟩ hdd
      congr 1
      have : d = d' := by
        funext v
        have := congrFun hdd v
        simp only [Phi_comp] at this
        exact Subtype.ext (Units.ext this)
      rw [this]
    · have h1 : Continuous (fun y : (Phi T ℓ).range => ((y.1 : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K)) :=
        (Units.continuous_val (M := RamanujanSelberg.Ad K)).comp continuous_subtype_val
      have h2 : ∀ v : T, Continuous (fun z : RamanujanSelberg.Ad K => (z.2 v.1 : FinitePlaceCompletion v.1)) := fun v =>
        (RestrictedProduct.continuous_eval v.1).comp continuous_snd
      exact continuous_pi fun v => (h2 v).comp h1
  let h := he.homeoOfEquivCompactToT2 (f := e.toEquiv)
  let ξB : (Phi T ℓ).range →* Circle := xD.comp e.symm.toMonoidHom
  have hξB : Continuous ξB := xD_cont.comp (show Continuous (e.symm : (Phi T ℓ).range → Dom T ℓ) from h.symm.continuous)
  obtain ⟨χ, hk, hχ⟩ := (hD K T (Phi T ℓ).range ξB (by rintro _ ⟨d, rfl⟩; exact Phi_mem_AS T ℓ d) hξB).2
    (isCompact_range (Phi_cont T ℓ))
  refine ⟨⟨1, one_pos, toG χ, isCuspForm_formOfCharacter hk⟩, rfl, spherical_formOfCharacter hk, fun v hv u hu => ?_⟩
  have hu' : u ∈ U1 v (ℓ v) := (mem_U1 (hℓT v hv) (hℓ0 v)).2 hu
  have key : χ (uF v u) = x0 ⟨v, hv⟩ ⟨u, hu'⟩ := by
    have e1 : uF v u = Phi T ℓ (Pi.mulSingle ⟨v, hv⟩ ⟨u, hu'⟩) := (Phi_single T ℓ ⟨v, hv⟩ ⟨u, hu'⟩).symm
    have e2 := hχ ⟨_, ⟨Pi.mulSingle ⟨v, hv⟩ ⟨u, hu'⟩, rfl⟩⟩
    rw [e1, e2]
    show xD (e.symm (e (Pi.mulSingle ⟨v, hv⟩ ⟨u, hu'⟩))) = _
    rw [MulEquiv.symm_apply_apply, xD_single]
  show toG χ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 u)) / toG χ 1 = _
  rw [toG, toG, ← uF, key, map_one, map_one, Circle.coe_one, div_one]
  rfl

end exchi
end ArtinGaloisProofs.e_adapt

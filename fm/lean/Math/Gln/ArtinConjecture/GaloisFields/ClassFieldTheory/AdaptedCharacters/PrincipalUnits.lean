import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.AdditiveCharacterNondegenerate
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
open scoped Valued
noncomputable section
namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F

section chi
variable {K : Type} [Field K] [NumberField K]

def U1 (v : HeightOneSpectrum (𝓞 K)) (ℓ : ℕ) : Subgroup (FinitePlaceCompletion v)ˣ := PrincipalUnits₅ v (log (Valued.v (ℓ : FinitePlaceCompletion v)))

theorem mem_U1 {v : HeightOneSpectrum (𝓞 K)} {ℓ : ℕ} (hℓ : (ℓ : 𝓞 K) ∈ v.asIdeal) (hℓ0 : ℓ ≠ 0) {u : (FinitePlaceCompletion v)ˣ} :
    u ∈ U1 v ℓ ↔ Valued.v ((u : FinitePlaceCompletion v) - 1) ≤ Valued.v (ℓ : FinitePlaceCompletion v) := by
  have h0 : Valued.v (ℓ : FinitePlaceCompletion v) ≠ 0 := by simpa using hℓ0
  have h1 := val_int_mem (w := v) hℓ
  show (_ ∧ _) ↔ _
  rw [exp_log h0]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hlt : Valued.v ((u : FinitePlaceCompletion v) - 1) < 1 := h.trans_lt (h1.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega))
  have e := Valuation.map_add_eq_of_lt_right (v := (Valued.v : Valuation (FinitePlaceCompletion v) ℤᵐ⁰)) (x := (u : FinitePlaceCompletion v) - 1) (y := 1)
    (by simpa using hlt)
  simpa using e

theorem compact_U1 (v : HeightOneSpectrum (𝓞 K)) (ℓ : ℕ) : IsCompact (U1 v ℓ : Set (FinitePlaceCompletion v)ˣ) :=
  (isCompact_completionUnits v).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_principalUnits₃ v _))
    fun _ hu => mem_completionUnits_iff_valued.2 hu.1

end chi
end ArtinGaloisProofs.e_adapt

namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F ArtinGaloisProofs.HeckeCharacterOfForm
section chi2
variable {K : Type} [Field K] [NumberField K]

theorem inR_inj : Function.Injective (inR : R K →* RamanujanSelberg.Ad K) := by
  intro x y h
  funext u
  have := congrArg (fun z : RamanujanSelberg.Ad K => (z.2 : ∀ u : RamanujanSelberg.Pl K, u.adicCompletion K) u) h
  exact Subtype.ext this

def toO (v : HeightOneSpectrum (𝓞 K)) (ℓ : ℕ) : U1 v ℓ →* (v.adicCompletionIntegers K)ˣ where
  toFun u := ⟨⟨(u : (FinitePlaceCompletion v)ˣ), (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).2 u.2.1.le⟩,
    ⟨((u⁻¹ : U1 v ℓ) : (FinitePlaceCompletion v)ˣ), (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).2 (u⁻¹).2.1.le⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  map_one' := by ext; rfl
  map_mul' x y := by ext; rfl

theorem map_subtype_toO (v : HeightOneSpectrum (𝓞 K)) (ℓ : ℕ) (u : U1 v ℓ) :
    Units.map ((v.adicCompletionIntegers K).subtype : _ →* _) (toO v ℓ u) = (u : (FinitePlaceCompletion v)ˣ) := Units.ext rfl

theorem continuous_toO (v : HeightOneSpectrum (𝓞 K)) (ℓ : ℕ) : Continuous (toO v ℓ) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Continuous.subtype_mk (Units.continuous_val.comp continuous_subtype_val) _
  · exact Continuous.subtype_mk (Units.continuous_val.comp (continuous_subtype_val.comp continuous_inv)) _

variable (T : Finset (HeightOneSpectrum (𝓞 K))) (ℓ : HeightOneSpectrum (𝓞 K) → ℕ)

abbrev Dom : Type := ∀ v : T, U1 v.1 (ℓ v.1)

def rho : Dom T ℓ →* (R K)ˣ :=
  ∏ v : T, (one_at v.1).comp ((toO v.1 (ℓ v.1)).comp (Pi.evalMonoidHom (fun v : T => U1 v.1 (ℓ v.1)) v))

open Classical in
theorem rho_apply (d : Dom T ℓ) (u : RamanujanSelberg.Pl K) :
    ((rho T ℓ d : (R K)ˣ) : R K) u = if h : u ∈ T then ((toO u (ℓ u) (d ⟨u, h⟩) : (u.adicCompletionIntegers K)ˣ) :
      u.adicCompletionIntegers K) else 1 := by
  simp only [rho, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, Units.coe_prod,
    Finset.prod_apply, one_at, Units.coe_map]
  split_ifs with h
  · rw [Finset.prod_eq_single ⟨u, h⟩]
    · simp
    · intro b _ hb
      have : b.1 ≠ u := fun e => hb (Subtype.ext e)
      simp [Pi.mulSingle_eq_of_ne' this]
    · simp
  · refine Finset.prod_eq_one fun b _ => ?_
    have : b.1 ≠ u := fun e => h (e ▸ b.2)
    simp [Pi.mulSingle_eq_of_ne' this]

end chi2
end ArtinGaloisProofs.e_adapt

namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F ArtinGaloisProofs.HeckeCharacterOfForm
section chi3
variable {K : Type} [Field K] [NumberField K]
variable (T : Finset (HeightOneSpectrum (𝓞 K))) (ℓ : HeightOneSpectrum (𝓞 K) → ℕ)

theorem one_at_cont (v : RamanujanSelberg.Pl K) : Continuous (one_at (F := K) v) := by
  classical
  unfold one_at
  apply Continuous.units_map
  convert continuous_mulSingle (A := fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) v using 1
  funext x
  rw [MonoidHom.mulSingle_apply]

open Classical in
theorem rho_cont : Continuous (rho T ℓ) := by
  have e : ∀ d, rho T ℓ d = ∏ v : T, one_at v.1 (toO v.1 (ℓ v.1) (d v)) := fun d => by
    simp [rho, MonoidHom.finsetProd_apply]
  rw [show (rho T ℓ : Dom T ℓ → (R K)ˣ) = fun d => ∏ v : T, one_at v.1 (toO v.1 (ℓ v.1) (d v)) from funext e]
  refine continuous_finsetProd _ fun v _ => ?_
  exact (one_at_cont v.1).comp ((continuous_toO v.1 (ℓ v.1)).comp (continuous_apply v))

open Classical in
theorem rho_inj : Function.Injective (rho T ℓ) := by
  intro d d' h
  funext v
  have := congrArg (fun r : (R K)ˣ => (r : R K) v.1) h
  simp only [rho_apply, dif_pos v.2] at this
  exact Subtype.ext (Units.ext (congrArg Subtype.val this))

def Phi : Dom T ℓ →* (RamanujanSelberg.Ad K)ˣ := (Units.map inR).comp (rho T ℓ)

theorem Phi_cont : Continuous (Phi T ℓ) := (Continuous.units_map _ inR_cont).comp (rho_cont T ℓ)

theorem Phi_inj : Function.Injective (Phi T ℓ) := (Units.map_injective inR_inj).comp (rho_inj T ℓ)

open Classical in
theorem Phi_mem_AS (d : Dom T ℓ) : Phi T ℓ d ∈ ArtinGalois.LocalGlobalCompatibilityInputs.IdelesSupportedOn T := by
  intro u hu
  show (((rho T ℓ d : (R K)ˣ) : R K) u : u.adicCompletion K) = 1
  rw [rho_apply, dif_neg hu]; rfl

open Classical in
theorem Phi_single (v : T) (x : U1 v.1 (ℓ v.1)) :
    Phi T ℓ (Pi.mulSingle v x) = uF v.1 (x : (FinitePlaceCompletion v.1)ˣ) := by
  have : rho T ℓ (Pi.mulSingle v x) = one_at v.1 (toO v.1 (ℓ v.1) x) := by
    refine Units.ext (funext fun u => ?_)
    rw [rho_apply]
    simp only [one_at, Units.coe_map, MonoidHom.mulSingle_apply]
    by_cases h : u ∈ T
    · rw [dif_pos h]
      by_cases e : u = v.1
      · subst e
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne (show (⟨u, h⟩ : T) ≠ v from fun e' => e (congrArg Subtype.val e')),
          Pi.mulSingle_eq_of_ne e, map_one]; rfl
    · rw [dif_neg h, Pi.mulSingle_eq_of_ne (fun e => h (by rw [e]; exact v.2))]
  rw [Phi, MonoidHom.comp_apply, this, one_at_eq, map_subtype_toO]

end chi3
end ArtinGaloisProofs.e_adapt

import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.ConjugateForms
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.AbelianCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open Matrix

section loc
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem inv_of_iso {V U : WD x n} (h : V.Iso U) (hV : V.inv = ⊤) : U.inv = ⊤ := by
  obtain ⟨X, -, hX⟩ := h
  refine ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => ?_
  have e := hX w
  rw [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero hV hw, mul_one] at e
  have : U.ρ w * X.val * X⁻¹.val = X.val * X⁻¹.val := by rw [e]
  rwa [mul_assoc, Units.mul_inv, mul_one] at this

theorem sum_inj {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ} {U : WD x n}
    (h : WD.IsSum V s U) : ∃ j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ, (∀ i, Function.Injective (j i).mulVecLin) ∧
      ∀ i, U.N * j i = j i * (V i).N ∧ ∀ w, U.ρ w * j i = LocalCorrespondence.LF.nrm (s i) w • (j i * (V i).ρ w) := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  refine ⟨j, fun i => ?_, hj⟩
  let Fm : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v => ∑ i, j i *ᵥ v i
      map_add' := fun a b => by simp [Matrix.mulVec_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Matrix.mulVec_smul, Finset.smul_sum] }
  have hF : ∀ i v, Fm (Pi.single i v) = (j i).mulVecLin v := fun i v => by
    show ∑ k, j k *ᵥ (Pi.single i v : ∀ i, Fin (d i) → ℂ) k = j i *ᵥ v
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  have hs : Function.Surjective Fm := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨Pi.single i v, hF i v⟩
  have hi : Function.Injective Fm := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_pi_fintype]; simp [hn])).2 hs
  intro a b hab
  have := hi (a₁ := Pi.single i a) (a₂ := Pi.single i b) (by rw [hF, hF, hab])
  simpa using congrFun this i

theorem sum_inv_members {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {U : WD x n}
    (h : WD.IsSum V 0 U) (hU : U.inv = ⊤) (i : ι) : (V i).inv = ⊤ := by
  obtain ⟨j, hinj, hj⟩ := sum_inj h
  refine ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => ?_
  have e := (hj i).2 w
  rw [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero hU hw, Matrix.one_mul] at e
  simp only [Pi.zero_apply, LocalCorrespondence.LF.nrm, mul_zero, Complex.cpow_zero, one_smul] at e
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun a => hinj i ?_
  simp only [Matrix.mulVecLin_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← e, Matrix.one_mulVec]

theorem sum_inv_total {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {U : WD x n}
    (h : WD.IsSum V 0 U) (hV : ∀ i, (V i).inv = ⊤) : U.inv = ⊤ := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  refine ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => ?_
  have e : ∀ i, U.ρ w * j i = j i := fun i => by
    have := (hj i).2 w
    simp only [Pi.zero_apply, LocalCorrespondence.LF.nrm, mul_zero, Complex.cpow_zero, one_smul] at this
    rw [this, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero (hV i) hw, Matrix.mul_one]
  have hle : ⨆ i, (j i).mulVecLin.range ≤ LinearMap.ker ((U.ρ w).mulVecLin - LinearMap.id) := by
    refine iSup_le fun i => ?_
    rintro _ ⟨b, rfl⟩
    simp [LinearMap.mem_ker, Matrix.mulVec_mulVec, e i]
  rw [hsp] at hle
  have hv : ∀ a : Fin n → ℂ, U.ρ w *ᵥ a = a := fun a => by
    have := hle (Submodule.mem_top (x := a))
    simpa [sub_eq_zero] using this
  exact Matrix.toLin'.injective (LinearMap.ext fun a => by simpa using hv a)
theorem tensor_inv_eq_top_iff_character {l : ℕ} {V : WD x n} {c : WD x 1} {U : WD x l} (hn : 0 < n) (h : V.IsTensorProductWD c U)
    (hV : V.inv = ⊤) : U.inv = ⊤ ↔ c.inv = ⊤ := by
  obtain ⟨hl, t, ht, hr⟩ := h
  have hext : ∀ A B : LocalCorrespondence.Mat l, (∀ a b, A *ᵥ t a b = B *ᵥ t a b) → A = B := by
    intro A B e
    apply Matrix.toLin'.injective
    refine LinearMap.ext_on ht ?_
    rintro _ ⟨a, b, rfl⟩
    simpa using e a b
  have hρ : ∀ w, LocalCorrespondence.LF.deg w = 0 → U.ρ w = (c.ρ w 0 0) • (1 : LocalCorrespondence.Mat l) := fun w hw => hext _ _ fun a b => by
    rw [(hr a b).2 w, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero hV hw, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have : c.ρ w *ᵥ b = c.ρ w 0 0 • b := by
      funext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    rw [this, map_smul]
  refine ⟨fun hU => ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => ?_, fun hc => ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => ?_⟩
  · have h1 := congrFun (congrFun ((hρ w hw).symm.trans (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero hU hw)) ⟨0, by rw [hl]; omega⟩)
      ⟨0, by rw [hl]; omega⟩
    ext i j; fin_cases i; fin_cases j
    simpa using h1
  · rw [hρ w hw, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero hc hw]; simp

theorem tensor_inv_eq_top_iff_left {l : ℕ} {V : WD x n} {c : WD x 1} {U : WD x l} (h : V.IsTensorProductWD c U) (hc : c.inv = ⊤) :
    U.inv = ⊤ ↔ V.inv = ⊤ := by
  obtain ⟨hl, t, ht, hr⟩ := h
  let e : Fin 1 → ℂ := fun _ => 1
  let T : (Fin n → ℂ) →ₗ[ℂ] (Fin l → ℂ) := t.flip e
  have hs : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← ht, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    refine ⟨b 0 • a, ?_⟩
    have hb : b = b 0 • e := by funext i; fin_cases i; simp [e]
    rw [map_smul]
    show b 0 • t a e = t a b
    conv_rhs => rw [hb, map_smul]
  have hi : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hl])).2 hs
  have hext : ∀ A B : LocalCorrespondence.Mat l, (∀ a, A *ᵥ T a = B *ᵥ T a) → A = B := fun A B h => by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun y => ?_
    obtain ⟨a, rfl⟩ := hs y
    simpa using h a
  have hρ : ∀ w, LocalCorrespondence.LF.deg w = 0 → ∀ a, U.ρ w *ᵥ T a = T (V.ρ w *ᵥ a) := fun w hw a => by
    show U.ρ w *ᵥ t a e = t (V.ρ w *ᵥ a) e
    rw [(hr a e).2 w, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero hc hw, Matrix.one_mulVec]
  refine ⟨fun h => ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => ?_, fun h => ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => hext _ _ fun a => ?_⟩
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun a => hi ?_
    simp [← hρ w hw, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero h hw]
  · rw [hρ w hw, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero h hw]; simp
end loc

end ArtinGaloisProofs.WeakInductionTransitivity

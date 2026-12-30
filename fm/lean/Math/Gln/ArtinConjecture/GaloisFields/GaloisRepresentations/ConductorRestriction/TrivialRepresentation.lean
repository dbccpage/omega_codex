import Gln.ArtinConjecture.GaloisFields.LFunctions.TensorConductor.ArtinConductorBound
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.UnramifiedTwist
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.condResUp2
open ArtinGaloisProofs.TensorProductConductor (fixP finrank_le_n)

variable {x : LF}

lemma fix_mem {n : ℕ} {P : x.W → Prop} {V : WD x n} {a : Fin n → ℂ} (ha : a ∈ fixP P V) {w : x.W}
    (hw : P w) : V.ρ w *ᵥ a = a := by
  have h1 := (Submodule.mem_iInf _).1 ha w
  have h2 := (Submodule.mem_iInf _).1 h1 hw
  rw [LinearMap.mem_ker] at h2
  simpa [Matrix.sub_mulVec, sub_eq_zero] using h2

lemma mem_fix {n : ℕ} {P : x.W → Prop} {V : WD x n} {a : Fin n → ℂ} (h : ∀ w, P w → V.ρ w *ᵥ a = a) :
    a ∈ fixP P V := by
  refine (Submodule.mem_iInf _).2 fun w => (Submodule.mem_iInf _).2 fun hw => ?_
  rw [LinearMap.mem_ker]
  simp [h w hw]

lemma finrank_fixP_mul_le_finrank_fixP_tensor (P : x.W → Prop) {n k l : ℕ} {V : WD x n} {W : WD x k} {T : WD x l}
    (h : V.IsTensorProductWD W T) :
    Module.finrank ℂ (fixP P V) * Module.finrank ℂ (fixP P W) ≤ Module.finrank ℂ (fixP P T) := by
  obtain ⟨hl, t, hspan, ht⟩ := h
  let φ : TensorProduct ℂ (Fin n → ℂ) (Fin k → ℂ) →ₗ[ℂ] (Fin l → ℂ) := TensorProduct.lift t
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro c ⟨a, b, rfl⟩
    exact ⟨a ⊗ₜ b, by simp [φ]⟩
  have hinj : Function.Injective φ := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hsurj
    · simp [Module.finrank_tensorProduct, hl]
  let ψ := φ ∘ₗ TensorProduct.map (fixP P V).subtype (fixP P W).subtype
  have hψ : Function.Injective ψ := hinj.comp (TensorProduct.map_injective_of_flat_flat _ _
    (fixP P V).injective_subtype (fixP P W).injective_subtype)
  have hrange : LinearMap.range ψ ≤ fixP P T := by
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      refine mem_fix fun w hw => ?_
      have e1 : ψ (a ⊗ₜ b) = t a.1 b.1 := by simp [ψ, φ]
      rw [e1, (ht a.1 b.1).2 w, fix_mem a.2 hw, fix_mem b.2 hw]
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  have h1 := Submodule.finrank_mono hrange
  rw [LinearMap.finrank_range_of_inj hψ, Module.finrank_tensorProduct] at h1
  exact h1

lemma codim_fixed_tensor_le (P : x.W → Prop) {n k l : ℕ} {V : WD x n} {W : WD x k} {T : WD x l}
    (h : V.IsTensorProductWD W T) :
    (l : ℚ) - Module.finrank ℂ (fixP P T) ≤
      (k : ℚ) * ((n : ℚ) - Module.finrank ℂ (fixP P V)) + (n : ℚ) * ((k : ℚ) - Module.finrank ℂ (fixP P W)) := by
  have hl : l = n * k := h.1
  have h1 := finrank_fixP_mul_le_finrank_fixP_tensor P h
  have ha : (Module.finrank ℂ (fixP P V) : ℚ) ≤ n := by exact_mod_cast finrank_le_n _
  have hb : (Module.finrank ℂ (fixP P W) : ℚ) ≤ k := by exact_mod_cast finrank_le_n _
  have h1q : (Module.finrank ℂ (fixP P V) : ℚ) * Module.finrank ℂ (fixP P W) ≤ Module.finrank ℂ (fixP P T) := by
    exact_mod_cast h1
  have hlq : (l : ℚ) = n * k := by exact_mod_cast hl
  rw [hlq]
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]

lemma mat_zero {n : ℕ} (A : Mat n) (h : ∀ v : Fin n → ℂ, A *ᵥ v = 0) : A = 0 := by
  ext i j
  have h1 := congrFun (h (Pi.single j 1)) i
  simpa using h1

lemma tensor_monodromy_eq_zero {n k l : ℕ} {V : WD x n} {W : WD x k} {T : WD x l} (h : V.IsTensorProductWD W T) (hV : V.N = 0)
    (hW : W.N = 0) : T.N = 0 := by
  obtain ⟨-, t, hspan, ht⟩ := h
  have hS : Submodule.span ℂ {c | ∃ a b, c = t a b} ≤ LinearMap.ker T.N.mulVecLin := by
    rw [Submodule.span_le]
    rintro c ⟨a, b, rfl⟩
    simp [(ht a b).1, hV, hW]
  rw [hspan] at hS
  exact mat_zero _ fun v => hS (Submodule.mem_top (x := v))

lemma ind_N {y : LF} {m n : ℕ} {e : Ext x y} {V : WD y m} {U : WD x n}
    (h : WD.IsInd (fun _ : Unit => e) (fun _ => V) U) (hV : V.N = 0) : U.N = 0 := by
  obtain ⟨-, jm, hgen, hrel⟩ := h
  have hk : ∀ w, U.N * (U.ρ w * jm ()) = 0 := by
    intro w
    have hc := ArtinGaloisProofs.BoundedConductorFiniteness₂.nrm_ne (1 : ℂ) w
    have r : U.N * U.ρ w = (nrm 1 w)⁻¹ • (U.ρ w * U.N) := by
      rw [U.rel w, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have r2 : U.N * jm () = 0 := by rw [(hrel ()).1]; simp [hV]
    rw [← Matrix.mul_assoc, r, Matrix.smul_mul, Matrix.mul_assoc, r2, Matrix.mul_zero, smul_zero]
  have hS : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ LinearMap.ker U.N.mulVecLin := by
    rw [← hgen]
    refine iSup_le fun i => iSup_le fun w => ?_
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    simp [Matrix.mulVec_mulVec, hk w]
  exact mat_zero _ fun v => hS (Submodule.mem_top (x := v))

def triv (x : LF) (n : ℕ) : WD x n where
  ρ := 1
  N := 0
  smooth := by simp
  nil := IsNilpotent.zero
  rel := fun w => by simp
  ss := fun w => by simp

lemma triv_N (x : LF) (n : ℕ) : (triv x n).N = 0 := rfl

lemma triv_tr (x : LF) (n : ℕ) : (triv x n).tr = fun _ => (n : ℂ) := by
  funext w
  simp [WD.tr, triv]

lemma triv_unr (x : LF) (n : ℕ) : (triv x n).Unr := by
  refine ⟨rfl, ?_⟩
  simp [WD.inv, triv]

lemma res_triv {y : LF} (e : Ext x y) (n : ℕ) : WD.IsRes e (triv x n) (triv y n) :=
  ⟨1, by simp [triv], fun _ _ _ => by simp [triv]⟩

end ArtinGaloisProofs.condResUp2

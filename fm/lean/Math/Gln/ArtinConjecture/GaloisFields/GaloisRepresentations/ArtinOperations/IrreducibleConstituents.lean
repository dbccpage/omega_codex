import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.TensorSumDual
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.ArtinFamilyOperations

section mas
variable {G : Type} [Group G] [Fintype G]

def Inv {n : ℕ} (τ : G →* GL (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) : Prop :=
  ∀ g, ∀ y ∈ W, (τ g).val.mulVec y ∈ W

def Irr {n : ℕ} (τ : G →* GL (Fin n) ℂ) : Prop := 0 < n ∧ ∀ W, Inv τ W → W = ⊥ ∨ W = ⊤

theorem T_mul {n : ℕ} (τ : G →* GL (Fin n) ℂ) (a b : G) (y : Fin n → ℂ) :
    (τ (a * b)).val.mulVec y = (τ a).val.mulVec ((τ b).val.mulVec y) := by
  rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]

theorem T_inv {n : ℕ} (τ : G →* GL (Fin n) ℂ) (g : G) (y : Fin n → ℂ) :
    (τ g).val.mulVec ((τ g⁻¹).val.mulVec y) = y := by
  rw [← T_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.one_mulVec]

theorem T_inv' {n : ℕ} (τ : G →* GL (Fin n) ℂ) (g : G) (y : Fin n → ℂ) :
    (τ g⁻¹).val.mulVec ((τ g).val.mulVec y) = y := by
  rw [← T_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mulVec]

theorem maschke {n : ℕ} (τ : G →* GL (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) (hW : Inv τ W) :
    ∃ W', Inv τ W' ∧ IsCompl W W' := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  let P : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := W.subtype ∘ₗ W.projectionOnto C hC
  let T : G → (Fin n → ℂ) → (Fin n → ℂ) := fun g y => (τ g).val.mulVec y
  let π : (Fin n → ℂ) → (Fin n → ℂ) := fun y => (Fintype.card G : ℂ)⁻¹ • ∑ g : G, T g (P (T g⁻¹ y))
  let πl : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := π
      map_add' := fun x y => by
        simp only [π, T, Matrix.mulVec_add, map_add, ← smul_add, ← Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [π, T, Matrix.mulVec_smul, map_smul, RingHom.id_apply, Finset.smul_sum, smul_comm c] }
  have hPW : ∀ y, P y ∈ W := fun y => (W.projectionOnto C hC y).2
  have hPid : ∀ y ∈ W, P y = y := fun y hy => by
    show ((W.projectionOnto C hC) (⟨y, hy⟩ : W) : Fin n → ℂ) = y
    rw [Submodule.projectionOnto_apply_left]
  have hmem : ∀ y, πl y ∈ W := fun y =>
    W.smul_mem _ (W.sum_mem fun g _ => hW g _ (hPW _))
  have hid : ∀ y ∈ W, πl y = y := fun y hy => by
    show π y = y
    have : ∀ g : G, T g (P (T g⁻¹ y)) = y := fun g => by
      simp only [T]; rw [hPid _ (hW _ _ hy), T_inv]
    simp only [π, this, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  have hcomm : ∀ h y, πl (T h y) = T h (πl y) := fun h y => by
    show π (T h y) = T h (π y)
    simp only [π, T, Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 1
    rw [← (Group.mulLeft_bijective h).sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [mul_inv_rev]
    rw [T_mul τ g⁻¹ h⁻¹, T_inv' τ h, T_mul τ h g]
  let f : (Fin n → ℂ) →ₗ[ℂ] W := πl.codRestrict W hmem
  have hf : ∀ x : W, f x = x := fun x => Subtype.ext (hid x x.2)
  refine ⟨LinearMap.ker f, fun g y hy => ?_, LinearMap.isCompl_of_proj hf⟩
  rw [LinearMap.mem_ker] at hy ⊢
  have hy' : πl y = 0 := congrArg Subtype.val hy
  apply Subtype.ext
  show πl (T g y) = 0
  rw [hcomm, hy']
  exact Matrix.mulVec_zero _

def resRep {n : ℕ} (τ : G →* GL (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) (hW : Inv τ W) :
    G →* Module.End ℂ W where
  toFun g := (τ g).val.mulVecLin.restrict (fun y hy => hW g y hy)
  map_one' := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    simp
  map_mul' a b := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    exact T_mul τ a b y

def subrepresentationGL {n : ℕ} (τ : G →* GL (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) (hW : Inv τ W) :
    G →* GL (Fin (Module.finrank ℂ W)) ℂ :=
  (Units.map (LinearMap.toMatrixAlgEquiv (Module.finBasisOfFinrankEq ℂ W rfl)).toRingEquiv.toMonoidHom).comp
    (resRep τ W hW).toHomUnits

theorem trace_subrepresentationGL {n : ℕ} (τ : G →* GL (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) (hW : Inv τ W) (g : G) :
    (subrepresentationGL τ W hW g).val.trace = LinearMap.trace ℂ W (resRep τ W hW g) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasisOfFinrankEq ℂ W rfl)]
  rfl

theorem tr_split {n : ℕ} (τ : G →* GL (Fin n) ℂ) (W W' : Submodule ℂ (Fin n → ℂ)) (hW : Inv τ W)
    (hW' : Inv τ W') (hC : IsCompl W W') (g : G) :
    (τ g).val.trace = (subrepresentationGL τ W hW g).val.trace + (subrepresentationGL τ W' hW' g).val.trace := by
  have hI : DirectSum.IsInternal (fun b : Bool => cond b W W') :=
    (DirectSum.isInternal_submodule_iff_isCompl (fun b : Bool => cond b W W') (i := true) (j := false)
      (by decide) (by ext b; cases b <;> simp)).2 hC
  have hf : ∀ b : Bool, Set.MapsTo (τ g).val.mulVecLin (((fun b : Bool => cond b W W') b : Submodule ℂ (Fin n → ℂ)) : Set (Fin n → ℂ))
      (((fun b : Bool => cond b W W') b : Submodule ℂ (Fin n → ℂ)) : Set (Fin n → ℂ)) := fun b => by
    cases b
    · exact fun y hy => hW' g y hy
    · exact fun y hy => hW g y hy
  rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_apply', LinearMap.trace_eq_sum_trace_restrict hI hf,
    Fintype.sum_bool, trace_subrepresentationGL, trace_subrepresentationGL]
  rfl

theorem decomp : ∀ (n : ℕ) (τ : G →* GL (Fin n) ℂ), ∃ L : List (Σ d : ℕ, G →* GL (Fin d) ℂ),
    (∀ p ∈ L, Irr p.2) ∧ ∀ g, (τ g).val.trace = (L.map fun p => (p.2 g).val.trace).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro τ
  by_cases hI : Irr τ
  · exact ⟨[⟨n, τ⟩], by simpa using hI, fun g => by simp⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], by simp, fun g => by simp⟩
  have hex : ∃ W, Inv τ W ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
    have h0 : ¬ ∀ W, Inv τ W → W = ⊥ ∨ W = ⊤ := fun h => hI ⟨hn, h⟩
    obtain ⟨W, hW⟩ := not_forall.1 h0
    obtain ⟨h1, h2⟩ := Classical.not_imp.1 hW
    obtain ⟨h3, h4⟩ := not_or.1 h2
    exact ⟨W, h1, h3, h4⟩
  obtain ⟨W, hW, hb, ht⟩ := hex
  obtain ⟨W', hW', hC⟩ := maschke τ W hW
  have hsum := Submodule.finrank_add_eq_of_isCompl hC
  rw [Module.finrank_fin_fun] at hsum
  have ha : 0 < Module.finrank ℂ W := Nat.pos_of_ne_zero fun h => hb (Submodule.finrank_eq_zero.1 h)
  have ha' : 0 < Module.finrank ℂ W' := Nat.pos_of_ne_zero fun h => by
    have h0 := Submodule.finrank_eq_zero.1 h
    have := hC.sup_eq_top
    rw [h0, sup_bot_eq] at this
    exact ht this
  obtain ⟨L1, hL1, htr1⟩ := ih _ (by omega) (subrepresentationGL τ W hW)
  obtain ⟨L2, hL2, htr2⟩ := ih _ (by omega) (subrepresentationGL τ W' hW')
  refine ⟨L1 ++ L2, fun p hp => ?_, fun g => ?_⟩
  · rcases List.mem_append.1 hp with h | h
    · exact hL1 p h
    · exact hL2 p h
  · rw [List.map_append, List.sum_append, ← htr1, ← htr2, tr_split τ W W' hW hW' hC]

end mas
end ArtinGaloisProofs.ArtinFamilyOperations

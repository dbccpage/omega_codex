import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.TopForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch

variable {W : Type} [Field W] [Algebra Qbar W] {d : ℕ} (C : Coordinates W d)

@[elab_as_elim] theorem multiIndex_induction {P : (Fin d →₀ ℕ) → Prop} (zero : P 0)
    (succ : ∀ α i, P α → P (α + .single i 1)) (α : Fin d →₀ ℕ) : P α := by
  induction α using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n α _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n ih => rw [Finsupp.single_add, ← add_assoc]; exact succ _ _ ih

private theorem cast_succ_ne_zero (n : ℕ) : (n + 1 : W) ≠ 0 :=
  haveI := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  Nat.cast_add_one_ne_zero n

private theorem deriv_step (i j : Fin d) (m n : ℕ) (f : W) :
    C.D j ((m : W)⁻¹ * (C.D i)^[n] f) = (m : W)⁻¹ * (C.D i)^[n] (C.D j f) := by
  simp [Derivation.leibniz_inv, Function.Commute.iterate_right (C.D_comm j i) n f]

theorem taylorCoeff_zero (b : W) : taylorCoeff C 0 b = b := by
  simp [taylorCoeff]

theorem deriv_taylorCoeff (i : Fin d) (α : Fin d →₀ ℕ) (b : W) :
    C.D i (taylorCoeff C α b) = taylorCoeff C α (C.D i b) := by
  unfold taylorCoeff
  induction List.finRange d with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, deriv_step, ih, List.foldr_cons]

theorem taylorCoeff_succ (i : Fin d) (α : Fin d →₀ ℕ) (b : W) :
    taylorCoeff C (α + .single i 1) b = ((α i + 1 : ℕ) : W)⁻¹ * C.D i (taylorCoeff C α b) := by
  unfold taylorCoeff
  have hn := List.nodup_finRange d
  have hi := List.mem_finRange i
  generalize List.finRange d = l at hn hi
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hn
    rw [List.foldr_cons, List.foldr_cons, deriv_step]
    by_cases h : i = j
    · subst h
      rw [List.foldr_ext _ (fun i f => ((α i).factorial : W)⁻¹ * (C.D i)^[α i] f) b fun k hk f => by
        have : i ≠ k := fun h => hn.1 (h ▸ hk)
        simp [this]]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul, mul_inv,
        Function.iterate_succ_apply, mul_assoc]
    · have := Function.Commute.iterate_left (f := C.D j) (g := fun f => ((α i + 1 : ℕ) : W)⁻¹ * f)
        (fun f => deriv_step C i j _ 0 f) (α j)
      have e : (α + Finsupp.single i 1 : Fin d →₀ ℕ) j = α j := by simp [h]
      rw [ih hn.2 (by simpa [h] using hi), e, this, mul_left_comm]

theorem taylorCoeff_single (i : Fin d) (b : W) : taylorCoeff C (.single i 1) b = C.D i b := by
  simpa [taylorCoeff_zero] using taylorCoeff_succ C i 0 b

def taylorAddHom : W →+ MvPowerSeries (Fin d) W :=
  .mk' (fun b α => taylorCoeff C α b) fun a b => by
    funext α
    change taylorCoeff C α (a + b) = taylorCoeff C α a + taylorCoeff C α b
    induction α using multiIndex_induction with
    | zero => simp only [taylorCoeff_zero]
    | succ α i ih => simp only [taylorCoeff_succ, ih, map_add, mul_add]

theorem constantCoeff_taylorAddHom (b : W) : (taylorAddHom C b).constantCoeff = b := taylorCoeff_zero C b

theorem pderiv_taylorAddHom (i : Fin d) (b : W) :
    MvPowerSeries.pderiv i (taylorAddHom C b) = taylorAddHom C (C.D i b) := by
  ext α
  rw [MvPowerSeries.coeff_pderiv]
  change taylorCoeff C _ b * _ = taylorCoeff C α _
  rw [taylorCoeff_succ, deriv_taylorCoeff, mul_comm, Nat.cast_succ,
    mul_inv_cancel_left₀ (cast_succ_ne_zero _)]

theorem taylorAddHom_algebraMap (c : Qbar) :
    taylorAddHom C (algebraMap Qbar W c) = MvPowerSeries.C (algebraMap Qbar W c) :=
  haveI := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  MvPowerSeries.pderiv.ext (by simp [pderiv_taylorAddHom]) (by simp [constantCoeff_taylorAddHom])

theorem taylorAddHom_mul (a b : W) : taylorAddHom C (a * b) = taylorAddHom C a * taylorAddHom C b := by
  ext α
  induction α using multiIndex_induction generalizing a b with
  | zero => simp [constantCoeff_taylorAddHom]
  | succ α i ih =>
    apply mul_right_cancel₀ (cast_succ_ne_zero (α i))
    simp only [← MvPowerSeries.coeff_pderiv, pderiv_taylorAddHom, Derivation.leibniz, smul_eq_mul,
      map_add, ih]

def taylor (C : Coordinates W d) : W →ₐ[Qbar] MvPowerSeries (Fin d) W where
  __ := taylorAddHom C
  map_one' := by simpa using taylorAddHom_algebraMap C 1
  map_mul' := taylorAddHom_mul C
  commutes' c := (taylorAddHom_algebraMap C c).trans MvPowerSeries.algebraMap_apply.symm

theorem coeff_taylor (α : Fin d →₀ ℕ) (b : W) : (taylor C b).coeff α = taylorCoeff C α b := rfl

theorem taylor_x (i : Fin d) : taylor C (C.x i) = MvPowerSeries.C (C.x i) + MvPowerSeries.X i := by
  have := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  change taylorAddHom C _ = _
  refine MvPowerSeries.pderiv.ext (fun j => ?_) (by simp [constantCoeff_taylorAddHom])
  rw [pderiv_taylorAddHom, C.D_x]
  split_ifs with h
  · simpa [h] using taylorAddHom_algebraMap C 1
  · simp [MvPowerSeries.pderiv_X_of_ne (Ne.symm h)]

private theorem deriv_comp {F : Type} [Field F] [Algebra Qbar F] (C' : Coordinates F d)
    (f : W →ₐ[Qbar] F) (hf : ∀ i, f (C.x i) = C'.x i) (i : Fin d) (b : W) :
    C'.D i (f b) = f (C.D i b) := by
  let _ : Algebra W F := f.toRingHom.toAlgebra
  have : IsScalarTower Qbar W F := .of_algHom f
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff W]
  intro φ
  have h : φ (C'.D i (f b)) = ∑ j, φ (C'.D i (f (C.x j))) * C.D j b :=
    C.derivation_apply (φ.compDer ((C'.D i).compAlgebraMap W)) b
  have h' : f (C.D i b) = C.D i b • (1 : F) := Algebra.algebraMap_eq_smul_one (C.D i b)
  rw [map_sub, h, h', map_smul]
  simp [hf, C'.D_x, apply_ite φ, mul_comm]

theorem taylorCoeff_map {F : Type} [Field F] [Algebra Qbar F] (C' : Coordinates F d) (f : W →ₐ[Qbar] F)
    (hf : ∀ i, f (C.x i) = C'.x i) (α : Fin d →₀ ℕ) (b : W) :
    taylorCoeff C' α (f b) = f (taylorCoeff C α b) := by
  induction α using multiIndex_induction with
  | zero => simp only [taylorCoeff_zero]
  | succ α i ih => simp only [taylorCoeff_succ, ih, deriv_comp C C' f hf, map_mul, map_inv₀, map_natCast]

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch

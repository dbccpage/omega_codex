import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

open Classical

namespace PadicSections.G.JacobianThetaData

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem deg_map [IsAlgClosed Ω] (C : Cv K Ω) (hF : B.IsFunField Ω C.F) (f : C.CurvePlace₂ → C.CurvePlace₂)
    (X : C.Dv) : B.HDiv.deg (Finsupp.mapDomain f X) = B.HDiv.deg X := by
  have h1 : ∀ V : C.CurvePlace₂, V.deg = 1 := fun V => PadicSections.V.CPDeg1_main Ω C.F hF V
  unfold B.HDiv.deg
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  exact Finsupp.sum_congr fun V _ => by rw [h1, h1]

theorem curve_principal_le_degreeZero [IsAlgClosed Ω] (C : Cv K Ω) (hF : B.IsFunField Ω C.F) :
    B.Prin Ω C.F ≤ B.DegreeZeroDivisors Ω C.F := fun D hD =>
  (AddMonoidHom.mem_ker).2 (PadicSections.K.deg_principal_eq_zero Ω C.F hF D hD)


structure Dat (C : Cv K Ω) where
  act : ∀ (σ : Ω ≃ₐ[K] Ω) (X : C.Dv), X ∈ B.DegreeZeroDivisors Ω C.F → C.gs σ X ∈ B.DegreeZeroDivisors Ω C.F
  one : ∀ X : C.Dv, C.gs 1 X = X
  mul : ∀ (σ τ : Ω ≃ₐ[K] Ω) (X : C.Dv), C.gs (σ * τ) X = C.gs σ (C.gs τ X)
  rp : Sp Ω → C.CurvePlace₂ → C.CurvePlace₂
  rpd : ∀ (s : Sp Ω) (X : C.Dv), X ∈ B.DegreeZeroDivisors Ω C.F → Finsupp.mapDomain (rp s) X ∈ B.DegreeZeroDivisors Ω C.F
  η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ
  d : C.Dv → Ω
  c : ↥(B.Prin Ω C.F) → Ωˣ
  χ : ↥(B.Prin Ω C.F) →+ ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ

variable {C : Cv K Ω}

def gsD (D : Dat C) (σ : Ω ≃ₐ[K] Ω) : ↥(B.DegreeZeroDivisors Ω C.F) →+ ↥(B.DegreeZeroDivisors Ω C.F) :=
  AddMonoidHom.codRestrict ((B.HDiv.push (C.lift σ)).comp (B.DegreeZeroDivisors Ω C.F).subtype) _
    fun X => D.act σ X X.2

@[instance_reducible] def degreeZeroDivisorGaloisAction (D : Dat C) : DistribMulAction (Ω ≃ₐ[K] Ω) ↥(B.DegreeZeroDivisors Ω C.F) where
  smul σ X := gsD D σ X
  one_smul X := Subtype.ext (D.one X)
  mul_smul σ τ X := Subtype.ext (D.mul σ τ X)
  smul_zero σ := map_zero (gsD D σ)
  smul_add σ X Y := map_add (gsD D σ) X Y

def iota : ↥((B.Prin Ω C.F).addSubgroupOf (B.DegreeZeroDivisors Ω C.F)) →+ ↥(B.Prin Ω C.F) where
  toFun y := ⟨((y : ↥(B.DegreeZeroDivisors Ω C.F)) : C.Dv), y.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def degreeZeroDivisorReduction (D : Dat C) (s : Sp Ω) : ↥(B.DegreeZeroDivisors Ω C.F) →+ ↥(B.DegreeZeroDivisors Ω C.F) :=
  AddMonoidHom.codRestrict ((Finsupp.mapDomain.addMonoidHom (D.rp s)).comp (B.DegreeZeroDivisors Ω C.F).subtype) _
    fun X => D.rpd s X X.2

def mkT (D : Dat C) : ThetaVarietyData K Ω where
  M := ↥(B.DegreeZeroDivisors Ω C.F)
  act := degreeZeroDivisorGaloisAction D
  Λ := (B.Prin Ω C.F).addSubgroupOf (B.DegreeZeroDivisors Ω C.F)
  ϑ X := ((Additive.toMul (D.η X) : Ωˣ) : Ω) * D.d (C.κ + (X : C.Dv))
  c y := D.c (iota y) * Additive.toMul (D.η y)
  χ := D.χ.comp iota
  fl X := C.fl (X : C.Dv)
  red s := degreeZeroDivisorReduction D s

def vv (D : Dat C) (X : (mkT D).M) : C.Dv := @Subtype.val C.Dv (· ∈ B.DegreeZeroDivisors Ω C.F) X

def mk (D : Dat C) (X : C.Dv) (h : X ∈ B.DegreeZeroDivisors Ω C.F) : (mkT D).M := (⟨X, h⟩ : ↥(B.DegreeZeroDivisors Ω C.F))

theorem vv_mk_eq_self (D : Dat C) (X : C.Dv) (h : X ∈ B.DegreeZeroDivisors Ω C.F) : vv D (mk D X h) = X := rfl

theorem underlyingDivisor_mem_degreeZero (D : Dat C) (X : (mkT D).M) : vv D X ∈ B.DegreeZeroDivisors Ω C.F :=
  @Subtype.property C.Dv (· ∈ B.DegreeZeroDivisors Ω C.F) X

theorem eq_of_underlyingDivisor_eq (D : Dat C) {X Y : (mkT D).M} (h : vv D X = vv D Y) : X = Y :=
  @Subtype.ext C.Dv (· ∈ B.DegreeZeroDivisors Ω C.F) X Y h

theorem underlyingDivisor_add (D : Dat C) (X Y : (mkT D).M) : vv D (X + Y) = vv D X + vv D Y := rfl
theorem underlyingDivisor_neg (D : Dat C) (X : (mkT D).M) : vv D (-X) = - vv D X := rfl
theorem vv_map_sub (D : Dat C) (X Y : (mkT D).M) : vv D (X - Y) = vv D X - vv D Y := rfl
theorem underlyingDivisor_zero (D : Dat C) : vv D (0 : (mkT D).M) = 0 := rfl
theorem vv_map_nsmul (D : Dat C) (n : ℕ) (X : (mkT D).M) : vv D (n • X) = n • vv D X :=
  AddSubgroup.coe_nsmul _ _ _
theorem vv_map_zsmul (D : Dat C) (n : ℤ) (X : (mkT D).M) : vv D (n • X) = n • vv D X :=
  AddSubgroup.coe_zsmul _ _ _

theorem smul_val (D : Dat C) (σ : Ω ≃ₐ[K] Ω) (X : (mkT D).M) :
    vv D (σ • X) = C.gs σ (vv D X) := rfl

theorem red_val (D : Dat C) (s : Sp Ω) (X : (mkT D).M) :
    vv D ((mkT D).red s X) = Finsupp.mapDomain (D.rp s) (vv D X) := rfl

theorem mem_Λ (D : Dat C) (X : (mkT D).M) : X ∈ (mkT D).Λ ↔ vv D X ∈ B.Prin Ω C.F := Iff.rfl

theorem ϑ_eq (D : Dat C) (X : (mkT D).M) :
    (mkT D).ϑ X = ((Additive.toMul (D.η X) : Ωˣ) : Ω) * D.d (C.κ + vv D X) := rfl

theorem divisorClassField_eq_underlyingDivisor (D : Dat C) (X : (mkT D).M) : (mkT D).fl X = C.fl (vv D X) := rfl

end PadicSections.G.JacobianThetaData

import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExactPoleOrder.PeriodAtEmbedding
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExactPoleOrder.ExactPole
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped TensorProduct Matrix
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L PadicHodge
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFieldsProofs.BaseRepresentationDeRham
namespace ArtinAllFieldsProofs.ExactPoleOrder
variable {p : ℕ} [Fact p.Prime]

theorem no_per (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (E : PField p) [FiniteDimensional ℚ_[p] E]
    {w₀ : ℕ} {V : LRep p C.N} (h𝒦 : Big C 𝒦) (hE : UnramifiedQuadraticBase C ≤ E) (hV : BaseRep C 𝒦 w₀ V)
    {χ : PadicHodge.Γ p → (Qp p)ˣ} (hχ : IsChi χ) {u : Fin C.N → PadicHodge.Γ p → (Qp p)ˣ}
    (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1)))
    (hcoef : ∀ g ∈ H0 p, ∀ i j, (V g).val i j ∈ K0 p)
    (hsum : ∀ g ∈ H0 p, ∀ i j : Fin C.N, ((0 < i.val ∧ i.val < C.N - 1) ∨ (0 < j.val ∧ j.val < C.N - 1)) →
      (V g).val i j = if i = j then (twistedOrdinaryCharacter C χ u w₀ i g : Qp p) else 0)
    (hpole : ∃ x : Fin C.N → ArtinSoluble.P.BdRScalarExtension p, (∀ i, x i ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) ∧
      (∀ g ∈ H0 p, (((twistedOrdinaryCharacter C χ u w₀ (Fin.last _) g)⁻¹ : (Qp p)ˣ) : Qp p) •
        ((V g).val.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) *ᵥ fun i => ArtinSoluble.P.DeRhamPeriods₂.ga g (x i)) = x) ∧
      (∀ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-(C.h 0 - C.h (Fin.last _)))) ∧
      ∃ i, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (x i) ∉ ArtinSoluble.P.DeRhamPeriods₂.Fil p (-(C.h 0 - C.h (Fin.last _)) + 1))
    {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ C.N) (σ : Sg E) (hσ : ∀ a : E, (a : Qp p) ∈ UnramifiedQuadraticBase C → σ a = (a : Qp p))
    (hline : i < C.N → ∀ v v0 : PeriodModule.Sub C.N i → ArtinSoluble.P.BdRScalarExtension p, WedgeTwistInvariantVector₂ C 𝒦 V χ u w₀ i v → WedgeTwistInvariantVector₂ C 𝒦 V χ u w₀ i v0 → v0 ≠ 0 →
      ∃ a : Qp p, v = fun s => algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) a * v0 s)
    (k : Sg E → ℕ) (hk : k σ = (if i = C.N then (C.h 0 - C.h (Fin.last _)).toNat else 0) + 1) :
    ¬ PeriodModule.HasPer 𝒦.fixingSubgroup
      (PeriodModule.twistedExteriorPower₂ i (fun h => (Soft.tm E (V h)).val) (fun g => Soft.tu E (partialCharacterProduct C χ u w₀ i g)))
      (AlgHom.id ℤ_[p] (PadicHodge.OE E)) (C.h 0 - C.h (Fin.last _)).toNat k := by
  classical
  intro hP
  have hG := Soft.le_h0 h𝒦.1
  have hK : K0 p = UnramifiedQuadraticBase C := UnramifiedQuadraticCyclotomic.k0_eq C
  have hE' : K0 p ≤ E := hK ▸ hE
  have hη : ∀ g ∈ H0 p, partialCharacterProduct C χ u w₀ i g ∈ Soft.G0 p := fun g hg => (Soft.G0 p).prod_mem fun l _ => by
    split_ifs
    · exact Soft.psi_mem hχ hu w₀ _ hg
    · exact (Soft.G0 p).one_mem
  have key : ∀ g ∈ (𝒦.fixingSubgroup : Subgroup (PadicHodge.Γ p)),
      (PeriodModule.twistedExteriorPower₂ i (fun h => (Soft.tm E (V h)).val) (fun g => Soft.tu E (partialCharacterProduct C χ u w₀ i g)) g).map (fun a : PadicHodge.OE E => (a : Qp p)) =
        PeriodModule.twistedExteriorPower₂ i (fun h => (V h).val) (partialCharacterProduct C χ u w₀ i) g := fun g hg => by
    have e1 : (Soft.tm E (V g)).val.map (PadicHodge.OE E).val = (V g).val :=
      congrArg Units.val (Soft.rho_spec (H := 𝒦.fixingSubgroup) hV.crys.1.1 (fun g hg a b => hE' (hcoef g (hG hg) a b)) hV.one hg).1
    have e2 := Soft.coe_integralUnit_of_mem (E := E) hE' (hη g (hG hg))
    ext a b
    have e3 := congrFun (congrFun (PeriodModule.CompoundMinorVanishing.cmp_map (i := i) ((PadicHodge.OE E).val : PadicHodge.OE E →+* Qp p) (Soft.tm E (V g)).val) a) b
    have e4 : ((((Soft.tu E (partialCharacterProduct C χ u w₀ i g))⁻¹ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) = ((partialCharacterProduct C χ u w₀ i g)⁻¹ : (Qp p)ˣ) := by
      have h := congrArg (fun a : PadicHodge.OE E => (a : Qp p)) (Units.inv_mul (Soft.tu E (partialCharacterProduct C χ u w₀ i g)))
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, e2] at h
      rw [Units.val_inv_eq_inv_val]
      exact eq_inv_of_mul_eq_one_left h
    simp only [PeriodModule.twistedExteriorPower₂, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Subalgebra.coe_mul, e4]
    congr 1
    exact e3.symm.trans (by rw [show (Soft.tm E (V g)).val.map ((PadicHodge.OE E).val : PadicHodge.OE E →+* Qp p) = (V g).val from e1])
  have fixed : ∀ h ∈ (𝒦.fixingSubgroup : Subgroup (PadicHodge.Γ p)), ∀ a b,
      σ (G.toE E (PeriodModule.twistedExteriorPower₂ i (fun h => (Soft.tm E (V h)).val) (fun g => Soft.tu E (partialCharacterProduct C χ u w₀ i g)) h a b)) =
        ((PeriodModule.twistedExteriorPower₂ i (fun h => (Soft.tm E (V h)).val) (fun g => Soft.tu E (partialCharacterProduct C χ u w₀ i g)) h a b : PadicHodge.OE E) : Qp p) :=
    fun h hh a b => hσ _ <| by
      have e : ((PeriodModule.twistedExteriorPower₂ i (fun h => (Soft.tm E (V h)).val) (fun g => Soft.tu E (partialCharacterProduct C χ u w₀ i g)) h a b : PadicHodge.OE E) : Qp p) =
          PeriodModule.twistedExteriorPower₂ i (fun h => (V h).val) (partialCharacterProduct C χ u w₀ i) h a b := congrFun (congrFun (key h hh) a) b
      change _ ∈ UnramifiedQuadraticBase C
      refine (congrArg (· ∈ UnramifiedQuadraticBase C) e).mpr ?_
      rw [← hK]
      simp only [PeriodModule.twistedExteriorPower₂, Matrix.smul_apply, smul_eq_mul, PeriodModule.cmp, Matrix.det_apply, Units.val_inv_eq_inv_val]
      refine (K0 p).mul_mem ((K0 p).inv_mem (hη h (hG hh)).1) (sum_mem fun π _ => ?_)
      rw [Units.smul_def, zsmul_eq_mul]
      exact (K0 p).mul_mem (intCast_mem _ _) (prod_mem fun r _ => hcoef h (hG hh) _ _)
  obtain ⟨v, hv0, hee, hinv, hfil⟩ := bridge hP σ fixed
  have hvW : WedgeTwistInvariantVector₂ C 𝒦 V χ u w₀ i v := ⟨hee, fun g hg => by
    rw [← key g hg, Matrix.map_map]; exact hinv g hg⟩
  have hh : (((C.h 0 - C.h (Fin.last _)).toNat : ℕ) : ℤ) = C.h 0 - C.h (Fin.last _) :=
    Int.toNat_of_nonneg (by
      simp only [Const.h, Fin.val_last, Fin.val_zero]
      have : (0:ℤ) ≤ C.κ * (2 * C.b : ℕ) := by positivity
      push_cast at this ⊢
      nlinarith)
  rcases hiN.lt_or_eq with hlt | rfl
  · rw [hk, if_neg hlt.ne] at hfil
    obtain ⟨v0, hW0, s, hs⟩ := pole C 𝒦 h𝒦.1 hχ hu hsum hpole hi1 hlt
    have hv00 : v0 ≠ 0 := fun h => hs (by rw [h, Pi.zero_apply, map_zero]; exact zero_mem _)
    obtain ⟨a, rfl⟩ := hline hlt v v0 hvW hW0 hv00
    have ha : a ≠ 0 := fun h => hv0 (funext fun s => by simp [h])
    have e := hfil s
    rw [hh, map_mul, ArtinSoluble.P.DeRhamPeriods₂.component_algebraMap, ArtinSoluble.P.DeRhamPeriods₂.fil_smul_iff ha] at e
    exact hs (by simpa using e)
  · rw [hk, if_pos rfl] at hfil
    refine hv0 (top C 𝒦 hV hχ hu hvW fun s => ?_)
    have e := hfil s
    push_cast at e
    simpa using e

end ArtinAllFieldsProofs.ExactPoleOrder

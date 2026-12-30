import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.UnitCoefficientStatement
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.StableSpaceStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.LinearBijection

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

theorem mem_C_y (C : IntermediateField (RationalBaseField₂ k0 y) Kt) : y ∈ C := by
  have := C.algebraMap_mem (⟨y, IntermediateField.mem_adjoin_simple_self k0 y⟩ : RationalBaseField₂ k0 y)
  simpa using this

variable {p : ℕ} [Fact p.Prime] [NeZero p] [Finite k0] [CharP k0 p]
  {C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt} {n : ℕ} {w w' : Kt} {Si Fs : Finset k0} {ga : ℤ}
  {om : KummerReductionSourceData.TeichmullerMapData k0 p} {D : PsiSemilinearData.Dat Kt (Nat.card k0)} {Dp : PsiSemilinearData.Dat Kt p} {de dv : B.HDiv k0 C}

theorem st_of (h0 : UnitCoefficientGivesFiniteSpace) (hPs : SemilinearMapRestricts) (hFF : IntermediateIsFunctionField) (hIn : StIn)
    (hs : FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp)
    (hde : DeP p k0 Kt y C Si Fs Dp de) (hdv : DvP k0 Kt y C n w dv) :
    ∃ St : Submodule k0 Kt, FiniteDimensional k0 St ∧ (St : Set Kt) ⊆ ShiftedRiemannRochSpace C de (fun P => SupportIndicator C Fs P - dv P) ∧
      Set.BijOn (T0 D n w) St St ∧
      ∀ yC ∈ ElementsEqualTo C y, ga.toNat - 1 + Nat.card (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) ≤ Module.finrank k0 St := by
  obtain ⟨yF, hyF, ⟨th, hMD⟩, -, hunit⟩ := hs.1.onC
  have hyF' : (yF : Kt) = y := hyF
  let fC : C := ⟨w ^ n, hs.1.f_mem⟩
  obtain ⟨L, hL, hL1⟩ := hs.1.ord yF hyF fC rfl
  obtain ⟨DC, hDC, hcomp⟩ := hPs p k0 Kt y C K1 n w w' Si Fs ga om D Dp hs yF hyF
  let ι : C →ₐ[k0] Kt := { C.val.toRingHom with commutes' := fun a => rfl }
  have hι : Function.Injective ι := ι.toRingHom.injective
  have htr : Transcendental k0 y := by
    have h := hMD.1
    rw [Transcendental, ← isAlgebraic_algHom_iff ι hι] at h
    simpa [Transcendental, ι, hyF'] using h
  have hFC : B.IsFunField k0 C := hFF k0 Kt y C hs.1.fun_field htr
  let g : C := fC ^ ((Nat.card k0 - 1) / n)
  have hg : ∀ v ∈ KummerReductionSourceData.PlacesOverSubfield (K := C) k0, v ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yF Fs → v.valuation g = 1 := by
    intro v hv hvS
    simp [g, map_pow, hunit v hv hvS fC rfl]
  obtain ⟨St, hfin, hsub, hbij, hdim⟩ :=
    h0 p k0 C yF th g Fs om DC L _ hFC hMD hDC hs.1.add hg hL hL1
  have hc : ∀ c : C, T0 D n w (ι.toLinearMap c) = ι.toLinearMap (PsiSemilinearData.psi DC (g * c)) := by
    intro c
    show PsiSemilinearData.psi D ((w ^ n) ^ ((Nat.card k0 - 1) / n) * (c : Kt)) = ((PsiSemilinearData.psi DC (g * c) : C) : Kt)
    rw [hcomp]
    simp [g, fC]
  have hbij' : Set.BijOn (T0 D n w) (St.map ι.toLinearMap) (St.map ι.toLinearMap) := by
    rw [Submodule.map_coe]
    exact bijOn_image (g := ι.toLinearMap) hι hc hbij
  have hfr : Module.finrank k0 (St.map ι.toLinearMap) = Module.finrank k0 St :=
    (Submodule.equivMapOfInjective _ hι St).finrank_eq.symm
  refine ⟨St.map ι.toLinearMap, inferInstance, ?_, hbij', ?_⟩
  · refine hIn p k0 Kt y C K1 n w w' Si Fs ga om D Dp de dv hs hde hdv yF th hyF' hMD _ inferInstance ?_ hbij'
    intro b hb
    obtain ⟨c, hcS, rfl⟩ := Submodule.mem_map.1 hb
    exact ⟨c, hsub hcS, rfl⟩
  · intro yC hyC
    have : yC = yF := Subtype.ext (hyC.trans hyF'.symm)
    subst this
    rw [hfr]; exact hdim

end InverseFrobeniusLinearOrders
end G
end PadicSections

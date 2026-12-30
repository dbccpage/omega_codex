import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.ModelStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.TautologicalModel
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.ModelTransport

noncomputable section

open Classical

namespace PadicSections.G.SubfieldModel

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B

theorem zmE (hMp0 : FunctionFieldMapProperties) : PadicSections.G.ModelStatements.ZmE := by
  intro p K k _ _ _ 𝒯 Ω _ _ hp hU N MX hMX C₂ j hC₂ hMp
  obtain ⟨-, -, hFL1, hFL2, -⟩ := hMp0 p k k Ω hp hU C₂ MX.C hC₂.1 hMX.2.1.1 j hMp
  have hjinj : Function.Injective j := (j : C₂.F →+* MX.C.F).injective
  have hL1 := hMX.2.2.1
  have hL3 := hMX.2.2.2.2.1
  let S : Subfield (fx k 𝒯.ρ N) := ((j : C₂.F →+* MX.C.F).fieldRange).comap MX.j
  have hSk : ∀ c : k, algebraMap k (fx k 𝒯.ρ N) c ∈ S := by
    intro c
    show MX.j (algebraMap k (fx k 𝒯.ρ N) c) ∈ (j : C₂.F →+* MX.C.F).fieldRange
    rw [hL1 c, RingHom.mem_fieldRange]
    exact ⟨algebraMap Ω C₂.F (algebraMap k Ω c), j.commutes _⟩
  let Z : IntermediateField k 𝒯.T :=
    (S.map ((fx k 𝒯.ρ N).val : fx k 𝒯.ρ N →+* 𝒯.T)).toIntermediateField
      (fun c => ⟨algebraMap k (fx k 𝒯.ρ N) c, hSk c, rfl⟩)
  have hZ : Z ≤ fx k 𝒯.ρ N := by
    rintro x ⟨y, -, rfl⟩; exact y.2
  have hmemZ : ∀ y : fx k 𝒯.ρ N, (y : 𝒯.T) ∈ Z ↔ MX.j y ∈ (j : C₂.F →+* MX.C.F).range := by
    intro y
    constructor
    · rintro ⟨y', hy', hyy⟩
      have : y' = y := Subtype.ext hyy
      subst this
      obtain ⟨f, hf⟩ := (RingHom.mem_fieldRange).1 hy'
      exact ⟨f, hf⟩
    · rintro ⟨f, hf⟩
      exact ⟨y, (RingHom.mem_fieldRange).2 ⟨f, hf⟩, rfl⟩
  have hex : ∀ z : Z, ∃ f : C₂.F, j f = MX.j (IntermediateField.inclusion hZ z) := fun z =>
    (hmemZ (IntermediateField.inclusion hZ z)).1 z.2
  choose fz hfz using hex
  have hfzFL : ∀ z, fz z ∈ C₂.FunctionSubfieldOver (k0 k k Ω) := fun z => hFL1 _ (by
    rw [hfz, hL3]; exact ⟨_, rfl⟩)
  let jZ : Z →+* C₂.F :=
    { toFun := fz
      map_one' := hjinj (by rw [hfz, map_one, map_one, map_one])
      map_mul' := fun a b => hjinj (by rw [hfz, map_mul, map_mul, map_mul, hfz, hfz])
      map_zero' := hjinj (by rw [hfz, map_zero, map_zero, map_zero])
      map_add' := fun a b => hjinj (by rw [hfz, map_add, map_add, map_add, hfz, hfz]) }
  letI := PadicSections.G.FunctionsOverBaseAlgebra.baseFunctionsAlgebra C₂
  let ψ : Z →+* C₂.FunctionSubfieldOver (k0 k k Ω) := jZ.codRestrict (C₂.FunctionSubfieldOver (k0 k k Ω)) hfzFL
  have hbij : Function.Bijective ψ := by
    refine ⟨ψ.injective, fun w => ?_⟩
    have h1 : j w.1 ∈ MX.C.FunctionSubfieldOver (k0 k k Ω) := hFL2 _ le_rfl w.1 w.2
    rw [hL3, RingHom.mem_fieldRange] at h1
    obtain ⟨y, hy⟩ := h1
    have hyZ : (y : 𝒯.T) ∈ Z := (hmemZ y).2 ⟨w.1, hy.symm⟩
    refine ⟨⟨y, hyZ⟩, Subtype.ext (hjinj ?_)⟩
    show j (fz ⟨y, hyZ⟩) = j w.1
    rw [hfz, ← hy]; rfl
  let Ψ := RingEquiv.ofBijective ψ hbij
  have hψ : ∀ c, Ψ (algebraMap k Z c) = algebraMap k (C₂.FunctionSubfieldOver (k0 k k Ω)) ((RingEquiv.refl k) c) := by
    intro c
    apply Subtype.ext
    apply hjinj
    show j (fz (algebraMap k Z c)) = j (algebraMap Ω C₂.F (algebraMap k Ω c))
    rw [hfz, j.commutes, (IntermediateField.inclusion hZ).commutes, hL1]
  obtain ⟨e₂, hok₂⟩ := PadicSections.G.SelfModelExistence.curveIsModelOfItsFunctions_holds p k Ω hp hU C₂ hC₂
  have hmo := PadicSections.G.ModelTransport.model_ok_of_ringEquiv _ hok₂ Ψ hψ
  exact ⟨Z, hZ, _, _, hmo, fun z => hfz z, hmemZ⟩

end PadicSections.G.SubfieldModel

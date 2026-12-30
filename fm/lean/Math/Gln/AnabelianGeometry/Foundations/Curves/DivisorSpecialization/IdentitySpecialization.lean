import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.ReductionAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.ValueAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.ResidueRational

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IdentitySpecialization (Ω : Type) [Field Ω] : Sp Ω where
  w := ⊤
  ρ := SubringClass.subtype (⊤ : ValuationSubring Ω)
  loc := ⟨fun a ha => by
    have h0 : (a : Ω) ≠ 0 := fun h => by simp [h] at ha
    exact ⟨⟨a, ⟨(a : Ω)⁻¹, ValuationSubring.mem_top _⟩, Subtype.ext (by simp [h0]),
      Subtype.ext (by simp [h0])⟩, rfl⟩⟩

def SpecializationPreimageSubring {Ω : Type} [Field Ω] (s : Sp Ω) (M : Subring Ω) : Subring Ω where
  carrier := {x | ∃ h : x ∈ s.w, s.ρ ⟨x, h⟩ ∈ M}
  one_mem' := ⟨one_mem _, by
    have e : s.ρ ⟨1, one_mem _⟩ = 1 := s.ρ.map_one
    rw [e]; exact M.one_mem⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    have : (⟨a * b, mul_mem ha hb⟩ : s.w) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul]; exact M.mul_mem ha' hb'
  zero_mem' := ⟨zero_mem _, by
    have e : s.ρ ⟨0, zero_mem _⟩ = 0 := s.ρ.map_zero
    rw [e]; exact M.zero_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨add_mem ha hb, ?_⟩
    have : (⟨a + b, add_mem ha hb⟩ : s.w) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add]; exact M.add_mem ha' hb'
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨neg_mem ha, ?_⟩
    have : (⟨-a, neg_mem ha⟩ : s.w) = -⟨a, ha⟩ := rfl
    rw [this, map_neg]; exact M.neg_mem ha'

def SpecializationRestrictHom {Ω : Type} [Field Ω] (s : Sp Ω) (M : Subring Ω) : SpecializationPreimageSubring s M →+* Ω where
  toFun a := s.ρ ⟨a.1, a.2.1⟩
  map_one' := s.ρ.map_one
  map_mul' a b := by
    have : (⟨(a * b : SpecializationPreimageSubring s M).1, (a * b).2.1⟩ : s.w) = ⟨a.1, a.2.1⟩ * ⟨b.1, b.2.1⟩ := rfl
    simp only [this, map_mul]
  map_zero' := s.ρ.map_zero
  map_add' a b := by
    have : (⟨(a + b : SpecializationPreimageSubring s M).1, (a + b).2.1⟩ : s.w) = ⟨a.1, a.2.1⟩ + ⟨b.1, b.2.1⟩ := rfl
    simp only [this, map_add]

theorem exists_reduction_to_infinity (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) (hJ8L : J8L) (hSp0 : RingHomExtendsToSpecialization) (hPv : PlaceDivisorSecondStatement) :
    ExistsReductionToInfinity := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC C' hC' P hP
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hOvid : (IdentitySpecialization Ω).IsSpecializationOver (k0 K k Ω) := fun c _ => ⟨ValuationSubring.mem_top _, rfl⟩
  obtain ⟨hX1, -⟩ := hXt p K k Ω hp hU C' hC' (k0 K k Ω) P le_rfl hP
  obtain ⟨s₁, hs₁, hs₁P⟩ := hX1 (IdentitySpecialization Ω) C'.inf hOvid
  have hOv₁ : s₁.IsSpecializationOver (k0 K k Ω) := fun c hc => hs₁ c hc c (hOvid c hc)
  obtain ⟨u₁', rd₁', rp₁', hR₁'⟩ := hJR p K k Ω hp hU C' hC' s₁ hOv₁
  have hrp₁ : rp₁' P = C'.inf := hs₁P u₁' rd₁' rp₁' hR₁'
  have hL := (hJ8L p K k Ω hp hU C' hC' s₁ u₁' rd₁' rp₁' hOv₁ hR₁').2.2 (k0 K k Ω) hCl hOv₁
  have hinf : C'.IsRationalPointOver (k0 K k Ω) C'.inf :=
    pointOver_mono hPv p K k Ω hp hU C' hC' bot_le _ hC'.2.2.2.2.2.2.2.1
  let M : Subring Ω := (k0 K k Ω).toSubalgebra.toSubring
  obtain ⟨s₀, hs₀τ, hs₀k⟩ := hSp0 Ω (SpecializationPreimageSubring s₁ M) (k0 K k Ω).toSubfield (SpecializationRestrictHom s₁ M)
    hCl.1 (fun a => a.2.2)
  have hk0R : ∀ c ∈ k0 K k Ω, ∃ h : c ∈ SpecializationPreimageSubring s₁ M, SpecializationRestrictHom s₁ M ⟨c, h⟩ = c := by
    intro c hc
    obtain ⟨h1, h2⟩ := hOv₁ c hc
    exact ⟨⟨h1, by rw [h2]; exact hc⟩, h2⟩
  have hOv₀ : s₀.IsSpecializationOver (k0 K k Ω) := fun c hc => by
    obtain ⟨h, e⟩ := hk0R c hc
    have := hs₀τ ⟨c, h⟩
    rwa [e] at this
  obtain ⟨u₀, rd₀, rp₀, hR₀⟩ := hJR p K k Ω hp hU C hC s₀ hOv₀
  obtain ⟨u₀', rd₀', rp₀', hR₀'⟩ := hJR p K k Ω hp hU C' hC' s₀ hOv₀
  refine ⟨s₀, u₀, rd₀, rp₀, u₀', rd₀', rp₀', hOv₀, hR₀, hR₀', ?_, fun a b h => hs₀k a b h⟩
  refine ((hJ8 p K k Ω hp hU C' hC' s₀ u₀' rd₀' rp₀' hOv₀ hR₀').1 P C'.inf).mpr ?_
  intro f hf hfi
  have hfi' : f ∈ (rp₁' P).1 := by rw [hrp₁]; exact hfi
  obtain ⟨hfP, hw⟩ := (hL f hf P).1.mp hfi'
  obtain ⟨hw', hρ⟩ := (hL f hf P).2 hfi'
  rw [hrp₁] at hρ
  refine ⟨hfP, ?_⟩
  have hmem : C'.vl P f ∈ SpecializationPreimageSubring s₁ M :=
    ⟨hw', by rw [hρ]; exact PlaceValueBasics.vl_mem_of_pt_of_mem_FL hinf hf hfi⟩
  have := hs₀τ ⟨_, hmem⟩
  have e : SpecializationRestrictHom s₁ M ⟨_, hmem⟩ = C'.vl C'.inf f := hρ
  rwa [e] at this

end PadicSections.G.Mv

import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.LocalUnits
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.TriangularModMaximalIdeal
set_option autoImplicit false
open Filter Topology NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.RationalGaloisHomLine

variable {l : ℕ} [Fact l.Prime] {L : Type} [Field L] [NumberField L] (hL : ∀ x : L, ∃ r : ℚ, (r : L) = x)
  {w : HeightOneSpectrum (𝓞 L)} (h : (l : 𝓞 L) ∈ w.asIdeal)
include hL h

theorem int_surj (z : WeilDeligneTheory.F.FinitePlaceCompletion w) (hz : Valued.v z ≤ 1) : ∃ a : ℤ_[l], PhiModuleTheory.PadicCompletionRank.padicToCompletion₂ h (a : ℚ_[l]) = z := by
  set S := Set.range (fun a : ℤ_[l] => PhiModuleTheory.PadicCompletionRank.padicToCompletion₂ h (a : ℚ_[l]))
  have hc : Continuous (fun a : ℤ_[l] => PhiModuleTheory.PadicCompletionRank.padicToCompletion₂ h (a : ℚ_[l])) :=
    (PhiModuleTheory.PadicCompletionRank.phi_cont h).comp continuous_subtype_val
  have cS : IsClosed S := (isCompact_range hc).isClosed
  suffices z ∈ closure S by rw [cS.closure_eq] at this; exact this
  rw [mem_closure_iff_nhds]
  intro t ht
  have hI : {x : WeilDeligneTheory.F.FinitePlaceCompletion w | Valued.v x ≤ 1} ∈ 𝓝 z :=
    (Valued.isOpen_integer (WeilDeligneTheory.F.FinitePlaceCompletion w)).mem_nhds ((Valuation.mem_integer_iff _ _).2 hz)
  obtain ⟨x, hx1, hx2⟩ := (HeightOneSpectrum.denseRange_algebraMap L w).mem_nhds (inter_mem ht hI)
  obtain ⟨r, rfl⟩ := hL x
  have e : algebraMap L (WeilDeligneTheory.F.FinitePlaceCompletion w) (r : L) = PhiModuleTheory.PadicCompletionRank.padicToCompletion₂ h ((r : ℚ) : ℚ_[l]) := by
    rw [map_ratCast, map_ratCast]
  rw [e] at hx1 hx2
  have hr : ‖((r : ℚ) : ℚ_[l])‖ ≤ 1 := (PhiModuleTheory.PadicCompletionRank.phi_int h _).1 hx2
  exact ⟨_, hx1, ⟨⟨_, hr⟩, rfl⟩⟩

theorem units_onto : ∃ ψ : (ℤ_[l])ˣ →* WeilDeligneTheory.F.CompletionUnits w, Continuous ψ ∧ Function.Surjective ψ := by
  set φ := PhiModuleTheory.PadicCompletionRank.padicToCompletion₂ h
  let g : ℤ_[l] →* WeilDeligneTheory.F.FinitePlaceCompletion w := (φ.comp PadicInt.Coe.ringHom).toMonoidHom
  have ge : ∀ a : ℤ_[l], g a = φ (a : ℚ_[l]) := fun _ => rfl
  have vle : ∀ a : ℤ_[l], Valued.v (g a) ≤ 1 := fun a => (PhiModuleTheory.PadicCompletionRank.phi_int h _).2 a.2
  have mem : ∀ u : (ℤ_[l])ˣ, Units.map g u ∈ WeilDeligneTheory.F.CompletionUnits w := fun u => by
    rw [WeilDeligneTheory.F.mem_completionUnits_iff_valued, Units.coe_map]
    have h1 : Valued.v (g u) * Valued.v (g ↑u⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    have a1 := vle u
    have a2 := vle ↑u⁻¹
    refine le_antisymm a1 ?_
    by_contra hlt
    push Not at hlt
    have := mul_lt_one_of_lt_of_le hlt a2
    rw [h1] at this
    exact lt_irrefl _ this
  have cg : Continuous g :=
    (PhiModuleTheory.PadicCompletionRank.phi_cont h).comp (continuous_subtype_val : Continuous (fun a : ℤ_[l] => (a : ℚ_[l])))
  refine ⟨(Units.map g).codRestrict _ mem, ?_, fun y => ?_⟩
  · refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
    · exact cg.comp Units.continuous_val
    · exact cg.comp Units.continuous_coe_inv
  · have y1 : Valued.v (y.1 : WeilDeligneTheory.F.FinitePlaceCompletion w) = 1 := WeilDeligneTheory.F.mem_completionUnits_iff_valued.1 y.2
    have y2 : Valued.v ((y.1⁻¹ : (WeilDeligneTheory.F.FinitePlaceCompletion w)ˣ) : WeilDeligneTheory.F.FinitePlaceCompletion w) = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, y1, inv_one]
    obtain ⟨a, ha⟩ := int_surj hL h _ y1.le
    obtain ⟨b, hb⟩ := int_surj hL h _ y2.le
    have ab : a * b = 1 := by
      apply Subtype.ext
      apply φ.injective
      rw [PadicInt.coe_mul, map_mul, ha, hb, PadicInt.coe_one, map_one, Units.mul_inv]
    refine ⟨⟨a, b, ab, by rw [mul_comm]; exact ab⟩, Subtype.ext (Units.ext ?_)⟩
    exact ha

end ArtinGaloisProofs.RationalGaloisHomLine

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.Defs
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section D1IA
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem local_riemannRoch_condition_pole_divisor_iff {t f : F} {E : HDiv Ω F} (hE : IsDivOf Ω F t E) (m : ℕ) (V : HPlace Ω F) {u : F}
    (hu : IsUnif V u) :
    V.1.valuation f ≤ V.1.valuation u ^ (-((m • PadicSections.O.DivisorPolePart₂ E) V)) ↔
      ((t ∈ V.1 → f ∈ V.1) ∧ (t ∉ V.1 → f / t ^ m ∈ V.1)) := by
  have hv := hE V u hu
  have h0 := valuation_ne_zero_of_isUnif₄ hu
  have hH : (m • PadicSections.O.DivisorPolePart₂ E) V = (m : ℤ) * max (-(E V)) 0 := by
    rw [Finsupp.smul_apply, PadicSections.O.DivisorPolePart₂, Finsupp.mapRange_apply, nsmul_eq_mul]
  rw [hH]
  by_cases htV : t ∈ V.1
  · have hle : V.1.valuation t ≤ 1 := (V.1.valuation_le_one_iff t).2 htV
    rw [hv] at hle
    have hE0 : 0 ≤ E V := (valuation_zpow_le_zpow_iff_of_isUnif₂ hu (E V) 0).1 (by rwa [zpow_zero])
    have hmax : max (-(E V)) 0 = 0 := by omega
    rw [hmax, mul_zero, neg_zero, zpow_zero, V.1.valuation_le_one_iff]
    exact ⟨fun h => ⟨fun _ => h, fun h' => absurd htV h'⟩, fun h => h.1 htV⟩
  · have hlt : 1 < V.1.valuation t := by
      by_contra hc; push Not at hc; exact htV ((V.1.valuation_le_one_iff t).1 hc)
    rw [hv] at hlt
    have hneg : E V < 0 := by
      by_contra hc; push Not at hc
      have := (valuation_zpow_le_zpow_iff_of_isUnif₂ hu (E V) 0).2 hc
      rw [zpow_zero] at this; exact absurd hlt (not_lt.2 this)
    have hmax : max (-(E V)) 0 = -(E V) := by omega
    have e1 : -((m : ℤ) * -(E V)) = E V * m := by ring
    rw [hmax, e1, zpow_mul, zpow_natCast]
    have hne : (V.1.valuation u ^ (E V)) ^ m ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ h0)
    rw [show ((t ∈ V.1 → f ∈ V.1) ∧ (t ∉ V.1 → f / t ^ m ∈ V.1)) ↔ f / t ^ m ∈ V.1 from
      ⟨fun h => h.2 htV, fun h => ⟨fun h' => absurd h' htV, fun _ => h⟩⟩]
    rw [← V.1.valuation_le_one_iff, map_div₀, map_pow, hv, div_le_iff₀ (zero_lt_iff.2 hne), one_mul]

theorem divisor_deg_nsmul (H : HDiv Ω F) (m : ℕ) : (m • H).deg = m * H.deg := by
  induction m with
  | zero => simp [HDiv.deg]
  | succ k ih => rw [succ_nsmul, divisor_deg_add₄, ih]; push_cast; ring

end D1IA

theorem poleSpaceDimensionBound_holds : PoleSpaceDimensionBound := by
  intro l _ Ω κ F _ _ _ _ b M g hRR
  have : IsAlgClosed Ω := b.ok.1.1
  have hF : IsFunField Ω F := M.ff.1
  have ht : Transcendental Ω M.t := M.ff.2.1
  obtain ⟨-, hu, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  obtain ⟨⟨E, hE⟩, hdeg⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds Ω F hF M.t ht
  obtain ⟨hfd, hn⟩ := hdeg E hE
  have hn1 : 1 ≤ Module.finrank Ω⟮M.t⟯ F := Module.finrank_pos
  refine ⟨2 * g, fun m hm => ?_⟩
  have hset : {f : F | MemPoleMultipleSpace M m f} = {f | InL (m • PadicSections.O.DivisorPolePart₂ E) f} := by
    ext f
    simp only [Set.mem_ofPred_eq, MemPoleMultipleSpace, InL]
    constructor
    · intro h V u hu'
      exact (local_riemannRoch_condition_pole_divisor_iff hE m V hu').2 ⟨h.1 V, h.2 V⟩
    · intro h
      refine ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩
      · obtain ⟨u, hu'⟩ := hu Q
        exact ((local_riemannRoch_condition_pole_divisor_iff hE m Q hu').1 (h Q u hu')).1 hQ
      · obtain ⟨u, hu'⟩ := hu Q
        exact ((local_riemannRoch_condition_pole_divisor_iff hE m Q hu').1 (h Q u hu')).2 hQ
  have hspan : Submodule.span Ω {f : F | MemPoleMultipleSpace M m f} = LSp (m • PadicSections.O.DivisorPolePart₂ E) := by
    rw [hset]; rfl
  have hdm : (m • PadicSections.O.DivisorPolePart₂ E).deg = m * Module.finrank Ω⟮M.t⟯ F := by
    rw [divisor_deg_nsmul, ← hn]
  have hmn : (m : ℤ) ≤ m * Module.finrank Ω⟮M.t⟯ F := by
    exact_mod_cast Nat.le_mul_of_pos_right m hn1
  have hm' : (2 * g : ℤ) ≤ m := by exact_mod_cast hm
  have hr := hRR (m • PadicSections.O.DivisorPolePart₂ E) (by rw [hdm]; omega)
  rw [hspan]
  refine ⟨?_, ?_⟩
  · have hpos : 0 < Module.finrank Ω (LSp (m • PadicSections.O.DivisorPolePart₂ E)) := by
      have : (0 : ℤ) < Module.finrank Ω (LSp (m • PadicSections.O.DivisorPolePart₂ E)) := by rw [hr, hdm]; omega
      exact_mod_cast this
    exact Module.finite_of_finrank_pos hpos
  · rw [hr, hdm]

end PadicSections.G.LocalCurveModels

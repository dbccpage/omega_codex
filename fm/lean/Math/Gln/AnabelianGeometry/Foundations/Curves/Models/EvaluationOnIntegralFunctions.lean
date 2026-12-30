import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.LocalRing
import Gln.AnabelianGeometry.Foundations.Statements.Models.BoundedDegreePoints
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
open ZeroSetFiniteness ValuationChartEvaluation
namespace EvaluationHomUniqueness
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

def cH (u : F) : b.O →+* IntegralClosureSubalgebra.I b u where
  toFun c := cst u c
  map_one' := Subtype.ext (by simp [cst])
  map_mul' c d := Subtype.ext (by simp [cst])
  map_zero' := Subtype.ext (by simp [cst])
  map_add' c d := Subtype.ext (by simp [cst])

def evI (u : F) (p : Polynomial b.O) : IntegralClosureSubalgebra.I b u := p.eval₂ (cH u) ⟨u, IntegralClosureSubalgebra.mem_u u⟩

theorem evI_coe_eq_eval2 (u : F) (p : Polynomial b.O) : (evI u p).1 = p.eval₂ (ArtinSchreierPicard.up b.O) u := by
  have h := Polynomial.hom_eval₂ p (cH (b := b) u) (IntegralClosureSubalgebra.I b u).val.toRingHom ⟨u, IntegralClosureSubalgebra.mem_u u⟩
  exact h

theorem ringHom_evI_eq_eval_map (u : F) (φ : IntegralClosureSubalgebra.I b u →+* κ) (hφ : ∀ c, φ (cst u c) = b.r c) (p : Polynomial b.O) :
    φ (evI u p) = (p.map b.r).eval (φ ⟨u, IntegralClosureSubalgebra.mem_u u⟩) := by
  rw [Polynomial.eval_map, evI, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun c => hφ c

end EvaluationHomUniqueness
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
open ZeroSetFiniteness ValuationChartEvaluation
namespace EvaluationHomUniqueness
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem hom_eq {u : F} (φ ψ : IntegralClosureSubalgebra.I b u →+* κ)
    (hφ : ∀ c, φ (cst u c) = b.r c) (hψ : ∀ c, ψ (cst u c) = b.r c)
    (h0 : φ ⟨u, IntegralClosureSubalgebra.mem_u u⟩ = ψ ⟨u, IntegralClosureSubalgebra.mem_u u⟩)
    (N : ℕ) (e : Fin N → F) (he : ∀ s, e s ∈ IntegralOverChart b u)
    (hrep : ∀ a ∈ IntegralOverChart b u, ∃ (p : Fin N → Polynomial b.O) (d : Polynomial b.O), d.map b.r = 1 ∧
      d.eval₂ (ArtinSchreierPicard.up b.O) u * a = ∑ s, (p s).eval₂ (ArtinSchreierPicard.up b.O) u * e s)
    (hes : ∀ s, φ ⟨e s, he s⟩ = ψ ⟨e s, he s⟩) : φ = ψ := by
  ext x
  obtain ⟨p, d, hd, hx⟩ := hrep x.1 x.2
  have key : evI u d * x = ∑ s, evI u (p s) * ⟨e s, he s⟩ := by
    apply Subtype.val_injective
    rw [MulMemClass.coe_mul, evI_coe_eq_eval2, hx, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MulMemClass.coe_mul, evI_coe_eq_eval2]
  have hφk := congrArg φ key
  have hψk := congrArg ψ key
  rw [map_mul, ringHom_evI_eq_eval_map u φ hφ, hd, Polynomial.eval_one, one_mul, map_sum] at hφk
  rw [map_mul, ringHom_evI_eq_eval_map u ψ hψ, hd, Polynomial.eval_one, one_mul, map_sum] at hψk
  rw [hφk, hψk]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, map_mul, ringHom_evI_eq_eval_map u φ hφ, ringHom_evI_eq_eval_map u ψ hψ, h0, hes s]

end EvaluationHomUniqueness

open EvaluationHomUniqueness in
theorem exists_finset_over_iff_val_reduces_zero (hM1 : M1) {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (w : M.SpecialFibrePlace) :
    ∃ T : Finset F, ∀ Q, M.PlaceReducesTo₂ Q w ↔ ∀ x ∈ T, ∃ c : b.O, Val Q x c.1 ∧ b.r c = 0 := by
  have hu := chart_eq_parameter_or_inv M w
  obtain ⟨-, -, N, e, he, hrep, -⟩ := hM1 l Ω κ F b M (M.ch w) hu
  choose ce hce using fun s => b.ok.2.1 (specialFibrePointHom M hM1 w ⟨e s, he s⟩)
  obtain ⟨cu, hcu⟩ := b.ok.2.1 (specialFibrePointHom M hM1 w ⟨M.ch w, IntegralClosureSubalgebra.mem_u _⟩)
  refine ⟨insert (M.ch w - algebraMap Ω F cu) (Finset.univ.image fun s => e s - algebraMap Ω F (ce s)),
    fun Q => ⟨?_, ?_⟩⟩
  · intro hQ x hx
    have gen : ∀ (a : IntegralClosureSubalgebra.I b (M.ch w)) (c : b.O), specialFibrePointHom M hM1 w a = b.r c →
        ∃ c' : b.O, Val Q (a.1 - algebraMap Ω F c) c'.1 ∧ b.r c' = 0 := by
      intro a c hac
      obtain ⟨c', h1, h2⟩ := hQ (a - cst (M.ch w) c).1 (a - cst (M.ch w) c).2
      refine ⟨c', h1, ?_⟩
      have h3 := val_red_specialFibrePointHom M hM1 w (a - cst (M.ch w) c)
      rw [map_sub, specialFibrePointHom_const, hac, sub_self] at h3
      exact val_uniq h2 h3
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact gen ⟨M.ch w, IntegralClosureSubalgebra.mem_u _⟩ cu hcu.symm
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
      exact gen ⟨e s, he s⟩ (ce s) (hce s).symm
  · intro hT
    obtain ⟨c', hc'1, hc'2⟩ := hT _ (Finset.mem_insert_self _ _)
    have hv : Val Q (M.ch w) (c'.1 + cu.1) := by
      have := val_add hc'1 (val_alg (W := Q) cu.1)
      rwa [sub_add_cancel] at this
    have hQu : M.ch w ∈ cQ M Q := ⟨mem_of_val' hv, c'.1 + cu.1, add_mem c'.2 cu.2, hv⟩
    have gen2 : ∀ (a : IntegralClosureSubalgebra.I b (M.ch w)) (c : b.O), specialFibrePointHom M hM1 w a = b.r c →
        (∃ c' : b.O, Val Q (a.1 - algebraMap Ω F c) c'.1 ∧ b.r c' = 0) → b.r (rho M Q hQu a) = specialFibrePointHom M hM1 w a := by
      intro a c hac ⟨c'', h1, h2⟩
      have h4 := val_add h1 (val_alg (W := Q) c.1)
      rw [sub_add_cancel] at h4
      have h5 : (rho M Q hQu a).1 = c''.1 + c.1 := val_uniq (rho_spec M Q hQu a) h4
      have h6 : rho M Q hQu a = c'' + c := Subtype.ext h5
      rw [h6, map_add, h2, zero_add, hac]
    have heq : (b.r).comp (rho M Q hQu) = specialFibrePointHom M hM1 w := by
      refine hom_eq _ _ (fun c => by rw [RingHom.comp_apply, rho_cst]) (fun c => specialFibrePointHom_const M hM1 w c) ?_ N e he hrep ?_
      · exact gen2 _ cu hcu.symm ⟨c', hc'1, hc'2⟩
      · intro s
        exact gen2 _ (ce s) (hce s).symm (hT _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩)))
    intro a ha
    refine ⟨rho M Q hQu ⟨a, ha⟩, rho_spec M Q hQu ⟨a, ha⟩, ?_⟩
    have := val_red_specialFibrePointHom M hM1 w ⟨a, ha⟩
    rwa [← heq] at this

theorem X.lz_of_m1 (hM1 : M1) : X.LocalElementsAreFractions := by
  intro l _ Ω κ F _ _ _ _ b M w
  exact ⟨exists_chart_fraction_of_regular hM1 M w, exists_finset_over_iff_val_reduces_zero hM1 M w⟩

end PadicSections.G.LocalCurveModels

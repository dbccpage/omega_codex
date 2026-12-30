import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LinearIndependence

noncomputable section

open Classical

namespace PadicSections.G.LocalBaseChange₂

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def RegularFunctionLocalQuotient : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ L : Subfield k, SL p L → ∀ J : Finset C.F,
    Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) = C.FunctionSubfieldOver (k0 k k Ω) →
    (∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y]) →
    ∀ V : C.CurvePlace₂, C.IsRationalPointOver (k0 k k Ω) V → ∀ h ∈ C.FunctionSubfieldOver (k0 k k Ω), h ∈ V.1 →
      ∃ b c : C.F, b ∈ Algebra.adjoin k ((PadicSections.G.ConstantModelFreeness.F1 C L J : Set C.F) ∩ (V.1 : Set C.F)) ∧
        c ∈ Algebra.adjoin k ((PadicSections.G.ConstantModelFreeness.F1 C L J : Set C.F) ∩ (V.1 : Set C.F)) ∧
        V.1.valuation c = 1 ∧ h * c = b

theorem loc_of (hB : RegularFunctionLocalQuotient) : PadicSections.G.ConstantModelFreeness.Loc := by
  intro p k Ω _ _ _ hp hU C hC L hSL J hJg hJd V hV h hh hhV
  have : Fact p.Prime := ⟨hp⟩
  have hk : CharP k p := hU.1
  have hCF : CharP C.F p := charP_of_injective_algebraMap (algebraMap k C.F).injective p
  set F1 := PadicSections.G.ConstantModelFreeness.F1 C L J
  set T : Set C.F := (F1 : Set C.F) ∩ (V.1 : Set C.F)
  set S := Algebra.adjoin k T with hS
  have hTmon : ∀ z ∈ Submonoid.closure T, z ∈ T := by
    intro z hz
    refine (Submonoid.closure_le (S := (F1.toSubmonoid ⊓ V.1.toSubring.toSubmonoid))).2 ?_ hz
    intro w hw
    exact ⟨hw.1, hw.2⟩
  have hrep : ∀ w ∈ S, ∃ (m : ℕ) (δ : Fin m → k) (g : Fin m → C.F), (∀ l, g l ∈ T) ∧
      w = ∑ l, δ l • g l := by
    intro w hw
    have hw' : w ∈ Submodule.span k (Submonoid.closure T : Set C.F) := by
      rw [← Algebra.adjoin_eq_span]
      exact hw
    obtain ⟨m, δ, g, hg⟩ := Submodule.mem_span_set'.1 hw'
    exact ⟨m, δ, fun l => (g l : C.F), fun l => hTmon _ (g l).2, hg.symm⟩
  obtain ⟨b, c, hbS, hcS, hcv, hhc⟩ := hB p k Ω hp hU C hC L hSL J hJg hJd V hV h hh hhV
  obtain ⟨mc, γ, cj, hcj, hceq⟩ := hrep c hcS
  have he : ∀ j, ∃ e : ℕ, γ j ^ p ^ e ∈ L := fun j => hSL.2 (γ j)
  choose e he using he
  set E := ∑ j, e j with hE
  have hmono : ∀ (a : k) (e₁ e₂ : ℕ), e₁ ≤ e₂ → a ^ p ^ e₁ ∈ L → a ^ p ^ e₂ ∈ L := by
    intro a e₁ e₂ h12 ha
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h12
    rw [pow_add, pow_mul]
    exact L.pow_mem ha _
  have hγq : ∀ j, γ j ^ p ^ E ∈ L := fun j =>
    hmono _ _ _ (Finset.single_le_sum (fun i _ => Nat.zero_le (e i)) (Finset.mem_univ j)) (he j)
  set q := p ^ E with hq
  have hq0 : 0 < q := pow_pos hp.pos _
  have hcq : c ^ q = ∑ j, (γ j ^ q) • cj j ^ q := by
    rw [hceq, hq, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_pow]
  have hcqF : c ^ q ∈ F1 := by
    rw [hcq]
    refine F1.sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    refine F1.mul_mem ?_ (F1.pow_mem (hcj j).1 _)
    exact Subfield.subset_closure (Or.inl ⟨_, hγq j, rfl⟩)
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hcv
    exact zero_ne_one hcv
  have hcqv : V.1.valuation (c ^ q) = 1 := by rw [map_pow, hcv, one_pow]
  have hcq0 : c ^ q ≠ 0 := pow_ne_zero _ hc0
  have hbq : b * c ^ (q - 1) ∈ S := S.mul_mem hbS (S.pow_mem hcS _)
  obtain ⟨m, δ, g, hg, hbeq⟩ := hrep _ hbq
  have hhq : h = b * c ^ (q - 1) / c ^ q := by
    rw [← hhc, mul_assoc, ← pow_succ', Nat.sub_add_cancel hq0, mul_div_cancel_right₀ _ hcq0]
  refine ⟨m, δ, fun l => g l / c ^ q, fun l => ⟨F1.div_mem (hg l).1 hcqF, ?_⟩, ?_⟩
  · have hinv : (c ^ q)⁻¹ ∈ V.1 := by
      exact (ValuationSubring.valuation_le_one_iff V.1 _).1 (by rw [map_inv₀, hcqv, inv_one])
    show g l / c ^ q ∈ V.1
    rw [div_eq_mul_inv]
    exact V.1.mul_mem _ _ (hg l).2 hinv
  · rw [hhq, hbeq, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_div_assoc]

end PadicSections.G.LocalBaseChange₂

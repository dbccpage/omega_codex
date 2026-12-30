import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DoublePointIndex

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem exists_basis_adapted_to_double_point (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {B₁ : C.Dv} (V : C.CurvePlace₂)
    (h0 : Φ.D₀ ≤ B₁) {n : ℕ} (f₁ : Module.Basis (Fin n) Ω (B.LSp B₁)) :
    ∃ f₂ : Module.Basis (Fin (n + 2)) Ω (B.LSp (B₁ + Finsupp.single V 2)),
      (∀ j, (f₂ (Fin.castSucc (Fin.castSucc j)) : C.F) = f₁ j) ∧
      C.cf V (Φ.t V) (B₁ V + 1) (f₂ (Fin.last n).castSucc) = 1 ∧
      C.cf V (Φ.t V) (B₁ V + 2) (f₂ (Fin.last n).castSucc) = 0 ∧
      C.cf V (Φ.t V) (B₁ V + 1) (f₂ (Fin.last (n + 1))) = 0 ∧
      C.cf V (Φ.t V) (B₁ V + 2) (f₂ (Fin.last (n + 1))) = 1 := by
  have hd := place_deg_eq_one_of_hasLaurentCoefficients hc Φ
  have hle := le_add_single_two B₁ V
  have hL := riemannRochSpace_LSp_mono (C := C) hle
  haveI : FiniteDimensional Ω (B.LSp (B₁ + Finsupp.single V 2)) := (hC.2.1.1 _).1
  haveI : FiniteDimensional Ω (B.LSp B₁) := (hC.2.1.1 _).1
  have r₁ : Module.finrank Ω (B.LSp B₁) = n := by
    rw [Module.finrank_eq_card_basis f₁, Fintype.card_fin]
  have r₂ : Module.finrank Ω (B.LSp (B₁ + Finsupp.single V 2)) = n + 2 := by
    have a := finrank_riemannRochSpace_eq_card_poleIndex hC hc Φ h0
    have b := finrank_riemannRochSpace_eq_card_poleIndex hC hc Φ (h0.trans hle)
    have ca := (finite_poleIndex_and_card_eq_deg_sub_deg hd h0).2
    have cb := (finite_poleIndex_and_card_eq_deg_sub_deg hd (h0.trans hle)).2
    have dd := deg_add_single_two hd B₁ V
    have : (Module.finrank Ω (B.LSp (B₁ + Finsupp.single V 2)) : ℤ) = (n : ℤ) + 2 := by
      rw [← r₁]; linarith
    exact_mod_cast this
  have hV := add_single_two_apply B₁ V V
  rw [if_pos rfl] at hV
  let x1 : C.I B₁ (B₁ + Finsupp.single V 2) := ⟨(V, B₁ V + 1), by
    show B₁ V < B₁ V + 1 ∧ B₁ V + 1 ≤ (B₁ + Finsupp.single V 2 : C.Dv) V
    omega⟩
  let x2 : C.I B₁ (B₁ + Finsupp.single V 2) := ⟨(V, B₁ V + 2), by
    show B₁ V < B₁ V + 2 ∧ B₁ V + 2 ≤ (B₁ + Finsupp.single V 2 : C.Dv) V
    omega⟩
  let ψ : B.LSp (B₁ + Finsupp.single V 2) →ₗ[Ω] (Fin 2 → Ω) :=
    LinearMap.pi fun i => (LinearMap.proj (![x1, x2] i)).comp (laurentCoeffLinearMap₂ hc Φ B₁ _)
  have hψ0 : ∀ f, ψ f 0 = C.cf V (Φ.t V) (B₁ V + 1) (f : C.F) := fun f => rfl
  have hψ1 : ∀ f, ψ f 1 = C.cf V (Φ.t V) (B₁ V + 2) (f : C.F) := fun f => rfl
  have hker : ∀ f, ψ f = 0 ↔ (f : C.F) ∈ B.LSp B₁ := by
    intro f
    rw [← forall_coeff_eq_zero_iff_mem_riemannRochSpace hc Φ f.2]
    constructor
    · intro h x
      rcases poleIndex_add_single_two_cases B₁ V x with hx | hx
      · have := congrFun h 0
        rw [hψ0] at this
        rw [hx]; exact this
      · have := congrFun h 1
        rw [hψ1] at this
        rw [hx]; exact this
    · intro h
      funext i
      fin_cases i
      · exact h x1
      · exact h x2
  have hkerEq : LinearMap.ker ψ = (B.LSp B₁).comap (B.LSp (B₁ + Finsupp.single V 2)).subtype := by
    ext f
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, hker]
  have hkr : Module.finrank Ω (LinearMap.ker ψ) = n := by
    rw [hkerEq, (Submodule.comapSubtypeEquivOfLe hL).finrank_eq, r₁]
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hrange : LinearMap.range ψ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    omega
  have hsurj := LinearMap.range_eq_top.1 hrange
  obtain ⟨u₁, hu₁⟩ := hsurj (Pi.single 0 1)
  obtain ⟨u₂, hu₂⟩ := hsurj (Pi.single 1 1)
  let g : Fin (n + 2) → B.LSp (B₁ + Finsupp.single V 2) :=
    Fin.snoc (α := fun _ => B.LSp (B₁ + Finsupp.single V 2))
      (Fin.snoc (α := fun _ => B.LSp (B₁ + Finsupp.single V 2))
        (fun j => (⟨f₁ j, hL (f₁ j).2⟩ : B.LSp (B₁ + Finsupp.single V 2))) u₁) u₂
  have g0 : ∀ j, g (Fin.castSucc (Fin.castSucc j)) = ⟨f₁ j, hL (f₁ j).2⟩ := by
    intro j; simp [g]
  have g1 : g (Fin.last n).castSucc = u₁ := by simp [g]
  have g2 : g (Fin.last (n + 1)) = u₂ := by simp [g]
  have hz : ∀ j, ψ ⟨f₁ j, hL (f₁ j).2⟩ = 0 := fun j => (hker _).2 (f₁ j).2
  have li : LinearIndependent Ω g := by
    rw [Fintype.linearIndependent_iff]
    intro c hcs
    have hψs := congrArg ψ hcs
    rw [map_sum, map_zero, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hψs
    simp only [map_smul, g0, g1, g2, hz, hu₁, hu₂, smul_zero, Finset.sum_const_zero,
      zero_add] at hψs
    have c1 : c (Fin.last n).castSucc = 0 := by
      have := congrFun hψs 0
      simpa using this
    have c2 : c (Fin.last (n + 1)) = 0 := by
      have := congrFun hψs 1
      simpa using this
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, c1, c2] at hcs
    simp only [g0, zero_smul, add_zero] at hcs
    have hcs' : (∑ j, c (Fin.castSucc (Fin.castSucc j)) • f₁ j : B.LSp B₁) = 0 := by
      apply Subtype.ext
      have := congrArg Subtype.val hcs
      simpa using this
    have hc0 := Fintype.linearIndependent_iff.1 f₁.linearIndependent _ hcs'
    intro i
    refine Fin.lastCases c2 (fun i' => ?_) i
    exact Fin.lastCases c1 (fun j => hc0 j) i'
  refine ⟨basisOfLinearIndependentOfCardEqFinrank li (by rw [Fintype.card_fin, r₂]), ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [coe_basisOfLinearIndependentOfCardEqFinrank, g0]
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank, g1, ← hψ0, hu₁]; simp
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank, g1, ← hψ1, hu₁]; simp
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank, g2, ← hψ0, hu₂]; simp
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank, g2, ← hψ1, hu₂]; simp

end Cv

end PadicSections.G.ThetaVarieties

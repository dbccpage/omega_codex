import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.LinearProjection
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.RootRationality
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties CharacterProjectionAdditive ProjectionEigenSubmodule

theorem cartierFixedBasis_of_cartier (hFt : FiniteDimensionalCharPStatement) (hLD : PlaceDivisorFirstStatement) (hCa0 : CartierOperatorStatement) (hAu0 : CurveAutomorphismProperties) (hDe2 : DerivationStatementTwo) : CartierFixedBasis := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ G _ _ ρ ε hG hρ hOd
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  haveI hkc : IsAlgClosed k := hU.2.1.isAlgClosed
  have : CharP K p := hU.1
  haveI hck : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  have hcΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hCa := hCa0 p K k Ω hp hU C hC Δ
  set n := Fintype.card G
  have hn0 : (n : Ω) ≠ 0 := by rw [Ne, CharP.cast_eq_zero_iff Ω p]; exact hG
  have hk0 : ∀ a : k, algebraMap k Ω a ∈ k0 K k Ω := fun a => ⟨a, rfl⟩
  letI : Module k C.F := Module.compHom C.F (algebraMap k Ω)
  have hsm : ∀ (a : k) (w : C.F), a • w = (algebraMap k Ω a) • w := fun a w => rfl
  have hsmk : ∀ c : Ω, c ∈ k0 K k Ω → ∀ w ∈ C.FunctionSubfieldOver (k0 K k Ω), c • w ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
    intro c hc w hw
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)) hw
  let Wk : Submodule k C.F :=
    { carrier := {w | w ∈ Δ.FormsWithBoundedPoles 0 ∧ w ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ Δ.eh ρ ε w = (n : Ω) • w}
      add_mem' := by
        rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
        exact ⟨Submodule.add_mem _ hx1 hy1, add_mem hx2 hy2, by rw [eh_map_add, hx3, hy3, smul_add]⟩
      zero_mem' := ⟨Submodule.zero_mem _, zero_mem _, by rw [eh_map_zero, smul_zero]⟩
      smul_mem' := by
        rintro a x ⟨hx1, hx2, hx3⟩
        rw [hsm]
        exact ⟨Submodule.smul_mem _ _ hx1, hsmk _ (hk0 a) x hx2, by rw [eh_map_smul, hx3, smul_comm]⟩ }
  have hWk : ∀ w, w ∈ Wk ↔ w ∈ Δ.FormsWithBoundedPoles 0 ∧ w ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ Δ.eh ρ ε w = (n : Ω) • w :=
    fun w => Iff.rfl
  have hfd0 : FiniteDimensional Ω (Δ.FormsWithBoundedPoles 0) := ((hC.2.1).1 _).1
  have hOmk : Δ.FormsWithBoundedPoles 0 = Submodule.span Ω ((Δ.FormsWithBoundedPoles 0 : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)) := by
    have := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).1 0
    simpa [CoordinateDerivation₂.FormsWithBoundedPoles, Cv.nInf, Cv.IsSpannedOverSubfield] using this
  set N := Module.finrank Ω (Δ.FormsWithBoundedPoles 0) with hN
  obtain ⟨b, hbS, -, hbsp⟩ := BasisFromSpanningSet.basis_in (Δ.FormsWithBoundedPoles 0) _ hOmk N hN.symm
  let L0 := ↥(k0 K k Ω)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L0 Ω)
    (LinearMap.ker_eq_bot.2 (algebraMap L0 Ω).injective)
  have hπb : ∀ c : L0, π (c : Ω) = c := fun c => by
    have := LinearMap.congr_fun hπ c
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.id_apply] at this
    exact this
  have hWb : ∀ w ∈ Wk, w ∈ Submodule.span k (Set.range b) := by
    intro w hw
    have hwO : w ∈ Submodule.span Ω (Set.range b) := by rw [hbsp]; exact hw.1
    obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hwO
    have hz : ∑ i : Fin (N + 1), (Fin.cons 1 (fun i => -cc i) : Fin (N + 1) → Ω) i •
        (Fin.cons w b : Fin (N + 1) → C.F) i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul, Finset.sum_neg_distrib, hcc,
        add_neg_cancel]
    have hx : ∀ i, (Fin.cons w b : Fin (N + 1) → C.F) i ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hw.2.1
      · simpa using (hbS i).2
    have h1 := hLD p K k Ω hp hU C hC (k0 K k Ω) π (N + 1) _ _ hx hz
    rw [Fin.sum_univ_succ] at h1
    simp only [Fin.cons_zero, Fin.cons_succ, map_neg] at h1
    rw [show π 1 = 1 from by simpa using hπb 1] at h1
    simp only [IntermediateField.coe_one, one_smul, IntermediateField.coe_neg, neg_smul,
      Finset.sum_neg_distrib] at h1
    have hw' : w = ∑ i, ((π (cc i) : L0) : Ω) • b i := by
      linear_combination h1
    have hd : ∀ i, ∃ d : k, algebraMap k Ω d = ((π (cc i) : L0) : Ω) := fun i => (π (cc i)).2
    choose d hd using hd
    rw [hw']
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← hd i, ← hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  haveI : FiniteDimensional k Wk := by
    haveI : FiniteDimensional k (Submodule.span k (Set.range b)) :=
      FiniteDimensional.span_of_finite k (Set.finite_range b)
    exact Submodule.finiteDimensional_of_le (fun w hw => hWb w hw)
  have hCaA : ∀ x y, Δ.CartierOperator p (x + y) = Δ.CartierOperator p x + Δ.CartierOperator p y := hCa.2.1.1
  let CaA : C.F →+ C.F := AddMonoidHom.mk' (Δ.CartierOperator p) hCaA
  have hCaW : ∀ w ∈ Wk, Δ.CartierOperator p w ∈ Wk := by
    rintro w ⟨h1, h2, h3⟩
    refine ⟨?_, cartier_mem_functionsOver_of_closed hDe2 p K k Ω hp hU C hC Δ (baseConstantField_closed_of_universal hU) h2, ?_⟩
    · have := hCa.2.2.2.2.1 0 w (by simpa using h1)
      simpa using this
    · rw [← cartier_characterSum_comm hCa0 hAu0 hp hU hC Δ ρ ε hρ, h3, Nat.cast_smul_eq_nsmul,
        Nat.cast_smul_eq_nsmul]
      show CaA (n • w) = n • CaA w
      exact map_nsmul CaA n w
  let CaW : Wk →+ Wk := AddMonoidHom.mk' (fun v => ⟨Δ.CartierOperator p v, hCaW v v.2⟩)
    (fun x y => Subtype.ext (hCaA x y))
  have hCaWv : ∀ v : Wk, ((CaW v : Wk) : C.F) = Δ.CartierOperator p v := fun v => rfl
  have hsemi : ∀ (a : k) (v : Wk), CaW (a ^ p • v) = a • CaW v := by
    intro a v
    apply Subtype.ext
    rw [hCaWv, Submodule.coe_smul, Submodule.coe_smul, hCaWv, hsm, hsm, Algebra.smul_def,
      Algebra.smul_def, map_pow, map_pow, hCa.2.1.2.1]
  have hinj : Function.Injective CaW := by
    refine (injective_iff_map_eq_zero CaW).2 fun v hv => ?_
    have hv' : Δ.CartierOperator p v = 0 := congrArg Subtype.val hv
    obtain ⟨h1, -, h3⟩ := v.2
    have h4 : Δ.CartierOperator p (Δ.eh ρ ε v) = 0 := by
      rw [h3, Nat.cast_smul_eq_nsmul]
      show CaA (n • (v : C.F)) = 0
      rw [map_nsmul]
      show n • Δ.CartierOperator p v = 0
      rw [hv', smul_zero]
    have h5 := hOd.2.2.2 v h1 h4
    rw [h3] at h5
    exact Subtype.ext ((smul_eq_zero.1 h5).resolve_left hn0)
  have hsurj : Function.Surjective CaW := by
    let bk := Module.finBasis k Wk
    have hli : LinearIndependent k (fun i => CaW (bk i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h1 : CaW (∑ j, c j ^ p • bk j) = 0 := by
        rw [map_sum]; simp only [hsemi]; exact hc
      have h2 := hinj (h1.trans (map_zero CaW).symm)
      have h3 := (Fintype.linearIndependent_iff.1 bk.linearIndependent) (fun j => c j ^ p) h2 i
      exact (pow_eq_zero_iff hp.ne_zero).1 h3
    have hsp : Submodule.span k (Set.range fun i => CaW (bk i)) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank' (by simp)
    intro v
    have hv : v ∈ Submodule.span k (Set.range fun i => CaW (bk i)) := hsp ▸ Submodule.mem_top
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hv
    refine ⟨∑ i, (e i ^ p) • bk i, ?_⟩
    rw [map_sum]; simp only [hsemi]; exact he
  have hFix := (hFt p k Wk hp CaW hsemi ⟨hinj, hsurj⟩).1
  set Sfix : Set C.F := {x | x ∈ Wk ∧ Δ.CartierOperator p x = x} with hSfix
  have htr : ∀ v : Wk, (v : C.F) ∈ Submodule.span Ω Sfix := by
    intro v
    have hv : v ∈ Submodule.span k {v : Wk | CaW v = v} := by rw [hFix]; trivial
    induction hv using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x.2, congrArg Subtype.val hx⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [Submodule.coe_smul, hsm]; exact Submodule.smul_mem _ _ hx
  let Sε : Submodule Ω C.F := EigenSubmodule₂ Δ ρ ε (n : Ω) ⊓ Δ.FormsWithBoundedPoles 0
  have hfdS : FiniteDimensional Ω Sε := Submodule.finiteDimensional_of_le inf_le_right
  have hS : Sε = Submodule.span Ω Sfix := by
    apply le_antisymm
    · rintro w ⟨hw1, hw2⟩
      have h1 := eigenForms_mem_span_rational hAu0 hDe2 p K k Ω hp hU C hC Δ ρ ε hG hρ hOd (n : Ω) (Or.inl rfl) w
        hw2 hw1
      refine (Submodule.span_le.2 ?_) h1
      intro x hx
      exact htr ⟨x, hx⟩
    · refine Submodule.span_le.2 ?_
      rintro x ⟨hxW, -⟩
      exact ⟨hxW.2.2, hxW.1⟩
  obtain ⟨h, hhS, hli, hsph⟩ := BasisFromSpanningSet.basis_in Sε Sfix hS _ rfl
  refine ⟨_, h, fun i => ⟨(hhS i).1.1, (hhS i).1.2.1, (hhS i).2, ?_⟩, hli, ?_⟩
  · rw [(hhS i).1.2.2, Nat.cast_smul_eq_nsmul]
  · intro w hw he
    rw [hsph]
    exact ⟨show Δ.eh ρ ε w = (n : Ω) • w by rw [he, Nat.cast_smul_eq_nsmul], hw⟩

end PadicSections.G.Mv
